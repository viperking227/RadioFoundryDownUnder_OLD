#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 The RadioFoundry Authors
"""
KISS TNC probe and monitor for a RadioFoundry radio (docs/spec/aprs.md 8).

    kiss_probe.py --port /dev/ttyACM0 | udp:192.168.10.1 | tcp:192.168.10.1[:8001]
                  [probe | monitor | send | raw on|off] [--from CALL] [--to CALL]
                  [--digis WIDE1-1] [--pid 0xF0] [--text "hello" | --hex 0102ff]
                  [--no-fcs] [--keep-raw] [--wait 1.5] [--baud 115200] [-v]

The radio is a KISS TNC on its host port while the KISS setting is on (Tools > APRS > KISS on USB, or
`rfoundry_debug.py aprs set kiss 1`); in USB network mode the same port answers UDP, and TCP 8001 is the
radio's own KISS-over-TCP port (core/net/kiss_tcp.c). Two dialects share those ports:

- APRS mode, the default: a data frame carries an AX.25 frame without its FCS, its source must be the radio's
  callsign, only UI frames with no layer 3 go out, only APRS frames come back, and the radio takes a burst of
  three frames then one per 10 s.
- General packet mode (set.aprs_kiss_raw, or a SetHardware 'R' frame - this tool's `raw on`): a data frame is a
  whole over-the-air frame with its FCS on the end, of any addresses and any control / protocol identifier, both
  ways, at a burst of six then one per 500 ms.

`probe` drives both dialects and says what each command is for, so a program that cannot drive the radio can be
told from a radio that is not configured. The radio's own side of it is not visible on the port: watch that with
`rfoundry_debug.py aprs` (aprs.host_in, aprs.host_dropped, aprs.host_out, aprs.rf_sent, aprs.rx_frames).
"""
import argparse
import socket
import sys
import time

FEND, FESC, TFEND, TFESC = 0xC0, 0xDB, 0xDC, 0xDD
CMD_DATA, CMD_SETHW, CMD_RETURN = 0x00, 0x06, 0xFF
CMD_SETPARAMS = 0x01						# SetHardwareParams, the extended commands' reply
TAG_RAW = ord("R")						# SetHardware: general packet mode on/off (8.3)
PID_NL3, PID_NETROM, CONTROL_UI = 0xF0, 0xCC, 0x03
AX25_MIN = 18							# two addresses, control, PID, FCS


def kiss_encode(cmd, payload=b""):
    """One KISS frame: FEND, the type byte, the escaped payload, FEND."""
    out = bytearray([FEND, cmd & 0x0F])
    for b in payload:
        if b == FEND:
            out += bytes([FESC, TFEND])
        elif b == FESC:
            out += bytes([FESC, TFESC])
        else:
            out.append(b)
    out.append(FEND)
    return bytes(out)


class KissDecoder:
    """KISS frames as they arrive, FEND to FEND. Empty frames (keepalives) are skipped."""

    def __init__(self):
        self.buf = bytearray()
        self.esc = False
        self.open = False

    def feed(self, data):
        frames = []
        for b in data:
            if b == FEND:
                if self.open and self.buf:
                    frames.append(bytes(self.buf))
                self.buf = bytearray()
                self.esc = False
                self.open = True
            elif self.open:
                if self.esc:
                    self.esc = False
                    self.buf.append(FEND if b == TFEND else FESC if b == TFESC else b)
                elif b == FESC:
                    self.esc = True
                else:
                    self.buf.append(b)
        return frames


PROBE_DECODER = KissDecoder()		# probe / send / raw share one: a reply can arrive in pieces


def ax25_fcs(data):
    """CRC-16 of HDLC / AX.25 as core/aprs/ax25.c computes it, appended low byte first."""
    crc = 0xFFFF
    for b in data:
        crc ^= b
        for _ in range(8):
            crc = (crc >> 1) ^ 0x8408 if crc & 1 else crc >> 1
    return (~crc) & 0xFFFF


def addr_name(seven):
    call = "".join(chr((c >> 1) & 0x7F) for c in seven[:6]).rstrip()
    ssid = (seven[6] >> 1) & 0x0F
    return call + ("" if ssid == 0 else "-%d" % ssid), bool(seven[6] & 1)


def ax25_decode(frame):
    """An AX.25 frame's parts, or None. The FCS is not guessed at: take it off first."""
    naddr = 0
    while (naddr + 1) * 7 <= len(frame) and naddr <= 10:
        naddr += 1
        if frame[naddr * 7 - 1] & 1:
            break
    if naddr < 2 or len(frame) < naddr * 7 + 2:
        return None
    addr = [addr_name(frame[i * 7:(i + 1) * 7]) for i in range(naddr)]
    body = frame[naddr * 7:]
    return {"dst": addr[0][0], "src": addr[1][0], "digis": [a[0] for a in addr[2:]],
            "control": body[0], "pid": body[1], "info": body[2:]}


def frame_text(d, info_max=48):
    path = "," + ",".join(d["digis"]) if d["digis"] else ""
    try:
        text = d["info"].decode("utf-8")
    except UnicodeDecodeError:
        text = d["info"].hex()
    if len(text) > info_max:
        text = text[:info_max] + "..."
    return "%s>%s%s ctrl 0x%02X pid 0x%02X: %s" % (d["src"], d["dst"], path, d["control"], d["pid"],
                                                   text or "<empty>")


def build_frame(src, dst, digis, control, pid, payload):
    """An AX.25 frame as its address block, control, PID and information field, without the FCS. The air order
    is destination, source, repeat addresses (AX.25 2.2 4.3), as core/aprs/ax25.c puts them."""
    def addr(call):
        call, _, ssid = call.partition("-")
        raw = [(c << 1) & 0xFE for c in call.upper().encode("ascii", "ignore")[:6]]
        raw += [ord(" ") << 1] * (6 - len(raw))		# padded with spaces, shifted like the rest
        return raw + [0x60 | ((int(ssid) if ssid.isdigit() else 0) & 0x0F) << 1]

    addrs = [dst, src] + [d for d in digis.split(",") if d]
    out = bytearray()
    for i, a in enumerate(addrs):
        seven = addr(a)
        seven[6] |= 1 if i == len(addrs) - 1 else 0		# the address that ends the block
        out += bytes(seven)
    out += bytes([control, pid])
    out += payload
    return bytes(out)


def with_fcs(frame):
    fcs = ax25_fcs(frame)
    return frame + bytes([fcs & 0xFF, fcs >> 8])


class Port:
    """The radio's host port: a serial device, udp:host[:3334], or tcp:host[:8001]."""

    def __init__(self, spec, baud):
        self.name = spec
        self.ser = None
        self.sock = None
        if spec.startswith("udp:") or spec.startswith("tcp:"):
            kind, host = spec.split(":", 1)
            host, _, port = host.rpartition(":") if ":" in host else (host, "", "")
            self.sock = socket.socket(socket.AF_INET,
                                      socket.SOCK_DGRAM if kind == "udp" else socket.SOCK_STREAM)
            self.sock.connect((host, int(port or ("3334" if kind == "udp" else "8001"))))
            self.sock.settimeout(0.2)
        else:
            import serial					# pip install pyserial
            self.ser = serial.Serial(spec, baud, timeout=0)

    def write(self, data):
        if self.ser is not None:
            self.ser.write(data)
        else:
            self.sock.send(data)

    def read(self, seconds):
        """Everything seen within `seconds`, stopping early once the port has gone quiet."""
        out = bytearray()
        end = time.time() + seconds
        while time.time() < end:
            try:
                chunk = self.ser.read(4096) if self.ser else self.sock.recv(4096)
            except (OSError, socket.timeout):
                chunk = b""
            if chunk:
                out += chunk
                continue
            if out:
                break
            time.sleep(0.02)
        return bytes(out)


def say(verbose, label, data):
    if data or verbose:
        text = data.decode("utf-8", "replace")
        shown = text.strip() if text.strip().isprintable() else data.hex(" ")
        print("    %-16s %d bytes: %s" % (label, len(data), shown or "nothing"))


def show(frames):
    """One line per KISS frame a reply carried, so a probe run reads as frames and not as hex."""
    for f in frames:
        kind, body = f[0] & 0x0F, f[1:]
        if kind != CMD_DATA:
            print("    reply: command 0x%02X %s" % (kind, body.hex(" ") or "no argument"))
            continue
        d = ax25_decode(body[:-2]) if len(body) >= AX25_MIN else None
        print("    reply:          %s" % (frame_text(d) if d else body.hex(" ")))


def talk(port, data, wait, verbose, label, decoder=None):
    """Send, listen, report. Frames in the reply are shown as frames, anything else as bytes."""
    port.write(data)
    got = port.read(wait)
    frames = (decoder if decoder is not None else PROBE_DECODER).feed(got)
    if frames:
        show(frames)
    else:
        say(verbose, label, got)
    return got


def cmd_send(port, args):
    frame = build_frame(args.from_call, args.to, args.digis, args.control, args.pid, args.payload)
    whole = frame if args.no_fcs else with_fcs(frame)
    print("send: %d bytes %sits FCS, %s" % (len(whole), "without " if args.no_fcs else "with",
                                            frame_text(ax25_decode(frame))))
    talk(port, kiss_encode(CMD_DATA, whole), args.wait, args.verbose, "sent:")
    print("  the radio keys the transmitter if it takes the frame; aprs.rf_sent counts it (rfoundry_debug.py aprs)")


def cmd_raw(port, args):
    on = args.state == "on"
    talk(port, kiss_encode(CMD_SETHW, bytes([TAG_RAW, 1 if on else 0])), args.wait, args.verbose, "SetHardware 'R':")
    print("  general packet mode %s for this session; set.aprs_kiss_raw is the saved setting"
          % ("on" if on else "off"))


def cmd_monitor(port, args):
    print("monitoring %s: every frame the radio sends, decoded. Ctrl-C to stop." % port.name)
    decoder = KissDecoder()
    port.write(bytes([FEND, FEND]))			# an empty frame: the port stays the TNC's
    keepalive = time.time()
    while True:
        got = port.read(args.wait)
        if time.time() - keepalive > 20:		# the radio ends its TNC mode after 30 s of silence
            port.write(bytes([FEND, FEND]))
            keepalive = time.time()
        for f in decoder.feed(got):
            kind, body = f[0] & 0x0F, f[1:]
            if kind == CMD_DATA:
                d = ax25_decode(body[:-2]) if len(body) >= AX25_MIN else None
                if d is not None:
                    ok = ax25_fcs(body[:-2]) == body[-2] | (body[-1] << 8)
                    print("  frame %3d B  %s  [%s]" % (len(body), frame_text(d),
                                                       "FCS ok" if ok else "its last two bytes are not the FCS"))
                else:
                    print("  frame %3d B  %s  [not an AX.25 frame]" % (len(body), body.hex(" ")))
            elif kind == CMD_SETHW:
                print("  SetHardware %r" % bytes(body).decode("utf-8", "replace"))
            elif kind == CMD_RETURN:
                print("  Return (leave KISS mode)")
            else:
                print("  command 0x%02X: %s" % (kind, body.hex(" ") or "no argument"))
        stray = bytes(b for b in got if not decoder.open and b != FEND)
        if stray:
            print("  other bytes on the port: %s" % stray[:120].hex(" "))


def cmd_probe(port, args):
    print("KISS probe on %s\n" % port.name)

    print("1. the port")
    say(args.verbose, "idle:", port.read(0.3))
    talk(port, bytes([FEND, FEND]), args.wait, args.verbose, "keepalive:")
    print("   an empty frame is how a KISS host keeps the port; the radio gives the port back after 30 s without one")
    talk(port, kiss_encode(CMD_RETURN), args.wait, args.verbose, "Return:")
    print("   'Return' leaves KISS mode on a vendor TNC; the radio has nothing to leave and ignores it")
    talk(port, kiss_encode(CMD_SETPARAMS, bytes([4, 20])), args.wait, args.verbose, "param TXDELAY:")
    print("   a TNC with the extended commands answers SetHardwareParams; here txdelay is a radio setting")

    print("\n2. APRS mode: an APRS frame without its FCS, from %s" % args.from_call)
    frame = build_frame(args.from_call, args.to, args.digis, CONTROL_UI, PID_NL3, b">kiss_probe in APRS mode")
    talk(port, kiss_encode(CMD_DATA, frame), args.wait, args.verbose, "aprs frame:")
    print("   the radio keys only if %s is its own callsign (any SSID); aprs.host_in / host_dropped tell you"
          % args.from_call)

    print("\n3. general packet mode: whole frames, any addresses")
    talk(port, kiss_encode(CMD_SETHW, bytes([TAG_RAW, 1])), args.wait, args.verbose, "'R' on:")
    foreign = args.dst_from or args.from_call
    frame = build_frame(foreign, "Q1LINK", "", CONTROL_UI, PID_NETROM, b"raw NET/ROM frame")
    talk(port, kiss_encode(CMD_DATA, with_fcs(frame)), args.wait, args.verbose, "whole frame:")
    print("   taken whatever the addresses and the protocol identifier are; aprs.rf_sent should go up by one")
    frame = build_frame(foreign, "Q1LINK", "QDIGI", CONTROL_UI, PID_NETROM, b"broken FCS")
    talk(port, kiss_encode(CMD_DATA, frame + b"\x00\x00"), args.wait, args.verbose, "bad FCS:")
    print("   refused: a frame whose FCS does not check never reaches the queue (aprs.host_dropped)")
    frame = build_frame(foreign, "Q1LINK", "", CONTROL_UI, PID_NL3, b"no FCS at all")
    talk(port, kiss_encode(CMD_DATA, frame), args.wait, args.verbose, "no FCS:")
    print("   refused too: in general packet mode the FCS is part of the frame")

    if args.keep_raw:
        print("\ngeneral packet mode left on (--keep-raw)")
    else:
        talk(port, kiss_encode(CMD_SETHW, bytes([TAG_RAW, 0])), args.wait, args.verbose, "'R' off:")

    print("\nEvery answer above is the port's; the radio decides on its own side. Check aprs.host_in,")
    print("aprs.host_dropped, aprs.host_out, aprs.rf_sent and aprs.rx_frames with `rfoundry_debug.py aprs`,")
    print("and listen to the air with `kiss_probe.py --port ... monitor`.")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--port", required=True, help="serial device, udp:host[:3334] or tcp:host[:8001]")
    ap.add_argument("--baud", type=int, default=115200, help="serial only: the USB port ignores it")
    ap.add_argument("--wait", type=float, default=1.5, help="seconds to listen after each command")
    ap.add_argument("--from", dest="from_call", default="Q0TST",
                    help="our callsign: the radio's own, which is what APRS mode insists on")
    ap.add_argument("--dst-from", help="a callsign that is not the radio's, for the general packet mode test")
    ap.add_argument("--to", default="APRDF0")
    ap.add_argument("--digis", default="WIDE1-1")
    ap.add_argument("--pid", type=lambda s: int(s, 0), default=PID_NL3)
    ap.add_argument("--control", type=lambda s: int(s, 0), default=CONTROL_UI)
    ap.add_argument("--text", default="hello from kiss_probe")
    ap.add_argument("--hex", help="the information field as hex bytes, instead of --text")
    ap.add_argument("--no-fcs", action="store_true", help="send the frame without its FCS")
    ap.add_argument("--keep-raw", action="store_true", help="probe: leave general packet mode on")
    ap.add_argument("-v", "--verbose", action="store_true", help="print every reply, not only the ones with bytes")
    ap.add_argument("command", nargs="?", default="probe", choices=["probe", "monitor", "send", "raw"])
    ap.add_argument("state", nargs="?", default="on", choices=["on", "off"])
    args = ap.parse_args(argv)
    args.payload = bytes.fromhex(args.hex) if args.hex else args.text.encode("utf-8")
    try:
        port = Port(args.port, args.baud)
    except ImportError:
        sys.exit("needs pyserial for a serial port: pip install pyserial")
    except OSError as exc:
        sys.exit("cannot reach %s: %s" % (args.port, exc))
    if args.command == "monitor":
        cmd_monitor(port, args)
    elif args.command == "send":
        cmd_send(port, args)
    elif args.command == "raw":
        cmd_raw(port, args)
    else:
        cmd_probe(port, args)
    return 0


if __name__ == "__main__":
    sys.exit(main())


