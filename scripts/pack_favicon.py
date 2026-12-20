#!/usr/bin/env python3
"""Pack favicon.ico and favicon-dark.ico from the exported PNG files.

Usage (paths relative to the repository root):

    python3 scripts/pack_favicon.py [ASSETS_FOLDER] [--name codicil]

ASSETS_FOLDER defaults to "assets". Each .ico is a PNG-in-ICO container holding,
in this order, the 16, 32 and 48 px PNG files exactly as exported:

    favicon.ico       icon/NAME-icon-16.png       icon/NAME-icon-32.png       icon/favicon-48.png
    favicon-dark.ico  icon/NAME-icon-16-dark.png  icon/NAME-icon-32-dark.png  icon/favicon-48-dark.png

The PNG bytes are copied, never decoded or re-encoded. The output depends only
on the input bytes, so it is deterministic. After writing, the script reads
each .ico back and checks that every embedded image equals its source PNG byte
for byte. Exit status 1 on any failure.

Standard library only.
"""

import argparse
import struct
import sys
import os

PNG_SIG = b"\x89PNG\r\n\x1a\n"


def png_info(data):
    """Return (width, height, bits per pixel) from the IHDR of a PNG."""
    if data[:8] != PNG_SIG or data[12:16] != b"IHDR":
        raise ValueError("not a PNG with IHDR first")
    w, h, depth, ctype = struct.unpack(">IIBB", data[16:26])
    channels = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}[ctype]
    return w, h, depth * channels


def build_ico(images):
    """images: list of PNG byte strings. Returns the ICO bytes."""
    count = len(images)
    header = struct.pack("<HHH", 0, 1, count)
    entries = b""
    body = b""
    offset = 6 + 16 * count
    for data in images:
        w, h, bpp = png_info(data)
        if w > 256 or h > 256:
            raise ValueError("image larger than 256 px")
        entries += struct.pack("<BBBBHHII", w % 256, h % 256, 0, 0, 1, bpp,
                               len(data), offset)
        body += data
        offset += len(data)
    return header + entries + body


def read_ico(data):
    """Return the list of embedded images as (width, height, bytes)."""
    reserved, kind, count = struct.unpack("<HHH", data[:6])
    if reserved != 0 or kind != 1:
        raise ValueError("not an ICO header")
    out = []
    for i in range(count):
        w, h, _, _, _, _, size, off = struct.unpack(
            "<BBBBHHII", data[6 + 16 * i:6 + 16 * (i + 1)])
        out.append((w or 256, h or 256, data[off:off + size]))
    return out


def main(argv):
    ap = argparse.ArgumentParser(description="Pack favicon.ico and favicon-dark.ico.")
    ap.add_argument("assets", nargs="?", default="assets")
    ap.add_argument("--name", default="codicil")
    args = ap.parse_args(argv)
    n = args.name
    sets = [
        ("icon/favicon.ico", ["icon/%s-icon-16.png" % n, "icon/%s-icon-32.png" % n,
                              "icon/favicon-48.png"]),
        ("icon/favicon-dark.ico", ["icon/%s-icon-16-dark.png" % n,
                                   "icon/%s-icon-32-dark.png" % n,
                                   "icon/favicon-48-dark.png"]),
    ]
    status = 0
    for out_rel, srcs in sets:
        images = []
        missing = [s for s in srcs if not os.path.isfile(os.path.join(args.assets, s))]
        if missing:
            print("FAIL %s: missing source %s; not packed" % (out_rel, ", ".join(missing)))
            status = 1
            continue
        for s, want in zip(srcs, (16, 32, 48)):
            with open(os.path.join(args.assets, s), "rb") as fh:
                data = fh.read()
            w, h, _ = png_info(data)
            if (w, h) != (want, want):
                print("FAIL %s: %s is %dx%d, not %dx%d" % (out_rel, s, w, h, want, want))
                status = 1
                images = None
                break
            images.append(data)
        if images is None:
            continue
        ico = build_ico(images)
        out_path = os.path.join(args.assets, out_rel)
        with open(out_path, "wb") as fh:
            fh.write(ico)
        with open(out_path, "rb") as fh:
            back = fh.read()
        embedded = read_ico(back)
        ok = len(embedded) == len(images)
        for (w, h, blob), src, data in zip(embedded, srcs, images):
            if blob != data:
                print("FAIL %s: embedded image differs from %s" % (out_rel, src))
                ok = False
            elif (w, h) != png_info(data)[:2]:
                print("FAIL %s: directory size %dx%d disagrees with %s" % (out_rel, w, h, src))
                ok = False
        if not ok:
            status = 1
            continue
        print("OK %s: %d bytes; %s embedded byte for byte"
              % (out_rel, len(back), ", ".join(srcs)))
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
