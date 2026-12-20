#!/usr/bin/env python3
"""Check (or write) the manifest of the brand assets folder.

Usage (paths relative to the repository root):

    python3 scripts/check_manifest.py [ASSETS_FOLDER] [--write]

ASSETS_FOLDER defaults to "assets"; the manifest is ASSETS_FOLDER/MANIFEST.tsv.
It is tab-separated with a header line and one line per file:

    path    bytes    sha256    pixels

"path" is relative to the assets folder; "pixels" is WIDTHxHEIGHT for PNG files
and empty otherwise. MANIFEST.tsv does not list itself.

Without --write the script exits 1 if any listed file is missing or changed
(bytes, digest or pixel size), if any file in the folder is not listed, or if
the manifest is malformed. With --write it writes the manifest from the
folder's current contents, sorted by path.

Standard library only.
"""

import argparse
import hashlib
import os
import struct
import sys

MANIFEST = "MANIFEST.tsv"
HEADER = ["path", "bytes", "sha256", "pixels"]


def png_pixels(data):
    if data[:8] != b"\x89PNG\r\n\x1a\n" or data[12:16] != b"IHDR":
        return "unreadable"
    w, h = struct.unpack(">II", data[16:24])
    return "%dx%d" % (w, h)


def scan(folder):
    rows = {}
    for dirpath, dirnames, filenames in os.walk(folder):
        dirnames.sort()
        for f in sorted(filenames):
            full = os.path.join(dirpath, f)
            rel = os.path.relpath(full, folder).replace(os.sep, "/")
            if rel == MANIFEST:
                continue
            with open(full, "rb") as fh:
                data = fh.read()
            pixels = png_pixels(data) if rel.lower().endswith(".png") else ""
            rows[rel] = (str(len(data)), hashlib.sha256(data).hexdigest(), pixels)
    return rows


def main(argv):
    ap = argparse.ArgumentParser(description="Check or write assets/MANIFEST.tsv.")
    ap.add_argument("folder", nargs="?", default="assets")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args(argv)
    if not os.path.isdir(args.folder):
        print("not a folder: %s" % args.folder)
        return 2
    path = os.path.join(args.folder, MANIFEST)
    actual = scan(args.folder)

    if args.write:
        lines = ["\t".join(HEADER)]
        for rel in sorted(actual):
            lines.append("\t".join((rel,) + actual[rel]))
        with open(path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("\n".join(lines) + "\n")
        print("wrote %s: %d files" % (path, len(actual)))
        return 0

    if not os.path.isfile(path):
        print("FAIL %s is missing" % MANIFEST)
        return 1
    failures = 0
    listed = {}
    with open(path, encoding="utf-8", newline="") as fh:
        lines = fh.read().split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    if not lines or lines[0].split("\t") != HEADER:
        print("FAIL %s: first line is not the header %s" % (MANIFEST, "\t".join(HEADER)))
        failures += 1
        lines = lines[1:] if lines else []
    else:
        lines = lines[1:]
    for n, line in enumerate(lines, start=2):
        cols = line.split("\t")
        if len(cols) != 4:
            print("FAIL %s line %d: %d columns, not 4" % (MANIFEST, n, len(cols)))
            failures += 1
            continue
        if cols[0] in listed:
            print("FAIL %s line %d: %s listed twice" % (MANIFEST, n, cols[0]))
            failures += 1
            continue
        listed[cols[0]] = tuple(cols[1:])
    for rel, want in sorted(listed.items()):
        if rel not in actual:
            print("FAIL missing: %s" % rel)
            failures += 1
            continue
        got = actual[rel]
        for label, w, g in zip(("bytes", "sha256", "pixels"), want, got):
            if w != g:
                print("FAIL changed: %s: %s is %s, the manifest says %s" % (rel, label, g, w))
                failures += 1
    for rel in sorted(set(actual) - set(listed)):
        print("FAIL not listed: %s" % rel)
        failures += 1
    print("SUMMARY listed=%d present=%d failures=%d" % (len(listed), len(actual), failures))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
