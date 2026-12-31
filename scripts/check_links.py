#!/usr/bin/env python3
"""Check the links between the files of this repository.

Usage (from anywhere in the repository):

    python3 scripts/check_links.py

It reads every Markdown file that git tracks. Each link to a file or folder of the
repository must name one that git tracks, and a link to a heading or anchor of a
Markdown file must name one that is there. It reads inline links and images, reference
definitions, and the href, src and srcset of HTML elements. It skips code, and it does
not follow links to other sites: it uses no network.

Every failure prints one line starting "FAIL". The exit status is 1 if there is one.

Standard library only.
"""

import os
import re
import subprocess
import sys
from collections import Counter
from urllib.parse import unquote

FENCE = re.compile(r" {0,3}(?:> ?)*(`{3,}|~{3,})")
CODE = re.compile(r"(`+)(?!`).*?(?<!`)\1(?!`)", re.S)
INLINE = re.compile(r"\]\(\s*(?:<([^>\n]*)>|([^)\s]+))(?:\s+[\"'(][^\n]*?[\"')])?\s*\)")
REFERENCE = re.compile(r"^ {0,3}\[[^\]\n]+\]:\s*<?([^\s>]+)", re.M)
HTML = re.compile(r"\b(?:href|src)=\"([^\"]*)\"")
SRCSET = re.compile(r"\bsrcset=\"([^\"]*)\"")
ANCHOR = re.compile(r"\b(?:id|name)=\"([^\"]+)\"")
HEADING = re.compile(r" {0,3}#{1,6}[ \t]+(.*?)(?:[ \t]+#+)?[ \t]*$")
ELSEWHERE = re.compile(r"[A-Za-z][A-Za-z0-9+.-]*:|//")


def without_fences(text):
    """The text with each line of a fenced code block emptied, so that lines keep their numbers."""
    out, fence = [], None
    for line in text.split("\n"):
        m = FENCE.match(line)
        if fence is None and m:
            fence = m.group(1)
            out.append("")
        elif fence is not None:
            if m and m.group(1).startswith(fence) and not line[m.end():].strip():
                fence = None
            out.append("")
        else:
            out.append(line)
    return "\n".join(out)


def blank(match):
    return re.sub(r"[^\n]", " ", match.group(0))


def slug(heading):
    """The anchor that GitHub gives a heading."""
    text = re.sub(r"!?\[([^\]]*)\]\([^)]*\)", r"\1", heading)
    text = re.sub(r"<[^>]*>", "", text) if "`" not in text else text.replace("`", "")
    return re.sub(r"[^\w\- ]", "", text.strip().lower()).replace(" ", "-")


def anchors(text):
    text = without_fences(text)
    found, seen = set(ANCHOR.findall(text)), Counter()
    for line in text.split("\n"):
        m = HEADING.match(line)
        if m:
            name = slug(m.group(1))
            found.add("%s-%d" % (name, seen[name]) if seen[name] else name)
            seen[name] += 1
    return found


def links(text):
    """Every link of a Markdown text, as (line, target)."""
    text = CODE.sub(blank, without_fences(text))
    found = [(m.start(), m.group(1) or m.group(2) or "") for m in INLINE.finditer(text)]
    found += [(m.start(), m.group(1)) for p in (REFERENCE, HTML) for m in p.finditer(text)]
    for m in SRCSET.finditer(text):
        found += [(m.start(), part.split()[0]) for part in m.group(1).split(",") if part.split()]
    return [(text.count("\n", 0, at) + 1, target) for at, target in sorted(found)]


def check(files, read):
    """The failures, and the number of links checked. `files` are paths from the root."""
    present, folders = set(files), {""}
    for path in files:
        while path:
            path = os.path.dirname(path).replace(os.sep, "/")
            folders.add(path)
    known, failures, checked = {}, [], 0
    for path in sorted(f for f in files if f.endswith(".md")):
        for line, link in links(read(path)):
            if ELSEWHERE.match(link):
                continue
            checked += 1
            target, _, anchor = link.partition("#")
            target = unquote(target)
            if target:
                target = os.path.normpath(os.path.join(os.path.dirname(path), target))
                target = "" if target == "." else target.replace(os.sep, "/")
            else:
                target = path
            if target not in present and target not in folders:
                failures.append("FAIL %s:%d: no file of the repository: %s" % (path, line, link))
            elif anchor and target.endswith(".md"):
                if target not in known:
                    known[target] = anchors(read(target))
                if unquote(anchor) not in known[target]:
                    failures.append("FAIL %s:%d: no such anchor: %s" % (path, line, link))
    return failures, checked


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    root = subprocess.run(["git", "-C", here, "rev-parse", "--show-toplevel"],
                          check=True, capture_output=True, text=True).stdout.rstrip("\n")
    listed = subprocess.run(["git", "-C", root, "ls-files", "-z"],
                            check=True, capture_output=True).stdout.decode("utf-8")
    files = [f for f in listed.split("\0") if f and os.path.exists(os.path.join(root, f))]

    def read(path):
        with open(os.path.join(root, path), encoding="utf-8") as fh:
            return fh.read()

    failures, checked = check(files, read)
    for failure in failures:
        print(failure)
    print("SUMMARY links=%d failures=%d" % (checked, len(failures)))
    # No link at all means that the check read nothing, not that every link is right.
    return 1 if failures or not checked else 0


if __name__ == "__main__":
    sys.exit(main())
