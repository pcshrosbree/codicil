#!/usr/bin/env python3
"""Check the links between the files of this repository.

Usage (from anywhere in a git checkout of the repository):

    python3 scripts/check_links.py

It reads every file that git tracks and whose name ends in .md. Each link to a file or
folder of the repository must name one that git tracks, and a link to an anchor of a .md
file must name one that is there. It uses no network, and does not follow links to other
sites.

The links it reads are those written [text](address), images among them; the definitions
of references, [name]: address; and the href, src and srcset of HTML tags. What looks like
a link of the first or the last kind and cannot be read is a failure. It skips code and
HTML comments. It does not look for a reference that has no definition.

The anchors it knows are the id of any HTML tag, the name of an <a>, and the headings
written with # at the start of a line, with the anchors that GitHub gives them. A link to
a heading that is underlined, or that stands in a block quote or a list, fails, although
GitHub accepts it. So does a path that starts with /.

A code fence that is never closed is a failure, and so is a tracked file that is missing
from the working tree, or is a symbolic link.

Every failure prints one line starting "FAIL". The exit status is 1 if there is one, or if
there was no link to check.

Standard library only.
"""

import os
import re
import subprocess
import sys
from html import unescape
from html.parser import HTMLParser
from urllib.parse import unquote

# A fence may stand in block quotes and list items. After backticks its line has no other backtick.
OPEN = re.compile(r"((?: {0,3}> ?)*) {0,3}(?:(?:[-*+]|\d+[.)])[ \t]+)*(`{3,}(?!.*`)|~{3,})")
CLOSE = re.compile(r"[ \t]*(`{3,}|~{3,})[ \t]*$")
# A code span ends within its block: it does not cross an empty line, or the start of a
# heading, a list item or a row of a table.
BLOCK = r"\n[ \t>]*(?:\n|#{1,6}[ \t]|[-*+][ \t]|\d+[.)][ \t]|\|)"
CODE = re.compile(r"(?<![\\`])(`+)(?!`)((?:(?!%s).)*?)(?<!`)\1(?!`)" % BLOCK, re.S)
COMMENT = re.compile(r"<!--.*?-->", re.S)

START = re.compile(r"\]\([ \t]*\n?[ \t]*")
END = re.compile(r"(?:\s+(?:\"(?:[^\"\\]|\\.)*\"|'(?:[^'\\]|\\.)*'|\((?:[^()\\]|\\.)*\)))?\s*\)")
POINTED = re.compile(r"<((?:[^<>\n\\]|\\.)*)>")
REFERENCE = re.compile(r"^(?:[ \t]*(?:>|[-*+][ \t]|\d+[.)][ \t]))*[ \t]*\[(?!\^)[^\]\n]+\]:"
                       r"[ \t]*\n?[ \t]*(?:<([^>\n]*)>|(\S+))", re.M)
ESCAPED = re.compile(r"\\([!-/:-@\[-`{-~])")
UNREAD = re.compile(r"(?<![\w-])(?:href|src|srcset)\s*=", re.I)
ELSEWHERE = re.compile(r"[A-Za-z][A-Za-z0-9+.-]*:|//")

HEADING = re.compile(r" {0,3}#{1,6}[ \t]+(.*?)(?:[ \t]+#+)?[ \t]*$")
EMPHASIS = re.compile(r"(?<![\w\\])(_{1,3})(?=[^\s_])(.+?)(?<=[^\s\\])\1(?!\w)")


def without_fences(text):
    """The text with each line of a fenced code block emptied, so that lines keep their numbers;
    and the line of a fence that is still open at the end of the text, or None."""
    out, fence, quotes, opened = [], None, 0, None
    for number, line in enumerate(text.split("\n"), start=1):
        if fence is not None:
            inside = re.match(r"(?: {0,3}> ?){%d}" % quotes, line)
            if inside:
                m = CLOSE.match(line, inside.end())
                if m and m.group(1).startswith(fence):
                    fence = None
                out.append("")
                continue
            # The block quote that holds the fence has ended, and the fence with it.
            fence = None
        m = OPEN.match(line)
        if m:
            fence, quotes, opened = m.group(2), m.group(1).count(">"), number
        out.append("" if m else line)
    return "\n".join(out), opened if fence is not None else None


def blank(match):
    return re.sub(r"[^\n]", " ", match.group(0))


def prose(text):
    """The text without its code and its HTML comments, every character in its old place."""
    return COMMENT.sub(blank, CODE.sub(blank, text))


class Tags(HTMLParser):
    """The HTML tags of a text: `found` has (line, tag, attributes), `rest` the text without them."""

    def __init__(self, text):
        super().__init__(convert_charrefs=False)
        self.found, self.rest = [], text
        self.starts = [0] + [m.end() for m in re.finditer("\n", text)]
        self.feed(text)
        self.close()

    def set_cdata_mode(self, *_args, **_kwargs):
        """After <script> and its like, go on reading tags."""

    def handle_starttag(self, tag, attrs):
        line, column = self.getpos()
        at = self.starts[line - 1] + column
        written = self.get_starttag_text()
        self.found.append((line, tag, attrs))
        self.rest = self.rest[:at] + re.sub(r"[^\n]", " ", written) + self.rest[at + len(written):]


def from_srcset(value):
    """The addresses of a srcset. An address may have a comma in it, but not at its end."""
    at = 0
    while True:
        m = re.compile(r"[\s,]*(\S+)").match(value, at)
        if not m:
            return
        yield m.group(1).rstrip(",")
        at = m.end()
        if not m.group(1).endswith(","):
            comma = value.find(",", at)
            at = len(value) if comma < 0 else comma


def destination(text, at):
    """The address of an inline link, whose first character is at `at`; None if it cannot be read."""
    m = POINTED.match(text, at)
    if m:
        written, at = m.group(1), m.end()
    else:
        start, depth = at, 0
        while at < len(text) and not text[at].isspace():
            if ESCAPED.match(text, at):
                at += 1
            elif text[at] == "(":
                depth += 1
            elif text[at] == ")":
                if not depth:
                    break
                depth -= 1
            at += 1
        written = text[start:at]
        if depth or written.startswith("<"):
            return None
    return plain(written) if END.match(text, at) else None


def plain(written):
    return unescape(ESCAPED.sub(r"\1", written))


def links(text):
    """Every link of a text that has no fences, as (line, address), in order. The address is None
    where there is a link that cannot be read."""
    text = prose(text)
    found = []

    def add(at, address):
        found.append((text.count("\n", 0, at) + 1, address))

    for m in START.finditer(text):
        add(m.start(), destination(text, m.end()))
    for m in REFERENCE.finditer(text):
        add(m.start(1) if m.group(2) is None else m.start(2),
            plain(m.group(1) if m.group(2) is None else m.group(2)))
    tags = Tags(text)
    for line, _tag, attributes in tags.found:
        for name, value in attributes:
            if name in ("href", "src"):
                found.append((line, value or ""))
            elif name == "srcset":
                found += [(line, address) for address in from_srcset(value or "")]
    for m in UNREAD.finditer(tags.rest):
        add(m.start(), None)
    return sorted(found, key=lambda link: link[0])


def slug(heading):
    """The anchor that GitHub gives a heading, before it is made unique."""
    def outside(part):
        part = re.sub(r"!\[[^\]]*\]\([^)]*\)", "", part)
        part = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", part)
        part = re.sub(r"</?[A-Za-z][^>]*>", "", part)
        return plain(EMPHASIS.sub(r"\2", part))

    text, at = "", 0
    for m in CODE.finditer(heading):
        text += outside(heading[at:m.start()]) + m.group(2)
        at = m.end()
    text += outside(heading[at:])
    return re.sub(r"[^\w\- ]", "", text.strip().lower()).replace(" ", "-")


def anchors(text):
    """The anchors of a text that has no fences."""
    found = {value for _line, tag, attributes in Tags(prose(text)).found
             for name, value in attributes if value and (name == "id" or (name, tag) == ("name", "a"))}
    given = {}
    for line in text.split("\n"):
        m = HEADING.match(line)
        if m:
            first = name = slug(m.group(1))
            while name in given:
                given[first] += 1
                name = "%s-%d" % (first, given[first])
            given[name] = 0
    return found | set(given)


def check(files, read):
    """The failures, and the number of links checked. `files` are paths from the root."""
    present, folders = set(files), {""}
    for path in files:
        while path:
            path = os.path.dirname(path)
            folders.add(path)
    texts = {path: without_fences(read(path)) for path in sorted(files) if path.endswith(".md")}
    known, failures, checked = {}, [], 0
    for path, (text, opened) in texts.items():
        def fail(line, what):
            failures.append("FAIL %s:%d: %s" % (path, line, what))

        if opened:
            fail(opened, "a code fence that is never closed")
        for line, link in links(text):
            if link is None:
                fail(line, "a link that this check cannot read")
                continue
            if not link:
                fail(line, "a link without an address")
                continue
            if ELSEWHERE.match(link):
                continue
            checked += 1
            target, _, anchor = link.partition("#")
            if target:
                target = os.path.normpath(os.path.join(os.path.dirname(path), unquote(target)))
                target = "" if target == "." else target.replace(os.sep, "/")
            else:
                target = path
            if target not in present and target not in folders:
                fail(line, "no file of the repository: %s" % link)
            elif anchor and target in texts:
                if target not in known:
                    known[target] = anchors(texts[target][0])
                if unquote(anchor) not in known[target]:
                    fail(line, "no such anchor: %s" % link)
    return failures, checked


def main(folder):
    """Check the repository that holds the folder. Returns the exit status."""
    def git(*arguments):
        return subprocess.run(("git", "-C", folder) + arguments, check=True,
                              capture_output=True).stdout.decode("utf-8")

    root = git("rev-parse", "--show-toplevel").rstrip("\n")
    files, failures = [], []
    for path in git("ls-files", "-z", "--full-name", "--", ":/").split("\0"):
        full = os.path.join(root, path)
        if not path:
            continue
        if os.path.islink(full):
            failures.append("FAIL %s: a symbolic link" % path)
        elif not os.path.exists(full):
            failures.append("FAIL %s: tracked by git, and missing from the working tree" % path)
        else:
            files.append(path)

    def read(path):
        with open(os.path.join(root, path), encoding="utf-8") as fh:
            return fh.read()

    found, checked = check(files, read)
    failures += found
    if not checked:
        failures.append("FAIL no link was read, so nothing was checked")
    for failure in failures:
        print(failure)
    print("SUMMARY links=%d failures=%d" % (checked, len(failures)))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(os.path.dirname(os.path.abspath(__file__))))
