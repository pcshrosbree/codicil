#!/usr/bin/env python3
"""Check the links between the files of this repository.

Usage (from anywhere in a git checkout of the repository):

    python3 scripts/check_links.py

It reads every file that git tracks and whose name ends in .md. Each link to a file or
folder of the repository must name one that git tracks, and a link to an anchor of a .md
file must name one that is there. It uses no network, and does not follow links to other
sites, those that start with // among them.

**What the check cannot read for certain, it fails.** It reads plain Markdown, and does not
try to do with the rest what GitHub does. So a failure can mean that a link is broken, or
that the text beside it has to be written more plainly.

The check is there to find links and anchors broken by mistake in plain Markdown. It is not
a full Markdown parser, and it is no defence against a text written to deceive it: such a
text may still hide a broken link where GitHub reads it otherwise than this check does.

Among what it refuses:

- a backtick without a partner in its own paragraph, heading, list item or table row, one
  after a backslash, and one inside an HTML tag or a block of HTML;
- a code fence that is not closed, with the indentation of its opening, before the list item
  or block quote that holds it ends, and one in a numbered item right after a line of text;
- a block quote that starts on the line of a list item, or is indented like code;
- code, a tag, a comment or a link with a bar in it, in a table, unless a backslash stands
  before the bar;
- a comment that is not closed on its line, unless it is at the very start of one;
- an HTML tag that is not written plainly, has a > inside it, or has content that is not read
  as Markdown is, such as <pre>;
- an address with a space, a backslash or an "&" in it, one with a ":" that is not of the web
  or of mail, and one that starts with a single /; and, outside an HTML tag, an address with a
  bracket in it, or with a parenthesis if it does not stand between < and >;
- a link whose words run on to a line that is indented like code, as they may in a list item;
- a definition of a reference, [name]: address, that is not plain, and a srcset that is not;
- a footnote;
- a tracked file that is missing from the working tree, or is a symbolic link.

The anchors it knows are the id and the name of an <a>, and the headings written with # at
the start of a line, with the anchors that GitHub gives them. A heading with anything but
words and code in it (a link, an image, a tag, emphasis, an escape), with an underscore beside
code, or with a space just inside the backticks of code, gives no anchor here. Neither does an
underlined heading or one in a block quote. A link to any of these fails.

Two things it does not see. A reference that has no definition, [text][name], is not
reported, since plain text can look the same. An anchor into a file that is not .md is not
looked for.

Every failure prints one line starting "FAIL". The exit status is 1 if there is one, or if
there was no link to check.

Standard library only.
"""

import os
import re
import subprocess
import sys
import unicodedata
from urllib.parse import unquote

QUOTES = re.compile(r"(?: {0,3}> ?)*")
ITEM = re.compile(r"[ \t]*(?:[-*+]|\d{1,9}[.)])(?:[ \t]+|$)")
FENCE = re.compile(r"( *(?:(?:[-*+]|\d{1,9}[.)]) {1,4})*)(`{3,}(?!.*`)|~{3,})")
# What stands before the text of a line. With four spaces or a tab in it, the line may be code.
BEFORE = re.compile(r"[ \t>]*(?:(?:[-*+]|\d{1,9}[.)])[ \t]+)*")
DEEP = re.compile(r" {4}|\t")
CLOSE = re.compile(r"([ \t]*)(`{3,}|~{3,})[ \t]*$")
RULE = re.compile(r"[ \t]*([-*_=])[ \t]*(?:\1[ \t]*)*$")
TABLE = re.compile(r"(?=[^\n]*[|:])(?=[^\n]*-)[ \t>|:-]+$")
HEADING = re.compile(r" {0,3}#{1,6}[ \t]+(.*?)(?:[ \t]+#+)?[ \t]*$")
HASHES = re.compile(r"[ \t]*#{1,6}(?:[ \t]|$)")

# An HTML tag as Markdown defines it.
VALUE = r"\s*=\s*(?:[^\s\"'=<>`]+|'[^']*'|\"[^\"]*\")"
TAG = re.compile(r"<([A-Za-z][A-Za-z0-9-]*)((?:\s+[A-Za-z_:][\w.:-]*(?:%s)?)*)\s*/?>"
                 r"|</[A-Za-z][A-Za-z0-9-]*\s*>" % VALUE, re.A)
ATTRIBUTES = re.compile(r"\s+([A-Za-z_:][\w.:-]*)(%s)?" % VALUE, re.A)
AUTOLINK = re.compile(r"<[A-Za-z][A-Za-z0-9+.-]{1,31}:[^\s<>`]*>")
# A line that starts with one of these, or that is one tag, starts a block of HTML.
BLOCKS = re.compile(
    r"[ \t]*(?:<!--|</?(?:address|article|aside|base|basefont|blockquote|body|caption|center|col|"
    r"colgroup|dd|details|dialog|dir|div|dl|dt|fieldset|figcaption|figure|footer|form|frame|"
    r"frameset|h[1-6]|head|header|hr|html|iframe|legend|li|link|main|menu|menuitem|nav|noframes|"
    r"ol|optgroup|option|p|param|search|section|source|summary|table|tbody|td|tfoot|th|thead|title|tr|"
    r"track|ul)(?![A-Za-z0-9-])|</?[A-Za-z][^<>]*>[ \t]*$)", re.I)
RAW = {"iframe", "noembed", "noframes", "plaintext", "pre", "script", "style", "svg", "math",
       "template", "textarea", "title", "xmp"}

ADDRESS = r"(?:<([^\s<>\\`\[\]]*)>|([^\s()<>\\`\[\]]+))"
TITLE = r"(?:[ \t]+(?:\"[^\"\\`<\[\n]*\"|'[^'\\`<\[\n]*'))?"
INLINE = re.compile(r"\]\(%s%s\)" % (ADDRESS, TITLE))
LABEL = re.compile(r"\[(?:[^\[\]\\]|\\.)+\]:", re.S)
DEFINITION = re.compile(r"\[(?!\^)[^\[\]\\`<\n]+\]:[ \t]*%s%s[ \t]*$" % (ADDRESS, TITLE), re.M)
SRCSET = re.compile(r"[^\s,]+(?: +[0-9.]+[wx])?(?:, +[^\s,]+(?: +[0-9.]+[wx])?)*")
ELSEWHERE = re.compile(r"(?:https?:)?//|mailto:")
SPECIAL = re.compile(r"[\\`<\[\]]")


class Page:
    """What a Markdown text holds: `links`, as (line, address); `faults`, as (line, what cannot
    be read); and `anchors`."""

    def __init__(self, text):
        self.links, self.faults, self.anchors, self.given = [], [], set(), {}
        self.lines = text.split("\n")
        self.blocks()
        self.links.sort(key=lambda link: link[0])
        self.faults.sort(key=lambda fault: fault[0])

    def fault(self, number, what):
        self.faults.append((number, what))

    # The lines

    def blocks(self):
        """Divide the lines into blocks, and read each. Too many blocks are safe: a code span cut
        in two is a backtick without a partner, twice."""
        block, html, number = [], None, 0  # html: the depth of quotes where a block of HTML began

        def end():
            if block:
                self.block(list(block), html is not None)
                block.clear()

        before = None
        while number < len(self.lines):
            line = self.lines[number]
            number += 1
            quotes = QUOTES.match(line).group(0)
            rest = line[len(quotes):]
            if not rest.strip(" \t"):
                end()
                if quotes.count(">") in (0, html):
                    html = None
                continue
            if re.match(r" {0,3}<!--", line):
                end()
                number = self.comment(number, line.startswith("<"))
                continue
            fence = FENCE.match(rest)
            if fence:
                if block and re.search(r"\d", fence.group(1)):
                    self.fault(number, "a code fence in a numbered item, after a line of text")
                end()
                if html is not None:
                    self.fault(number, "a code fence in a block of HTML")
                number = self.fence(number, quotes.count(">"), fence)
                continue
            inner = rest
            while ITEM.match(inner) and not RULE.match(inner):
                inner = inner[ITEM.match(inner).end():]
            now = (quotes.count(">"), bool(DEEP.search(BEFORE.match(rest).group(0))))
            if inner != rest or now != before or RULE.match(rest) or HASHES.match(inner):
                end()
            before = now
            if inner.lstrip(" \t").startswith(">"):
                self.fault(number, "a block quote in a list item")
            if html is None and BLOCKS.match(inner):
                html = now[0]
            block.append((number, line))
            if now[1] or HASHES.match(inner) or RULE.match(rest):
                heading = HEADING.match(line)
                if heading and html is None:
                    self.heading(heading.group(1))
                end()
        end()

    def comment(self, number, alone):
        """Read a comment that starts a line; give the number of the line after it. If it is not
        `alone`, it may be in a list item, and end with that."""
        start, text = number, self.lines[number - 1].split("<!--", 1)[1]
        if text.startswith((">", "->")):
            self.fault(start, "a comment")
            return start
        while "-->" not in text:
            if number == len(self.lines) or not alone:
                self.fault(start, "a comment that is never closed")
                return number
            text = self.lines[number]
            number += 1
        if text.split("-->", 1)[1].strip(" \t"):
            self.fault(number, "text after a comment, on its line")
        return number

    def fence(self, number, depth, opening):
        """Read a code fence; give the number of the line after it."""
        start, indent, marks = number, len(opening.group(1)), opening.group(2)
        if opening.group(1).startswith("    "):
            self.fault(start, "a code fence indented by more than three spaces")
        while number < len(self.lines):
            line = self.lines[number]
            number += 1
            inside = re.match(r"(?: {0,3}> ?){%d}" % depth, line)
            rest = line[inside.end():] if inside else ""
            if not inside or rest.strip(" \t") and not rest.startswith(" " * indent):
                self.fault(start, "a code fence that is still open where its block ends")
                return number - 1
            close = CLOSE.match(rest)
            if close and close.group(2).startswith(marks):
                if close.group(1) != " " * indent:
                    self.fault(number, "a closing fence indented otherwise than the opening one")
                return number
        self.fault(start, "a code fence that is never closed")
        return number

    # The text of a block

    def block(self, lines, html):
        """Read a block; each row of a table is a block of its own."""
        table = any(TABLE.match(line) or line.lstrip(" \t>").startswith("|") for _, line in lines)
        for part in [[line] for line in lines] if table else [lines]:
            self.inline(part[0][0], "\n".join(line for _, line in part), html, table)

    def inline(self, first, text, html, table):
        def line(at):
            return first + text.count("\n", 0, at)

        at = 0
        for m in re.finditer(r"^%s(?=\[)" % BEFORE.pattern, text, re.M):
            if not LABEL.match(text, m.end()):
                continue
            definition = DEFINITION.match(text, m.end())
            if not definition:
                self.fault(line(m.end()), "a definition of a reference")
            else:
                self.code_free(text[at:m.end()], line(at), html, table)
                self.link(line(m.end()), definition)
                at = definition.end()
        self.code_free(text[at:], line(at), html, table)

    def code_free(self, text, first, html, table):
        """Read a text from left to right: code, escapes, tags and links."""
        def fault(what):
            self.fault(first + text.count("\n", 0, at), what)

        at = brackets = 0
        while True:
            special = SPECIAL.search(text, at)
            if not special:
                return
            at = special.start()
            mark, here = text[at], first + text.count("\n", 0, at)
            if mark == "\\":
                if html or text.startswith(("`", "<!--"), at + 1):
                    fault("a backslash here")
                end = at + 2
            elif mark == "`":
                run = re.compile("`+").match(text, at).group(0)
                close = re.compile(r"(?<!`)%s(?!`)" % run).search(text, at + len(run))
                end = close.end() if close and not html else at + len(run)
                if html:
                    fault("a backtick in a block of HTML")
                elif not close:
                    fault("a backtick without a partner")
            elif mark == "<":
                end = self.angle(text, at, here, fault)
            elif mark == "[":
                brackets += 1
                end = at + 1
            elif text.startswith("](", at):
                link = INLINE.match(text, at) if brackets else None
                if link:
                    self.link(here, link)
                else:
                    fault("a link")
                brackets -= bool(brackets)
                end = link.end() if link else at + 2
            elif text.startswith("]:", at):
                fault("a definition of a reference")
                end = at + 2
            else:
                brackets -= bool(brackets)
                end = at + 1
            # GitHub cuts a row into cells before it reads anything else.
            if table and re.search(r"(?<!\\)\|", text[at:end]):
                fault("a bar in code, a tag, a comment or a link, in a table")
            at = end

    def angle(self, text, at, line, fault):
        """Read what starts with <; give the place after it."""
        if text.startswith("<!--", at):
            close = text.find("-->", at + 4)
            if (close < 0 or re.search(r"\n|--|-$", text[at + 4:close])
                    or text.startswith((">", "->"), at + 4)):
                fault("a comment")
                return at + 4
            return close + 3
        autolink = AUTOLINK.match(text, at)
        if autolink:
            return autolink.end()
        tag = TAG.match(text, at)
        if not tag:
            if re.match(r"[A-Za-z/!?]", text[at + 1:at + 2]):
                fault("an HTML tag")
            return at + 1
        if "`" in tag.group(0):
            fault("a backtick in an HTML tag")
        if ">" in tag.group(0)[:-1]:
            fault("a > in an HTML tag")
        if (tag.group(1) or "").lower() in RAW:
            fault("the content of <%s>" % tag.group(1))
        start = text[text.rfind("\n", 0, at) + 1:at]
        for name, value in ATTRIBUTES.findall(tag.group(2) or ""):
            name, value = name.lower(), value.strip().lstrip("=").strip()
            value = value[1:-1] if value[:1] in ("'", '"') else value
            if name in ("href", "src"):
                self.address(line, value)
            elif name == "srcset":
                if SRCSET.fullmatch(value):
                    for part in value.split(","):
                        self.address(line, part.split()[0])
                else:
                    fault("a srcset")
            elif name in ("id", "name") and tag.group(1) in ("a", "A") and "&" not in value:
                if value and not DEEP.search(BEFORE.match(start).group(0)):
                    self.anchors.add(value)
        return tag.end()

    def link(self, line, match):
        self.address(line, match.group(1) if match.group(2) is None else match.group(2))

    def address(self, line, address):
        if not address:
            self.fault(line, "a link without an address")
        elif ELSEWHERE.match(address):
            return
        elif re.search(r"[&:\\\s]|//|^/", address):
            self.fault(line, "the address %s" % address)
        else:
            self.links.append((line, address))

    def heading(self, text):
        """Add the anchor of a heading, if it is plain."""
        words = re.sub(r"(?<!`)`(?![ `])([^`]*[^` ])`(?!`)", r"\1", text)
        outside = re.sub(r"(?<!`)`(?![ `])([^`]*[^` ])`(?!`)", "'", text)
        if (re.search(r"[][<>*&\\`~$\t]|:\w+:", outside)
                or re.search(r"(?<![^\W_])_|_(?![^\W_])", outside)):
            return
        first = name = slug(words)
        if not name:
            return
        while name in self.given:
            self.given[first] += 1
            name = "%s-%d" % (first, self.given[first])
        self.given[name] = 0
        self.anchors.add(name)


def slug(words):
    """The anchor that GitHub gives a heading of these words, before it is made unique."""
    return "".join(c for c in words.strip().lower().replace(" ", "-")
                   if c == "-" or unicodedata.category(c) in ("Nd", "Pc")
                   or unicodedata.category(c)[0] in "LM")


def check(files, read):
    """The failures, and the number of links checked. `files` are paths from the root."""
    present, folders = set(files), {""}
    for path in files:
        while path:
            path = os.path.dirname(path)
            folders.add(path)
    pages = {path: Page(read(path)) for path in sorted(files) if path.endswith(".md")}
    failures, checked = [], 0
    for path, page in pages.items():
        for line, what in page.faults:
            failures.append("FAIL %s:%d: cannot read %s" % (path, line, what))
        for line, link in page.links:
            checked += 1
            name, _, anchor = link.partition("#")
            target = path
            if name:
                target = os.path.normpath(os.path.join(os.path.dirname(path), unquote(name)))
                target = "" if target == "." else target.replace(os.sep, "/")
            if target not in folders and (target not in present or name.endswith("/")):
                what = "no file of the repository"
            elif anchor and (target in folders
                             or target in pages and unquote(anchor) not in pages[target].anchors):
                what = "no such anchor"
            else:
                continue
            failures.append("FAIL %s:%d: %s: %s" % (path, line, what, link))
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
