"""Tests of check_links.py. Run: python3 -m unittest discover -s scripts"""

import contextlib
import io
import os
import subprocess
import tempfile
import unittest

import check_links

FILE = "no file of the repository: "
ANCHOR = "no such anchor: "
C = FILE + "c.md"
TICK = "cannot read a backtick without a partner"
HTML_TICK = "cannot read a backtick in a block of HTML"
LINK = "cannot read a link"
EMPTY = "cannot read a link without an address"
DEFINITION = "cannot read a definition of a reference"
TAG = "cannot read an HTML tag"
COMMENT = "cannot read a comment"
SRCSET = "cannot read a srcset"
SLASH = "cannot read a backslash here"
OPEN = "cannot read a code fence that is never closed"
ENDED = "cannot read a code fence that is still open where its block ends"
INDENT = "cannot read a closing fence indented otherwise than the opening one"


class Texts(unittest.TestCase):
    """Each test gives the text of docs/a.md, beside the other files below."""

    def failures(self, text, b):
        files = {"docs/a.md": text, "docs/b.md": b, "docs/c d.md": "# \u00c9\n",
                 "src/x.lean": "", "README.md": '<a id="here"></a> <a name="there"></a>\n'}
        return check_links.check(list(files), files.__getitem__)[0]

    def good(self, text, b="# One `two`\n\n# Same\n\n# Same\n"):
        self.assertEqual(self.failures(text, b), [])

    def bad(self, text, *whats, b=""):
        """The text has these failures and no other: each a text, on line 1, or (line, text)."""
        whats = [w if isinstance(w, tuple) else (1, w) for w in whats]
        self.assertEqual(self.failures(text, b), ["FAIL docs/a.md:%d: %s" % w for w in whats])

    def test_files_and_folders(self):
        self.good("[b](b.md) [r](../README.md) [s](../src/) [x](../src/x.lean) [root](..)")
        self.bad("[b](c.md)", C)
        self.bad("[b](../srx/)", FILE + "../srx/")
        self.bad("[b](b.md/)", FILE + "b.md/")
        self.bad("[b](../../README.md)", FILE + "../../README.md")

    def test_anchors(self):
        self.good("# Own\n[o](#own) [b](b.md#one-two) [s](b.md#same) [t](b.md#same-1)")
        self.good("[h](../README.md#here) [t](../README.md#there)")
        self.bad("[o](#own)", ANCHOR + "#own")
        self.bad("[b](b.md#one)", ANCHOR + "b.md#one", b="# One two")
        self.bad("[s](b.md#same-2)", ANCHOR + "b.md#same-2", b="# Same\n# Same")
        self.bad("[d](../src#own)", ANCHOR + "../src#own")

    def test_an_anchor_into_another_kind_of_file_is_not_looked_for(self):
        self.good("[x](../src/x.lean#L3)")

    def test_percent_encoding(self):
        self.good("[c](c%20d.md) [e](c%20d.md#%C3%A9)")
        self.bad("[c](c%20e.md)", FILE + "c%20e.md")

    def test_other_sites_are_skipped(self):
        self.good("[a](https://example.org/c.md?a&b) [m](mailto:a@example.org) [p](//example.org/c)")
        self.good("<https://example.org/c.md>")

    # Links

    def test_inline_links(self):
        self.bad("![i](c.md)", C)
        self.bad('[b](c.md "title")', C)
        self.bad("[b](c.md 'title')", C)
        self.bad("[b](<c.md>)", C)
        self.bad("[`c`](c.md)", C)
        self.bad("[![i](i.png)](c.md)", FILE + "i.png", C)

    def test_inline_links_that_are_refused(self):
        for address in ("b c.md", "e(f).md", "\nb.md", " b.md", "<b.md", "b.md", "b\\_c.md",
                        'b.md "a [x](c.md)"', "b.md 'a [x](c.md)'", "b.md (title)"):
            text = "[b](" + address + ("" if address == "b.md" else ")")
            found = self.failures(text, "")
            self.assertIn("FAIL docs/a.md:1: " + LINK, found, text)
        self.bad("[b](<>)", EMPTY)
        self.bad("](<https://example.org/ [b](c.md)>)", LINK, TAG, C)
        self.bad("[a](b.md) ](b.md)", LINK)
        self.bad("[a] ](b.md)", LINK)
        self.good("[a [b](b.md) c](b.md)")

    def test_brackets_and_parentheses_that_are_read(self):
        self.bad('<a href="c[d].md">b</a>', FILE + "c[d].md")
        self.bad("[b](<c(d).md>)", FILE + "c(d).md")

    def test_words_of_a_link_on_a_line_like_code_are_refused(self):
        self.good("[a\nb](b.md)\n\n- [a\n  b](b.md)")
        self.bad("10. [a\n    b](b.md)", (2, LINK))

    def test_addresses_that_are_refused(self):
        self.bad("[b](b&period;md)", "cannot read the address b&period;md")
        self.bad("[b](b.md:)", "cannot read the address b.md:")
        self.bad("[b](/README.md)", "cannot read the address /README.md")
        self.bad("[b](../docs//b.md)", "cannot read the address ../docs//b.md")
        self.bad("[b](<c d.md>)", LINK)
        self.bad("[b](c[d].md)", LINK)

    def test_definitions(self):
        self.bad("[b][r]\n\n[r]: c.md", (3, C))
        self.bad("[r]: <c.md> 'title'", C)
        self.bad("a\n\n[q]: b.md\n[r]: c.md\n[s](c.md)", (4, C), (5, C))
        self.bad("> [r]: c.md", C)
        self.bad("[b](c.md)\n[r]: b.md", C)
        self.bad("- [r]: c.md", C)

    def test_definitions_that_are_refused(self):
        self.bad("[r]:\n  b.md", DEFINITION, DEFINITION)
        self.bad("[r\\]s]: b.md", DEFINITION, DEFINITION)
        self.bad("[r`s]: c.md `t`", DEFINITION, TICK)
        self.bad("a [r]: b.md", DEFINITION)
        self.bad("[^1]: b.md", DEFINITION, DEFINITION)
        self.bad("[^1]: b c", DEFINITION, DEFINITION)
        self.bad("[r]: b.md c", DEFINITION, DEFINITION)

    # HTML

    def test_tags(self):
        self.good('<img src="b.md"> <a href="b.md">b</a>')
        self.bad('<a href="c.md">b</a>', C)
        self.bad("<a href='c.md'>b</a>", C)
        self.bad("<img src=c.md>", C)
        self.bad('<a HREF = "c.md">b</a>', C)
        self.bad('<img src="c.md"/>', C)
        self.bad('a <b>c</b>\n<img\n  src="c.md">', (2, C))

    def test_tags_that_are_refused(self):
        self.bad('<img src="b.md"', TAG)
        self.bad('<img src="b.md"alt="b">', TAG)
        self.bad("a <!X> b", TAG)
        self.bad("a <?x> b", TAG)
        self.bad('<img alt="a > b" src="c.md">', "cannot read a > in an HTML tag", C)
        self.bad('<span title=">">\n# Own\n</span>', "cannot read a > in an HTML tag")
        self.bad("a </b c> b", TAG)
        self.bad("a <pre> b", "cannot read the content of <pre>")
        self.bad('a <img alt="`" src="c.md" title="`">', "cannot read a backtick in an HTML tag", C)
        self.bad("a <a href>b</a>", EMPTY)
        self.good("a < b, a <= b")

    def test_a_block_of_html(self):
        self.bad('<p>\n` <img src="b.md"> `\n</p>', (2, HTML_TICK), (2, HTML_TICK))
        self.bad('<source> a\n`a`', (2, HTML_TICK), (2, HTML_TICK))
        self.bad('a\n<b class="c">\n`a`', (3, HTML_TICK), (3, HTML_TICK))
        self.bad("<p>\n\\<b>", (2, SLASH))
        self.bad("- <!-- a --> \\<b>", SLASH)
        self.bad("<p>\n~~~\n~~~", (2, "cannot read a code fence in a block of HTML"))
        self.bad("[o](#own)\n\n<p>\n# Own\n</p>", ANCHOR + "#own")
        self.good("<p>\na\n</p>\n\n`a` \\<b>\n# Own\n[o](#own)")
        self.good("<b>a</b> `a`")
        self.bad("<p>\n>\n`a`", (3, HTML_TICK), (3, HTML_TICK))
        self.good("> <p>\n>\n> `a`")
        self.bad("<p>\n> <p>\n>\n> `a`", (4, HTML_TICK), (4, HTML_TICK))

    def test_srcset(self):
        self.good('<source srcset="b.md, b.md 2x, b.md 1.5x">')
        self.bad('<source srcset="b.md 1x, c.md 2x">', C)
        for value in ("", '=""', '="b.md,"', '="b.md,b.md 1x"', '="b.md 2x 3x"', '="b.md\u00a02x, c.md 2x"'):
            self.bad("a <source srcset%s>" % value, SRCSET)

    def test_comments(self):
        self.good('<!-- [b](c.md)\n\n<img src="c.md"> -->')
        self.good("a <!-- [b](c.md) --> b")
        self.bad("<!-- a -->\n[b](c.md)\n<!-- b -->", (2, C))
        self.bad("[x](b.md#own)", ANCHOR + "b.md#own", b="<!--\n# Own\n-->")

    def test_comments_that_are_refused(self):
        never = "cannot read a comment that is never closed"
        self.bad("a\n<!-- b", (2, never))
        self.bad("- a\n  <!-- b\n\n[b](b.md)\n\n-->", (2, never))
        self.bad("a <!-- b\nc -->", COMMENT)
        self.bad("a <!-- b", COMMENT)
        self.bad("a <!-- b -- c -->", COMMENT)
        self.bad("a <!-- b --->", COMMENT)
        self.bad("a <!--> b -->", COMMENT)
        self.bad("<!--> b -->", COMMENT)
        self.bad("a <!---> b -->", COMMENT)
        self.bad("\\<!-- [b](b.md) -->", SLASH)
        self.bad("<!-- a --> [b](b.md)", "cannot read text after a comment, on its line")

    # Code

    def test_code_is_skipped(self):
        self.good("`[b](c.md)` ``a ` [b](c.md)``")
        self.good("a `b\n[b](c.md)` c")
        self.good("~~~ [b](c.md)\n```\n[b](c.md)\n~~~")
        self.bad("```\ncode\n```\n[b](c.md)", (4, C))
        self.bad("a \\\\`b` [b](c.md)", C)

    def test_a_backtick_without_a_partner_in_its_block_is_refused(self):
        for text, line in (("a `\n\nb `", 3), ("> a `\n>\n> b `", 3), ("# a `\nb `", 2),
                           ("- # a `\n  b `", 2), ("a `\n# b `", 2), ("- a `\n- b `", 2),
                           ("1. a `\n2. b `", 2), ("| a ` |\n| b ` |", 2), ("a | `\n-|-\nb | `", 3),
                           ("a `\n===\nb `", 3), ("> a `\nb `", 2), ("    a `\nb `", 2),
                           ("\ta `\nb `", 2), ("-     a `\n  b `", 2),
                           ("-     a `\n    b `", 2), ("a `` b `", 1),
                           ("a `\n<!-- c -->\nb `", 3), ("a `\n~~~\n~~~\nb `", 4)):
            self.bad(text, TICK, (line, TICK))
        self.bad("a \\` b", SLASH)

    def test_a_block_quote_in_a_list_item_is_refused(self):
        quote = "cannot read a block quote in a list item"
        self.bad("- > a", quote)
        self.bad("- a\n\n    > b", (3, quote))
        self.good("> - a\n\n- b\n  > c")

    def test_a_bar_within_a_cell_is_refused(self):
        bar = (3, "cannot read a bar in code, a tag, a comment or a link, in a table")
        for cell in ("`b|c`", '<b class="|">', "<!-- | -->", '[b](b.md "|")', "<https://a.b/|>"):
            self.bad("| a |\n|---|\n| %s |" % cell, bar)
        self.good("| a |\n|---|\n| `b\\|c` |\n\n`b|c`")

    def test_fences(self):
        self.good("> ```\n> [b](c.md)\n> ```\n[b](b.md)")
        self.good("- ```\n  [b](c.md)\n\n  ```\n[b](b.md)")
        self.good("- a\n- ```\n  [b](c.md)\n  ```\n\n1. ```\n   [b](c.md)\n   ```")
        self.good("```\n> ```\n[b](c.md)\n```")
        self.good("10. ```\n    [b](c.md)\n    ```")
        self.good("````\n```\n[b](c.md)\n`````")
        self.bad("```a``` b\n[b](c.md)", (2, C))

    def test_fences_that_are_refused(self):
        self.bad("a\n```\n[b](c.md)", (2, OPEN))
        self.bad("> ```\n> code\n\n[b](c.md)", ENDED, (4, C))
        self.bad("- ~~~\n  code\n\n[b](c.md)", ENDED, (4, C))
        self.bad("~~~\na\n  ~~~", (3, INDENT))
        self.bad("- ~~~\n    ~~~", (2, INDENT))
        self.bad("a\n2. ~~~\n   b\n   ~~~",
                 (2, "cannot read a code fence in a numbered item, after a line of text"))
        deep = "cannot read a code fence indented by more than three spaces"
        self.bad("    ~~~\n    ~~~", deep)
        self.bad("a\n    - ~~~\n      b\n      ~~~", (2, deep))

    # Anchors

    def test_what_is_no_anchor(self):
        for b in ("```\n# Own\n```", '`<a id="own"></a>`', 'id="own"', '<img name="own">',
                  '<b id="own">a</b>', '<a class="own"></a>', '    <a id="own"></a>', '\ta <a id="own"></a>', "Own\n===", "> # Own", "- # Own",
                  "    # Own", "#Own", "####### Own", '<a id="&#111;wn"></a>'):
            self.bad("[x](b.md#own)", ANCHOR + "b.md#own", b=b)

    def test_plain_headings(self):
        self.good("[x](b.md#a-b-c)", b="  ### A b `C` ###")
        self.good("[x](b.md#snake_case_1)", b="# snake_case_1")
        self.good("[x](b.md#_a_-b)", b="# `_a_` b")
        self.good("[x](b.md#a--b)", b="# A (\u00b2) (B)")
        self.good("[a](b.md#a) [b](b.md#a-1) [c](b.md#a-2)", b="# A\n# A-1\n# A")
        self.bad("[d](b.md#a-3)", ANCHOR + "b.md#a-3", b="# A\n# A-1\n# A")

    def test_a_heading_without_a_word_gives_no_anchor(self):
        self.assertEqual(check_links.Page("# \n## ?\n<a id=''></a><a id='a&amp;b'></a>").anchors, set())

    def test_a_heading_with_markup_gives_no_anchor(self):
        for heading, anchor in (("[Own](b.md)", "own"), ("Own <b>a</b>", "own-a"), ("*Own*", "own"),
                                ("_Own_", "own"), ("_Use `x`_", "_use-x_"), ("`a`_b_`c`", "a_b_c"), ("Own &amp; a", "own-amp-a"),
                                ("Own\\_a", "own_a"), ("~Own~", "own"), ("$Own$", "own"),
                                (":own:", "own"), ("`` Own ``", "own"), ("` Own `", "own"),
                                ("A ` b ` C", "a--b--c"), ("A ` b ` C", "a-b-c"), ("`own`_a", "own_a")):
            self.bad("[x](b.md#%s)" % anchor, ANCHOR + "b.md#" + anchor, b="# " + heading)


class Main(unittest.TestCase):
    """The program on a repository of its own: its exit status, and what it prints."""

    def run_on(self, files, change=None):
        with tempfile.TemporaryDirectory() as root:
            for path, text in files.items():
                os.makedirs(os.path.dirname(os.path.join(root, path)), exist_ok=True)
                with open(os.path.join(root, path), "w", encoding="utf-8") as fh:
                    fh.write(text)
            os.makedirs(os.path.join(root, "scripts"), exist_ok=True)
            if change:
                change(root)
            for command in (["init", "-q"], ["add", "-A"]):
                subprocess.run(["git", "-C", root] + command, check=True)
            if "gone.md" in files:
                os.remove(os.path.join(root, "gone.md"))
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                status = check_links.main(os.path.join(root, "scripts"))
            return status, out.getvalue().splitlines()

    def test_all_good(self):
        self.assertEqual(self.run_on({"a.md": "[b](b.md)", "b.md": ""}),
                         (0, ["SUMMARY links=1 failures=0"]))

    def test_a_broken_link(self):
        self.assertEqual(self.run_on({"a.md": "[b](b.md)"}),
                         (1, ["FAIL a.md:1: " + FILE + "b.md", "SUMMARY links=1 failures=1"]))

    def test_no_link_at_all(self):
        self.assertEqual(self.run_on({"a.md": "[b](https://example.org)"}),
                         (1, ["FAIL no link was read, so nothing was checked",
                              "SUMMARY links=0 failures=1"]))

    def test_a_tracked_file_that_is_missing(self):
        self.assertEqual(self.run_on({"a.md": "[a](a.md)", "gone.md": ""}),
                         (1, ["FAIL gone.md: tracked by git, and missing from the working tree",
                              "SUMMARY links=1 failures=1"]))

    def test_a_symbolic_link(self):
        self.assertEqual(self.run_on({"a.md": "[a](a.md)"},
                                     lambda root: os.symlink("a.md", os.path.join(root, "l.md"))),
                         (1, ["FAIL l.md: a symbolic link", "SUMMARY links=1 failures=1"]))


if __name__ == "__main__":
    unittest.main()
