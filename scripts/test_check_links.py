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
UNREAD = "a link that this check cannot read"
EMPTY = "a link without an address"
OPEN = "a code fence that is never closed"


class Texts(unittest.TestCase):
    """Each test gives the text of docs/a.md, beside the other files below."""

    def failures(self, text):
        files = {"docs/a.md": text, "docs/b.md": "# One `two`\n\n# Same\n\n# Same\n",
                 "docs/c d.md": "# É\n", "docs/e(f).md": "", "docs/g,h.png": "",
                 "src/x.lean": "", "README.md": '<a id="here"></a>\n'}
        return check_links.check(list(files), files.__getitem__)[0]

    def good(self, text):
        self.assertEqual(self.failures(text), [])

    def bad(self, text, *whats, line=1):
        """The text has these failures and no other, all on one line."""
        self.assertEqual(self.failures(text), ["FAIL docs/a.md:%d: %s" % (line, w) for w in whats])

    def test_files_and_folders(self):
        self.good("[b](b.md) [r](../README.md) [s](../src/) [x](../src/x.lean) [root](..)")
        self.bad("[b](c.md)", FILE + "c.md")
        self.bad("[b](../srx/)", FILE + "../srx/")

    def test_a_path_out_of_the_repository_fails(self):
        self.bad("[b](../../README.md)", FILE + "../../README.md")
        self.bad("[b](/README.md)", FILE + "/README.md")

    def test_anchors(self):
        self.good("# Own\n[o](#own) [b](b.md#one-two) [s](b.md#same) [t](b.md#same-1)")
        self.good("[h](../README.md#here)")
        self.bad("[o](#own)", ANCHOR + "#own")
        self.bad("[b](b.md#one)", ANCHOR + "b.md#one")
        self.bad("[s](b.md#same-2)", ANCHOR + "b.md#same-2")

    def test_an_anchor_into_another_kind_of_file_is_not_checked(self):
        self.good("[x](../src/x.lean#L3)")

    def test_percent_encoding(self):
        self.good("[c](c%20d.md) [e](c%20d.md#%C3%A9)")
        self.bad("[c](c%20e.md)", FILE + "c%20e.md")

    # Links

    def test_inline_links(self):
        self.bad("![i](c.png)", FILE + "c.png")
        self.bad('[b](c.md "title")', FILE + "c.md")
        self.bad("[b](c.md 'title')", FILE + "c.md")
        self.bad("[b](c.md (title))", FILE + "c.md")
        self.bad("[b](<c e.md>)", FILE + "c e.md")
        self.bad("[b](\nc.md)", FILE + "c.md")
        self.bad("[`c`](c.md)", FILE + "c.md")
        self.bad("[![i](i.png)](c.md)", FILE + "i.png", FILE + "c.md")

    def test_an_address_with_parentheses(self):
        self.good("[e](e(f).md) [e](e\\(f\\).md) [e](<e(f).md>)")
        self.bad("[e](e(g).md)", FILE + "e(g).md")
        self.bad("[e](e\\(.md)", FILE + "e(.md")

    def test_an_address_with_an_entity_or_an_escape(self):
        self.bad("[e](c&amp;d.md)", FILE + "c&d.md")
        self.bad("[e](c\\_d.md)", FILE + "c_d.md")

    def test_an_inline_link_that_cannot_be_read_fails(self):
        self.bad("[b](b c.md)", UNREAD)
        self.bad("[b](b(.md", UNREAD)
        self.bad('[b](b( "title")', UNREAD)
        self.bad("[b](<b.md)", UNREAD)
        self.bad("[b](b.md", UNREAD)

    def test_a_link_without_an_address_fails(self):
        self.bad("[b]()", EMPTY)
        self.bad("<a href>b</a>", EMPTY)

    def test_references(self):
        self.bad("[b][r]\n\n[r]: c.md", FILE + "c.md", line=3)
        self.bad("[r]:\n  c.md", FILE + "c.md", line=2)
        self.bad("[r]: <c e.md>", FILE + "c e.md")
        self.bad("> [r]: c.md", FILE + "c.md")
        self.bad("- [r]: c.md", FILE + "c.md")
        self.good("[^1]: A footnote.")

    def test_html(self):
        self.good('<img src="g,h.png"> <a href="b.md">b</a>')
        self.bad('<a href="c.md">b</a>', FILE + "c.md")
        self.bad("<a href='c.md'>b</a>", FILE + "c.md")
        self.bad("<img src=c.png>", FILE + "c.png")
        self.good('Some words before the image.\n\n<img src="b.md">')
        self.bad('<a HREF = "c.md">b</a>', FILE + "c.md")
        self.bad('<img alt="a > b" src="c.png"/>', FILE + "c.png")
        self.bad('a\n<img\n  src="c.png">', FILE + "c.png", line=2)
        self.bad('<script>\n<img src="c.png">', FILE + "c.png", line=2)

    def test_html_that_cannot_be_read_fails(self):
        self.bad('<img src="c.png"', UNREAD)
        self.bad('a <img src="b.md"> b\n< img src="c.png">', UNREAD, line=2)

    def test_srcset(self):
        self.good('<source srcset="b.md, g,h.png 2x">')
        self.bad('<source srcset="b.md 1x, c.png 2x">', FILE + "c.png")
        self.bad('<source srcset="c.png, b.md">', FILE + "c.png")

    def test_other_sites_are_skipped(self):
        self.good("[a](https://example.org/c.md) [m](mailto:a@example.org) [p](//example.org/c)")

    # Code and comments

    def test_code_is_skipped(self):
        self.good("`[b](c.md)`")
        self.good("```\n[b](c.md)\n```")
        self.good("~~~\n```\n[b](c.md)\n~~~")
        self.good("~~~ [b](c.md)\ncode\n~~~")

    def test_comments_are_skipped(self):
        self.good('<!-- [b](c.md)\n<img src="c.png"> -->')
        self.bad("<!-- a -->\n[b](c.md)\n<!-- b -->", FILE + "c.md", line=2)

    def test_text_after_code_is_checked(self):
        self.bad("```\ncode\n```\n[b](c.md)", FILE + "c.md", line=4)

    def test_a_code_span_ends_within_its_block(self):
        self.good("a `b\n[b](c.md)` c")
        self.bad("a ` b\n\n[b](c.md)\n\nc ` d", FILE + "c.md", line=3)
        self.bad("a `` b\n\n[b](c.md)\n\nc `` d", FILE + "c.md", line=3)
        self.bad("> a ` b\n>\n> [b](c.md) ` d", FILE + "c.md", line=3)
        self.bad("a ` b\n# [b](c.md) `", FILE + "c.md", line=2)
        self.bad("- a ` b\n- [b](c.md) `", FILE + "c.md", line=2)
        self.bad("1. a ` b\n2. [b](c.md) `", FILE + "c.md", line=2)
        self.bad("| a ` b |\n| [b](c.md) ` |", FILE + "c.md", line=2)

    def test_backticks_that_start_no_code(self):
        self.bad("a \\` [b](c.md) ` c", FILE + "c.md")
        self.bad("a `` [b](c.md) ` c", FILE + "c.md")

    def test_a_fence_in_a_block_quote_ends_with_it(self):
        self.good("> ```\n> [b](c.md)\n> ```\n[b](b.md)")
        self.bad("> ```\n> code\n\n[b](c.md)", FILE + "c.md", line=4)

    def test_a_quoted_fence_does_not_close_another(self):
        self.good("```\n> ```\n[b](c.md)\n```")

    def test_a_fence_in_a_list_item(self):
        self.good("- ```\n  [b](c.md)\n  ```\n")
        self.bad("- ```\n  code\n  ```\n\n[b](c.md)", FILE + "c.md", line=5)

    def test_code_at_the_start_of_a_line_is_no_fence(self):
        self.bad("```a``` b\n[b](c.md)", FILE + "c.md", line=2)

    def test_a_fence_that_is_never_closed_fails(self):
        self.bad("a\n```\n[b](c.md)", OPEN, line=2)

    # Anchors

    def test_what_is_no_anchor(self):
        self.bad("[o](#own)\n```\n# Own\n```", ANCHOR + "#own")
        self.bad('[o](#own) `<a id="own"></a>`', ANCHOR + "#own")
        self.bad('[o](#own) id="own"', ANCHOR + "#own")
        self.bad('[o](#own) <img name="own">', ANCHOR + "#own")

    def test_anchors_of_tags(self):
        self.good("[o](#own) <a id='own'></a>")
        self.good("[o](#own) <a name=own></a>")
        self.good('[o](#own) <h2 ID="own">a</h2>')

    def test_repeated_headings(self):
        self.good("# A\n# A-1\n# A\n[a](#a) [b](#a-1) [c](#a-2)")
        self.bad("# A\n# A-1\n# A\n\n[d](#a-3)", ANCHOR + "#a-3", line=5)

    def test_headings_with_marks(self):
        self.good("# _Example_ of __two__\n[a](#example-of-two)")
        self.good("# snake_case_name\n[a](#snake_case_name)")
        self.good("# ![i](b.md) Own\n[a](#own)")
        self.good("# `_a_` b\n[a](#_a_-b)")
        self.good("# See [the _page_](b.md) & <b>c</b> ##\n[a](#see-the-page--c)")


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
        status, out = self.run_on({"a.md": "[a](a.md)", "gone.md": ""})
        self.assertEqual((status, out[0]),
                         (1, "FAIL gone.md: tracked by git, and missing from the working tree"))

    def test_a_symbolic_link(self):
        status, out = self.run_on({"a.md": "[a](a.md)"},
                                  lambda root: os.symlink("a.md", os.path.join(root, "l.md")))
        self.assertEqual((status, out[0]), (1, "FAIL l.md: a symbolic link"))


if __name__ == "__main__":
    unittest.main()
