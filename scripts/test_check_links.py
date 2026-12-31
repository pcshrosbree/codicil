"""Tests of check_links.py. Run: python3 -m unittest discover -s scripts"""

import unittest

import check_links


def failures(text, **others):
    files = {"docs/a.md": text, "docs/b.md": "# One `two`\n\n# Same\n\n# Same\n",
             "src/x.lean": "", "README.md": '<a id="here"></a>\n'}
    files.update(others)
    return check_links.check(list(files), files.__getitem__)[0]


class Links(unittest.TestCase):
    def good(self, text):
        self.assertEqual(failures(text), [])

    def bad(self, text, line=1):
        found = failures(text)
        self.assertEqual(len(found), 1, found)
        self.assertIn("docs/a.md:%d:" % line, found[0])

    def test_files_and_folders(self):
        self.good("[b](b.md) [r](../README.md) [s](../src/) [x](../src/x.lean) [root](..)")
        self.bad("[b](c.md)")
        self.bad("[b](../srx/)")

    def test_a_path_out_of_the_repository_fails(self):
        self.bad("[b](../../README.md)")

    def test_anchors(self):
        self.good("# Own\n[o](#own) [b](b.md#one-two) [s](b.md#same) [t](b.md#same-1)")
        self.good("[h](../README.md#here)")
        self.bad("[o](#own)")
        self.bad("[b](b.md#one)")
        self.bad("[s](b.md#same-2)")

    def test_an_anchor_into_another_kind_of_file_is_not_checked(self):
        self.good("[x](../src/x.lean#L3)")

    def test_every_form_of_link(self):
        self.bad("![i](c.png)")
        self.bad('[b](c.md "title")')
        self.bad("[b](<c d.md>)")
        self.bad("[b][r]\n\n[r]: c.md", line=3)
        self.bad('<a href="c.md">b</a>')
        self.bad('<img src="c.png">')
        self.bad('<source srcset="b.md 1x, c.png 2x">')

    def test_a_link_with_code_in_its_text_is_checked(self):
        self.bad("[`c`](c.md)")

    def test_code_is_skipped(self):
        self.good("`[b](c.md)`")
        self.good("```\n[b](c.md)\n```")
        self.good("~~~\n```\n[b](c.md)\n~~~")
        self.good("~~~ [b](c.md)\ncode\n~~~")

    def test_text_after_code_is_checked(self):
        self.bad("```\ncode\n```\n[b](c.md)", line=4)

    def test_a_heading_in_code_is_no_anchor(self):
        self.bad("[o](#own)\n```\n# Own\n```")

    def test_other_sites_are_skipped(self):
        self.good("[a](https://example.org/c.md) [m](mailto:a@example.org) [p](//example.org/c)")


if __name__ == "__main__":
    unittest.main()
