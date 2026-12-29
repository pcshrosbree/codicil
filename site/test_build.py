"""Tests of the site builder. From the root of the repository:

    python3 -m unittest discover -s site

A test of a check breaks one rule of a small made-up input, and asserts that the build fails
with that check's message and with no other.
"""

import contextlib
import copy
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from html.parser import HTMLParser
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
COMMIT = "0123456789abcdef0123456789abcdef01234567"
BASE = "https://example.org/docs/"
CSS = "body { color: #261E1A; background: #FAF4E9; }\n"
NOTICE = """# Notice of **this** test

A paragraph with *one* mark, `code` and a link to [`SOURCES.md`](SOURCES.md).

> "First line of
> the quotation <2012>
>
> and its end."

## Second

> Another quotation.
"""


def standard(section="III.1", locator="paragraph 1"):
    return {"kind": "standard", "section": section, "locator": locator,
            "cite": f"§{section}, {locator}"}


def augment():
    return {"kind": "augment", "area": "Area", "heading": "Heading", "section": "III.1",
            "cite": "Augments, Area, “Heading”, amending §III.1"}


def clause(name, **changes):
    return {"id": name, "kind": "requires", "verdict": "invalid", "line": "test",
            "text": "a statement", "lean": ".test x", "basis": "the text", "leftOut": None,
            "needs": [], "sources": [{"place": standard()}], **changes}


def finding(name, **changes):
    return {"id": name, "number": 1, "kind": "silent", "summary": "a question",
            "workingChoice": "a choice", "convention": None, "ruling": None, "pending": None,
            "couldReject": False, "clauses": [], "about": [standard()],
            "readings": [{"reading": "another", "effect": "acceptsMore"}], **changes}


def definition(name, file="Codicil/One.lean", **changes):
    return {"id": name, "file": file, "defines": "a thing", "writtenBy": "blind",
            "cites": [standard()], "findings": [], "others": [], "onFail": None,
            "leftOut": None, "lean": "def a := 1", **changes}


def declaration(name, file="Codicil/One.lean", **changes):
    return {"id": name, "file": file, "first": 3, "last": 5, "lean": "def b := 2",
            "usedBy": ["fam"], **changes}


def section(name, **changes):
    return {"id": name, "citedBy": ["fam"], "augments": [], "notes": [], **changes}


def small():
    """A small data set with every collection, which builds."""
    return {
        "families": [{
            "id": "fam", "forms": ["fam x"], "parameters": "x", "describedIn": standard(),
            "writtenBy": "blind", "clauses": ["fam.one", "fam.two"], "findings": ["F-001"],
            "openPoints": ["a point"], "crossVerdict": [], "crossVerdictReason": None,
            "rule": {"id": "Codicil.Fam.rule", "lean": "def rule :=\n  .test x"}}],
        "groups": [{"id": "grp", "what": "a group", "clauses": ["grp.one", "fam.two"]}],
        "judgments": [{
            "id": "jud", "what": "a judgment", "writtenBy": "joined", "findings": ["F-001"],
            "notCited": ["F-002"], "definitions": ["Codicil.A"],
            "trees": [{"id": "Codicil.Jud.tree", "site": "entry", "about": "the entry",
                       "lean": "def tree := 0", "clauses": ["jud.one"]}]}],
        "clauses": [
            clause("fam.one", sources=[{"place": standard()}, {"finding": "F-001"}]),
            clause("fam.two", needs=["fam.one"], sources=[{"place": augment()}]),
            clause("grp.one"), clause("jud.one")],
        "findings": [
            finding("F-001", clauses=["fam.one"], ruling="R-001", convention="C-1"),
            finding("F-002", kind="conflict", pending="nothing cites it")],
        "rulings": [{"id": "R-001", "finding": "F-001", "date": "2000-01-01", "chosen": "this",
                     "basis": "the text", "observation": None, "note": "a note"}],
        "conventions": [{"id": "C-1", "statement": "a convention", "restsOn": [standard()]}],
        "definitions": [definition("Codicil.A", others=["Codicil.B", "Codicil.outside"],
                                   findings=["F-001"])],
        "declarations": [declaration("Codicil.B")],
        "sections": [section("III.1", augments=[7],
                             notes=[{"by": "fam", "line": 7, "reason": "a reason"}])],
        "augments": [{"line": 7, "area": "Area", "heading": "Heading", "amends": ["III.1"],
                      "note": "", "misprints": [
                          {"printed": "III.l", "section": "III.1", "finding": "F-001"}]}],
    }


class Page(HTMLParser):
    """A strict reading of a page: its tags close in order; its headings and its text."""

    VOID = {"meta", "link", "img", "source", "br"}

    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.open, self.headings, self.codes, self.wrong = [], [], [], []
        self.feed(text)
        self.close()
        if self.open:
            self.wrong.append(f"left open: {self.open}")

    def handle_starttag(self, tag, attributes):
        if re.fullmatch("h[1-6]", tag):
            self.headings.append(int(tag[1]))
        if tag == "code":
            self.codes.append("")
        if tag not in self.VOID:
            self.open.append(tag)

    def handle_endtag(self, tag):
        if not self.open or self.open.pop() != tag:
            self.wrong.append(f"</{tag}> at {self.getpos()}")

    def handle_data(self, text):
        if "code" in self.open:
            self.codes[-1] += text


class Case(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)
        self.out = self.folder / "out"
        self.data = small()
        self.notice = NOTICE
        self.css = CSS
        self.raw = None
        self.assets = {name: f"made-up bytes of {name}".encode()
                       for name in build.ASSETS + [build.PREVIEW]}
        self.manifest = {name: [name, str(len(b)), hashlib.sha256(b).hexdigest(), ""]
                         for name, b in self.assets.items()}

    def build(self, *more, out=None):
        """Write the inputs, run the builder, and return its status and its output."""
        for name, content in self.assets.items():
            path = self.folder / "assets" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
        rows = [["path", "bytes", "sha256", "pixels"], *self.manifest.values()]
        (self.folder / "assets/MANIFEST.tsv").write_text(
            "".join("\t".join(r) + "\n" for r in rows), encoding="utf-8")
        raw = self.raw if self.raw is not None else json.dumps(self.data, ensure_ascii=False)
        (self.folder / "data.json").write_text(raw, encoding="utf-8")
        (self.folder / "notice.md").write_text(self.notice, encoding="utf-8")
        (self.folder / "site.css").write_text(self.css, encoding="utf-8")
        said, complained = io.StringIO(), io.StringIO()
        arguments = ["--data", str(self.folder / "data.json"), "--assets",
                     str(self.folder / "assets"), "--notice", str(self.folder / "notice.md"),
                     "--out", str(out or self.out), "--commit", COMMIT, *more]
        with contextlib.redirect_stdout(said), contextlib.redirect_stderr(complained):
            try:
                status = build.main(arguments, css_path=self.folder / "site.css")
            except SystemExit as e:
                status = e.code
        self.complained = complained.getvalue()
        return status, said.getvalue()

    def fails(self, check, words, *more):
        """The build fails, with failures of this check only, one of which has these words."""
        status, said = self.build(*more)
        self.assertEqual(status, 1, said)
        lines = said.splitlines()
        self.assertTrue(lines)
        for line in lines:
            self.assertTrue(line.startswith(f"FAIL {check}: "), line)
        self.assertTrue(any(words in line for line in lines), said)
        self.assertFalse(self.out.exists(), "a failed build wrote its output")

    def builds(self, *more):
        status, said = self.build(*more)
        self.assertEqual(status, 0, said + self.complained)
        self.assertEqual(len(said.splitlines()), 1)
        return {p.relative_to(self.out).as_posix(): p.read_bytes()
                for p in self.out.rglob("*") if p.is_file()}

    def page(self, name):
        return self.builds()[name].decode("utf-8")


class Output(Case):
    """The checks of the rendered output, given a sound output with one thing changed."""

    def changed(self, name, old, new):
        files = self.builds()
        del files[build.MARKER]
        text = files[name].decode("utf-8")
        self.assertIn(old, text)
        files[name] = text.replace(old, new, 1).encode("utf-8")
        return files

    def check(self, check, files):
        readers = {p: build.Reader(b.decode("utf-8")) for p, b in files.items()
                   if p.endswith(".html")}
        failures = build.Failures()
        check(files, readers, failures)
        return failures.lines

    def one(self, lines, words):
        self.assertEqual(len(lines), 1, lines)
        self.assertIn(words, lines[0])


class DataTests(Case):
    def test_small_data_builds(self):
        self.assertIn("rules/fam.html", self.builds())

    def test_not_json(self):
        self.raw = "{"
        self.fails("data", "not a JSON file")

    def test_missing_field(self):
        del self.data["rulings"][0]["note"]
        self.fails("data", "rulings[0]: the field 'note' is missing")

    def test_unknown_field(self):
        self.data["rulings"][0]["extra"] = 1
        self.fails("data", "rulings[0]: the field 'extra' is not known")

    def test_unknown_collection(self):
        self.data["more"] = []
        self.fails("data", "the field 'more' is not known")

    def test_wrong_type(self):
        self.data["declarations"][0]["first"] = "3"
        self.fails("data", "declarations[0].first: expected int, found str")

    def test_not_a_list(self):
        self.data["groups"][0]["clauses"] = "grp.one"
        self.fails("data", "groups[0].clauses: expected a list")

    def test_not_an_object(self):
        self.data["families"][0]["rule"] = "x"
        self.fails("data", "families[0].rule: expected an object")

    def test_unknown_code(self):
        self.data["findings"][0]["readings"][0]["effect"] = "other"
        self.fails("data", "findings[0].readings[0].effect: 'other' is not one of")

    def test_unknown_kind_of_clause(self):
        self.data["clauses"][0]["kind"] = "other"
        self.fails("data", "clauses[0]: not an object of a known kind")

    def test_citation_that_disagrees_with_its_fields(self):
        self.data["conventions"][0]["restsOn"][0]["cite"] = "§III.1, paragraph 2"
        self.fails("data", "conventions.restsOn of C-1: the citation")


class ReferenceTests(Case):
    def test_every_field_is_checked(self):
        """Break each reference of the small data in turn: each one alone fails the build."""
        def names(value, where=()):
            if isinstance(value, dict):
                for k, x in value.items():
                    yield from names(x, where + (k,))
            elif isinstance(value, list):
                for i, x in enumerate(value):
                    yield from names(x, where + (i,))
            else:
                yield where, value
        self.data["families"][0]["crossVerdict"] = [{"clause": "fam.one", "needs": "fam.two"}]
        good = self.data
        fields = {"clauses", "findings", "notCited", "definitions", "needs", "finding",
                  "convention", "ruling", "citedBy", "by", "usedBy", "clause"}
        broken = set()
        for where, value in names(good):
            field = [k for k in where if isinstance(k, str)][-1]
            if len(where) < 3 or field not in fields or value is None:
                continue
            self.data = copy.deepcopy(good)
            at = self.data
            for k in where[:-1]:
                at = at[k]
            at[where[-1]] = "nothing"
            failures = build.Failures()
            build.check_references(self.data, failures)
            with self.subTest(where):
                self.assertEqual(len(failures.lines), 1, failures.lines)
                self.assertIn("FAIL reference: ", failures.lines[0])
            broken.add((where[0], field))
        self.assertEqual(len(broken), 20, sorted(broken))

    def test_reference_to_nothing(self):
        self.data["definitions"][0]["findings"] = ["F-009"]
        self.fails("reference", "definitions.findings of Codicil.A: 'F-009' names nothing")

    def test_section_of_a_clause_must_resolve(self):
        self.data["clauses"][0]["sources"] = [{"place": standard("III.9")}]
        self.fails("reference", "clauses.sources.section of fam.one: 'III.9' names nothing")

    def test_heading_must_resolve(self):
        self.data["findings"][0]["about"] = [{
            "kind": "augmentHeading", "area": "Area", "heading": "Other",
            "cite": "Augments, Area, “Other”"}]
        self.fails("reference", "findings.about.heading of F-001")

    def test_line_of_a_section_must_resolve(self):
        self.data["sections"][0]["augments"] = [7, 8]
        self.fails("reference", "sections.augments of III.1: 8 names nothing")

    def test_note_on_a_line_that_the_section_does_not_list(self):
        self.data["sections"][0]["augments"] = []
        self.fails("reference", "its note would be on no page")

    def test_section_outside_the_data_is_shown_without_a_link(self):
        self.data["augments"][0]["amends"] = ["III.9.9"]
        page = self.page("augments.html")
        self.assertIn("<td>§III.9.9</td>", page)

    def test_section_outside_the_data_must_be_a_section(self):
        self.data["augments"][0]["amends"] = ["III.9x"]
        self.fails("reference", "augments.amends of 7: 'III.9x' names nothing")

    def test_section_of_a_misprint_must_be_a_section(self):
        self.data["augments"][0]["misprints"][0]["section"] = "III.9x"
        self.fails("reference", "augments.misprints.section of 7: 'III.9x' names nothing")

    def test_declaration_outside_the_data_must_be_a_name_of_the_library(self):
        self.data["definitions"][0]["others"] = ["Other.thing"]
        self.fails("reference", "definitions.others of Codicil.A: 'Other.thing' names nothing")


class AddressTests(Case):
    def test_two_records_with_one_identifier(self):
        self.data["rulings"].append(copy.deepcopy(self.data["rulings"][0]))
        self.fails("address", "rulings R-001: two records have this identifier")

    def test_two_files_with_one_page(self):
        self.data["definitions"].append(definition("Codicil.C", file="Codicil/X/Y.lean"))
        self.data["declarations"].append(declaration("Codicil.D", file="Codicil/x/y.lean"))
        self.fails("address", "both have the page definitions/Codicil.x.y.html")

    def test_two_records_at_one_place(self):
        with mock.patch.object(build, "definition_page", lambda file: "rulings.html"), \
                mock.patch.object(build, "FIXED_PAGES", ["index.html"]):
            data = self.data
            data["definitions"] = [definition("R-001")]
            failures = build.Failures()
            build.assign_addresses(data, failures)
        self.assertIn("FAIL address: definitions R-001 and rulings R-001 both have the address "
                      "rulings.html#R-001", failures.lines)

    def test_family_named_like_a_fixed_page(self):
        text = json.dumps(self.data, ensure_ascii=False)
        self.raw = text.replace('"fam"', '"index"')
        self.fails("address", "families index and a fixed page both have the page rules/index.html")

    def test_identifier_that_is_no_file_name(self):
        text = json.dumps(self.data, ensure_ascii=False)
        self.raw = text.replace('"fam"', '"fam/x"')
        self.fails("address", "families fam/x: the identifier cannot be a file name")

    def test_identifier_that_is_no_anchor(self):
        text = json.dumps(self.data, ensure_ascii=False)
        self.raw = text.replace('"fam.one"', '"fam one"')
        self.fails("address", "clauses fam one: the identifier cannot be an anchor")

    def test_file_outside_the_library(self):
        self.data["declarations"][0]["file"] = "../One.lean"
        self.fails("address", "../One.lean: not the address of a Lean file")

    def test_clause_on_no_page(self):
        self.data["clauses"].append(clause("lost.one"))
        self.fails("address", "clauses lost.one: on no page")

    def test_clause_of_two_rules(self):
        self.data["judgments"][0]["trees"][0]["clauses"].append("fam.one")
        self.fails("address", "clauses fam.one: more than one address")

    def test_name_of_two_kinds_of_record(self):
        self.data["groups"].append({"id": "fam", "what": "x", "clauses": []})
        self.fails("address", "fam: names a record of families and one of groups")

    def test_definition_and_its_declaration_share_an_entry(self):
        self.data["declarations"].append(declaration("Codicil.A", lean="def a := 1"))
        page = self.page("definitions/Codicil.One.html")
        self.assertEqual(page.count('id="Codicil.A"'), 1)
        self.assertEqual(page.count("def a := 1"), 1)
        self.assertIn("One.lean#L3-L5", page.split('id="Codicil.B"')[0])

    def test_declaration_whose_text_the_definition_lacks_is_shown(self):
        self.data["declarations"].append(declaration("Codicil.A", lean="def other := 1"))
        self.assertIn("def other := 1", self.page("definitions/Codicil.One.html"))

    def test_identifier_with_a_question_mark(self):
        self.data["definitions"][0]["others"] = ["Codicil.B?"]
        self.data["declarations"][0]["id"] = "Codicil.B?"
        page = self.page("definitions/Codicil.One.html")
        self.assertIn('id="Codicil.B?"', page)
        self.assertIn('href="#Codicil.B%3F"', page)


class MarkupTests(Case):
    def summary(self, text):
        self.data["findings"][0]["summary"] = text
        page = self.page("findings/F-001.html")
        return re.search(r"</h1>\n<p>(.*?)</p>", page, re.S).group(1)

    def test_unmatched_backtick(self):
        self.data["findings"][0]["summary"] = "a `b` and `c"
        self.fails("markup", "findings[F-001].summary: unmatched backtick")

    def test_unknown_link(self):
        self.data["findings"][0]["summary"] = "see [this](page.md)"
        self.fails("markup", "findings[F-001].summary: unknown link [this](page.md)")

    def test_link_to_an_unknown_family(self):
        self.data["groups"][0]["what"] = "see [x](../rules/other.md)"
        self.fails("markup", "groups[grp].what: unknown link")

    def test_link_with_code_as_its_label(self):
        self.data["groups"][0]["what"] = "see [`fam`](../rules/fam.md)"
        self.fails("markup", "groups[grp].what: unknown link")

    def test_line_break(self):
        self.data["findings"][0]["summary"] = "one\ntwo"
        self.fails("markup", "findings[F-001].summary: line break")

    def test_escaping(self):
        self.assertEqual(self.summary('a < b & "c" > d'), "a &lt; b &amp; &quot;c&quot; &gt; d")

    def test_code_span(self):
        self.assertEqual(self.summary("a `x < [y](z)` b"), "a <code>x &lt; [y](z)</code> b")

    def test_asterisks_and_underscores_are_literal(self):
        self.assertEqual(self.summary("stind.* and *a* and _b_"), "stind.* and *a* and _b_")

    def test_the_supported_link(self):
        self.data["groups"][0]["what"] = "see [the *rule*](../rules/fam.md)."
        files = self.builds()
        self.assertIn('see <a href="../rules/fam.html">the *rule*</a>.',
                      files["groups/grp.html"].decode())
        self.assertIn('see <a href="rules/fam.html">the *rule*</a>.', files["index.html"].decode())

    def test_lean_text_is_unchanged(self):
        text = "def rule :=\n  `x` <| [a](b) & \"c\"\n\n  -- *end*"
        self.data["families"][0]["rule"]["lean"] = text
        self.assertIn(text, Page(self.page("rules/fam.html")).codes)

    def test_attributes_are_escaped(self):
        self.data["declarations"][0]["id"] = 'Codicil.B"x'
        self.data["definitions"][0]["others"] = []
        page = self.page("definitions/Codicil.One.html")
        self.assertIn('id="Codicil.B&quot;x"', page)


class AssetTests(Case):
    def test_asset_not_in_the_manifest(self):
        del self.manifest[build.LOGO]
        self.fails("asset", f"{build.LOGO}: not in MANIFEST.tsv")

    def test_asset_of_another_size(self):
        self.manifest[build.LOGO][1] = "1"
        self.fails("asset", f"{build.LOGO}: ")

    def test_asset_of_another_digest(self):
        content = self.assets[build.LOGO]
        self.assets[build.LOGO] = b"X" + content[1:]
        self.fails("asset", f"{build.LOGO}: its SHA-256 is not the one")

    def test_missing_asset(self):
        del self.assets[build.LOGO]
        self.fails("asset", f"{build.LOGO}: cannot be read")

    def read_manifest(self, text):
        (self.folder / "MANIFEST.tsv").write_text(text, encoding="utf-8")
        failures = build.Failures()
        build.read_assets(self.folder, [], failures)
        return failures.lines

    def test_manifest_of_another_form(self):
        self.assertEqual(self.read_manifest("name\tsize\n"), [
            "FAIL asset: MANIFEST.tsv: its columns are not path, bytes, sha256, pixels"])

    def test_manifest_with_a_short_line(self):
        self.assertEqual(self.read_manifest("path\tbytes\tsha256\tpixels\nx\t1\n"), [
            "FAIL asset: MANIFEST.tsv: a line of 2 fields"])

    def test_only_the_assets_in_use_are_copied(self):
        copied = {n.removeprefix("assets/") for n in self.builds() if n.startswith("assets/")}
        self.assertEqual(copied, set(build.ASSETS))


class PaletteTests(Case):
    def test_colours_off_the_palette(self):
        for value in ("#FFFFFF", "#fff", "#FAF4E9CC", "white", "transparent",
                      "rgba(0, 0, 0, 0.5)", "rgb(38 30 26)", "hsl(0, 0%, 0%)",
                      "color-mix(in srgb, #FAF4E9 50%, black)"):
            with self.subTest(value):
                self.css = f"p {{ color: {value}; }}\n"
                self.fails("palette", "is not on the palette (color: ")

    def test_colours_on_the_palette(self):
        self.css = ("/* red */ :root { --red: #faf4e9; }\n@media (prefers-color-scheme: dark) {\n"
                    "p { color: var(--red); border: 1px solid rgba(38, 30, 26, 0.2);\n"
                    "background: color-mix(in srgb, #FAF4E9 8%, #261E1A); } }\n")
        self.builds()


class NoticeTests(Case):
    def test_rendering(self):
        page = self.page("notice.html")
        self.assertIn("<h1>Notice of <strong>this</strong> test</h1>", page)
        self.assertIn("<em>one</em> mark, <code>code</code>", page)
        self.assertIn(f'<a href="{build.REPOSITORY}/blob/{COMMIT}/SOURCES.md">'
                      "<code>SOURCES.md</code></a>", page)
        self.assertIn("<blockquote>\n<p>&quot;First line of\nthe quotation &lt;2012&gt;</p>\n"
                      "<p>and its end.&quot;</p>\n</blockquote>", page)

    def test_quotation_that_is_not_word_for_word(self):
        self.notice += "\n> A quotation with a *mark* in it.\n"
        self.fails("notice", "the block quote beginning 'A quotation with a *mark*")

    def test_quotation_left_out(self):
        failures = build.Failures()
        build.check_notice("> One two.\n", "<p>One.</p><p>two</p>", failures)
        self.assertEqual(len(failures.lines), 1)

    def test_notice_without_a_quotation(self):
        self.notice = "# Notice\n\nNothing.\n"
        self.fails("notice", "has no block quote")

    def test_unknown_constructs(self):
        for text in ("- an item", "* an item", "1. an item", "```", "~~~", "    code", "| a | b |",
                     "---", "Heading\n===", "#### Deep", "two spaces  ", "> > nested", "> - item"):
            with self.subTest(text):
                self.notice = NOTICE + "\n" + text + "\n"
                self.fails("notice", "a line that the renderer does not know")

    def test_unknown_marks(self):
        for text, words in (("a * b", "unmatched or unknown mark '*'"),
                            ("a ` b", "unmatched or unknown mark '`'"),
                            ("[a](b)", "unmatched or unknown mark '['"),
                            ("a <b>c</b>", "HTML"), ("_a_", "unknown mark '_'"),
                            ("~~a~~", "unknown mark '~~'"), ("a \\ b", "unknown mark"),
                            ("&amp;", "character reference"), ("https://x.y", "bare address")):
            with self.subTest(text):
                self.notice = NOTICE + "\nWord " + text + "\n"
                self.fails("notice", words)


class OutputTests(Output):
    def test_sound_output_has_no_failure(self):
        files = self.changed("index.html", "<h2>Lists</h2>", "<h2>Lists</h2>")
        self.assertEqual(self.check(build.check_links, files), [])
        self.assertEqual(self.check(build.check_content, files), [])

    def test_link_to_no_file(self):
        files = self.changed("rules/fam.html", 'href="../findings/F-001.html"',
                             'href="../findings/F-009.html"')
        self.one(self.check(build.check_links, files), "points to no file of the output")

    def test_link_to_no_id(self):
        files = self.changed("rules/fam.html", 'href="#fam.one"', 'href="#fam.none"')
        self.one(self.check(build.check_links, files), "points to no id of rules/fam.html")

    def test_link_from_the_root_of_the_server(self):
        files = self.changed("index.html", 'href="notice.html"', 'href="/notice.html"')
        self.one(self.check(build.check_links, files), "points to no file of the output")

    def test_id_that_stands_twice(self):
        files = self.changed("rules/fam.html", "<h2>Clauses</h2>", '<h2 id="fam.one">Clauses</h2>')
        self.one(self.check(build.check_links, files), "the id fam.one stands twice")

    def test_link_outside_the_repository(self):
        files = self.changed("index.html", 'href="notice.html"', 'href="https://example.org/"')
        self.one(self.check(build.check_content, files), "a link outside the repository")

    def test_link_to_a_repository_with_a_longer_name(self):
        files = self.changed("index.html", 'href="notice.html"',
                             f'href="{build.REPOSITORY}-other/"')
        self.one(self.check(build.check_content, files), "a link outside the repository")

    def test_resources_of_another_site(self):
        name = build.LOGO
        for old, new in ((f'src="assets/{name}"', 'src="https://example.org/x.svg"'),
                         (f'src="assets/{name}"', 'src="//example.org/x.svg"'),
                         (f'srcset="assets/{build.LOGO_DARK}"',
                          f'srcset="assets/{build.LOGO_DARK}, https://example.org/x.svg 2x"'),
                         ('rel="stylesheet" href="site.css"',
                          'rel="stylesheet" href="https://example.org/x.css"'),
                         (f'href="assets/{build.FAVICON}"', 'href="https://example.org/x.ico"')):
            with self.subTest(new):
                files = self.changed("index.html", old, new)
                self.one(self.check(build.check_content, files), "loads from another site")

    def test_script(self):
        files = self.changed("index.html", "<footer>", "<SCRIPT></SCRIPT><footer>")
        self.one(self.check(build.check_content, files), "contains a script")

    def test_stylesheet_that_loads_a_file(self):
        for text in ("p { background: url(x.png); }", '@import "x.css";', "@font-face { }"):
            with self.subTest(text):
                self.css = CSS + text + "\n"
                self.fails("content", "the stylesheet loads a file")

    def test_machine_paths(self):
        for path in ("/data/", "/home/", "/tmp/"):
            with self.subTest(path):
                self.data["rulings"][0]["note"] = f"see {path}x"
                self.fails("content", f"contains the machine path {path}")

    def test_the_name_of_the_drawing_tool(self):
        self.data["rulings"][0]["note"] = "drawn in FigMa"
        self.fails("content", "contains the word figma")

    def image(self, text):
        content = self.assets[build.TOUCH_ICON] = text
        self.manifest[build.TOUCH_ICON][1:3] = [str(len(content)),
                                                hashlib.sha256(content).hexdigest()]

    def test_the_name_of_the_drawing_tool_inside_an_image(self):
        self.image(b"tEXtSoftware Figma")
        self.builds()

    def test_a_link_to_the_drawing_tool_inside_an_image(self):
        self.image(b"tEXt see Figma.com/x")
        self.fails("content", f"assets/{build.TOUCH_ICON}: contains the word figma")

    def test_copies_are_exact(self):
        failures = build.Failures()
        build.check_copies({"codicil.json": b"{} "}, {"codicil.json": b"{}"}, failures)
        self.one(failures.lines, "codicil.json differs from the file it is a copy of")

    def test_the_data_file_is_copied_byte_for_byte(self):
        self.raw = json.dumps(self.data, indent=3) + "\n\n"
        self.assertEqual(self.builds()["codicil.json"], self.raw.encode())


class WiringTests(Case):
    """The build runs the checks of the output, and stops at what they find."""

    def spoil(self, change):
        """Build with a renderer that makes one mistake."""
        true = build.render_files

        def false(*arguments):
            files = true(*arguments)
            change(files)
            return files
        return mock.patch.object(build, "render_files", false)

    def test_links_are_checked(self):
        def change(files):
            files["index.html"] = files["index.html"].replace(b"#groups", b"#nowhere", 1)
        with self.spoil(change):
            self.fails("link", "points to no id of index.html")

    def test_ids_are_checked(self):
        def change(files):
            files["index.html"] = files["index.html"].replace(b"<h2>", b'<h2 id="groups">', 1)
        with self.spoil(change):
            self.fails("address", "the id groups stands twice")

    def test_the_first_copies_are_checked(self):
        true = build.check_copies

        def false(files, originals, failures):
            files = dict(files)
            files["codicil.json"] += b" "
            true(files, originals, failures)
        with mock.patch.object(build, "check_copies", false):
            self.fails("copy", "codicil.json differs")

    def test_the_files_written_are_checked(self):
        true = build.write_output

        def false(out, files, old):
            true(out, files, old)
            (out / "codicil.json").write_bytes(b"{}")
        with mock.patch.object(build, "write_output", false):
            status, said = self.build()
        self.assertEqual(status, 1)
        self.assertEqual(said, "FAIL copy: codicil.json differs from the file it is a copy of\n")

    def test_renderings_that_differ(self):
        count = iter(range(100))

        def change(files):
            files["index.html"] += b"<!-- %d -->" % next(count)
        with self.spoil(change):
            self.fails("determinism", "index.html: two renderings differ")


class CommandTests(Case):
    def test_status_and_footer_on_every_page(self):
        for name, content in self.builds().items():
            if name.endswith(".html"):
                page = content.decode()
                self.assertIn(
                    "Nothing here is yet a reference for any instruction. <a "
                    f'href="{build.REPOSITORY}/blob/{COMMIT}/README.md#status-work-in-progress">',
                    page)
                self.assertIn(f'{build.REPOSITORY}/commit/{COMMIT}"><code>{COMMIT[:12]}</code>',
                              page)
                self.assertIn('notice.html">Notice</a>' if name != "notice.html"
                              else ">Notice</a>", page)

    def test_base_url(self):
        without = self.builds()["rules/fam.html"].decode()
        for word in ("canonical", "og:url", "og:image"):
            self.assertNotIn(word, without)
        files = self.builds("--base-url", BASE)
        page = files["rules/fam.html"].decode()
        self.assertIn(f'<link rel="canonical" href="{BASE}rules/fam.html">', page)
        self.assertIn(f'<meta property="og:image" content="{BASE}assets/{build.PREVIEW}">', page)
        self.assertEqual(files["assets/" + build.PREVIEW], self.assets[build.PREVIEW])
        # Nothing else depends on the base address.
        self.assertEqual(page.split("<body>")[1], without.split("<body>")[1])

    def test_usage_errors(self):
        self.assertEqual(self.build("--commit", "abc")[0], 2)
        self.assertEqual(self.build("--base-url", "docs/")[0], 2)
        self.assertEqual(self.build("--data", str(self.folder / "none.json"))[0], 2)

    def test_folder_that_is_not_the_builders(self):
        self.out.mkdir()
        (self.out / "mine.txt").write_text("mine")
        self.assertEqual(self.build()[0], 2)
        self.assertIn("neither empty nor an output of the builder", self.complained)
        self.assertEqual([p.name for p in self.out.iterdir()], ["mine.txt"])

    def test_strange_file_in_a_previous_output(self):
        self.builds()
        (self.out / "rules/mine.txt").write_text("mine")
        self.assertEqual(self.build()[0], 2)
        self.assertIn("rules/mine.txt", self.complained)
        self.assertTrue((self.out / "rules/fam.html").exists())

    def test_folder_that_is_a_link(self):
        self.builds()
        link = self.folder / "link"
        link.symlink_to(self.out, target_is_directory=True)
        self.assertEqual(self.build(out=link)[0], 2)

    def test_previous_output_is_replaced(self):
        self.builds()
        self.raw = json.dumps(self.data, ensure_ascii=False).replace('"jud"', '"other"')
        files = self.builds()
        self.assertIn("judgments/other.html", files)
        self.assertNotIn("judgments/jud.html", files)

    def test_failed_build_leaves_the_previous_output(self):
        before = self.builds()
        self.data["rulings"][0]["note"] = "a ` b"
        self.assertEqual(self.build()[0], 1)
        self.assertEqual(before["rulings.html"], (self.out / "rulings.html").read_bytes())


class OrderTests(unittest.TestCase):
    def test_numbers_are_compared_as_numbers(self):
        self.assertEqual(sorted(["F-10", "F-9"], key=build.natural), ["F-9", "F-10"])
        self.assertEqual(sorted(["III.3.19", "III.3", "III.3.9", "II.4"], key=build.section_order),
                         ["II.4", "III.3", "III.3.9", "III.3.19"])


class RepositoryTests(unittest.TestCase):
    """The site of the repository's own data."""

    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.outs = []
        for seed in ("1", "2"):     # the order of Python's sets depends on the seed
            out = Path(folder.name) / f"out{seed}"
            done = subprocess.run(
                [sys.executable, str(ROOT / "site/build.py"), "--data",
                 "docs/generated/codicil.json", "--assets", "assets", "--notice", "NOTICE.md",
                 "--out", str(out), "--commit", COMMIT, "--base-url", BASE],
                cwd=ROOT, env={**os.environ, "PYTHONHASHSEED": seed}, capture_output=True,
                text=True, encoding="utf-8")
            if done.returncode:
                raise AssertionError(done.stdout + done.stderr)
            cls.outs.append({p.relative_to(out).as_posix(): p.read_bytes()
                             for p in sorted(out.rglob("*")) if p.is_file()})
        cls.files = cls.outs[0]
        cls.raw = (ROOT / "docs/generated/codicil.json").read_bytes()
        cls.data = json.loads(cls.raw)

    def test_two_builds_are_the_same(self):
        self.assertEqual(*self.outs)

    def test_counts(self):
        def pages(folder):
            return {n for n in self.files if n.startswith(folder + "/")} - {f"{folder}/index.html"}
        d = self.data
        kinds = {f["kind"] for f in d["findings"]}
        files = {x["file"] for x in d["definitions"] + d["declarations"]}
        self.assertEqual(len(pages("rules")), len(d["families"]))
        self.assertEqual(len(pages("groups")), len(d["groups"]))
        self.assertEqual(len(pages("judgments")), len(d["judgments"]))
        self.assertEqual(len(pages("findings")), len(d["findings"]) + len(kinds))
        self.assertEqual(len(pages("definitions")), len(files))
        self.assertEqual(len(pages("sections")), len(d["sections"]))
        self.assertEqual(self.files["codicil.json"], self.raw)

    def test_every_record_is_on_the_page_of_identifiers(self):
        page = self.files["identifiers.html"].decode()
        self.assertEqual(page.split("<main")[1].split("</main")[0].count("<li>"),
                         sum(map(len, self.data.values())))

    def test_every_clause_has_its_place(self):
        found = sum(re.search(rf'<section class="entry" id="{re.escape(c)}">',
                              self.files[f"rules/{f['id']}.html"].decode()) is not None
                    for f in self.data["families"] for c in f["clauses"])
        self.assertEqual(found, sum(len(f["clauses"]) for f in self.data["families"]))

    def test_pages_are_well_formed(self):
        for name, content in self.files.items():
            if not name.endswith(".html"):
                continue
            page = Page(content.decode())
            self.assertEqual(page.wrong, [], name)
            self.assertEqual(page.headings.count(1), 1, name)
            self.assertEqual(page.headings[0], 1, name)
            for before, after in zip(page.headings, page.headings[1:]):
                self.assertLessEqual(after, before + 1, name)


if __name__ == "__main__":
    unittest.main()
