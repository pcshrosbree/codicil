"""Tests of the site builder. From the root of the repository:

    python3 -m unittest discover -s site

A test of a check breaks one rule of a small made-up input, and asserts that the build fails
with that check's message and with no other.
"""

import contextlib
import copy
import hashlib
import html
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
from xml.etree import ElementTree

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
COMMIT = "0123456789abcdef0123456789abcdef01234567"
BASE = "https://example.org/docs/"
CSS = "body { color: #261E1A; background: #FAF4E9; }\n"
SCRIPT = "/* a made-up script */\n"
# What the check of the stylesheet says of the text `url(`, before and after the place.
URL_FAIL = "FAIL css: url( stands where it may not, at: "
URL_WHY = (". It may stand only in a font face that is a statement of the stylesheet itself, and "
           "not in a comment or a string")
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
            clause("grp.one"),
            clause("jud.one", sources=[{"place": standard()}, {"finding": "F-001"}])],
        "findings": [
            finding("F-001", clauses=["fam.one", "jud.one"], ruling="R-001", convention="C-1"),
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
        "subjects": [{"id": "sub", "title": "A subject", "families": ["fam"]}],
        "notice": {"file": "NOTICE.md", "text": NOTICE},
    }


def words():
    """A made-up text file: every text that the builder asks for, each with words of its own.
    The names are written out here, and are not taken from the builder."""
    names = ("ABOUT WHY JUMP NOTHING_FOUND READING CHART_INTRO CHECK REPORT DATA_NOTE "
             "SUBJECTS_NOTE CLAUSES_NOTE LEAN_NOTE FINDINGS_NOTE MISSING BUILT_FROM "
             "EFFECT_ACCEPTS_MORE EFFECT_REJECTS_MORE EFFECT_VERDICT_ONLY "
             "EFFECT_NOT_ESTABLISHED").split()
    text = {name: f"The words of {name}." for name in names}
    text["NOTES"] = [f"Note {n}." for n in range(12)]
    text["CHART"] = [f"Part {n}." for n in range(10)]
    return text


class Page(HTMLParser):
    """A strict reading of a page: its tags close in order; its headings and its text."""

    VOID = {"meta", "link", "img", "source", "br", "input", "base"}

    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.open, self.headings, self.codes, self.wrong = [], [], [], []
        self.anchors = []       # each link: its address and the text of its label
        self.places = []        # the tag and id of each element that has one
        self.feed(text)
        self.close()
        if self.open:
            self.wrong.append(f"left open: {self.open}")

    def handle_starttag(self, tag, attributes):
        if re.fullmatch("h[1-6]", tag):
            self.headings.append(int(tag[1]))
        if tag == "code":
            self.codes.append("")
        attributes = dict(attributes)
        if "id" in attributes:
            self.places.append((tag, attributes["id"]))
        if tag == "a":
            if "a" in self.open:
                self.wrong.append(f"a link in a link at {self.getpos()}")
            self.anchors.append((attributes["href"], ""))
        if tag not in self.VOID:
            self.open.append(tag)

    def handle_endtag(self, tag):
        if not self.open or self.open.pop() != tag:
            self.wrong.append(f"</{tag}> at {self.getpos()}")

    def handle_data(self, text):
        if "code" in self.open:
            self.codes[-1] += text
        if "a" in self.open:
            address, label = self.anchors[-1]
            self.anchors[-1] = (address, label + text)


class Case(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)
        self.out = self.folder / "out"
        self.data = small()
        self.notice = NOTICE
        self.same_notice = True     # the data's notice is given the text of the notice file
        self.css = CSS
        self.script = SCRIPT
        self.text = words()         # the text file beside the stylesheet
        self.raw_text = None        # or what the text file holds instead; False for no file
        self.fonts = {}             # the files of the folder of fonts, by name
        self.font_rows = None       # or the lines of their manifest, if not made from them
        self.font_head = ["path", "bytes", "sha256", "source"]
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
        if self.raw is None and self.same_notice:
            self.data["notice"]["text"] = self.notice
        raw = self.raw if self.raw is not None else json.dumps(self.data, ensure_ascii=False)
        (self.folder / "data.json").write_text(raw, encoding="utf-8")
        (self.folder / "notice.md").write_text(self.notice, encoding="utf-8")
        (self.folder / "site.css").write_text(self.css, encoding="utf-8")
        (self.folder / "site.js").write_text(self.script, encoding="utf-8")
        raw_text = json.dumps(self.text) if self.raw_text is None else self.raw_text
        (self.folder / "text.json").unlink(missing_ok=True)
        if isinstance(raw_text, bytes):
            (self.folder / "text.json").write_bytes(raw_text)
        elif raw_text is not False:
            (self.folder / "text.json").write_text(raw_text, encoding="utf-8")
        if self.fonts or self.font_rows is not None:
            (self.folder / "fonts").mkdir(exist_ok=True)
            for name, content in self.fonts.items():
                (self.folder / "fonts" / name).write_bytes(content)
            lines = self.font_rows if self.font_rows is not None else [
                [name, str(len(b)), hashlib.sha256(b).hexdigest(), "made up"]
                for name, b in self.fonts.items()]
            (self.folder / "fonts/MANIFEST.tsv").write_text(
                "".join("\t".join(r) + "\n" for r in [self.font_head, *lines]), encoding="utf-8")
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

    def fails(self, check, message):
        """The build fails with this one failure, says nothing else, and writes nothing. Each
        call has a folder of its own, so that one case cannot change what the next one meets."""
        self.count = getattr(self, "count", 0) + 1
        self.out = self.folder / f"out{self.count}"
        self.assertEqual(self.build(), (1, f"FAIL {check}: {message}\n"))
        self.assertEqual(self.complained, "")
        self.assertFalse(self.out.exists(), "a failed build wrote its output")

    def refused(self, message, out=None, shown=None):
        """The build is refused as a wrong use, with this message and nothing else."""
        self.assertEqual(self.build(out=out), (2, ""))
        self.assertEqual(self.complained, f"error: --out {shown or out or self.out}: {message}\n")

    def builds(self, *more):
        """Build into a new folder, and return its files."""
        self.count = getattr(self, "count", 0) + 1
        self.out = self.folder / f"out{self.count}"
        status, said = self.build(*more)
        self.assertEqual((status, self.complained), (0, ""), said)
        self.assertEqual(len(said.splitlines()), 1)
        return self.files(self.out)

    @staticmethod
    def files(folder):
        return {p.relative_to(folder).as_posix(): p.read_bytes()
                for p in folder.rglob("*") if p.is_file()}

    def page(self, name):
        return self.builds()[name].decode("utf-8")


class Output(Case):
    """The checks of the rendered output, given a sound output with one thing changed."""

    def changed(self, name, old, new):
        files = self.builds()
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

    def one(self, lines, line):
        self.assertEqual(lines, ["FAIL " + line])


class DataTests(Case):
    def test_small_data_builds(self):
        self.assertIn("rules/fam.html", self.builds())

    def test_not_json(self):
        self.raw = "{"
        status, said = self.build()
        # The rest of the line is Python's, and differs from version to version.
        self.assertRegex(said, r"\AFAIL data: not a JSON file in UTF-8: [^\n]*\n\Z")
        self.assertEqual((status, self.complained), (1, ""))
        self.assertFalse(self.out.exists())

    def test_half_of_a_surrogate_pair(self):
        """JSON can write one, and the builder could not write the page that held it."""
        self.data["findings"][0]["summary"] = "MARK"
        for half in ("\\ud800", "\\udc00", "\\udfff \\ud83d"):
            with self.subTest(half):
                self.raw = json.dumps(self.data).replace("MARK", f"a {half} b")
                self.fails("data", "findings[F-001].summary: half of a surrogate pair, which no "
                           "page can hold")
        # In the Lean text too, which the check of strings leaves alone.
        self.raw = json.dumps(self.data).replace("def tree := 0", "def tree := \\ud800")
        self.fails("data", "judgments[jud].trees[Codicil.Jud.tree].lean: half of a surrogate "
                   "pair, which no page can hold")

    def test_a_whole_surrogate_pair_is_one_character(self):
        self.data["findings"][0]["summary"] = "MARK"
        self.raw = json.dumps(self.data).replace("MARK", "a \\ud83d\\ude00 b")
        self.out = self.folder / "pair"
        self.assertEqual(self.build()[0], 0)
        self.assertIn("a \U0001F600 b", (self.out / "findings/F-001.html").read_text("utf-8"))

    def test_no_clause_for_the_first_page_to_take_apart(self):
        """Every collection empty: one named failure, and no exception."""
        self.data = {name: [] if isinstance(value, list) else value
                     for name, value in small().items()}
        self.fails("data", "no family of instructions has a clause, and the first page takes one "
                   "clause apart as its example")
        self.data = small()
        self.data["families"] = [family("fam")]
        self.data["groups"][0]["clauses"] = ["grp.one", "fam.one", "fam.two"]
        self.fails("data", "no family of instructions has a clause, and the first page takes one "
                   "clause apart as its example")

    def test_the_example_is_of_the_first_family_that_has_a_clause(self):
        self.data["families"].insert(0, family("none"))
        self.data["subjects"][0]["families"].insert(0, "none")
        anatomy = self.page("index.html").split('<div class="anatomy">')[1].split("</ol>")[0]
        self.assertIn(">fam.<b>one</b></a>", anatomy)

    def test_missing_field(self):
        del self.data["rulings"][0]["note"]
        self.fails("data", "rulings[0]: the field 'note' is missing")

    def test_unknown_field(self):
        self.data["rulings"][0]["extra"] = 1
        self.fails("data", "rulings[0]: the field 'extra' is not known to the builder")

    def test_unknown_collection(self):
        self.data["more"] = []
        self.fails("data", "the data file: the field 'more' is not known to the builder")

    def test_wrong_type(self):
        self.data["declarations"][0]["first"] = "3"
        self.fails("data", "declarations[0].first: expected int, found str")

    def test_not_a_list(self):
        self.data["groups"][0]["clauses"] = "grp.one"
        self.fails("data", "groups[0].clauses: expected a list")

    def test_not_an_object(self):
        self.data["families"][0]["rule"] = "x"
        self.fails("data", "families[0].rule: expected an object")

    def test_the_notice_is_an_object_and_no_list(self):
        self.same_notice = False
        self.data["notice"] = [self.data["notice"]]
        self.fails("data", "notice: expected an object")

    def test_unknown_code(self):
        self.data["findings"][0]["readings"][0]["effect"] = "other"
        self.fails("data",
                   "findings[0].readings[0].effect: 'other' is not one of acceptsMore, "
                   "rejectsMore, verdictOnly, notEstablished")

    def test_unknown_kind_of_clause(self):
        self.data["clauses"][0]["kind"] = "other"
        self.fails("data", "clauses[0]: not an object of a known kind")

    def test_citation_that_disagrees_with_its_fields(self):
        self.data["conventions"][0]["restsOn"][0]["cite"] = "§III.1, paragraph 2"
        self.fails("data",
                   "conventions.restsOn of C-1: the citation '§III.1, paragraph 2' does not agree"
                   " with its fields")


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
        self.fails("reference",
                   "definitions.findings of Codicil.A: 'F-009' names nothing in the data")

    def test_section_of_a_clause_must_resolve(self):
        self.data["clauses"][0]["sources"] = [{"place": standard("III.9")}]
        self.fails("reference",
                   "clauses.sources.section of fam.one: 'III.9' names nothing in the data")

    def test_heading_must_resolve(self):
        self.data["findings"][0]["about"] = [{
            "kind": "augmentHeading", "area": "Area", "heading": "Other",
            "cite": "Augments, Area, “Other”"}]
        self.fails("reference",
                   "findings.about.heading of F-001: ('Area', 'Other') names nothing in the data")

    def test_line_of_a_section_must_resolve(self):
        self.data["sections"][0]["augments"] = [7, 8]
        self.fails("reference", "sections.augments of III.1: 8 names nothing in the data")

    def test_note_on_a_line_that_the_section_does_not_list(self):
        self.data["sections"][0]["augments"] = []
        self.fails("reference",
                   "sections.notes of III.1: line 7 is not among the section's headings, so its "
                   "note would be on no page")

    def test_section_outside_the_data_is_shown_without_a_link(self):
        self.data["augments"][0]["amends"] = ["III.9.9"]
        page = self.page("augments.html")
        self.assertIn("<td>§III.9.9</td>", page)

    def test_section_outside_the_data_must_be_a_section(self):
        self.data["augments"][0]["amends"] = ["III.9x"]
        self.fails("reference", "augments.amends of 7: 'III.9x' names nothing in the data")

    def test_section_of_a_misprint_must_be_a_section(self):
        self.data["augments"][0]["misprints"][0]["section"] = "III.9x"
        self.fails("reference",
                   "augments.misprints.section of 7: 'III.9x' names nothing in the data")

    def test_declaration_outside_the_data_must_be_a_name_of_the_library(self):
        self.data["definitions"][0]["others"] = ["Other.thing"]
        self.fails("reference",
                   "definitions.others of Codicil.A: 'Other.thing' names nothing in the data")


def family(name):
    """A family with no clause, beside the one of the small data."""
    return {**copy.deepcopy(small()["families"][0]), "id": name, "clauses": [], "findings": []}


class SubjectTests(Case):
    """The subjects that the index of the rules groups the families under."""

    def test_subject_that_names_no_family(self):
        self.data["subjects"][0]["families"] = ["fam", "other"]
        self.fails("reference", "subjects.families of sub: 'other' names nothing in the data")

    def test_family_in_no_subject(self):
        self.data["families"].append(family("left"))
        self.fails("reference", "subjects: the family 'left' is in no subject")

    def test_family_twice_in_one_subject(self):
        self.data["subjects"][0]["families"] = ["fam", "fam"]
        self.fails("reference", "subjects.families of sub: the family 'fam' stands twice")

    def test_family_in_two_subjects(self):
        self.data["subjects"].append({"id": "two", "title": "Another", "families": ["fam"]})
        self.fails("reference",
                   "subjects.families of two: the family 'fam' is in the subject sub too")

    def test_two_subjects_with_one_identifier(self):
        self.data["subjects"].append({"id": "sub", "title": "Another", "families": []})
        self.fails("address", "subjects sub: two records have this identifier")

    def test_subject_that_is_no_anchor(self):
        for name in ("a b", "", "a\u00a0b"):
            with self.subTest(name):
                self.data["subjects"][0]["id"] = name
                self.fails("address", f"subjects {name}: the identifier cannot be an anchor")

    def test_subject_named_like_a_heading_of_the_index(self):
        for name in build.RULES_ANCHORS:
            with self.subTest(name):
                self.data["subjects"][0]["id"] = name
                self.fails("address", f"subjects {name} and a heading of the index of the rules "
                           f"both have the address rules/index.html#{name}")

    def test_title_is_checked_as_a_string_of_the_data(self):
        self.data["subjects"][0]["title"] = "see [this](page.md)"
        self.fails("markup", "subjects[sub].title: unknown link [this](page.md)")

    def test_the_index_of_the_rules_follows_the_subjects(self):
        """The headings are the subjects, in their order, each at its address; under each stand
        its families, in the order of its list and not of the list of families."""
        self.data["families"] += [family("a"), family("b"), family("c")]
        self.data["subjects"] = [
            {"id": "second", "title": "Two `x`", "families": ["c", "fam"]},
            {"id": "first", "title": "One", "families": ["b", "a"]}]
        text = self.page("rules/index.html")
        page = Page(text)
        self.assertEqual([i for tag, i in page.places if tag == "h2"],
                         ["second", "first", *build.RULES_ANCHORS])
        self.assertIn('<h2 id="second">Two <code>x</code> <span class="count">2</span></h2>', text)
        pages = [f"{name}.html" for name in ("c", "fam", "b", "a")]
        self.assertEqual([address for address, _ in page.anchors if address in pages], pages)
        first = text.index('<h2 id="first">')
        self.assertLess(text.index('href="fam.html"'), first)
        self.assertLess(first, text.index('href="b.html"'))
        self.assertIn('<p class="lead">The words of SUBJECTS_NOTE.</p>', text)

    def test_a_subject_without_a_family_is_shown_as_empty(self):
        self.data["subjects"].append({"id": "none", "title": "Nothing yet", "families": []})
        self.assertIn('<h2 id="none">Nothing yet <span class="count">0</span></h2>\n<p>None.</p>',
                      self.page("rules/index.html"))


class AddressTests(Case):
    def test_two_records_with_one_identifier(self):
        self.data["rulings"].append(copy.deepcopy(self.data["rulings"][0]))
        self.fails("address", "rulings R-001: two records have this identifier")

    def test_two_files_with_one_page(self):
        self.data["definitions"].append(definition("Codicil.C", file="Codicil/X/Y.lean"))
        self.data["declarations"].append(declaration("Codicil.D", file="Codicil/x/y.lean"))
        self.fails("address",
                   "the definitions of Codicil/x/y.lean and the definitions of Codicil/X/Y.lean "
                   "both have the page definitions/Codicil.x.y.html")

    def test_two_records_at_one_place(self):
        # A clause named like the anchor of a tree on the page of the same judgment.
        text = json.dumps(self.data, ensure_ascii=False)
        self.raw = text.replace('"jud.one"', '"tree-entry"')
        self.fails("address", "clauses tree-entry and trees jud entry both have the address "
                   "judgments/jud.html#tree-entry")

    def test_two_trees_at_one_place(self):
        trees = self.data["judgments"][0]["trees"]
        trees.append({**trees[0], "clauses": []})
        self.fails("address", "trees jud entry: two records have this identifier")

    def test_tree_that_is_no_anchor(self):
        for site in ("on entry", "", "a\u00a0b", "a\x01b"):
            with self.subTest(site):
                self.data["judgments"][0]["trees"][0]["site"] = site
                self.fails("address", f"trees jud {site}: the identifier cannot be an anchor")

    def test_two_headings_with_the_same_words(self):
        self.data["augments"].append({**self.data["augments"][0], "line": 9})
        self.fails("address",
                   "the headings on lines 7 and 9 of the augments document have the same area and"
                   " words")

    def test_the_same_words_in_two_areas(self):
        self.data["augments"].append({**self.data["augments"][0], "line": 9, "area": "Other"})
        self.builds()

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
        self.fails("address",
                   "clauses fam.one: more than one address, rules/fam.html and judgments/jud.html")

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
        return re.search(r'<p class="lead">(.*?)</p>', page, re.S).group(1)

    def test_unmatched_backtick(self):
        self.data["findings"][0]["summary"] = "a `b` and `c"
        self.fails("markup", "findings[F-001].summary: unmatched backtick")

    def test_unknown_link(self):
        self.data["findings"][0]["summary"] = "see [this](page.md)"
        self.fails("markup", "findings[F-001].summary: unknown link [this](page.md)")

    def test_link_to_an_unknown_family(self):
        self.data["groups"][0]["what"] = "see [x](../rules/other.md)"
        self.fails("markup", "groups[grp].what: unknown link [x](../rules/other.md)")

    def test_link_with_code_as_its_label(self):
        self.data["groups"][0]["what"] = "see [`fam`](../rules/fam.md)"
        self.fails("markup", "groups[grp].what: unknown link")

    def test_broken_link_before_a_good_one(self):
        self.data["groups"][0]["what"] = "see a](b and [x](../rules/fam.md)"
        self.fails("markup", "groups[grp].what: unknown link")

    def test_link_with_an_empty_label(self):
        for label in ("", " "):
            with self.subTest(label):
                self.data["groups"][0]["what"] = f"see [{label}](../rules/fam.md)"
                self.fails("markup", "groups[grp].what: link with an empty label "
                           f"[{label}](../rules/fam.md)")

    def test_blank_heading(self):
        text = json.dumps(self.data, ensure_ascii=False)
        for heading in ("", " ", "` `"):
            with self.subTest(heading):
                self.raw = text.replace("Heading", heading)
                self.fails("markup", "the heading on line 7 of the augments document is blank")

    def test_heading_that_holds_a_link(self):
        text = json.dumps(self.data, ensure_ascii=False)
        self.raw = text.replace("Heading", "Heading [x](../rules/fam.md)")
        self.fails("markup",
                   "the heading on line 7 of the augments document holds a link, and is itself "
                   "shown as a link")

    def test_heading_with_a_link_in_a_code_span(self):
        text = json.dumps(self.data, ensure_ascii=False)
        self.raw = text.replace("Heading", "Heading `[x](../rules/fam.md)`")
        self.builds()

    def test_line_break(self):
        self.data["findings"][0]["summary"] = "one\ntwo"
        self.fails("markup", "findings[F-001].summary: line break outside a lean field")

    def test_only_the_text_of_the_notice_and_the_lean_text_are_not_checked(self):
        """Of the strings, `strings` leaves out the `text` of the top-level `notice` and every
        `lean`. A field named `text` or `notice` anywhere else is checked like any other."""
        data = {"notice": {"file": "a", "text": "b\nc"}, "text": "d",
                "families": [{"id": "f", "text": "e", "lean": "g\nh",
                              "notice": {"text": "i", "file": "j"}}]}
        self.assertEqual(sorted(build.strings(data)), [
            ("families[f].id", "f"), ("families[f].notice.file", "j"),
            ("families[f].notice.text", "i"), ("families[f].text", "e"),
            ("notice.file", "a"), ("text", "d")])

    def test_the_notice_of_the_small_data_would_fail_the_check_of_strings(self):
        """So that the exemption is what lets it build: its text has what the check refuses."""
        with self.assertRaises(build.MarkupError):
            build.spans(self.data["notice"]["text"], {"fam"})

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
        self.assertIn('see <a href="fam.html">the *rule*</a>.',
                      files["rules/index.html"].decode())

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
        self.fails("asset", "logo/codicil-lockup-horizontal.svg: 51 bytes, and MANIFEST.tsv says 1")

    def test_asset_of_another_digest(self):
        content = self.assets[build.LOGO]
        self.assets[build.LOGO] = b"X" + content[1:]
        self.fails("asset",
                   "logo/codicil-lockup-horizontal.svg: its SHA-256 is not the one in "
                   "MANIFEST.tsv")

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

    def manifest_row(self, *rows):
        return self.read_manifest("path\tbytes\tsha256\tpixels\n"
                                  + "".join("\t".join(row) + "\n" for row in rows))

    def test_manifest_with_three_or_five_fields(self):
        for more, count in (((), 3), (("", ""), 5)):
            with self.subTest(count):
                self.assertEqual(self.manifest_row(("x", "1", "0" * 64, *more)), [
                    f"FAIL asset: MANIFEST.tsv: a line of {count} fields"])

    def test_manifest_with_a_path_on_two_lines(self):
        row = ("x", "1", "0" * 64, "")
        self.assertEqual(self.manifest_row(row, row), [
            "FAIL asset: MANIFEST.tsv: x is on two lines"])

    def test_manifest_with_a_size_that_is_no_number(self):
        self.assertEqual(self.manifest_row(("x", "1k", "0" * 64, "")), [
            "FAIL asset: MANIFEST.tsv: the size of x is not a number"])

    def test_manifest_with_a_digest_of_another_form(self):
        for digest in ("0" * 63, "g" * 64):
            with self.subTest(digest):
                self.assertEqual(self.manifest_row(("x", "1", digest, "")), [
                    "FAIL asset: MANIFEST.tsv: the digest of x is not 64 hexadecimal digits"])

    def test_only_the_assets_in_use_are_copied(self):
        copied = {n.removeprefix("assets/") for n in self.builds() if n.startswith("assets/")}
        self.assertEqual(copied, set(build.ASSETS))


class PaletteTests(Case):
    def test_colours_off_the_palette(self):
        for value in ("#FFFFFF", "#fff", "#FAF4E9CC",
                      "rgba(0, 0, 0, 0.5)", "rgba(38, 30, 26, 1.5)", "rgba(38, 30, 26, 50%)",
                      "rgba(38, 30, 26)", "rgba(38, 30, 26, x)", "rgba(var(--ink), 0.5)",
                      "color-mix(in srgb, #FAF4E9 50%, black)",
                      "color-mix(in srgb, #FAF4E9 50%, #000000)",
                      "color-mix(in srgb, #000000, #FAF4E9 50%)",
                      "color-mix(in srgb, #FAF4E9 150%, #261E1A)",
                      "color-mix(in srgb, #FAF4E9 5px, #261E1A)",
                      "color-mix(in srgb, #FAF4E9 0%, #261E1A 0.0%)",
                      "color-mix(in hsl, #FAF4E9, #261E1A)",
                      "color-mix(in srgb, var(--x), #261E1A)"):
            with self.subTest(value):
                self.css = f"p {{ color: {value}; }}\n"
                self.fails("palette", f"{value} is not on the palette (color: {value})")

    def test_functions_that_are_not_known(self):
        for value, name in (("rgb(38 30 26)", "rgb"), ("hsl(0, 0%, 0%)", "hsl"),
                            ("color-mix(((x)))", "color-mix"), ("rgba(((x)))", "rgba"),
                            ("-x(1)", "-x"), ("--x(1)", "--x"),
                            ("src(x)", "src"), ("format(x)", "format"),
                            ("image(x)", "image"), ("image-set(x 1x)", "image-set"),
                            ("-webkit-image-set(x 1x)", "-webkit-image-set")):
            with self.subTest(value):
                self.css = f"p {{ background: {value}; }}\n"
                self.fails("css", f"{name}() is not a function that the stylesheet may use "
                           f"(background: {' '.join(value.split())})")

    def test_words_that_are_not_known(self):
        for word in ("MenuText", "white", "transparent", "currentColor", "-x"):
            with self.subTest(word):
                self.css = f"p {{ color: {word}; }}\n"
                self.fails("css", f"{word} is not a word that the stylesheet may use "
                           f"(color: {word})")

    def test_parentheses_that_do_not_balance(self):
        for value in ("var(--text", "var(--text))", ")var(--text", ")("):
            with self.subTest(value):
                self.css = f"p {{ color: {value}; }}\n"
                self.fails("css", f"parentheses that do not balance: color: {value}")

    def test_a_line_ending_that_could_close_a_string(self):
        # Between the two quotation marks a reader of CSS ends the string at the line ending,
        # and reads the colour; the check must not take the whole for one string.
        for ending in ("\r", "\f"):
            with self.subTest(repr(ending)):
                self.css = f'p {{ content: "{ending}; color: red; content: "{ending}; }}\n'
                self.fails("css", "a carriage return or a form feed that is not part of a "
                           "line ending")

    def test_line_endings_of_two_characters(self):
        self.css = "p { margin: 0; }\r\nq { margin: 0; }\r\n"
        self.assertIn("site.css", self.builds())

    def test_a_file_named_in_a_string(self):
        self.css = 'p { background: image-set("x.png" 1x); }\n'
        self.fails("css", "image-set() is not a function that the stylesheet may use "
                   "(background: image-set( 1x))")

    def test_every_block_is_read(self):
        for css in ("p { margin: 0; color: #FFFFFF; } q { margin: 0; }",
                    "@media print { p { margin: 0; } q { color: #FFFFFF } }",
                    "@media print { p { margin: 0; } } q { color: #FFFFFF; }"):
            with self.subTest(css):
                self.css = css
                self.fails("palette", "#FFFFFF is not on the palette (color: #FFFFFF)")

    def test_stylesheets_of_another_form(self):
        place = "a block that is not a rule, or not in its place: "
        for css, message in (
                ("p { color: #FFFFFF; & b { margin: 0; } }", place + "& b"),
                ("p { @media print { margin: 0; } }", place + "@media print"),
                ("@media print { @media print { p { margin: 0; } } }", place + "@media print"),
                ("@media print { p { b { margin: 0; } } }", place + "b"),
                ("@font-face { }", place + "@font-face"),
                ("@mediaprint { }", place + "@mediaprint"),
                ("@media-print { p { margin: 0; } }", place + "@media-print"),
                ("@supports (x) { p { margin: 0; } }", place + "@supports (x)"),
                ("{ margin: 0; }", place),
                ('@import "x.css";', "not a declaration of a rule: @import"),
                ("p { margin: 0; } color: #FFFFFF", "not a declaration of a rule: color: #FFFFFF"),
                ("@media print { margin: 0; }", "not a declaration of a rule: margin: 0"),
                ("p { white }", "not a declaration of a rule: white"),
                ("p { margin: 0; } }", "a block is closed that is not open"),
                ("p { margin: 0;", "a block is not closed"),
                ("p { background: \\75rl(x); }",
                 "an escape, or a string or comment that is not closed, at \\"),
                ("p { content: \"x; }",
                 "an escape, or a string or comment that is not closed, at \""),
                ("p { margin: 0; } /* x",
                 "an escape, or a string or comment that is not closed, at /*")):
            with self.subTest(css):
                self.css = css
                self.fails("css", message)

    def test_colours_on_the_palette(self):
        self.css = ("/* red */ :root { --red: #faf4e9; }\n@media (prefers-color-scheme: dark) {\n"
                    "p { color: var(--red); border: 1px solid rgba(38, 30, 26, 0.2);\n"
                    "background: color-mix(in srgb, #FAF4E9 8%, #261E1A);\n"
                    "color: color-mix(in srgb, #FAF4E9 0%, #261E1A 1%); content: '} red';\n"
                    "margin: minmax(1px, 2px); color: color-mix(in srgb, #FAF4E9 0%, #261E1A);\n"
                    "outline: 1px solid rgba(250,244,233,1); fill: rgba(250, 244, 233, 0);\n"
                    "stroke: color-mix(in srgb, #92352d, #F09B88 12.5%); } }\n")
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
        self.fails("notice",
                   "block quote 3, beginning 'A quotation with a *mark* in it.': notice.html does"
                   " not have the block quotes of the notice file, in order and word for word")

    def test_notice_of_the_data_file_that_is_not_the_notice_file(self):
        """One character more, one fewer, another line ending, another letter, or nothing."""
        self.same_notice = False
        for text in (NOTICE + "\n", NOTICE[:-1], NOTICE.replace("\n", "\r\n"),
                     NOTICE.replace("First", "first"), " " + NOTICE, ""):
            with self.subTest(text[:12] + "…" + text[-6:]):
                self.data["notice"]["text"] = text
                self.fails("notice", "the notice in the data file is not the text of the notice "
                           "file, character for character")

    def test_notice_file_that_changes_and_the_data_file_does_not(self):
        self.same_notice = False
        self.notice = NOTICE + "\nOne more paragraph.\n"
        self.fails("notice", "the notice in the data file is not the text of the notice file, "
                   "character for character")

    def test_notice_of_the_data_file_that_names_another_file(self):
        for name in ("notice.md", "docs/NOTICE.md", ""):
            with self.subTest(name):
                self.data["notice"]["file"] = name
                self.fails("notice", f"the data file names its notice {name!r}, not 'NOTICE.md'")

    def quotes(self, page, notice="> One two.\n\n> Three.\n"):
        failures = build.Failures()
        build.check_notice(notice, page, failures)
        return failures.lines

    def one_quote(self, lines, number, words):
        self.assertEqual(lines, [
            f"FAIL notice: block quote {number}, {words}: notice.html does not have the block "
            "quotes of the notice file, in order and word for word"])

    def test_quotations_as_in_the_file(self):
        self.assertEqual(self.quotes("<blockquote>\n<p>One\ntwo.</p>\n</blockquote><p>x</p>"
                                     "<blockquote><p>Three.</p></blockquote>"), [])

    def test_quotation_changed(self):
        self.one_quote(self.quotes("<blockquote>One.</blockquote><blockquote>Three.</blockquote>"),
                       1, "beginning 'One two.'")

    def test_quotation_outside_a_block_quote(self):
        self.one_quote(self.quotes("<blockquote>One two.</blockquote><p>Three.</p>"),
                       2, "beginning 'Three.'")

    def test_quotation_shown_once_for_two(self):
        self.one_quote(self.quotes("<blockquote>One.</blockquote>", "> One.\n\n> One.\n"),
                       2, "beginning 'One.'")

    def test_quotation_shown_twice_for_one(self):
        self.one_quote(self.quotes("<blockquote>One.</blockquote>" * 2, "> One.\n"),
                       2, "that is not in the file")

    def test_quotations_in_another_order(self):
        self.one_quote(self.quotes("<blockquote>Three.</blockquote>"
                                   "<blockquote>One two.</blockquote>"), 1, "beginning 'One two.'")

    def test_notice_without_a_quotation(self):
        self.notice = "# Notice\n\nNothing.\n"
        self.fails("notice", "the notice file has no block quote")

    def test_unknown_constructs(self):
        for text, line in (("- an item",) * 2, ("* an item",) * 2, ("1. an item",) * 2,
                           ("```",) * 2, ("~~~",) * 2, ("    code",) * 2, ("| a | b |",) * 2,
                           ("---",) * 2, ("Heading\n===", "==="), ("#### Deep",) * 2,
                           ("two spaces  ",) * 2, ("> > nested", "> nested"),
                           ("> - item", "- item")):
            with self.subTest(text):
                self.notice = NOTICE + "\n" + text + "\n"
                self.fails("notice", f"a line that the renderer does not know: {line!r}")

    def test_unknown_marks(self):
        for text, words in (("a * b", "unmatched or unknown mark '*'"),
                            ("a ` b", "unmatched or unknown mark '`'"),
                            ("[a](b)", "unmatched or unknown mark '['"),
                            ("a <b>c</b>", "HTML '<b'"), ("_a_", "unknown mark '_'"),
                            ("~~a~~", "unknown mark '~~'"), ("a \\ b", "unknown mark '\\\\'"),
                            ("&amp;", "character reference '&amp;'"),
                            ("https://x.y", "bare address '://'")):
            with self.subTest(text):
                self.notice = NOTICE + "\nWord " + text + "\n"
                self.fails("notice", f"{words} in {'Word ' + text!r}")


class OutputTests(Output):
    def test_sound_output_has_no_failure(self):
        files = self.changed("index.html", "<h1>", "<h1>")
        for check in (build.check_html, build.check_links, build.check_content):
            self.assertEqual(self.check(check, files), [])

    def test_link_to_no_file(self):
        files = self.changed("rules/fam.html", 'href="../findings/F-001.html"',
                             'href="../findings/F-009.html"')
        self.one(self.check(build.check_links, files),
                 "link: rules/fam.html: href='../findings/F-009.html' points to no file of the "
                 "output")

    def test_link_to_no_id(self):
        files = self.changed("rules/fam.html", 'href="#fam.one"', 'href="#fam.none"')
        self.one(self.check(build.check_links, files),
                 "link: rules/fam.html: href='#fam.none' points to no id of rules/fam.html")

    def test_link_from_the_root_of_the_server(self):
        files = self.changed("index.html", 'href="notice.html"', 'href="/notice.html"')
        self.one(self.check(build.check_links, files),
                 "link: index.html: href='/notice.html' points to no file of the output")

    def html(self, text):
        """The failures of a page that holds this text."""
        return self.check(build.check_html, {"x.html": f"<p>{text}</p>".encode()})

    def test_id_that_stands_twice(self):
        self.one(self.html('<b id="x"></b><b id="x"></b>'),
                 "address: x.html: the id x stands twice in the page")

    def test_id_that_cannot_be_one(self):
        for attribute, shown in (('id="a b"', "'a b'"), ('id=""', "''"), ("id", "''")):
            with self.subTest(attribute):
                self.one(self.html(f"<b {attribute}></b>" * 2),
                         f"address: x.html: {shown} cannot be an id")

    def test_faults_in_the_tags(self):
        for text, fault in (
                ('<a href="x">x <em><a href="x">x</a></em></a>', "a link stands inside a link"),
                ('</a><a href="x">x</a>', "</a> does not close the element that is open"),
                ('</a><a href="x"><a href="x">x</a></a>',
                 "</a> does not close the element that is open"),
                ('<b><a href="x">x</b></a>', "</b> does not close the element that is open"),
                ("</blockquote>", "</blockquote> does not close the element that is open"),
                ("<blockquote>x <blockquote>y</blockquote></blockquote>",
                 "a block quote stands inside a block quote")):
            with self.subTest(text):
                self.one(self.html(text), f"html: x.html: {fault}")

    def test_address_that_is_missing_or_empty(self):
        for tag, name in (("a", "href"), ("img", "src"), ("source", "srcset"), ("link", "href")):
            for attribute in ("", name, f'{name}=""', f'{name}=" "'):
                with self.subTest((tag, attribute)):
                    text = f"<{tag} {attribute}>" + ("x</a>" if tag == "a" else "")
                    self.one(self.html(text),
                             f"html: x.html: <{tag}> has no address in its {name}")
        self.one(self.html('<source srcset="a.svg, ">'),
                 "html: x.html: <source> has no address in its srcset")

    def test_attribute_that_stands_twice(self):
        self.one(self.html('<a href="https://example.org/" href="x">x</a>'),
                 "html: x.html: <a> has an attribute twice")

    def test_element_that_closes_itself(self):
        for text in ("<br/>", '<img src="x" alt="x"/>', '<link href="x" />'):
            with self.subTest(text):
                self.assertEqual(self.html(text), [])
        for tag in ("blockquote", "b"):
            with self.subTest(tag):
                self.one(self.html(f"<{tag}/>"), f"html: x.html: <{tag}/> closes itself, and is "
                         "not an element that may")

    def test_address_of_an_element_that_closes_itself(self):
        self.assertEqual(self.check(build.check_links, {"x.html": b'<img src="y" alt="y"/>'}),
                         ["FAIL link: x.html: src='y' points to no file of the output"])

    def test_element_that_is_never_closed(self):
        for opened in ('a href="x"', "blockquote", "p"):
            tag = opened.split()[0]
            with self.subTest(tag):
                page = f"<p>x</p><{opened}>x".encode()
                self.one(self.check(build.check_html, {"x.html": page}),
                         f"html: x.html: <{tag}> is never closed")

    def test_link_that_shows_nothing(self):
        for text in ("", " ", "<b></b>", '<img src="x">', '<img src="x" alt=" ">', "&#160;"):
            with self.subTest(text):
                self.one(self.html(f'before <a href="x">{text}</a>'),
                         "html: x.html: a link shows no text and no image with a text for it")

    def test_link_that_shows_something(self):
        for text in ("x", "<b>x</b>", '<img src="x" alt="x">'):
            with self.subTest(text):
                self.assertEqual(self.html(f'<a href="x">{text}</a>'), [])

    def test_a_quotation_goes_on_after_a_tag_inside_it(self):
        self.assertEqual(build.Reader("<blockquote><p>a</p><p>b</p></blockquote>c").quotes,
                         [" a b"])

    def test_link_outside_the_repository(self):
        files = self.changed("index.html", 'href="notice.html"', 'href="https://example.org/"')
        self.one(self.check(build.check_content, files),
                 "content: index.html: a link outside the repository, 'https://example.org/'")

    def test_link_to_a_repository_with_a_longer_name(self):
        files = self.changed("index.html", 'href="notice.html"',
                             f'href="{build.REPOSITORY}-other/"')
        self.one(self.check(build.check_content, files),
                 "content: index.html: a link outside the repository, "
                 "'https://github.com/pcshrosbree/codicil-other/'")

    def test_resources_of_another_site(self):
        name = build.LOGO
        for old, new, shown in (
                (f'src="assets/{name}"', 'src="https://example.org/x.svg"',
                 "<img src='https://example.org/x.svg'>"),
                (f'src="assets/{name}"', 'src="//example.org/x.svg"',
                 "<img src='//example.org/x.svg'>"),
                (f'srcset="assets/{build.LOGO_DARK}"',
                 f'srcset="assets/{build.LOGO_DARK}, https://example.org/x.svg 2x"',
                 "<source srcset='https://example.org/x.svg'>"),
                ('rel="stylesheet" href="site.css"',
                 'rel="stylesheet" href="https://example.org/x.css"',
                 "<link href='https://example.org/x.css'>"),
                (f'href="assets/{build.FAVICON}"', 'href="https://example.org/x.ico"',
                 "<link href='https://example.org/x.ico'>")):
            with self.subTest(new):
                files = self.changed("index.html", old, new)
                self.one(self.check(build.check_content, files),
                         f"content: index.html: {shown} loads from another site")

    SCRIPT_TAG = '<script src="site.js" defer></script>'

    def with_script(self, new):
        """What the check of content says when the script element of the home page is `new`."""
        return self.check(build.check_content, self.changed("index.html", self.SCRIPT_TAG, new))

    def test_the_one_script_element(self):
        self.assertEqual(self.check(build.check_content, self.builds()), [])
        for path, page in self.builds().items():
            if path.endswith(".html"):
                self.assertEqual(page.decode().lower().count("<script"), 1, path)

    def test_script_elements_that_are_not_the_one(self):
        """None, two, another file, another site, or an attribute that loads or runs more."""
        for new in ("", self.SCRIPT_TAG * 2, self.SCRIPT_TAG + "<SCRIPT></SCRIPT>",
                    '<script src="other.js" defer></script>',
                    '<script src="./site.js" defer></script>',
                    '<script src="site.js"></script>',
                    '<script src="site.js" defer async></script>',
                    '<script src="site.js" defer type="module"></script>',
                    '<script src="site.js" defer integrity="sha256-x"></script>',
                    '<script defer></script>'):
            with self.subTest(new):
                lines = self.with_script(new)
                self.assertEqual(len(lines), 1, lines)
                self.assertTrue(lines[0].startswith(
                    "FAIL content: index.html: its script elements are not the one that loads "
                    "site.js, "), lines)

    def test_script_from_another_site(self):
        lines = self.with_script('<script src="https://example.org/site.js" defer></script>')
        self.assertEqual(len(lines), 2, lines)
        self.assertIn("loads from another site", lines[1])

    def test_script_written_into_a_page(self):
        files = self.changed("index.html", self.SCRIPT_TAG,
                             '<script src="site.js" defer>run()</script>')
        self.one(self.check(build.check_html, files),
                 "html: index.html: a script is written into the page")
        files = self.changed("index.html", "</main>", '<script src="site.js">run()</script></main>')
        self.one(self.check(build.check_html, files),
                 "html: index.html: a script is written into the page")
        self.assertEqual(len(self.check(build.check_content, files)), 1)

    def test_attribute_that_names_something_to_run(self):
        for attribute in ("onclick", "ONLOAD", "onerror", "on"):
            with self.subTest(attribute):
                files = self.changed("index.html", "<h1>", f'<h1 {attribute}="run()">')
                self.one(self.check(build.check_content, files),
                         f"content: index.html: <h1 {attribute.lower()}> names something to run")

    def test_address_that_runs_a_script(self):
        files = self.changed("rules/fam.html", 'href="../findings/F-001.html"',
                             'href="javascript:run()"')
        self.one(self.check(build.check_content, files),
                 "content: rules/fam.html: a link outside the repository, 'javascript:run()'")

    def test_form_that_sends_to_another_site_or_to_no_page(self):
        files = self.changed("index.html", 'action="identifiers.html"',
                             'action="https://example.org/find"')
        self.one(self.check(build.check_content, files), "content: index.html: <form "
                 "action='https://example.org/find'> loads from another site")
        files = self.changed("index.html", 'action="identifiers.html"', 'action="nowhere.html"')
        self.one(self.check(build.check_links, files),
                 "link: index.html: action='nowhere.html' points to no file of the output")

    def test_script_in_a_file_that_is_no_page(self):
        for name in ("site.css", "site.js", build.SEARCH_FILE, "codicil.json"):
            with self.subTest(name):
                files = self.builds()
                files[name] += b"<Script>"
                self.one(self.check(build.check_content, files),
                         f"content: {name}: contains a script")

    def test_nothing_waits_for_the_script_but_the_results_and_the_filters(self):
        """A page without its script element has every link and every word that it had, and
        the only things it keeps hidden are those that only the script can use."""
        for path, content in self.builds().items():
            if not path.endswith(".html"):
                continue
            text = content.decode()
            bare = re.sub(r"<script\b[^>]*></script>", "", text)
            self.assertNotEqual(bare, text, path)
            with self.subTest(path):
                self.assertEqual(Page(bare).anchors, Page(text).anchors)
                self.assertEqual(re.sub(r"<[^>]*>", "", bare), re.sub(r"<[^>]*>", "", text))
                hidden = re.findall(r"<(\w+)([^>]*)\shidden[\s>]", text)
                self.assertEqual({(tag, re.search(r'class="([^"]*)"', rest).group(1))
                                  for tag, rest in hidden} - {("div", "results"), ("form", "filters")},
                                 set())


    def test_machine_paths(self):
        for path in (f"/{name}/" for name in ("data", "home", "tmp")):
            with self.subTest(path):
                self.css = CSS + f"/* see {path}x */\n"
                self.fails("content", f"site.css: contains the machine path {path}")

    def test_the_pages_and_the_data_file_are_both_searched(self):
        path = "/{}/".format("home")
        self.data["rulings"][0]["note"] = f"see {path}x"
        self.assertEqual(self.build(), (1, "".join(
            f"FAIL content: {name}: contains the machine path {path}\n"
            for name in ("rulings.html", "codicil.json"))))

    def test_the_name_of_the_drawing_tool(self):
        self.css = CSS + "/* drawn in FigMa */\n"
        self.fails("content", "site.css: contains the word figma")

    def image(self, text):
        content = self.assets[build.TOUCH_ICON] = text
        self.manifest[build.TOUCH_ICON][1:3] = [str(len(content)),
                                                hashlib.sha256(content).hexdigest()]

    def test_the_name_of_the_drawing_tool_inside_an_image(self):
        self.image(b"tEXtSoftware Figma")
        self.builds()

    def test_a_link_to_the_drawing_tool_inside_an_image(self):
        self.image(b"tEXt see Figma" + b".com/x")
        self.fails("content", f"assets/{build.TOUCH_ICON}: contains the word figma")

    def test_copies_are_exact(self):
        failures = build.Failures()
        build.check_copies({"codicil.json": b"{} "}, {"codicil.json": b"{}"}, failures)
        self.one(failures.lines, "copy: codicil.json differs from the file it is a copy of")

    def test_the_data_file_is_copied_byte_for_byte(self):
        self.raw = json.dumps(self.data, indent=3) + "\n\n"
        self.assertEqual(self.builds()["codicil.json"], self.raw.encode())


class SearchTests(Case):
    """The search file: one value, made from the data, with the data's notice."""

    PREFIX = f"window.{build.SEARCH_NAME}="

    def value(self):
        files = self.builds()
        text = files[build.SEARCH_FILE].decode("utf-8")
        self.assertTrue(text.startswith(self.PREFIX) and text.endswith(";\n"))
        return files, text, json.loads(text[len(self.PREFIX):-2])

    def test_the_form_of_the_file(self):
        files, text, value = self.value()
        self.assertEqual(sorted(value), ["items", "kinds", "none", "notice"])
        self.assertEqual(value["none"], "The words of NOTHING_FOUND.")
        self.assertEqual(value["kinds"], build.SEARCH_KINDS)
        ids = {p: {i for _, i in Page(b.decode()).places} for p, b in files.items()
               if p.endswith(".html")}
        for item in value["items"]:
            with self.subTest(item[1]):
                self.assertEqual([type(x) for x in item], [int, str, str, str])
                self.assertIn(item[0], range(len(build.SEARCH_KINDS)))
                page, _, anchor = item[3].partition("#")
                self.assertIn(page, ids)
                if anchor:
                    self.assertIn(anchor, ids[page])

    def test_every_entry_of_the_small_data(self):
        """One record of every kind, each entry whole: its kind, its name, the one field
        beside it or nothing, and its address."""
        kinds = build.SEARCH_KINDS
        self.assertEqual(kinds, ["Instruction", "Rule", "Judgment", "Shared clauses", "Finding",
                                 "Ruling", "Convention", "Section", "Clause", "Definition",
                                 "Declaration", "Augments"])
        self.assertEqual([[kinds[k], name, words, at] for k, name, words, at in
                          self.value()[2]["items"]], [
            ["Instruction", "fam x", "fam", "rules/fam.html"],
            ["Rule", "fam", "fam x", "rules/fam.html"],
            ["Judgment", "jud", "a judgment", "judgments/jud.html"],
            ["Shared clauses", "grp", "a group", "groups/grp.html"],
            ["Finding", "F-001", "a question", "findings/F-001.html"],
            ["Finding", "F-002", "a question", "findings/F-002.html"],
            ["Ruling", "R-001", "F-001", "rulings.html#R-001"],
            ["Convention", "C-1", "a convention", "conventions.html#C-1"],
            ["Section", "§III.1", "", "sections/III.1.html"],
            ["Clause", "fam.one", "a statement", "rules/fam.html#fam.one"],
            ["Clause", "fam.two", "a statement", "rules/fam.html#fam.two"],
            ["Clause", "grp.one", "a statement", "groups/grp.html#grp.one"],
            ["Clause", "jud.one", "a statement", "judgments/jud.html#jud.one"],
            ["Definition", "Codicil.A", "a thing", "definitions/Codicil.One.html#Codicil.A"],
            ["Declaration", "Codicil.B", "", "definitions/Codicil.One.html#Codicil.B"],
            ["Augments", "Heading", "Area", "augments.html#line-7"]])

    def test_a_declaration_that_shares_the_entry_of_a_definition_has_none(self):
        self.data["declarations"].append(declaration("Codicil.A"))
        found = [item[1:] for item in self.value()[2]["items"] if item[1] == "Codicil.A"]
        self.assertEqual(found, [["Codicil.A", "a thing", "definitions/Codicil.One.html#Codicil.A"]])

    def test_a_declaration_named_like_a_definition_of_another_file_has_its_own(self):
        self.data["declarations"].append(declaration("Codicil.A", file="Codicil/Two.lean"))
        found = [item[1:] for item in self.value()[2]["items"] if item[1] == "Codicil.A"]
        self.assertEqual(found, [["Codicil.A", "a thing", "definitions/Codicil.One.html#Codicil.A"],
                                 ["Codicil.A", "", "definitions/Codicil.Two.html#Codicil.A"]])

    def test_the_words_of_an_entry_are_those_of_the_data_without_its_marks(self):
        """A code span keeps what it holds, link notation too; a link gives its label."""
        self.data["findings"][0]["summary"] = "a `[x](y)` and `code`, [the rule](../rules/fam.md)"
        self.data["augments"][0]["heading"] = "Heading `[a](b)`"
        for c in self.data["clauses"]:
            for s in c["sources"]:
                if s.get("place", {}).get("kind") == "augment":
                    s["place"].update(heading="Heading `[a](b)`",
                                      cite="Augments, Area, “Heading `[a](b)`”, amending §III.1")
        items = self.value()[2]["items"]
        self.assertIn("a [x](y) and code, the rule", [item[2] for item in items])
        self.assertIn("Heading [a](b)", [item[1] for item in items])

    def test_the_notice_is_the_data_s(self):
        self.assertEqual(self.value()[2]["notice"], self.data["notice"])
        self.notice = NOTICE + "\nMore.\n"
        self.assertEqual(self.value()[2]["notice"], {"file": "NOTICE.md", "text": self.notice})

    def test_every_record_is_found_by_its_identifier(self):
        names = {item[1] for item in self.value()[2]["items"]}
        d = self.data
        for kind in ("families", "groups", "judgments", "clauses", "findings", "rulings",
                     "conventions", "definitions", "declarations"):
            for record in d[kind]:
                self.assertIn(record["id"], names)
        self.assertIn("§III.1", names)
        self.assertIn("fam x", names)
        self.assertIn("Heading", names)

    def test_only_the_fields_of_the_list_go_in(self):
        """Each field that may go in is given words of its own, and each field that may not
        is given others: the first are all in the file and the second are nowhere in it."""
        d = self.data
        inside = {"clauses": "text", "findings": "summary", "groups": "what", "judgments": "what",
                  "definitions": "defines", "conventions": "statement"}
        for kind, field in inside.items():
            for n, record in enumerate(d[kind]):
                record[field] = f"IN{kind}{n}"
        outside = [(d["findings"], ("workingChoice", "pending")), (d["clauses"], ("lean", "leftOut")),
                   (d["families"], ("parameters",)),
                   (d["rulings"], ("chosen", "note", "basis", "date")),
                   (d["definitions"], ("lean", "leftOut")), (d["declarations"], ("lean",)),
                   (d["augments"], ("note",))]
        for records, fields in outside:
            for n, record in enumerate(records):
                for field in fields:
                    record[field] = f"OUT{field}{n}"
        d["findings"][0]["readings"][0]["reading"] = "OUTreading"
        d["families"][0]["openPoints"] = ["OUTpoint"]
        d["families"][0]["rule"]["lean"] = "OUTrule"
        d["judgments"][0]["trees"][0]["about"] = "OUTabout"
        d["judgments"][0]["trees"][0]["lean"] = "OUTtree"
        for c in d["clauses"]:
            for s in c["sources"]:
                if "place" in s and s["place"]["kind"] == "standard":
                    s["place"].update(standard(locator="OUTlocator"))
        items = json.dumps(self.value()[2]["items"], ensure_ascii=False)
        self.assertNotIn("OUT", items)
        self.assertEqual(sorted(set(re.findall(r"IN[a-z]+[0-9]+", items))), sorted(
            f"IN{kind}{n}" for kind in inside for n in range(len(d[kind]))))

    def test_the_file_holds_no_tag(self):
        self.data["findings"][0]["summary"] = "a <b> and `<i>` & more"
        files, text, value = self.value()
        self.assertNotIn("<", text)
        self.assertIn("a <b> and <i> & more", [item[2] for item in value["items"]])


class ProseTests(Case):
    """In the data's prose a finding and a section become links, and no word changes."""

    def site(self, page="rules/fam.html"):
        failures = build.Failures()
        site = build.Site(self.data, build.assign_addresses(self.data, failures), COMMIT, "",
                          NOTICE, words())
        self.assertEqual(failures.lines, [])
        site.page = page
        return site

    def test_a_finding_and_a_section_of_the_data_are_links(self):
        self.assertEqual(
            self.site().prose("see finding F-001, F-002 and §III.1."),
            'see finding <a href="../findings/F-001.html">F-001</a>, '
            '<a href="../findings/F-002.html">F-002</a> and '
            '<a href="../sections/III.1.html">§III.1</a>.')

    def test_what_the_data_does_not_record_stays_text(self):
        for words in ("F-009 and F-0010", "§III.9 and §IX", "F-1", "§III.1.1 is no section here",
                      "III.1 without its sign", "XF-001x"):
            with self.subTest(words):
                site = self.site()
                self.assertEqual(site.prose(words), site.text(words))

    def test_nothing_in_a_code_span_or_a_quotation_is_a_link(self):
        for words in ("`F-001` and `§III.1`", 'it says "see §III.1 and F-001" there',
                      "it says “see §III.1 and F-001” there",
                      'a "quotation with `code` and §III.1 after it" and more',
                      "“one” and “F-001”"):
            with self.subTest(words):
                site = self.site()
                self.assertNotIn("<a ", site.prose(words))
                self.assertEqual(site.prose(words), site.text(words))

    def test_a_quotation_inside_a_quotation_stops_every_link(self):
        """The marks are of two kinds, so the builder does not say where the quotation ends."""
        for words in ('it says “the "inner" words and F-001” there, and F-002',
                      'it says "the “inner” words and F-001" there, and F-002',
                      "it says “the ‘inner’ words and §III.1” there, and F-002",
                      "it says ‘the “inner” words and §III.1’ there, and F-002",
                      "it says 'the \"inner\" words and F-001' there, and F-002",
                      "“one” and 'two' and F-001"):
            with self.subTest(words):
                site = self.site()
                self.assertEqual(site.prose(words), site.text(words))

    def test_a_quotation_in_single_marks_is_a_quotation(self):
        for words in ("the finding 'F-001' is named", "the finding ‘F-001’ is named",
                      "see ‘§III.1 and F-001’ there", "see '§III.1' there"):
            with self.subTest(words):
                self.assertNotIn("<a ", self.site().prose(words))
        self.assertEqual(self.site().prose("‘F-001’ is F-002, and 'F-001' is not"),
                         self.site().text("‘F-001’ is F-002, and 'F-001' is not"))
        self.assertEqual(self.site().prose("‘F-001’ is F-002"),
                         '‘F-001’ is <a href="../findings/F-002.html">F-002</a>')
        self.assertEqual(self.site().prose("‘one’ F-001 ‘two’ §III.1 ‘F-002’"),
                         '‘one’ <a href="../findings/F-001.html">F-001</a> ‘two’ '
                         '<a href="../sections/III.1.html">§III.1</a> ‘F-002’')

    def test_an_apostrophe_is_no_quotation_mark(self):
        for words in ("the method's flag and the clause’s name, see F-001",
                      "it isn't “F-002” but F-001", "the rule’s ‘F-002’ and F-001"):
            with self.subTest(words):
                site = self.site()
                shown = site.prose(words)
                self.assertEqual(re.findall(r'<a href="([^"]*)">', shown), ["../findings/F-001.html"])
                self.assertEqual(re.sub(r"<[^>]*>", "", shown), site.text(words))
        # A single mark at the end of a word could close a quotation, and is taken for one: it
        # has no partner, so nothing in the string is linked.
        for words in ("the clauses' names, see F-001", "the clauses’ names, see F-001",
                      "’tis F-001", "a mark ‘ alone and F-001", "closed ’ before ‘ opened, F-001"):
            with self.subTest(words):
                site = self.site()
                self.assertEqual(site.prose(words), site.text(words))

    def test_curly_marks_of_two_kinds_stop_every_link(self):
        """Side by side, each pair well formed, or one kind opened and the other closed: only
        the rule on kinds refuses these, since each sequence of marks pairs by itself."""
        for words in ("“one” and ‘two’ and F-001", "‘one’ F-001 “two” §III.1",
                      "a “double opened and a single closed’ and F-001",
                      "a ‘single opened and a double closed” and F-001"):
            with self.subTest(words):
                site = self.site()
                self.assertEqual(site.prose(words), site.text(words))

    def test_a_straight_single_mark_that_counts_stops_every_link(self):
        """It may open a quotation, close one or end a possessive, and a count cannot tell
        which: in the first string four of them are an even number, and two are possessives."""
        for words in ("The authors' example 'see F-001' matches the editors' draft.",
                      "the finding 'F-001' is named, and F-002",
                      "see 'the words' there, and F-001 and §III.1",
                      "Both authors' drafts cite F-001",
                      "the rule’s 'F-002' and F-001"):
            with self.subTest(words):
                site = self.site()
                self.assertEqual(site.prose(words), site.text(words))

    def test_the_possessive_of_an_identifier_is_no_quotation(self):
        shown = self.site().prose("F-002's reading is F-001, in §III.1’s words")
        self.assertEqual(re.findall(r'<a href="([^"]*)">', shown), [
            "../findings/F-002.html", "../findings/F-001.html", "../sections/III.1.html"])

    def test_an_opening_single_mark_always_counts(self):
        """Between two word characters too, where a closing mark would be an apostrophe."""
        for words in ("1‘F-001’2 and F-002", "a‘F-001’s and §III.1"):
            with self.subTest(words):
                site = self.site()
                self.assertEqual(site.prose(words), site.text(words))
        self.assertEqual(self.site().prose("x‘F-001’ and F-002"),
                         'x‘F-001’ and <a href="../findings/F-002.html">F-002</a>')

    def test_after_a_quotation_a_link_is_made_again(self):
        self.assertEqual(self.site().prose('"§III.1" is in §III.1 and "F-001" is F-001'),
                         '&quot;§III.1&quot; is in <a href="../sections/III.1.html">§III.1</a> and '
                         '&quot;F-001&quot; is <a href="../findings/F-001.html">F-001</a>')
        self.assertEqual(self.site().prose("“§III.1” is in §III.1 and “F-001” is F-001"),
                         '“§III.1” is in <a href="../sections/III.1.html">§III.1</a> and '
                         '“F-001” is <a href="../findings/F-001.html">F-001</a>')
        # Marks of two kinds in one string, though neither is inside the other: nothing is linked.
        site = self.site()
        words = '"§III.1" is in §III.1 and “F-001” is F-001'
        self.assertEqual(site.prose(words), site.text(words))

    def test_marks_that_do_not_pair_up_stop_every_link(self):
        for words in ('5" wide, see F-001', "an “open quotation, see F-001", "a close” and F-001"):
            with self.subTest(words):
                site = self.site()
                self.assertEqual(site.prose(words), site.text(words))

    def test_a_finding_is_not_linked_on_its_own_page(self):
        self.data["findings"][0]["summary"] = "F-001 is about F-002"
        page = self.page("findings/F-001.html")
        self.assertIn('<p class="lead">F-001 is about <a href="F-002.html">F-002</a></p>', page)

    def test_the_words_are_those_of_the_text(self):
        site = self.site()
        for words in ('see F-001, "F-002" and `x` in §III.1 & [the rule](../rules/fam.md) <b>',
                      "F-001F-002§III.1§III.1"):
            with self.subTest(words):
                self.assertEqual(re.sub(r"<[^>]*>", "", site.prose(words)),
                                 re.sub(r"<[^>]*>", "", site.text(words)))


class FigureTests(Case):
    def figures(self):
        page = self.page("index.html")
        return dict((what, int(n)) for n, what in re.findall(
            r'<span class="n">([0-9]+)</span><span class="what">([^<]*)</span>', page))

    def test_each_figure_is_counted_from_the_data(self):
        before = self.figures()
        self.assertEqual(before, {
            "Families of instructions": 1, "Judgments on a whole method": 1, "Clauses": 4,
            "Findings": 2, "Sections of the standard": 1, "Shared definitions": 1})
        self.data["families"].append(family("more"))
        self.data["subjects"][0]["families"].append("more")
        self.data["findings"].append(finding("F-003"))
        self.data["definitions"].append(definition("Codicil.C"))
        after = self.figures()
        self.assertEqual({k: after[k] - before[k] for k in before}, {
            "Families of instructions": 1, "Judgments on a whole method": 0, "Clauses": 0,
            "Findings": 1, "Sections of the standard": 0, "Shared definitions": 1})


class VerdictTests(Case):
    """`invalid` and `unverifiable` are never shown alike: each has its own word and its own
    form, on the page and in the stylesheet."""

    def test_each_condition_shows_its_own_verdict(self):
        self.data["clauses"][1]["verdict"] = "unverifiable"     # fam.two
        page = self.page("rules/fam.html")
        shown = re.findall(r'<li class="clause (\w+)" id="([^"]*)" data-kind="(\w+)".*?'
                           r'<span class="badge (\w+)"><b>(\w+)</b> if it fails</span>', page, re.S)
        self.assertEqual(shown, [
            ("invalid", "fam.one", "invalid", "invalid", "invalid"),
            ("unverifiable", "fam.two", "unverifiable", "unverifiable", "unverifiable")])
        marks = re.findall(r'<span class="m (\w+)"></span><span class="vh">([^<]*)</span>', page)
        self.assertEqual(sorted(set(marks)), [
            ("invalid", "fam.one: condition; invalid if it fails"),
            ("unverifiable", "fam.two: condition; unverifiable if it fails")])
        for verdict in ("invalid", "unverifiable"):
            self.assertIn(f'<li><span class="m {verdict}"></span><strong>1</strong> {verdict} if '
                          "it fails</li>", page)

    def test_a_definition_shows_its_verdict_in_the_same_forms(self):
        self.data["definitions"] += [definition("Codicil.C", onFail="unverifiable"),
                                     definition("Codicil.D")]
        self.data["definitions"][0]["onFail"] = "invalid"
        page = self.page("definitions/Codicil.One.html")
        entries = dict(re.findall(r'<section class="entry" id="([^"]*)">(.*?)</section>', page,
                                  re.S))
        shown = r'<dt>Verdict if it fails</dt><dd><span class="badge (\w+)"><b>(\w+)</b></span></dd>'
        self.assertEqual(re.findall(shown, entries["Codicil.A"]), [("invalid", "invalid")])
        self.assertEqual(re.findall(shown, entries["Codicil.C"]),
                         [("unverifiable", "unverifiable")])
        self.assertNotIn("Verdict if it fails", entries["Codicil.D"])
        # No verdict is written on these pages in another form than the badge.
        for word in ("invalid", "unverifiable"):
            self.assertEqual(page.count(word), 2 * page.count(f'<span class="badge {word}"><b>'))

    def test_the_first_page_shows_the_two_verdicts_in_the_same_forms(self):
        page = self.page("index.html")
        self.assertIn('<span class="badge invalid"><b>invalid</b></span> '
                      '<span class="badge unverifiable"><b>unverifiable</b></span>', page)

    def test_the_stylesheet_gives_each_verdict_a_form_of_its_own(self):
        css = re.sub(r"/\*.*?\*/", "", (ROOT / "site/site.css").read_text(encoding="utf-8"),
                     flags=re.S)
        rules = [(s.strip(), b.strip()) for s, b in re.findall(r"([^{}]+)\{([^{}]*)\}", css)]

        def form(selector):
            found = [body for s, body in rules if s == selector]
            self.assertTrue(found, selector)
            return found

        # No rule is for both at once.
        self.assertEqual([s for s, _ in rules if "invalid" in s and "unverifiable" in s], [])
        for element in (".badge", ".clause"):
            self.assertNotEqual(form(element + ".invalid"), form(element + ".unverifiable"))
        # Filled and outlined with a broken line; and of the small marks, filled and hollow.
        self.assertIn("background", form(".badge.invalid")[0])
        self.assertNotIn("dashed", form(".badge.invalid")[0])
        self.assertIn("dashed", form(".badge.unverifiable")[0])
        self.assertNotIn("background", form(".badge.unverifiable")[0])
        self.assertIn("background", form(".m.invalid")[0])
        self.assertEqual([s for s, _ in rules if ".m.unverifiable" in s], [])


class HiddenTests(unittest.TestCase):
    """What has the attribute `hidden` is not shown: the filters until the script shows them,
    and the rows that a filter leaves out. The stylesheet's own rules must not undo that."""

    def test_no_rule_that_sets_a_display_outweighs_the_rule_that_hides(self):
        css = re.sub(r"/\*.*?\*/", "", (ROOT / "site/site.css").read_text(encoding="utf-8"),
                     flags=re.S)
        rules = [(s.strip(), b.strip()) for s, b in re.findall(r"([^{}]+)\{([^{}]*)\}", css)]
        hiding = [(s, b) for s, b in rules if "[hidden]" in s]
        self.assertEqual(hiding, [("[hidden][hidden][hidden]", "display: none;")])

        def weight(selector):
            """The classes, attributes and pseudo-classes of a selector."""
            return len(re.findall(r"\.[\w-]+|\[[^\]]*\]|(?<!:):(?!:)[\w-]+", selector))

        self.assertEqual(weight(hiding[0][0]), 3)
        seen = 0
        for selectors, body in rules:
            if not re.search(r"(?<![\w-])display\s*:", body) or (selectors, body) == hiding[0]:
                continue
            for selector in (s.strip() for s in selectors.split(",")):
                seen += 1
                if "#" in selector:
                    # The parts of the chart are chosen by id; none of them is ever hidden by
                    # the attribute.
                    self.assertRegex(selector, r"^#part-[1-5]:checked ~ \.p[1-5]$")
                else:
                    self.assertLess(weight(selector), 3, selector)
        self.assertGreater(seen, 40)

    def test_what_the_script_hides_and_shows_has_the_attribute(self):
        """The script does not set a display itself: it sets and removes `hidden`."""
        script = (ROOT / "site/site.js").read_text(encoding="utf-8")
        self.assertNotIn("display", script)
        self.assertIn(".hidden = ", script)


class SideTests(Case):
    """The column beside the text: the contents of a page, and the pages before and after."""

    def test_the_long_pages_have_their_contents(self):
        files = self.builds()
        for name, first in (("rules/index.html", "sub"), ("rules/fam.html", "clauses"),
                            ("groups/grp.html", "clauses"), ("judgments/jud.html", "trees"),
                            ("findings/F-001.html", "choice"), ("rulings.html", "R-001"),
                            ("conventions.html", "C-1"), ("definitions/index.html", "files"),
                            ("definitions/Codicil.One.html", "shared"),
                            ("sections/index.html", "partition-III"),
                            ("sections/III.1.html", "cited-by"), ("identifiers.html", "families")):
            with self.subTest(name):
                page = files[name].decode("utf-8")
                self.assertEqual(page.count('<aside class="side">'), 1)
                side = page.split('<aside class="side">')[1].split("</aside>")[0]
                links = re.findall(r'<li class="l[123]"><a href="#([^"]*)">', side)
                self.assertEqual(links[0], first)
                places = [i for _, i in Page(page).places]
                self.assertEqual([link for link in links if places.count(link) != 1], [])

    def test_the_contents_of_a_file_of_definitions(self):
        self.data["declarations"].append(declaration("Codicil.C"))
        page = self.page("definitions/Codicil.One.html")
        side = page.split('<aside class="side">')[1].split("</aside>")[0]
        self.assertEqual(re.findall(r'<li class="(l[123])"><a href="#([^"]*)">([^<]*)</a>', side), [
            ("l1", "shared", "Shared definitions"), ("l3", "Codicil.A", "A"),
            ("l1", "declarations", "Declarations that the rules use"), ("l3", "Codicil.B", "B"),
            ("l3", "Codicil.C", "C")])
        self.assertIn('<h2 id="shared">Shared definitions <span class="count">1</span></h2>', page)
        self.assertIn('<h2 id="declarations">Declarations that the rules use '
                      '<span class="count">2</span></h2>', page)

    def test_the_sections_before_and_after_a_section(self):
        self.data["sections"] += [section("III.2"), section("II.9")]
        files = self.builds()
        for name, pager in (
                ("II.9", '<span></span><a href="III.1.html">§III.1 →</a>'),
                ("III.1", '<a href="II.9.html">← §II.9</a><a href="III.2.html">§III.2 →</a>'),
                ("III.2", '<a href="III.1.html">← §III.1</a><span></span>')):
            self.assertIn(f'<p class="pager">{pager}</p>', files[f"sections/{name}.html"].decode())

    def test_the_counts_in_the_headings_of_a_section(self):
        page = self.page("sections/III.1.html")
        for heading, anchor, count in (("Clauses that cite it", "clauses", 4),
                                       ("Findings about it", "findings", 2),
                                       ("Conventions that rest on it", "conventions", 1),
                                       ("Headings of the augments document", "augments", 1)):
            self.assertIn(f'<h2 id="{anchor}">{heading} <span class="count">{count}</span></h2>',
                          page)


class FontTests(Case):
    """The stylesheet names a file in one form only: a face of the typeface, under fonts/."""

    FACE = ('@font-face { font-family: "Newsreader"; font-style: normal; font-weight: 400; '
            'font-display: swap; src: url("fonts/Face-Regular.woff2") format("woff2"); }\n')

    def said(self, css, fonts=("fonts/Face-Regular.woff2",)):
        failures = build.Failures()
        build.check_stylesheet(css, failures, None if fonts is None else set(fonts))
        return failures.lines

    def test_a_face_whose_file_is_copied(self):
        self.css = self.FACE + CSS
        self.fonts = {"Face-Regular.woff2": b"made-up bytes of a font", "OFL.txt": b"a licence",
                      "Other.woff2": b"a font that the stylesheet does not name"}
        files = self.builds()
        self.assertEqual({name: b for name, b in files.items() if name.startswith("fonts/")}, {
            "fonts/Face-Regular.woff2": b"made-up bytes of a font", "fonts/OFL.txt": b"a licence"})
        self.assertEqual(self.said(self.FACE + CSS), [])
        self.assertEqual(self.said(self.FACE.replace("normal", "italic").replace("400", "200 800")
                                   + CSS), [])

    def test_a_face_whose_file_is_not_among_the_files_of_the_site(self):
        self.assertEqual(self.said(self.FACE + CSS, fonts=("fonts/Other.woff2",)), [
            "FAIL css: the stylesheet names the font file fonts/Face-Regular.woff2, which is not "
            "among the files of the site"])

    def test_a_face_whose_file_is_not_in_the_manifest_or_not_there(self):
        self.css = self.FACE + CSS
        self.fonts = {"OFL.txt": b"a licence"}
        self.fails("font", "Face-Regular.woff2: not in MANIFEST.tsv")
        self.font_rows = [["OFL.txt", "9", hashlib.sha256(b"a licence").hexdigest(), "made up"],
                          ["Face-Regular.woff2", "4", hashlib.sha256(b"face").hexdigest(), "made up"]]
        self.fails("font", "Face-Regular.woff2: cannot be read")

    def test_font_files_without_their_licence(self):
        self.css = self.FACE + CSS
        self.fonts = {"Face-Regular.woff2": b"made-up bytes of a font"}
        self.fails("font", "OFL.txt: not in MANIFEST.tsv")

    def test_a_font_file_of_another_size_or_digest(self):
        self.css = self.FACE + CSS
        self.fonts = {"Face-Regular.woff2": b"face", "OFL.txt": b"a licence"}
        licence = ["OFL.txt", "9", hashlib.sha256(b"a licence").hexdigest(), "made up"]
        self.font_rows = [licence, ["Face-Regular.woff2", "5", hashlib.sha256(b"face").hexdigest(),
                                    "made up"]]
        self.fails("font", "Face-Regular.woff2: 4 bytes, and MANIFEST.tsv says 5")
        self.font_rows = [licence, ["Face-Regular.woff2", "4", hashlib.sha256(b"fact").hexdigest(),
                                    "made up"]]
        self.fails("font", "Face-Regular.woff2: its SHA-256 is not the one in MANIFEST.tsv")
        self.font_rows = [["OFL.txt", "9", hashlib.sha256(b"A licence").hexdigest(), "made up"],
                          ["Face-Regular.woff2", "4", hashlib.sha256(b"face").hexdigest(), "made up"]]
        self.fails("font", "OFL.txt: its SHA-256 is not the one in MANIFEST.tsv")

    def test_a_manifest_of_the_fonts_with_other_columns(self):
        self.css = self.FACE + CSS
        self.fonts = {"Face-Regular.woff2": b"face", "OFL.txt": b"a licence"}
        self.font_head = ["path", "bytes", "sha256", "pixels"]
        self.fails("font", "MANIFEST.tsv: its columns are not path, bytes, sha256, source")

    def test_a_face_and_no_folder_of_fonts(self):
        self.css = self.FACE + CSS
        self.assertEqual(self.build(), (2, ""))
        self.assertEqual(self.complained, f"error: {self.folder / 'fonts' / 'MANIFEST.tsv'}: No "
                         "such file or directory\n")
        self.assertFalse(self.out.exists())

    def test_a_stylesheet_without_a_face_reads_no_folder_of_fonts(self):
        self.fonts = {"Face-Regular.woff2": b"face"}
        self.font_rows = [["not", "a", "manifest"]]
        self.assertEqual([name for name in self.builds() if name.startswith("fonts/")], [])

    def faces(self, css):
        """The files that the font faces of a stylesheet name, and what its check says."""
        return build.font_faces(css)[1], self.said(css, fonts=None)

    def refused(self, css):
        """No font face of the stylesheet counts, and it fails on its `url(` and nothing else."""
        named, lines = self.faces(css)
        self.assertEqual(named, [])
        self.assertEqual(len(lines), 1, lines)
        self.assertTrue(lines[0].startswith(URL_FAIL), lines)

    def test_a_face_counts_at_the_beginning_of_a_statement(self):
        other = self.FACE.replace("Face-Regular", "Face-Italic")
        for css in (self.FACE + CSS, CSS + self.FACE, CSS + self.FACE + other + CSS,
                    "/* a comment */ " + self.FACE + " /* another */ " + other,
                    "@media print { p { margin: 0; } }\n" + self.FACE, "\n\t " + self.FACE,
                    "p[x] { margin: 0; } q:not(p) { margin: 0; }\n" + self.FACE):
            with self.subTest(css):
                named, lines = self.faces(css)
                self.assertEqual(lines, [])
                self.assertEqual(named, ["fonts/Face-Regular.woff2", "fonts/Face-Italic.woff2"][
                    :css.count("@font-face")])

    def test_the_white_space_of_a_face_is_that_of_css(self):
        """A tab, a line feed, a carriage return and a form feed may stand where a space may."""
        spaced = self.FACE.strip().replace("@font-face {", "@font-face\t\r\n{\n").replace(
            "; ", ";\f\t\r").replace(": ", ":\n ")
        self.assertNotEqual(spaced, self.FACE.strip())
        self.assertEqual(self.faces("\r\n\t" + spaced + "\r\n" + CSS),
                         (["fonts/Face-Regular.woff2"], []))
        # Outside a font face a carriage return or a form feed that stands alone is refused as
        # before: there it could close a string.
        self.assertEqual(self.faces("\f" + spaced + "\n" + CSS), (
            ["fonts/Face-Regular.woff2"],
            ["FAIL css: a carriage return or a form feed that is not part of a line ending"]))

    def test_a_space_that_css_takes_for_a_letter_is_no_white_space(self):
        """A no-break space is a letter of a name in CSS, and so are the other spaces that are
        not in its list. With one of them in it or before it, a browser reads no font face."""
        face = self.FACE.strip()
        for space in ("\u00a0", "\u2003", "\u3000", "\u0085", "\u001f", "\v"):
            for css in (face.replace("@font-face {", f"@font-face{space}{{"),
                        face.replace("@font-face {", f"@font-face {{{space}"),
                        face.replace("; font-style", f";{space}font-style"),
                        face.replace("src: url", f"src:{space}url"),
                        face.replace(" }", f"{space}}}"), space + face, CSS + space + face):
                with self.subTest(space=repr(space), css=css):
                    self.assertNotEqual(css, face)
                    self.refused(css + "\n" + CSS)

    def test_a_face_inside_a_comment_names_no_file_and_is_refused(self):
        """It is a comment, and a comment may not hold `url(`. The second and third have a
        closing brace before the face, where a statement could begin if the comment were not
        one."""
        face = self.FACE.strip()
        for css in (f"/* {face} */\n" + CSS, f"/* p {{ margin: 0; }} {face} */\n" + CSS,
                    CSS + f"/* }} {face} */", f"/*{face}*/"):
            with self.subTest(css):
                self.refused(css)

    def test_a_face_in_a_comment_is_not_copied_and_the_build_fails(self):
        self.css = "/* " + self.FACE.strip() + " */\n" + CSS
        self.fonts = {"Face-Regular.woff2": b"made-up bytes of a font", "OFL.txt": b"a licence"}
        status, said = self.build()
        self.assertEqual((status, said.count("\n"), self.complained), (1, 1, ""))
        self.assertTrue(said.startswith(URL_FAIL) and said.endswith(URL_WHY + "\n"), said)
        self.assertFalse(self.out.exists())

    def test_a_face_inside_a_string_names_no_file_and_is_refused(self):
        face = self.FACE.strip()
        for css in (f"p::after {{ content: '{face}'; }}\n",
                    f"p {{ margin: 0; }} q::after {{ content: 'x }} {face}'; }}\n",
                    f"p::after {{ content: '}} {face}'; }}\n"):
            with self.subTest(css):
                self.refused(css)

    def test_a_face_inside_a_block_is_refused(self):
        face = self.FACE.strip()
        for css in (f"p {{ {face} }}\n", f"p {{ margin: 0; {face} }}\n",
                    f"@media print {{ {face} }}\n",
                    f"@media print {{ p {{ margin: 0; }} {face} }}\n"):
            with self.subTest(css):
                self.refused(css)

    def test_a_face_that_does_not_begin_a_statement_is_refused(self):
        """A browser takes the words before it for a selector, and reads no font face."""
        face = self.FACE.strip()
        for before in ("p ", "/", "p, ", "x; ", '"a" ', "@media print ", "[x] ", "(x) ", "} ",
                       "p { margin: 0; } ] ", "p { margin: 0; } ) "):
            with self.subTest(before):
                self.refused(before + face + "\n" + CSS)

    def test_a_brace_closes_a_statement_only_with_every_bracket_closed(self):
        """In each of these a square bracket or a parenthesis is open when the brace closes, so
        in CSS no statement has ended, and what follows is no font face."""
        face = self.FACE.strip()
        for before in ("p[{}", "p[ { margin: 0; } ", "p:not({}", "p( { } ", "p[ ( { } ) ",
                       "p { ( } ", "p { [ } ", "p:not( { ) } ", "p[ { ] } ", "p { } q[ { } "):
            with self.subTest(before):
                self.refused(before + face + "\n" + CSS)
        # And with them closed again, a statement has ended.
        for before in ("p[{}] { margin: 0; } ", "p:not(q) { margin: 0; } "):
            with self.subTest(before):
                self.assertEqual(build.font_faces(before + face)[1], ["fonts/Face-Regular.woff2"])

    def test_nothing_before_and_after_a_face_is_joined_by_taking_it_out(self):
        """A slash before and a star after would open a comment, and hide what follows: here a
        colour that is not on the palette."""
        css = "/" + self.FACE.strip() + "* p { color: #123456; } */\n" + CSS
        self.refused(css)

    def test_the_text_url_stands_nowhere_but_in_a_face_that_counts(self):
        """In a rule, before a block, in a comment, in a string; in any case of its letters."""
        for css in ("p { background: url(x.png); }\n", "p { background: URL( x ); }\n",
                    "p { background: Url(x.png); }\n", "/* url(x.png) */\n" + CSS,
                    "/* URL(x.png) */\n" + CSS, "/* see url( */\n" + CSS,
                    "p::after { content: 'url(x.png)'; }\n", 'p::after { content: "uRl("; }\n',
                    "@media (x:url(y.png)) { p { margin: 0; } }\n",
                    "p:not(url(y.png)) { margin: 0; }\n", "p { --x: url(x.png); }\n",
                    self.FACE + 'body { background: url("fonts/Face-Regular.woff2"); }\n',
                    self.FACE + "/* url( */\n", self.FACE * 2 + "p { margin: 0; } /*URL(*/"):
            with self.subTest(css):
                lines = self.said(css, fonts=None)
                self.assertEqual(len(lines), 1, lines)
                self.assertTrue(lines[0].startswith(URL_FAIL) and lines[0].endswith(URL_WHY), lines)
        self.assertEqual(self.said("p { background: url(x.png); }\n", fonts=None),
                         [URL_FAIL + "p { background: url(x.png); }" + URL_WHY])
        self.css = "p { background: url(x.png); }\n"
        self.fails("css", URL_FAIL[len("FAIL css: "):] + "p { background: url(x.png); }" + URL_WHY)

    def test_a_comment_that_css_does_not_read_as_one_cannot_hide_a_rule(self):
        """In CSS `/*` inside an address without quotation marks is part of the address. The
        builder would take all from the first `/*` to the last `*/` for a comment, and see no
        rule; a browser reads three statements, and the second loads a file."""
        hidden = ("@media (x:url(/*)){}\nbody { background: url(x.png); }\n"
                  "@media (x:url(*/)){}\n")
        for css in (hidden, CSS + hidden, self.FACE + hidden,
                    # What is hidden need not itself hold the text: a colour off the palette,
                    "@media (x:url(/*)){}\nbody { color: #123456; }\n@media (x:url(*/)){}\n",
                    # or a font face, which the builder would not see and a browser would read.
                    "@media (x:url(/*)){}\n" + self.FACE + "@media (x:url(*/)){}\n",
                    "p { background: url(/*); }\nbody { color: #123456; }\np { margin: 0; } /* */\n"):
            with self.subTest(css):
                lines = self.said(css, fonts=None)
                self.assertEqual(len(lines), 1, lines)
                self.assertTrue(lines[0].startswith(URL_FAIL), lines)

    def test_a_face_of_another_form(self):
        for old, new in (('url("fonts/Face-Regular.woff2")', 'url("https://example.org/a.woff2")'),
                         ('url("fonts/Face-Regular.woff2")', 'url("../Face-Regular.woff2")'),
                         ('url("fonts/Face-Regular.woff2")', 'url("fonts/../site.css")'),
                         ('url("fonts/Face-Regular.woff2")', 'url("fonts/a/b.woff2")'),
                         ('url("fonts/Face-Regular.woff2")', "url(fonts/Face-Regular.woff2)"),
                         ('"Newsreader"', '"Other"'),
                         ("font-display: swap;", "font-display: swap; unicode-range: U+0-7F;"),
                         ('format("woff2");', 'format("woff2"), url("fonts/Face-Regular.woff2");'),
                         ("font-weight: 400", "font-weight: 450")):
            with self.subTest(new):
                self.assertIn(old, self.FACE)
                # Without the list of the files copied, so that the form alone is what fails:
                # a file that is not there would be refused for that reason too.
                lines = self.said(self.FACE.replace(old, new) + CSS, fonts=None)
                self.assertEqual(len(lines), 1, lines)
                self.assertTrue(lines[0].startswith("FAIL css: "), lines)

    def test_a_file_named_anywhere_else(self):
        lines = self.said(self.FACE + 'body { background: url("fonts/Face-Regular.woff2"); }\n')
        self.assertEqual(lines, [URL_FAIL + 'body { background: url("fonts/Face-Regular.woff'
                                 + URL_WHY])


class TextTests(Case):
    """The text file: every sentence of the pages that is not the data's, by its name."""

    def said(self, message):
        """The build fails with this one failure of the text file."""
        self.fails("text", message)

    def test_each_text_is_shown_where_it_belongs(self):
        effects = {"acceptsMore": "EFFECT_ACCEPTS_MORE", "rejectsMore": "EFFECT_REJECTS_MORE",
                   "verdictOnly": "EFFECT_VERDICT_ONLY", "notEstablished": "EFFECT_NOT_ESTABLISHED"}
        self.assertEqual(build.EFFECTS, effects)
        self.data["findings"][0]["readings"] = [{"reading": f"a reading, {code}", "effect": code}
                                                for code in effects]
        files = self.builds("--base-url", BASE)
        for code, name in effects.items():
            self.assertIn(f"<p>a reading, {code}</p>\n"
                          f'<p class="effect"><span class="label">Effect</span> The words of '
                          f"{name}.</p>", files["findings/F-001.html"].decode("utf-8"))
        where = {"index.html": ["ABOUT", "WHY", "JUMP", "READING", "NOTES", "CHART_INTRO",
                                "CHART", "CHECK", "REPORT", "DATA_NOTE", "BUILT_FROM"],
                 "findings/F-001.html": list(effects.values()) + ["BUILT_FROM"],
                 "notice.html": ["BUILT_FROM"],
                 "rules/index.html": ["SUBJECTS_NOTE"], "rules/fam.html": ["CLAUSES_NOTE", "LEAN_NOTE"],
                 "groups/grp.html": ["CLAUSES_NOTE"], "findings/index.html": ["FINDINGS_NOTE"],
                 "findings/silent.html": ["FINDINGS_NOTE"], "404.html": ["MISSING", "JUMP"],
                 build.SEARCH_FILE: ["NOTHING_FOUND"]}
        self.assertEqual({name for names in where.values() for name in names}, set(self.text))
        for file, names in where.items():
            shown = files[file].decode("utf-8")
            for name in names:
                value = self.text[name]
                for words in [value] if isinstance(value, str) else value:
                    self.assertIn(words, shown, (file, name))

    def test_the_pairs_of_the_notes_and_of_the_chart(self):
        page = self.page("index.html")
        for n in range(0, 12, 2):
            self.assertIn(f"<strong>Note {n}.</strong> Note {n + 1}.</li>", page)
        for n in range(0, 10, 2):
            self.assertIn(f"<p><strong>Part {n}.</strong> Part {n + 1}.</p>", page)

    def test_the_marks_of_a_text(self):
        at = f"{build.REPOSITORY}/blob/{COMMIT}"
        self.text["ABOUT"] = ("a `code <i>` & [the status](README.md#status-work-in-progress), "
                              "[docs/process.md](docs/process.md), [the data](codicil.json) <b>")
        self.text["SUBJECTS_NOTE"] = "[codicil.json](codicil.json)"
        files = self.builds()
        self.assertIn(
            '<p class="lead">a <code>code &lt;i&gt;</code> &amp; '
            f'<a href="{at}/README.md#status-work-in-progress">the status</a>, '
            f'<a href="{at}/docs/process.md"><code>docs/process.md</code></a>, '
            '<a href="codicil.json">the data</a> &lt;b&gt;</p>', files["index.html"].decode())
        self.assertIn('<p class="lead"><a href="../codicil.json"><code>codicil.json</code></a></p>',
                      files["rules/index.html"].decode())

    def test_what_the_script_says_comes_with_the_search_file(self):
        self.text["NOTHING_FOUND"] = 'Nothing <at> "all" & more.'
        text = self.builds()[build.SEARCH_FILE].decode("utf-8")
        value = json.loads(text[len(f"window.{build.SEARCH_NAME}="):-2])
        self.assertEqual(value["none"], 'Nothing <at> "all" & more.')
        self.assertNotIn("<", text)

    def test_a_text_that_is_missing(self):
        for name in list(words()):
            with self.subTest(name):
                self.text = words()
                del self.text[name]
                self.said(f"{name} is missing")

    def test_a_text_that_the_pages_do_not_show(self):
        self.text["MORE"] = "More words."
        self.said("MORE is not a text that the pages show")

    def test_a_text_that_stands_twice(self):
        self.raw_text = json.dumps(self.text)[:-1] + ', "ABOUT": "The words of ABOUT."}'
        self.said("ABOUT stands more than once")

    def test_a_text_of_another_shape(self):
        # Each case has one fault only: a list of the right length whose one member is no
        # string; twelve of something that is no list; a list one short or one long.
        twelve = [f"Note {n}." for n in range(12)]
        for name, value, shape in (
                ("ABOUT", ["The words of ABOUT."], "a string"), ("ABOUT", 1, "a string"),
                ("ABOUT", None, "a string"), ("ABOUT", {"a": "b"}, "a string"),
                ("NOTES", "x" * 12, "a list of 12 strings"),
                ("NOTES", dict.fromkeys(twelve, "x"), "a list of 12 strings"),
                ("NOTES", twelve[:11], "a list of 12 strings"),
                ("NOTES", twelve + ["Note 12."], "a list of 12 strings"),
                ("NOTES", twelve[:11] + [11], "a list of 12 strings"),
                ("NOTES", twelve[:11] + [["Note 11."]], "a list of 12 strings"),
                ("CHART", "x" * 10, "a list of 10 strings"),
                ("CHART", twelve[:9], "a list of 10 strings"),
                ("CHART", twelve[:11], "a list of 10 strings")):
            with self.subTest(name=name, value=value):
                self.text = words()
                self.text[name] = value
                self.said(f"{name} is not {shape}")

    def test_a_blank_text(self):
        for name, at, value in (("ABOUT", None, ""), ("WHY", None, " \t"), ("NOTES", 3, ""),
                                ("CHART", 9, "  ")):
            with self.subTest(name=name, value=value):
                self.text = words()
                if at is None:
                    self.text[name] = value
                else:
                    self.text[name][at] = value
                self.said(f"{name} has a blank string")

    def test_a_text_with_half_of_a_surrogate_pair(self):
        self.raw_text = json.dumps(self.text).replace("The words of ABOUT.", "half \\udc00")
        self.said("ABOUT has half of a surrogate pair")
        self.raw_text = json.dumps(self.text).replace("Part 4.", "\\ud800 half")
        self.said("CHART has half of a surrogate pair")

    def test_a_text_on_two_lines(self):
        for value in ("two\nlines", "two\rlines", "two\u2028lines"):
            with self.subTest(value):
                self.text["CHART"][4] = value
                self.said("CHART has a line break")

    def test_a_text_with_a_mark_that_is_not_known(self):
        for value, fault in (
                ("an `unmatched backtick", "unmatched backtick"),
                ("[a site](https://example.org/)", "unknown link [a site](https://example.org/)"),
                ("[a rule](../rules/fam.md)", "unknown link [a rule](../rules/fam.md)"),
                ("[a file](site.css)", "unknown link [a file](site.css)"),
                ("[a file](Codicil/One.lean)", "unknown link [a file](Codicil/One.lean)"),
                ("[a folder](docs/differences/)", "unknown link [a folder](docs/differences/)"),
                ("[up](../README.md)", "unknown link [up](../README.md)"),
                ("[a heading](README.md#Not a heading)",
                 "unknown link [a heading](README.md#Not a heading)"),
                ("[a heading](README.md#)", "unknown link [a heading](README.md#)"),
                ("[an address](README.md?plain=1)", "unknown link [an address](README.md?plain=1)"),
                ("[ ](README.md)", "link with an empty label [ ](README.md)"),
                ("[`README.md`](README.md)", "unknown link")):
            with self.subTest(value):
                self.text = words()
                self.text["REPORT"] = value
                self.said(f"REPORT: {fault}")

    def test_a_mark_where_none_can_be_shown(self):
        for name in ("JUMP", "NOTHING_FOUND"):
            for value in ("with `code`", "with [a link](README.md)"):
                with self.subTest(name=name, value=value):
                    self.text = words()
                    self.text[name] = value
                    self.said(f"{name} is shown where no mark can be, and has a code span or a "
                              "link")

    def test_a_text_file_that_is_no_object_of_json(self):
        self.raw_text = "[]"
        self.said("not an object")
        for raw in ("{", b"\xff", '{"ABOUT": "one"} more'):
            with self.subTest(raw):
                self.raw_text = raw
                self.out = self.folder / f"other{len(str(raw))}"
                status, said = self.build()
                self.assertEqual(status, 1)
                self.assertEqual(said.count("\n"), 1)
                self.assertTrue(said.startswith("FAIL text: not a JSON file in UTF-8: "), said)
                self.assertFalse(self.out.exists())

    def test_no_text_file(self):
        self.raw_text = False
        self.assertEqual(self.build(), (2, ""))
        self.assertEqual(self.complained,
                         f"error: {self.folder / 'text.json'}: No such file or directory\n")
        self.assertFalse(self.out.exists())

    def test_a_string_of_the_data_has_no_link_of_the_text_file(self):
        self.data["groups"][0]["what"] = "[the README](README.md)"
        self.fails("markup", "groups[grp].what: unknown link [the README](README.md)")
        self.data["groups"][0]["what"] = "[the data](codicil.json)"
        self.fails("markup", "groups[grp].what: unknown link [the data](codicil.json)")

    def test_the_filter_of_the_findings_has_every_effect(self):
        page = self.page("findings/index.html")
        legend = ('<fieldset data-facet="effect"><legend class="label">A reading, against the '
                  "working choice</legend>")
        self.assertEqual(page.count(legend), 1)
        field = page.split(legend)[1].split("</fieldset>")[0]
        self.assertEqual(re.findall(r'value="([^"]*)"', field), list(build.EFFECTS))
        self.assertIn(">effect not established</label>", field)


class MissingTests(Output):
    """What is made only when the site's address is given: the page that the host shows at an
    address the site does not have, and the sitemap."""

    BASE_ELEMENT = f'<base href="{BASE}">\n'

    def with_base(self, name=None, old=None, new=None):
        files = self.builds("--base-url", BASE)
        if name:
            text = files[name].decode("utf-8")
            self.assertEqual(text.count(old), 1, old)
            files[name] = text.replace(old, new).encode("utf-8")
        return files

    def content(self, files):
        return self.check(lambda *given: build.check_content(*given, BASE), files)

    def test_neither_is_made_without_the_address_of_the_site(self):
        files = self.builds()
        self.assertNotIn("404.html", files)
        self.assertNotIn("sitemap.xml", files)
        self.assertEqual([name for name, b in files.items() if b"<base" in b], [])

    def test_the_page_names_its_addresses_from_the_site_s(self):
        files = self.with_base()
        page = files["404.html"].decode("utf-8")
        self.assertTrue(page.startswith(
            '<!DOCTYPE html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n'
            + self.BASE_ELEMENT + '<meta name="robots" content="noindex">\n'), page[:300])
        self.assertEqual(page.count("<base"), 1)
        for word in ("canonical", "og:url", "og:image", 'href="#', "Skip to the content"):
            self.assertNotIn(word, page)
        # Every address of the page but the base and the repository's is that of a file of
        # the site, as the first page would name it.
        reader = build.Reader(page)
        own = [value.split("#")[0] for tag, _, _, value in reader.addresses
               if tag != "base" and not value.startswith(build.REPOSITORY)]
        self.assertIn("site.css", own)
        self.assertIn("site.js", own)
        self.assertIn("identifiers.html", own)
        self.assertEqual([value for value in own if value not in files], [])
        self.assertEqual([name for name, b in files.items()
                          if b"<base" in b and name != "404.html"], [])

    def test_the_page_has_the_frame_of_every_page_and_the_search(self):
        page = self.with_base()["404.html"].decode("utf-8")
        self.assertIn("<title>No page at this address – Codicil</title>", page)
        self.assertIn("<h1>No page at this address</h1>", page)
        self.assertIn('<p class="lead">The words of MISSING.</p>', page)
        self.assertIn("Nothing here is yet a reference for any instruction. <a "
                      f'href="{build.REPOSITORY}/blob/{COMMIT}/README.md#status-work-in-progress">',
                      page)
        self.assertIn('<a href="notice.html">Notice</a>', page)
        self.assertEqual(page.count('action="identifiers.html"'), 2)
        self.assertIn('placeholder="The words of JUMP."', page)
        self.assertEqual(Page(page).wrong, [])

    def test_the_sitemap_lists_the_canonical_address_of_each_page(self):
        files = self.with_base()
        text = files["sitemap.xml"].decode("utf-8")
        self.assertTrue(text.startswith('<?xml version="1.0" encoding="UTF-8"?>\n'))
        root = ElementTree.fromstring(text)
        space = "{http://www.sitemaps.org/schemas/sitemap/0.9}"
        self.assertEqual(root.tag, space + "urlset")
        self.assertEqual({child.tag for child in root}, {space + "url"})
        self.assertEqual({len(child) for child in root}, {1})
        listed = [loc.text for loc in root.iter(space + "loc")]
        canonical = {}
        for name, content in files.items():
            if name.endswith(".html"):
                found = re.findall(r'<link rel="canonical" href="([^"]*)">', content.decode())
                canonical[name] = found
        self.assertEqual(canonical.pop("404.html"), [])
        self.assertEqual(sorted(listed), sorted(a for found in canonical.values() for a in found))
        self.assertEqual({len(found) for found in canonical.values()}, {1})
        self.assertEqual(len(listed), len(set(listed)))
        self.assertEqual(listed[0], BASE)
        self.assertIn(BASE + "rules/fam.html", listed)
        self.assertNotIn(BASE + "404.html", listed)
        self.assertNotIn(BASE + "index.html", listed)

    def test_sound_output_with_the_address_has_no_failure(self):
        files = self.with_base()
        self.assertEqual(self.content(files), [])
        self.assertEqual(self.check(build.check_links, files), [])
        self.assertEqual(self.check(build.check_html, files), [])

    def test_base_element_on_another_page(self):
        files = self.with_base("index.html", '<meta charset="utf-8">\n',
                               '<meta charset="utf-8">\n' + self.BASE_ELEMENT)
        self.one(self.content(files), "content: index.html: its base elements are not as they "
                 f"must be, [{{'href': '{BASE}'}}]")

    def test_base_elements_that_are_not_the_one(self):
        for new, shown in (
                ("", "[]"),
                (f'<base href="{BASE}x/">\n', f"[{{'href': '{BASE}x/'}}]"),
                ('<base href="https://example.com/docs/">\n',
                 "[{'href': 'https://example.com/docs/'}]"),
                (f'<base href="{BASE}" target="_blank">\n',
                 f"[{{'href': '{BASE}', 'target': '_blank'}}]"),
                (self.BASE_ELEMENT * 2, f"[{{'href': '{BASE}'}}, {{'href': '{BASE}'}}]")):
            with self.subTest(new):
                files = self.with_base("404.html", self.BASE_ELEMENT, new)
                self.one(self.content(files), "content: 404.html: its base elements are not as "
                         f"they must be, {shown}")

    def test_the_address_of_the_site_reaches_the_check(self):
        """Without it, the check takes the page's base element for a wrong one."""
        files = self.with_base()
        self.one(self.check(build.check_content, files), "content: 404.html: its base elements "
                 f"are not as they must be, [{{'href': '{BASE}'}}]")

    def test_link_to_a_place_of_the_page_itself(self):
        files = self.with_base("404.html", '<main id="main">\n',
                               '<main id="main">\n<p><a href="#main">The content</a></p>\n')
        self.one(self.check(build.check_links, files), "link: 404.html: href='#main' is a place "
                 "of the page itself; the page has a base element, which would send it to "
                 "another page")
        # On any other page such a link is sound.
        files = self.with_base("index.html", '<main id="main">\n',
                               '<main id="main">\n<p><a href="#main">The content</a></p>\n')
        self.assertEqual(self.check(build.check_links, files), [])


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
            files["rules/index.html"] = files["rules/index.html"].replace(
                b'href="#groups"', b'href="#nowhere"', 1)
        with self.spoil(change):
            self.fails("link", "rules/index.html: href='#nowhere' points to no id of "
                       "rules/index.html")

    def test_ids_are_checked(self):
        def change(files):
            files["rules/index.html"] = files["rules/index.html"].replace(
                b"<h1>", b'<h1 id="groups">', 1)
        with self.spoil(change):
            self.fails("address", "rules/index.html: the id groups stands twice in the page")

    def test_the_tags_are_checked(self):
        def change(files):
            files["index.html"] = files["index.html"].replace(b"</h2>", b"", 1)
        with self.spoil(change):
            self.fails("html", "index.html: </main> does not close the element that is open")

    def test_the_files_written_are_checked(self):
        true = build.write_output

        def false(out, files):
            true(out, files)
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
        # Nothing else of a page depends on the base address.
        self.assertEqual(page.split("<body>")[1], without.split("<body>")[1])

    def test_usage_errors(self):
        self.assertEqual(self.build("--commit", "abc")[0], 2)
        self.assertEqual(self.build("--base-url", "docs/")[0], 2)
        self.assertEqual(self.build("--data", str(self.folder / "none.json"))[0], 2)

    VACANT = "not an empty folder. Remove it, or name another; the builder deletes nothing"
    INCOMPLETE = "The folder is incomplete, and must be removed before the next build"

    def mine(self):
        """A folder that is not the builder's, with a file that it must not touch."""
        folder = self.folder / "existing"
        folder.mkdir()
        (folder / "index.html").write_text("mine")
        return folder

    def untouched(self, folder):
        self.assertEqual([(p.name, p.read_text()) for p in folder.iterdir()],
                         [("index.html", "mine")])

    def test_folder_with_a_file(self):
        folder = self.mine()
        self.refused(self.VACANT, folder)
        self.untouched(folder)

    def test_folder_with_an_empty_folder(self):
        (self.out / "sub").mkdir(parents=True)
        self.refused(self.VACANT)
        self.assertEqual([p.name for p in self.out.rglob("*")], ["sub"])

    def test_empty_folder(self):
        self.out.mkdir()
        self.assertEqual(self.build()[0], 0, self.complained)
        self.assertTrue((self.out / "index.html").is_file())

    def test_file_in_the_place_of_the_folder(self):
        self.out.write_text("mine")
        self.refused(self.VACANT)
        self.assertEqual(self.out.read_text(), "mine")

    def test_second_build_into_the_same_folder(self):
        before = self.builds()
        self.data["rulings"][0]["note"] = "another note"
        self.refused(self.VACANT)
        self.assertEqual(self.files(self.out), before)

    def test_the_output_holds_the_pages_and_the_copied_files_only(self):
        files = self.builds()
        copied = {"codicil.json", "site.css", "site.js"} | {
            "assets/" + name for name in build.ASSETS}
        self.assertEqual({n for n in files if not n.endswith(".html")},
                         copied | {build.SEARCH_FILE})

    def test_folder_that_is_a_link(self):
        self.out.mkdir()
        link = self.folder / "link"
        link.symlink_to(self.out, target_is_directory=True)
        self.refused("is a link", link)
        self.assertEqual(list(self.out.iterdir()), [])

    def test_path_that_goes_up(self):
        (self.folder / "empty").mkdir()
        self.refused("has a '..' in it", self.folder / "missing/../empty")
        self.assertEqual(list((self.folder / "empty").iterdir()), [])
        self.assertFalse((self.folder / "missing").exists())

    def test_path_through_a_link_is_resolved_first(self):
        real = self.folder / "real"
        real.mkdir()
        (self.folder / "way").symlink_to(real, target_is_directory=True)
        self.assertEqual(self.build(out=self.folder / "way/out")[0], 0, self.complained)
        self.assertTrue((real / "out/index.html").is_file())

    def during(self, happens):
        """Something happens while the pages are rendered, after the first look at the folder."""
        true = build.render_files

        def false(*arguments):
            if not self.happened:
                self.happened = True
                happens()
            return true(*arguments)
        self.happened = False
        return mock.patch.object(build, "render_files", false)

    def test_folder_that_appears_during_the_build(self):
        with self.during(lambda: self.mine().rename(self.out)):
            self.refused(self.VACANT)
        self.untouched(self.out)

    def test_link_that_appears_in_the_place_of_the_folder(self):
        with self.during(lambda: self.out.symlink_to(self.folder / "none")):
            self.refused("a link has appeared on the way to it")
        self.assertFalse((self.folder / "none").exists())

    def test_link_that_appears_on_the_way_during_the_build(self):
        elsewhere = self.folder / "elsewhere"
        elsewhere.mkdir()
        with self.during(lambda: (self.folder / "way").symlink_to(elsewhere)):
            self.refused("a link has appeared on the way to it", self.folder / "way/out")
        self.assertEqual(list(elsewhere.iterdir()), [])

    def test_link_that_appears_before_a_folder_on_the_way_is_made(self):
        elsewhere = self.folder / "elsewhere"
        elsewhere.mkdir()
        with self.during(lambda: (self.folder / "way").symlink_to(elsewhere)):
            self.refused("a link has appeared on the way to it", self.folder / "way/new/out")
        self.assertEqual(list(elsewhere.iterdir()), [])

    def test_link_that_appears_while_a_folder_on_the_way_is_made(self):
        way, elsewhere = self.folder / "way", self.folder / "elsewhere"
        elsewhere.mkdir()
        true = Path.mkdir

        def false(path, *arguments, **named):
            if path == way:
                way.symlink_to(elsewhere)
            else:
                true(path, *arguments, **named)
        with mock.patch.object(Path, "mkdir", false):
            self.refused("a link has appeared on the way to it", way / "out")
        self.assertEqual(list(elsewhere.iterdir()), [])

    def test_empty_folder_that_is_filled_during_the_build(self):
        self.out.mkdir()
        with self.during(lambda: (self.out / "mine.txt").write_text("mine")):
            self.refused(self.VACANT)
        self.assertEqual(self.files(self.out), {"mine.txt": b"mine"})

    def test_folder_that_cannot_be_listed(self):
        self.out.mkdir()
        true = Path.iterdir

        def false(path):
            if path == self.out:
                raise PermissionError(13, "Permission denied", str(path))
            return true(path)
        # The folder is looked at before the work: the pages are never rendered.
        with mock.patch.object(Path, "iterdir", false), \
                mock.patch.object(build, "render_files", side_effect=AssertionError("rendered")):
            self.refused(f"[Errno 13] Permission denied: '{self.out}'")
        self.assertEqual(list(self.out.iterdir()), [])

    def test_failure_after_some_files_are_written(self):
        true, written = build.write_new, []

        def false(path, content):
            if len(written) == 5:
                raise OSError(28, "No space left on device")
            true(path, content)
            written.append(path)
        with mock.patch.object(build, "write_new", false):
            self.refused(f"[Errno 28] No space left on device. {self.INCOMPLETE}")
        before = self.files(self.out)
        self.assertEqual(len(before), 5)
        self.refused(self.VACANT)
        self.assertEqual(self.files(self.out), before)

    def test_failure_in_reading_back(self):
        true = Path.read_bytes

        def false(path):
            if path == self.out / "codicil.json":
                raise OSError(5, "Input/output error")
            return true(path)
        with mock.patch.object(Path, "read_bytes", false):
            self.refused(f"[Errno 5] Input/output error. {self.INCOMPLETE}")
        self.refused(self.VACANT)

    def collides(self, happens, place):
        """Something appears in the place of a page or a folder after the last look: the build
        stops and says that the folder is incomplete, and the next build refuses it."""
        true = build.make_folder

        def false(out):
            true(out)
            happens()
        with mock.patch.object(build, "make_folder", false):
            self.refused(f"[Errno 17] File exists: '{self.out / place}'. {self.INCOMPLETE}")
        self.refused(self.VACANT)

    def test_file_in_the_place_of_a_page(self):
        page = self.out / "index.html"
        self.collides(lambda: page.write_text("mine"), "index.html")
        self.assertEqual(page.read_text(), "mine")

    def test_link_in_the_place_of_a_page(self):
        target = self.folder / "target"
        self.collides(lambda: (self.out / "index.html").symlink_to(target), "index.html")
        self.assertFalse(target.exists())

    def test_link_to_a_file_in_the_place_of_a_page(self):
        target = self.folder / "target"
        target.write_text("mine")
        self.collides(lambda: (self.out / "index.html").symlink_to(target), "index.html")
        self.assertEqual(target.read_text(), "mine")

    def test_folder_in_the_place_of_a_page(self):
        self.collides((self.out / "index.html").mkdir, "index.html")
        self.assertEqual(list((self.out / "index.html").iterdir()), [])

    def test_link_in_the_place_of_a_folder(self):
        elsewhere = self.folder / "elsewhere"
        elsewhere.mkdir()
        self.collides(lambda: (self.out / "rules").symlink_to(elsewhere), "rules")
        self.assertEqual(list(elsewhere.iterdir()), [])

    def test_folder_is_looked_at_before_the_work(self):
        folder = self.mine()
        with mock.patch.object(build, "render_files", side_effect=AssertionError("rendered")):
            self.refused(self.VACANT, folder)

    def test_error_in_the_first_look_is_reported(self):
        with mock.patch.object(build, "check_vacant",
                               side_effect=PermissionError(13, "Permission denied")):
            self.refused("[Errno 13] Permission denied")

    def test_error_in_making_the_folder_is_reported(self):
        way = self.folder / "file"
        way.write_text("mine")
        self.refused(f"[Errno 17] File exists: '{way}'", way / "out")


class FlagTests(Case):
    """`couldReject` is shown where the generator shows it, in the generator's words."""

    RESTS = "(an acceptance rests on it)"
    MORE = "(a reading of it would reject more)"

    def shown(self, flag, kind="requires"):
        """The rows of findings with a mark, on every page: (page, finding, mark)."""
        self.data["findings"][0]["couldReject"] = flag
        self.data["clauses"][3]["kind"] = kind
        if kind != "requires":
            self.data["clauses"][3].pop("verdict", None)
        rows, chips, phrases = [], [], 0
        for name, content in sorted(self.builds().items()):
            if name.endswith(".html"):
                text = content.decode()
                phrases += text.count(self.RESTS) + text.count(self.MORE)
                rows += [(name, *row) for row in re.findall(
                    r'<tr><th scope="row"><a href="[^"]*">(F-[0-9]+)</a> ([^<]+)</th>', text)]
                chips += [(name, *chip) for chip in re.findall(
                    r'<li><a href="[^"]*">(F-[0-9]+)</a><span class="rests" title="[^"]*">●'
                    r'<span class="vh"> ([^<]+)</span>', text)]
        self.assertEqual(phrases, len(rows) + len(chips),
                         "a mark stands outside the row and the chip of a finding")
        # A finding has its mark beside a clause that cites it where it has it in the table.
        self.assertEqual(sorted(set(chips)), rows)
        return rows

    def test_a_judgment_that_states_a_condition(self):
        for kind in ("requires", "allows"):
            with self.subTest(kind):
                self.assertEqual(self.shown(True, kind), [
                    ("judgments/jud.html", "F-001", self.RESTS),
                    ("rules/fam.html", "F-001", self.RESTS)])

    def test_a_judgment_that_states_none(self):
        self.assertEqual(self.shown(True, "defines"), [
            ("judgments/jud.html", "F-001", self.MORE),
            ("rules/fam.html", "F-001", self.RESTS)])

    def test_a_finding_without_the_flag(self):
        self.assertEqual(self.shown(False), [])

    def test_only_the_findings_with_the_flag_have_the_mark(self):
        self.data["families"][0]["findings"] = ["F-002", "F-001"]
        self.assertEqual(self.shown(True), [
            ("judgments/jud.html", "F-001", self.RESTS),
            ("rules/fam.html", "F-001", self.RESTS)])

    def test_a_finding_that_no_clause_cites_has_no_mark(self):
        self.data["findings"][1]["couldReject"] = True
        self.assertEqual(self.shown(False), [])


class OrderTests(unittest.TestCase):
    def test_numbers_are_compared_as_numbers(self):
        self.assertEqual(sorted(["F-10", "F-9"], key=build.natural), ["F-9", "F-10"])
        self.assertEqual(sorted(["III.3.19", "III.3", "III.3.9", "II.4"], key=build.section_order),
                         ["II.4", "III.3", "III.3.9", "III.3.19"])


class OwnFilesTests(unittest.TestCase):
    def test_the_files_of_the_folder_hold_no_machine_path_and_no_address_of_the_tool(self):
        words = [f"/{name}/" for name in ("data", "home", "tmp")] + ["figma" + ".com"]
        for path in sorted((ROOT / "site").glob("*.*")):
            text = path.read_text(encoding="utf-8").lower()
            self.assertEqual([w for w in words if w in text], [], path.name)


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

    def expected(self):
        """The address that each record should have, worked out from the brief's table and not
        by the builder: (label on the page of identifiers, address)."""
        d = self.data
        out = [(r["id"], f"rules/{r['id']}.html") for r in d["families"]]
        out += [(r["id"], f"groups/{r['id']}.html") for r in d["groups"]]
        out += [(r["id"], f"judgments/{r['id']}.html") for r in d["judgments"]]
        out += [(r["id"], f"findings/{r['id']}.html") for r in d["findings"]]
        out += [("§" + r["id"], f"sections/{r['id']}.html") for r in d["sections"]]
        out += [(r["id"], f"rulings.html#{r['id']}") for r in d["rulings"]]
        out += [(r["id"], f"conventions.html#{r['id']}") for r in d["conventions"]]
        out += [(f"line {a['line']}", f"augments.html#line-{a['line']}") for a in d["augments"]]
        for r in d["definitions"] + d["declarations"]:
            file = r["file"][:-len(".lean")].replace("/", ".")
            out.append((r["id"], f"definitions/{file}.html#{r['id']}"))
        homes = {}
        for g in d["groups"]:
            homes.update((c, f"groups/{g['id']}.html") for c in g["clauses"])
        for f in d["families"]:
            homes.update((c, f"rules/{f['id']}.html") for c in f["clauses"])
        for j in d["judgments"]:
            homes.update((c, f"judgments/{j['id']}.html") for t in j["trees"]
                         for c in t["clauses"])
        self.assertEqual(set(homes), {c["id"] for c in d["clauses"]})
        return out + [(c, f"{page}#{c}") for c, page in homes.items()]

    def test_the_page_of_identifiers(self):
        text = self.files["identifiers.html"].decode().split("<main")[1].split("</main")[0]
        # In an address, the one character of an identifier that is not plain is a `?`. A
        # definition and its declaration are two links to one address.
        self.assertEqual(sorted(Page("<main" + text + "</main>").anchors), sorted(
            (address.replace("?", "%3F"), label) for label, address in self.expected()))

    def test_every_record_stands_at_its_address(self):
        places = {n: Page(b.decode()).places for n, b in self.files.items()
                  if n.endswith(".html")}
        for label, address in self.expected():
            page, _, anchor = address.partition("#")
            tag = ("tr" if page == "augments.html" else
                   "li" if page.split("/")[0] in ("rules", "groups", "judgments") else "section")
            if anchor:
                self.assertEqual(places[page].count((tag, anchor)), 1, address)
            else:
                heading = re.search("<h1>(.*?)</h1>", self.files[page].decode()).group(1)
                self.assertTrue(re.sub("<[^>]*>", "", heading).endswith(label), address)

    def test_the_index_of_the_rules_has_every_subject_and_every_family_once(self):
        d = self.data
        page = Page(self.files["rules/index.html"].decode())
        self.assertEqual([i for tag, i in page.places if tag == "h2"],
                         [s["id"] for s in d["subjects"]] + list(build.RULES_ANCHORS))
        # The families of a subject are the links of the list under its heading.
        lists = re.findall(r'<ul class="families">.*?</ul>\n</section>',
                           self.files["rules/index.html"].decode(), re.S)
        self.assertEqual([[address[:-len(".html")] for address, _ in Page(text[:-11]).anchors]
                          for text in lists], [s["families"] for s in d["subjects"]])
        self.assertEqual(sorted(name for s in d["subjects"] for name in s["families"]),
                         sorted(f["id"] for f in d["families"]))

    def test_the_fixed_pages_are_all_built(self):
        """The addresses that are no record's, from a list kept beside the builder: a change of
        the builder cannot drop one of them unnoticed, nor add a fixed page that is not listed."""
        listed = (ROOT / "site/fixed-pages.txt").read_text(encoding="utf-8").split()
        self.assertEqual(len(listed), len(set(listed)))
        self.assertEqual([name for name in listed if name not in self.files], [])
        kinds = [f"findings/{k}.html" for k in build.FINDING_KINDS]
        self.assertEqual(sorted(listed), sorted(
            build.FIXED_PAGES + kinds + [build.DATA_FILE, build.STYLESHEET, build.SCRIPT,
                                         build.SEARCH_FILE, build.MISSING, build.SITEMAP]))

    def test_the_notice_of_the_data_file_is_the_notice_file(self):
        self.assertEqual(self.data["notice"], {
            "file": "NOTICE.md", "text": (ROOT / "NOTICE.md").read_bytes().decode("utf-8")})

    def text_file(self):
        text = json.loads((ROOT / "site/text.json").read_text(encoding="utf-8"))
        return text, [s for value in text.values()
                      for s in ([value] if isinstance(value, str) else value)]

    def test_what_the_text_file_takes_from_the_readme_stands_there(self):
        """Word for word, whatever the lines of the README are: a change of the README cannot
        leave the site saying something else."""
        text, _ = self.text_file()
        readme = " ".join((ROOT / "README.md").read_text(encoding="utf-8").split())
        for name in ("ABOUT", "WHY"):
            self.assertIn(text[name], readme, name)

    def test_a_link_to_a_document_names_a_file_and_a_heading_that_are_there(self):
        """The builder never opens a document of the repository, so this test does: for each
        link of the text file, and for the two that the frame of every page has."""
        _, strings = self.text_file()
        links = [m.group(2) for s in strings for m in build.ANY_LINK.finditer(s)]
        self.assertIn("README.md#showing-it-wrong", links)
        for link in links + [build.STATUS_TARGET, build.LICENCE]:
            file, _, heading = link.partition("#")
            path = ROOT / ("docs/generated/codicil.json" if file == build.DATA_FILE else file)
            self.assertTrue(path.is_file(), link)
            if heading:
                titles = [line.lstrip("#").strip() for line in
                          path.read_text(encoding="utf-8").splitlines() if line.startswith("#")]
                self.assertIn(heading, [re.sub(r"[^\w\- ]", "", t.lower()).replace(" ", "-")
                                        for t in titles], link)

    def test_the_documents_that_every_page_or_the_first_links_to_are_in_the_repository(self):
        """The builder links to them at the built commit and never opens them: a document that
        is renamed or removed would leave a link to nothing."""
        for path, view in build.DOCUMENTS:
            target = ROOT / path
            self.assertTrue(target.is_dir() if view == "tree" else target.is_file(), path)
        for _, path in build.POLICIES:
            self.assertTrue((ROOT / path).is_file(), path)

    def test_every_string_of_the_text_file_is_on_the_site(self):
        _, strings = self.text_file()
        shown = "\n".join(html.unescape(re.sub(r"<[^>]*>", "", b.decode("utf-8")))
                          for name, b in sorted(self.files.items()) if name.endswith(".html"))
        index = html.unescape(self.files["index.html"].decode("utf-8"))
        search = self.files[build.SEARCH_FILE].decode("utf-8")
        for s in strings:
            words = build.plain(s, (), build.text_documents())
            self.assertTrue(words in shown or words in search or f'placeholder="{words}"' in index,
                            s)

    def test_the_font_files_and_their_licence(self):
        """Each file of the folder of fonts is in its manifest, with its size, its SHA-256 and
        where it comes from at a commit of the publisher's repository; each is in the output
        as it is, the licence among them; and the manifest is not."""
        folder = ROOT / "site/fonts"
        lines = (folder / "MANIFEST.tsv").read_text(encoding="utf-8").splitlines()
        rows = [line.split("\t") for line in lines[1:]]
        self.assertEqual(sorted(row[0] for row in rows),
                         sorted(p.name for p in folder.iterdir() if p.name != "MANIFEST.tsv"))
        for name, size, digest, source in rows:
            content = (folder / name).read_bytes()
            self.assertEqual((str(len(content)), hashlib.sha256(content).hexdigest()),
                             (size, digest), name)
            self.assertEqual(self.files["fonts/" + name], content)
            self.assertRegex(source, r"^https://github\.com/productiontype/Newsreader/blob/"
                             r"[0-9a-f]{40}/\S+$")
        self.assertIn(b"SIL OPEN FONT LICENSE Version 1.1", self.files["fonts/OFL.txt"])
        self.assertEqual(sorted(n for n in self.files if n.startswith("fonts/")),
                         sorted("fonts/" + row[0] for row in rows))

    def test_a_group_shows_all_its_clauses(self):
        for g in self.data["groups"]:
            places = Page(self.files[f"groups/{g['id']}.html"].decode()).places
            self.assertEqual([i for tag, i in places if tag == "li"], g["clauses"])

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
