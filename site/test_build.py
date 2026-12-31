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


class Page(HTMLParser):
    """A strict reading of a page: its tags close in order; its headings and its text."""

    VOID = {"meta", "link", "img", "source", "br"}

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
        self.assertEqual([i for tag, i in page.places if tag == "h2"], ["second", "first"])
        self.assertIn('<h2 id="second">Two <code>x</code></h2>', text)
        pages = [f"{name}.html" for name in ("c", "fam", "b", "a")]
        self.assertEqual([address for address, _ in page.anchors if address in pages], pages)
        first = text.index('<h2 id="first">')
        self.assertLess(text.index('href="fam.html"'), first)
        self.assertLess(first, text.index('href="b.html"'))
        self.assertIn(f"<p>{build.SUBJECTS_NOTE}</p>", text)

    def test_a_subject_without_a_family_is_shown_as_empty(self):
        self.data["subjects"].append({"id": "none", "title": "Nothing yet", "families": []})
        self.assertIn('<h2 id="none">Nothing yet</h2>\n<p>None.</p>',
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
        return re.search(r"</h1>\n<p>(.*?)</p>", page, re.S).group(1)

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
                            ("url(x.png)", "url"), ("URL( x )", "URL"), ("src(x)", "src"),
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
        files = self.changed("index.html", "<h2>Lists</h2>", "<h2>Lists</h2>")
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

    def test_script(self):
        files = self.changed("index.html", "<footer>", "<SCRIPT></SCRIPT><footer>")
        self.one(self.check(build.check_content, files), "content: index.html: contains a script")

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
            self.fails("link", "index.html: href='#nowhere' points to no id of index.html")

    def test_ids_are_checked(self):
        def change(files):
            files["index.html"] = files["index.html"].replace(b"<h2>", b'<h2 id="groups">', 1)
        with self.spoil(change):
            self.fails("address", "index.html: the id groups stands twice in the page")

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
        # Nothing else depends on the base address.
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
        copied = {"codicil.json", "site.css"} | {"assets/" + name for name in build.ASSETS}
        self.assertEqual({n for n in files if not n.endswith(".html")}, copied)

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
        rows, phrases = [], 0
        for name, content in sorted(self.builds().items()):
            if name.endswith(".html"):
                text = content.decode()
                phrases += text.count(self.RESTS) + text.count(self.MORE)
                rows += [(name, *row) for row in re.findall(
                    r'<tr><th scope="row"><a href="[^"]*">(F-[0-9]+)</a> ([^<]+)</th>', text)]
        self.assertEqual(phrases, len(rows), "a mark stands outside the row of a finding")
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
            tag = "tr" if page == "augments.html" else "section"
            if anchor:
                self.assertEqual(places[page].count((tag, anchor)), 1, address)
            else:
                heading = re.search("<h1>(.*?)</h1>", self.files[page].decode()).group(1)
                self.assertTrue(re.sub("<[^>]*>", "", heading).endswith(label), address)

    def test_the_index_of_the_rules_has_every_subject_and_every_family_once(self):
        d = self.data
        page = Page(self.files["rules/index.html"].decode())
        self.assertEqual([i for tag, i in page.places if tag == "h2"],
                         [s["id"] for s in d["subjects"]])
        pages = {f"{f['id']}.html" for f in d["families"]}
        self.assertEqual([address for address, _ in page.anchors if address in pages],
                         [f"{name}.html" for s in d["subjects"] for name in s["families"]])
        self.assertEqual(sorted(name for s in d["subjects"] for name in s["families"]),
                         sorted(f["id"] for f in d["families"]))

    def test_the_notice_of_the_data_file_is_the_notice_file(self):
        self.assertEqual(self.data["notice"], {
            "file": "NOTICE.md", "text": (ROOT / "NOTICE.md").read_bytes().decode("utf-8")})

    def test_a_group_shows_all_its_clauses(self):
        for g in self.data["groups"]:
            places = Page(self.files[f"groups/{g['id']}.html"].decode()).places
            self.assertEqual([i for tag, i in places if tag == "section"], g["clauses"])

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
