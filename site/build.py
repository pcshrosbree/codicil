#!/usr/bin/env python3
"""Build the documentation site of Codicil as static HTML.

    python3 site/build.py --data docs/generated/codicil.json --assets assets \\
        --notice NOTICE.md --out _site --commit SHA [--base-url URL]

The project data on the pages comes from the file given as --data and from nothing else.
Besides it, the builder reads the asset files that it copies and their manifest, the
stylesheet, the script and the text file beside this file, and the notice file. The text file,
text.json, holds every sentence of the pages that is not the data's. Standard library only; no
network.

The work goes in four steps:

1. read the data and check its shape, its strings and its references;
2. render every page in memory;
3. check the rendered output;
4. write it, and read the copied files back.

Nothing is written unless every check of steps 1 to 3 passes. The output folder must be missing
or empty: the builder deletes nothing, and replaces nothing. Each failure is printed on a
line beginning FAIL, with the name of the check. The exit status is 0 on success, 1 if a
check fails and 2 on a usage error.
"""

import argparse
import hashlib
import html
import json
import os
import posixpath
import re
import sys
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote, unquote

# ---------------------------------------------------------------------------
# Fixed text and constants. The builder states no fact about the project that is not in
# the data: what stands here is titles, headings and labels. Every whole sentence of the pages
# that is not the data's is in the text file, by a name of TEXT, but for the line on the status
# below, and "None." and "No note." under an empty list.

REPOSITORY = "https://github.com/pcshrosbree/codicil"
TITLE = "Codicil"
TAGLINE = "A formal reading of CIL verification"
STATUS = "Nothing here is yet a reference for any instruction."
STATUS_TARGET = "README.md#status-work-in-progress"

# Hand-written pages of the repository. They are linked at the built commit, never opened.
DOCUMENTS = [
    ("README.md", "blob"),
    ("docs/status.md", "blob"),
    ("CHARTER.md", "blob"),
    ("SOURCES.md", "blob"),
    ("RULINGS.md", "blob"),
    ("DIFFERENCES.md", "blob"),
    ("docs/process.md", "blob"),
    ("docs/rule-format.md", "blob"),
    ("docs/conventions.md", "blob"),
    ("docs/driver.md", "blob"),
    ("docs/differences/", "tree"),
    ("observations/README.md", "blob"),
]

NAVIGATION = [
    ("Home", "index.html", ""),
    ("Rules", "rules/index.html", ""),
    ("Judgments", "rules/index.html", "judgments"),
    ("Findings", "findings/index.html", ""),
    ("Rulings", "rulings.html", ""),
    ("Conventions", "conventions.html", ""),
    ("Definitions", "definitions/index.html", ""),
    ("Sections", "sections/index.html", ""),
    ("Augments", "augments.html", ""),
    ("Identifiers", "identifiers.html", ""),
]

LOGO = "logo/codicil-lockup-horizontal.svg"
LOGO_DARK = "logo/codicil-lockup-horizontal-dark.svg"
FAVICON_SVG = "icon/favicon.svg"
FAVICON = "icon/favicon.ico"
FAVICON_DARK = "icon/favicon-dark.ico"
TOUCH_ICON = "icon/apple-touch-icon-180.png"
PREVIEW = "social/codicil-docs-open-graph-1200x630.png"
ASSETS = [LOGO, LOGO_DARK, FAVICON_SVG, FAVICON, FAVICON_DARK, TOUCH_ICON]

STYLESHEET = "site.css"
DATA_FILE = "codicil.json"

# The codes of the data, with the label that each is shown as.
# Every code but the first is the work of one author, and the label says so: the generator's
# own text adds to each "It is not the product of two independent readings."
ONE_READING = "; not the product of two independent readings"
WRITTEN_BY = {
    "blind": "two blind authors, reconciled",
    "example": "one author, as an example of the format" + ONE_READING,
    "afterDecision": "one author, after a decision of the maintainer" + ONE_READING,
    "oneDraft": "one of the two blind authors" + ONE_READING,
    "joined": "one author, joining the two drafts" + ONE_READING,
    "thirdDraft": "one author so far; two blind authors are still to draft it",
}
FINDING_KINDS = {
    "conflict": "conflict",
    "ambiguous": "ambiguous",
    "silent": "silent",
    "failedLaw": "a law that does not hold",
}
# What a reading does, against the working choice: each code with the name of the sentence
# that says it, which is in the text file.
EFFECTS = {
    "acceptsMore": "EFFECT_ACCEPTS_MORE",
    "rejectsMore": "EFFECT_REJECTS_MORE",
    "verdictOnly": "EFFECT_VERDICT_ONLY",
    "notEstablished": "EFFECT_NOT_ESTABLISHED",
}
# What `couldReject` means on the page of a rule or of a judgment that cites the finding. The
# generator's page of findings does not show the flag, and neither does a finding's page here.
ACCEPTANCE_RESTS = "an acceptance rests on it"
WOULD_REJECT = "a reading of it would reject more"
VERDICTS = {"invalid": "invalid", "unverifiable": "unverifiable"}
LINES = {"test": "test", "bind": "bind", "note": "note", "done": "done"}


# ---------------------------------------------------------------------------
# Failures

class UsageError(Exception):
    """The command line, or a file that it names, cannot be used."""


class Stop(Exception):
    """Go no further: the failures so far make the next step meaningless."""


class Failures:
    """The failures found, in the order found, each once."""

    def __init__(self):
        self.lines = []

    def add(self, check, message):
        line = f"FAIL {check}: {message}"
        if line not in self.lines:
            self.lines.append(line)

    def stop_if_any(self):
        if self.lines:
            raise Stop()


# ---------------------------------------------------------------------------
# The shape of the data

class Opt:
    """A value that may be null."""

    def __init__(self, inner):
        self.inner = inner


class Codes:
    """One of a known set of codes."""

    def __init__(self, known):
        self.known = known


class Variant:
    """An object whose fields depend on its own content."""

    def __init__(self, choose):
        self.choose = choose


PLACES = {
    "standard": {"kind": str, "cite": str, "section": str, "locator": str},
    "augment": {"kind": str, "cite": str, "section": str, "area": str, "heading": str},
    "augmentHeading": {"kind": str, "cite": str, "area": str, "heading": str},
}
PLACE = Variant(lambda v: PLACES.get(v.get("kind")) if isinstance(v.get("kind"), str) else None)

CLAUSE = {
    "id": str, "kind": str, "line": Codes(LINES), "text": str, "lean": str, "basis": str,
    "leftOut": Opt(str), "needs": [str],
    "sources": [Variant(lambda v: {"finding": str} if "finding" in v else {"place": PLACE})],
}
CLAUSES = {
    "requires": {**CLAUSE, "verdict": Codes(VERDICTS)},
    "defines": CLAUSE,
    "allows": CLAUSE,
}

SCHEMA = {
    "families": [{
        "id": str, "forms": [str], "parameters": str, "describedIn": PLACE,
        "writtenBy": Codes(WRITTEN_BY), "clauses": [str], "findings": [str],
        "openPoints": [str], "crossVerdict": [{"clause": str, "needs": str}],
        "crossVerdictReason": Opt(str), "rule": {"id": str, "lean": str},
    }],
    "groups": [{"id": str, "what": str, "clauses": [str]}],
    "judgments": [{
        "id": str, "what": str, "writtenBy": Codes(WRITTEN_BY), "findings": [str],
        "notCited": [str], "definitions": [str],
        "trees": [{"id": str, "site": str, "about": str, "lean": str, "clauses": [str]}],
    }],
    "clauses": [Variant(
        lambda v: CLAUSES.get(v.get("kind")) if isinstance(v.get("kind"), str) else None)],
    "findings": [{
        "id": str, "number": int, "kind": Codes(FINDING_KINDS), "summary": str,
        "workingChoice": str, "convention": Opt(str), "ruling": Opt(str),
        "pending": Opt(str), "couldReject": bool, "clauses": [str], "about": [PLACE],
        "readings": [{"reading": str, "effect": Codes(EFFECTS)}],
    }],
    "rulings": [{
        "id": str, "finding": str, "date": str, "chosen": str, "basis": str,
        "observation": Opt(str), "note": str,
    }],
    "conventions": [{"id": str, "statement": str, "restsOn": [PLACE]}],
    "definitions": [{
        "id": str, "file": str, "defines": str, "writtenBy": Codes(WRITTEN_BY),
        "cites": [PLACE], "findings": [str], "others": [str],
        "onFail": Opt(Codes(VERDICTS)), "leftOut": Opt(str), "lean": str,
    }],
    "declarations": [{
        "id": str, "file": str, "first": int, "last": int, "lean": str, "usedBy": [str],
    }],
    "sections": [{
        "id": str, "citedBy": [str], "augments": [int],
        "notes": [{"by": str, "line": int, "reason": str}],
    }],
    "augments": [{
        "line": int, "area": str, "heading": str, "amends": [str], "note": str,
        "misprints": [{"printed": str, "section": str, "finding": Opt(str)}],
    }],
    "subjects": [{"id": str, "title": str, "families": [str]}],
    "notice": {"file": str, "text": str},
}

# The top-level values that are lists of records. `notice` is the one that is not: an object.
COLLECTIONS = [name for name, spec in SCHEMA.items() if isinstance(spec, list)]
# The file that the data's notice names, and the one string besides the Lean text that is not
# checked as a string of the data: it is the text of that file, with its lines and its marks.
NOTICE_FILE = "NOTICE.md"
VERBATIM = ("notice", "text")


def check_shape(value, spec, where, failures):
    """Fail on a missing field, an unknown field, or a value of another type."""
    name = where or "the data file"
    if isinstance(spec, Opt):
        if value is not None:
            check_shape(value, spec.inner, where, failures)
    elif isinstance(spec, Codes):
        if not isinstance(value, str) or value not in spec.known:
            failures.add("data", f"{where}: {value!r} is not one of {', '.join(spec.known)}")
    elif isinstance(spec, Variant):
        chosen = spec.choose(value) if isinstance(value, dict) else None
        if chosen is None:
            failures.add("data", f"{where}: not an object of a known kind")
        else:
            check_shape(value, chosen, where, failures)
    elif isinstance(spec, list):
        if not isinstance(value, list):
            failures.add("data", f"{where}: expected a list")
            return
        for i, item in enumerate(value):
            check_shape(item, spec[0], f"{where}[{i}]", failures)
    elif isinstance(spec, dict):
        if not isinstance(value, dict):
            failures.add("data", f"{name}: expected an object")
            return
        for key in spec:
            if key not in value:
                failures.add("data", f"{name}: the field {key!r} is missing")
        for key, item in value.items():
            if key not in spec:
                failures.add("data", f"{name}: the field {key!r} is not known to the builder")
            else:
                check_shape(item, spec[key], f"{where}.{key}" if where else key, failures)
    elif type(value) is not spec:
        failures.add("data", f"{where}: expected {spec.__name__}, found {type(value).__name__}")


# ---------------------------------------------------------------------------
# The markup of the data's strings

SPAN = re.compile(r"`([^`]+)`")
ANY_LINK = re.compile(r"\[([^\]]*)\]\(([^)]*)\)")
RULE_LINK = re.compile(r"\.\./rules/([A-Za-z0-9._-]+)\.md")
# In the text file only: a file by its path, and a heading of it.
DOCUMENT_LINK = re.compile(r"([A-Za-z0-9._/-]+)(?:#[a-z0-9-]+)?")
BREAKS = re.compile("[\n\r\v\f\x85\u2028\u2029]")


class MarkupError(Exception):
    pass


def spans(text, families, documents=()):
    """Split a string into ("text", s), ("code", s) and ("rule", label, family). A string of
    the text file is given `documents`, the files that a link of it may name, and may hold
    ("document", label, address) too; a string of the data is given none."""
    if BREAKS.search(text):
        raise MarkupError("line break outside a lean field")
    out = []

    def words(part):
        if "](" in part:
            raise MarkupError("unknown link")
        out.append(("text", part))

    def plain(part):
        if "`" in part:
            raise MarkupError("unmatched backtick")
        at = 0
        for m in ANY_LINK.finditer(part):
            rule = RULE_LINK.fullmatch(m.group(2))
            document = DOCUMENT_LINK.fullmatch(m.group(2))
            if rule and rule.group(1) in families:
                found = ("rule", m.group(1), rule.group(1))
            elif document and document.group(1) in documents:
                found = ("document", m.group(1), m.group(2))
            else:
                raise MarkupError(f"unknown link {m.group(0)}")
            if not m.group(1).strip():
                raise MarkupError(f"link with an empty label {m.group(0)}")
            words(part[at:m.start()])
            out.append(found)
            at = m.end()
        words(part[at:])

    at = 0
    for m in SPAN.finditer(text):
        plain(text[at:m.start()])
        out.append(("code", m.group(1)))
        at = m.end()
    plain(text[at:])
    return [s for s in out if s[1]]


# Half of a surrogate pair. JSON can write one by itself, as `\ud800`, and Python reads it;
# no file in UTF-8 can hold it, so no page could be written.
SURROGATE = re.compile(r"[\ud800-\udfff]")


def lone_surrogates(value, where=""):
    """The place of every string of a value read from JSON, at any depth and in any field,
    that holds half of a surrogate pair."""
    if isinstance(value, dict):
        for key, item in value.items():
            yield from lone_surrogates(item, f"{where}.{key}" if where else key)
    elif isinstance(value, list):
        for i, item in enumerate(value):
            name = item.get("id", i) if isinstance(item, dict) else i
            yield from lone_surrogates(item, f"{where}[{name}]")
    elif isinstance(value, str) and SURROGATE.search(value):
        yield where


def strings(value, where=""):
    """Every string of the data that is not in a `lean` field, with its place. The text of the
    notice, the field `text` of the top-level `notice`, is left out as well, and no other field
    of that name is."""
    if isinstance(value, dict):
        for key, item in value.items():
            if key != "lean" and (where, key) != VERBATIM:
                yield from strings(item, f"{where}.{key}" if where else key)
    elif isinstance(value, list):
        for i, item in enumerate(value):
            name = item.get("id", i) if isinstance(item, dict) else i
            yield from strings(item, f"{where}[{name}]")
    elif isinstance(value, str):
        yield where, value


def check_markup(data, failures):
    families = {f["id"] for f in data["families"]}
    for where, text in strings(data):
        try:
            spans(text, families)
        except MarkupError as e:
            failures.add("markup", f"{where}: {e}")
    # A heading of the augments document is shown as a link: it needs words, and holds no link.
    for a in data["augments"]:
        if not a["heading"].replace("`", "").strip():
            failures.add("markup", f"the heading on line {a['line']} of the augments document "
                         "is blank")
        if ANY_LINK.search(SPAN.sub("", a["heading"])):
            failures.add("markup", f"the heading on line {a['line']} of the augments document "
                         "holds a link, and is itself shown as a link")


# ---------------------------------------------------------------------------
# The text file: the sentences of the pages that are not the data's

TEXT_FILE = "text.json"
# Each text by its name, with the number of its strings: one is a string, more are a list of
# that many. The notes and the parts of the chart are pairs: the words that are set in bold,
# with their own stop, and then the rest.
TEXT = {
    "ABOUT": 1, "WHY": 1, "JUMP": 1, "NOTHING_FOUND": 1, "READING": 1, "NOTES": 12,
    "CHART_INTRO": 1, "CHART": 10, "CHECK": 1, "REPORT": 1, "DATA_NOTE": 1, "SUBJECTS_NOTE": 1,
    "CLAUSES_NOTE": 1, "LEAN_NOTE": 1, "FINDINGS_NOTE": 1, "MISSING": 1, "BUILT_FROM": 1,
    "EFFECT_ACCEPTS_MORE": 1, "EFFECT_REJECTS_MORE": 1, "EFFECT_VERDICT_ONLY": 1,
    "EFFECT_NOT_ESTABLISHED": 1,
}
# The texts that are shown where no mark can be: in an attribute, and by the script.
UNMARKED = ("JUMP", "NOTHING_FOUND")


def text_documents():
    """What a link of the text file may name: the data file, which is linked as a file of the
    site, or a document of the repository, which is linked at the built commit."""
    return {DATA_FILE} | {path for path, view in DOCUMENTS if view == "blob"}


def check_text(raw, failures):
    """The text file is an object that has every name of TEXT and no other, each once. Each
    text is a string, or a list of as many strings as TEXT says; no string is blank; each has
    the markup of the data's strings, and a link of it names what `text_documents` allows.
    Returns the texts."""
    def once(pairs):
        names = [name for name, _ in pairs]
        for name in names:
            if names.count(name) > 1:
                failures.add("text", f"{name} stands more than once")
        return dict(pairs)

    try:
        text = json.loads(raw.decode("utf-8"), object_pairs_hook=once)
    except ValueError as e:
        failures.add("text", f"not a JSON file in UTF-8: {e}")
        return {}
    if not isinstance(text, dict):
        failures.add("text", "not an object")
        return {}
    for name in text:
        if name not in TEXT:
            failures.add("text", f"{name} is not a text that the pages show")
    for name, count in TEXT.items():
        if name not in text:
            failures.add("text", f"{name} is missing")
            continue
        given = [text[name]] if count == 1 else text[name]
        if (not isinstance(given, list) or len(given) != count
                or not all(isinstance(s, str) for s in given)):
            failures.add("text", f"{name} is not "
                         + ("a string" if count == 1 else f"a list of {count} strings"))
            continue
        for s in given:
            if SURROGATE.search(s):
                failures.add("text", f"{name} has half of a surrogate pair")
                continue
            if BREAKS.search(s):
                failures.add("text", f"{name} has a line break")
                continue
            try:
                parts = spans(s, (), text_documents())
            except MarkupError as e:
                failures.add("text", f"{name}: {e}")
                continue
            if not s.strip():
                failures.add("text", f"{name} has a blank string")
            if name in UNMARKED and any(part[0] != "text" for part in parts):
                failures.add("text", f"{name} is shown where no mark can be, and has a code "
                             "span or a link")
    return text


# ---------------------------------------------------------------------------
# References between records

SECTION = re.compile(r"[IVX]+(\.[0-9]+)*")
LEAN_NAME = re.compile(r"Codicil(\.[^\s.]+)+")

# Fields whose references may go outside the data, with the form that such a reference has.
# The standard has more sections, and the library more declarations, than the data records.
OUTSIDE = {
    "augments.amends": SECTION,
    "augments.misprints.section": SECTION,
    "findings.about.section": SECTION,
    "definitions.others": LEAN_NAME,
}

USERS = ("families", "groups", "judgments")
CITERS = USERS + ("definitions",)


def places(data):
    """Every citation of the data: the field, the record and the place."""
    for f in data["families"]:
        yield "families.describedIn", f["id"], f["describedIn"]
    for c in data["clauses"]:
        for s in c["sources"]:
            if "place" in s:
                yield "clauses.sources", c["id"], s["place"]
    for f in data["findings"]:
        for p in f["about"]:
            yield "findings.about", f["id"], p
    for c in data["conventions"]:
        for p in c["restsOn"]:
            yield "conventions.restsOn", c["id"], p
    for d in data["definitions"]:
        for p in d["cites"]:
            yield "definitions.cites", d["id"], p


def references(data):
    """Every reference of the data: the field, the record it stands in, the collections
    that it may refer to, and what it names."""
    for f in data["families"]:
        for x in f["clauses"]:
            yield "families.clauses", f["id"], ("clauses",), x
        for x in f["findings"]:
            yield "families.findings", f["id"], ("findings",), x
        for x in f["crossVerdict"]:
            yield "families.crossVerdict", f["id"], ("clauses",), x["clause"]
            yield "families.crossVerdict", f["id"], ("clauses",), x["needs"]
    for g in data["groups"]:
        for x in g["clauses"]:
            yield "groups.clauses", g["id"], ("clauses",), x
    for j in data["judgments"]:
        for x in j["findings"]:
            yield "judgments.findings", j["id"], ("findings",), x
        for x in j["notCited"]:
            yield "judgments.notCited", j["id"], ("findings",), x
        for x in j["definitions"]:
            yield "judgments.definitions", j["id"], ("definitions",), x
        for t in j["trees"]:
            for x in t["clauses"]:
                yield "judgments.trees.clauses", j["id"], ("clauses",), x
    for c in data["clauses"]:
        for x in c["needs"]:
            yield "clauses.needs", c["id"], ("clauses",), x
        for s in c["sources"]:
            if "finding" in s:
                yield "clauses.sources.finding", c["id"], ("findings",), s["finding"]
    for f in data["findings"]:
        for x in f["clauses"]:
            yield "findings.clauses", f["id"], ("clauses",), x
        if f["convention"] is not None:
            yield "findings.convention", f["id"], ("conventions",), f["convention"]
        if f["ruling"] is not None:
            yield "findings.ruling", f["id"], ("rulings",), f["ruling"]
    for r in data["rulings"]:
        yield "rulings.finding", r["id"], ("findings",), r["finding"]
    for d in data["definitions"]:
        for x in d["findings"]:
            yield "definitions.findings", d["id"], ("findings",), x
        for x in d["others"]:
            yield "definitions.others", d["id"], ("definitions", "declarations"), x
    for d in data["declarations"]:
        for x in d["usedBy"]:
            yield "declarations.usedBy", d["id"], USERS, x
    for s in data["sections"]:
        for x in s["citedBy"]:
            yield "sections.citedBy", s["id"], CITERS, x
        for n in s["notes"]:
            yield "sections.notes.by", s["id"], CITERS, n["by"]
        for x in s["augments"]:
            yield "sections.augments", s["id"], ("augments",), x
    for s in data["subjects"]:
        for x in s["families"]:
            yield "subjects.families", s["id"], ("families",), x
    for a in data["augments"]:
        for x in a["amends"]:
            yield "augments.amends", a["line"], ("sections",), x
        for m in a["misprints"]:
            yield "augments.misprints.section", a["line"], ("sections",), m["section"]
            if m["finding"] is not None:
                yield "augments.misprints.finding", a["line"], ("findings",), m["finding"]
    for field, record, p in places(data):
        if "section" in p:
            yield field + ".section", record, ("sections",), p["section"]
        if "heading" in p:
            yield field + ".heading", record, ("headings",), (p["area"], p["heading"])


def known_names(data):
    names = {k: {r["id"] for r in data[k]} for k in COLLECTIONS if k != "augments"}
    names["augments"] = {a["line"] for a in data["augments"]}
    names["headings"] = {(a["area"], a["heading"]) for a in data["augments"]}
    return names


def check_references(data, failures):
    """Fail on a reference that resolves to nothing. Return, for each field that may refer
    outside the data, how many of its references do."""
    names = known_names(data)
    outside = dict.fromkeys(OUTSIDE, 0)
    for field, record, kinds, target in references(data):
        if any(target in names[k] for k in kinds):
            continue
        if field in OUTSIDE and OUTSIDE[field].fullmatch(target):
            outside[field] += 1
            continue
        failures.add("reference", f"{field} of {record}: {target!r} names nothing in the data")
    for s in data["sections"]:
        for n in s["notes"]:
            if n["line"] not in s["augments"]:
                failures.add("reference", f"sections.notes of {s['id']}: line {n['line']} is not "
                             "among the section's headings, so its note would be on no page")
    for field, record, p in places(data):
        if p["cite"] != cite_of(p):
            failures.add("data", f"{field} of {record}: the citation {p['cite']!r} does not "
                         "agree with its fields")
    check_subjects(data, failures)
    return outside


def check_subjects(data, failures):
    """Every family is in exactly one subject, once: the index of the rules is made from the
    subjects, and a family that is in none would be on no index."""
    subject = {}
    for s in data["subjects"]:
        for x in s["families"]:
            if x in subject:
                failures.add("reference", f"subjects.families of {s['id']}: the family {x!r} "
                             + ("stands twice" if subject[x] == s["id"]
                                else f"is in the subject {subject[x]} too"))
            subject.setdefault(x, s["id"])
    for f in data["families"]:
        if f["id"] not in subject:
            failures.add("reference", f"subjects: the family {f['id']!r} is in no subject")


def check_notice_of_data(data, notice, failures):
    """The notice that travels in the data file is the notice file, character for character."""
    if data["notice"]["file"] != NOTICE_FILE:
        failures.add("notice", f"the data file names its notice {data['notice']['file']!r}, "
                     f"not {NOTICE_FILE!r}")
    if data["notice"]["text"] != notice:
        failures.add("notice", "the notice in the data file is not the text of the notice file, "
                     "character for character")


def cite_of(p):
    """The citation in words, from the fields of a place."""
    if p["kind"] == "standard":
        return f"§{p['section']}, {p['locator']}"
    words = f"Augments, {p['area']}, “{p['heading']}”"
    return words + f", amending §{p['section']}" if p["kind"] == "augment" else words


# ---------------------------------------------------------------------------
# Addresses

# What an `id` may be: not empty, and without white space or control characters.
ANCHOR = re.compile(r"[^\s\x00-\x1f\x7f-\x9f]+")
PAGE_NAME = re.compile(r"[A-Za-z0-9_-][A-Za-z0-9._-]*")
LEAN_FILE = re.compile(r"([A-Za-z0-9_-]+/)*[A-Za-z0-9_-]+\.lean")
FIXED_PAGES = [
    "index.html", "rules/index.html", "findings/index.html", "rulings.html",
    "conventions.html", "definitions/index.html", "sections/index.html", "augments.html",
    "identifiers.html", "notice.html",
]
# Made only when the site's address is given. The page for a missing address is served by the
# host at any address that the site does not have; the sitemap lists the pages for a search
# engine.
MISSING = "404.html"
SITEMAP = "sitemap.xml"


def definition_page(file):
    return "definitions/" + file.removesuffix(".lean").replace("/", ".") + ".html"


def tree_anchor(site):
    return f"tree-{site}" if site else ""


def assign_addresses(data, failures):
    """Give every record its address, (page, fragment). Two records never share one, but for
    a definition and the declaration of the same Lean name in the same file: they are two
    records of one thing, and are shown as one entry."""
    pages = {}      # the page's address in small letters -> what it is for
    owners = {}     # (page, fragment) -> what stands there
    address = {}    # (collection, identifier) -> (page, fragment)

    def page(path, what):
        # Small letters: some file systems do not tell `A.html` from `a.html`.
        key = path.lower()
        if key in pages:
            failures.add("address", f"{what} and {pages[key]} both have the page {path}")
        pages[key] = what

    def entry(kind, name, path, fragment=None):
        what = f"{kind} {name}"
        if fragment is not None and not ANCHOR.fullmatch(fragment):
            failures.add("address", f"{what}: the identifier cannot be an anchor")
            return
        fragment = fragment or ""
        if (kind, name) in address:
            failures.add("address", f"{what}: two records have this identifier")
        elif (path, fragment) in owners:
            failures.add("address", f"{what} and {owners[path, fragment]} both have the "
                         f"address {path}#{fragment}")
        owners[path, fragment] = what
        address[kind, name] = (path, fragment)

    def own_page(kind, name, folder):
        if not PAGE_NAME.fullmatch(name):
            failures.add("address", f"{kind} {name}: the identifier cannot be a file name")
        path = f"{folder}/{name}.html"
        page(path, f"{kind} {name}")
        entry(kind, name, path)

    for path in FIXED_PAGES:
        page(path, "a fixed page")
    for kind in FINDING_KINDS:
        page(f"findings/{kind}.html", f"the list of findings of the kind {kind}")
    for f in data["families"]:
        own_page("families", f["id"], "rules")
    # A subject has no page of its own: it is a heading of the index of the rules, and may not
    # take the place of one of that page's own headings.
    for anchor in RULES_ANCHORS:
        owners["rules/index.html", anchor] = "a heading of the index of the rules"
    for s in data["subjects"]:
        entry("subjects", s["id"], "rules/index.html", s["id"])
    for g in data["groups"]:
        own_page("groups", g["id"], "groups")
    for j in data["judgments"]:
        own_page("judgments", j["id"], "judgments")
        for t in j["trees"]:
            entry("trees", f"{j['id']} {t['site']}", f"judgments/{j['id']}.html",
                  tree_anchor(t["site"]))
    for f in data["findings"]:
        own_page("findings", f["id"], "findings")
    for s in data["sections"]:
        own_page("sections", s["id"], "sections")
    for r in data["rulings"]:
        entry("rulings", r["id"], "rulings.html", r["id"])
    for c in data["conventions"]:
        entry("conventions", c["id"], "conventions.html", c["id"])
    for a in data["augments"]:
        entry("augments", a["line"], "augments.html", f"line-{a['line']}")
    # A citation names a heading by its area and its words.
    lines = {}
    for a in data["augments"]:
        first = lines.setdefault((a["area"], a["heading"]), a["line"])
        if first != a["line"]:
            failures.add("address", f"the headings on lines {first} and {a['line']} of the "
                         "augments document have the same area and words")

    files = []
    for record in data["definitions"] + data["declarations"]:
        file = record["file"]
        if file not in files:
            files.append(file)
            if not LEAN_FILE.fullmatch(file):
                failures.add("address", f"{file}: not the address of a Lean file")
            page(definition_page(file), f"the definitions of {file}")
    for d in data["definitions"]:
        entry("definitions", d["id"], definition_page(d["file"]), d["id"])
    for d in data["declarations"]:
        where = (definition_page(d["file"]), d["id"])
        if address.get(("definitions", d["id"])) == where \
                and ("declarations", d["id"]) not in address:
            address["declarations", d["id"]] = where
        else:
            entry("declarations", d["id"], *where)

    # A clause stands on the page of its family or its judgment. A group may show clauses
    # that a family has; a clause that only a group has stands on the group's page.
    homes = {}
    for f in data["families"]:
        for c in f["clauses"]:
            homes.setdefault(c, []).append(f"rules/{f['id']}.html")
    for j in data["judgments"]:
        for t in j["trees"]:
            for c in t["clauses"]:
                homes.setdefault(c, []).append(f"judgments/{j['id']}.html")
    owned = set(homes)
    for g in data["groups"]:
        for c in g["clauses"]:
            if c not in owned:
                homes.setdefault(c, []).append(f"groups/{g['id']}.html")
    for c in data["clauses"]:
        home = homes.get(c["id"], [])
        if not home:
            failures.add("address", f"clauses {c['id']}: on no page")
            continue
        if len(home) > 1:
            failures.add("address", f"clauses {c['id']}: more than one address, "
                         + " and ".join(home))
        entry("clauses", c["id"], home[0], c["id"])

    # Some fields name a family, a group, a judgment or a definition without saying which.
    seen = {}
    for kind in CITERS:
        for record in data[kind]:
            other = seen.setdefault(record["id"], kind)
            if other != kind:
                failures.add("address", f"{record['id']}: names a record of {other} and one "
                             f"of {kind}")
    return address


# ---------------------------------------------------------------------------
# Order

def natural(name):
    """A sort key that compares the numbers in an identifier as numbers."""
    return [(0, int(part), "") if part.isdigit() else (1, 0, part)
            for part in re.split(r"([0-9]+)", name) if part]


def section_order(name):
    """A sort key for sections: partition, then each number of the section."""
    return [(0, int(part), "") if part.isdigit() else (1, 0, part) for part in name.split(".")]


# ---------------------------------------------------------------------------
# Rendering

def esc(text):
    return html.escape(str(text), quote=True)


def code(text):
    return f"<code>{esc(text)}</code>"


def lean(text):
    return f'<pre tabindex="0"><code>{esc(text)}</code></pre>\n'


def table(label, heads, rows, ids=None):
    """A table in a box of its own, which scrolls if the table is wide. The first cell of a
    row is the head of the row."""
    if not rows:
        return "<p>None.</p>\n"
    out = [f'<div class="scroll" role="region" tabindex="0" aria-label="{esc(label)}">\n<table>\n'
           "<thead><tr>"]
    out += [f'<th scope="col">{esc(h)}</th>' for h in heads]
    out.append("</tr></thead>\n<tbody>\n")
    for i, row in enumerate(rows):
        at = f' id="{esc(ids[i])}"' if ids else ""
        out.append(f'<tr{at}><th scope="row">{row[0]}</th>')
        out += [f"<td>{cell}</td>" for cell in row[1:]]
        out.append("</tr>\n")
    out.append("</tbody>\n</table>\n</div>\n")
    return "".join(out)


def facts(pairs):
    """A list of names and values."""
    return ("<dl>\n" + "".join(f"<dt>{esc(k)}</dt><dd>{v}</dd>\n" for k, v in pairs) + "</dl>\n")


def bullets(items):
    items = list(items)
    if not items:
        return "<p>None.</p>\n"
    return "<ul>\n" + "".join(f"<li>{x}</li>\n" for x in items) + "</ul>\n"


def relative(page, target, fragment=""):
    """The address of a page (and a place on it), as a link on the page `page`."""
    path = "" if target == page else posixpath.relpath(target, posixpath.dirname(page) or ".")
    return path + ("#" + quote(fragment, safe="") if fragment else "" if path
                   else posixpath.basename(page))


STATUS_LABEL = "Work in progress."
LICENCE = "README.md#licence"
POLICIES = [("Contributing", "CONTRIBUTING.md"), ("Security", "SECURITY.md"),
            ("Code of conduct", "CODE_OF_CONDUCT.md")]
SCRIPT = "site.js"
SEARCH_FILE = "search-index.js"
SEARCH_NAME = "CODICIL_SEARCH"
# The entry of the navigation that the pages of a folder belong to.
NAV_OF = {
    "rules": ("rules/index.html", ""), "groups": ("rules/index.html", ""),
    "judgments": ("rules/index.html", "judgments"), "findings": ("findings/index.html", ""),
    "sections": ("sections/index.html", ""), "definitions": ("definitions/index.html", ""),
}
# The places of the index of the rules that no subject may take.
RULES_ANCHORS = ("groups", "judgments")
# In plain words of the data: a quotation mark, or what may name a finding or a section.
# A quotation mark is a double mark, an opening single mark, or another single mark that does
# not stand between two word characters: there it is taken for an apostrophe.
MARKS = "\"“”'‘’"
MARK = r"[\"“”‘]|(?<!\w)['’]|['’](?!\w)"
MARK_KINDS = {'"': "straight double", "“": "curly double", "”": "curly double",
              "'": "straight single", "‘": "curly single", "’": "curly single"}
PROSE_TOKEN = re.compile(MARK + r"|(?<![\w-])F-[0-9]+(?![\w-])|§[IVX]+(?:\.[0-9]+)*(?!\w)")


def marks_pair(texts):
    """Whether the quotations of a string can be told from the rest of it, given its plain
    words span by span. Where they cannot, nothing in the string counts as outside a quotation,
    and nothing in it is linked.

    They can be told if the quotation marks are all of one kind and pair. Straight double marks
    pair if their number is even. Curly marks, double or single, pair if each opening mark is
    closed before the next opens: a quotation inside a quotation is not followed. **A straight
    single mark that counts is never followed:** it may open a quotation, close one or end a
    possessive (`the authors' drafts`), and no count of such marks can tell which, so a string
    that has one links nothing.

    A single mark between two word characters is taken for an apostrophe and does not count;
    digits and the underscore are word characters, since the possessive of an identifier has
    that form (`F-268's`). An opening curly mark is never an apostrophe, and always counts."""
    found = [mark for text in texts for mark in re.findall(MARK, text)]
    kinds = {MARK_KINDS[mark] for mark in found}
    if len(kinds) > 1:
        return False
    if kinds == {"straight double"}:
        return len(found) % 2 == 0
    # No mark, or curly marks, which say which of them opens. A straight single mark is not one
    # of them, so a string with such a mark ends here, and is refused.
    return re.fullmatch("(?:[“‘][”’])*", "".join(found)) is not None


# In a citation, as HTML: the words between quotation marks.
QUOTED = re.compile(r"“[^”]*”|&quot;.*?&quot;")
# What a clause rests on, as the class of its badge. The words shown are the data's.
BASES = {"the text": "text", "a working choice under an open finding": "choice"}
# The kinds of clause, in the order of a tally, with the words for a count and for a filter.
TALLY = [("invalid", "invalid if it fails"), ("unverifiable", "unverifiable if it fails"),
         ("allows", "record what is accepted"), ("defines", "define the result")]
FILTER_WORDS = {"invalid": "invalid if it fails", "unverifiable": "unverifiable if it fails",
                "allows": "records what is accepted", "defines": "defines the result"}
SHORT_EFFECTS = {"acceptsMore": "accepts more", "rejectsMore": "rejects more",
                 "verdictOnly": "changes only the verdict",
                 "notEstablished": "effect not established"}
# The kinds of entry of the search file, in the order of their weight, and the fields of the
# data that an entry may show: an identifier or a form as its name, and one of these beside it.
SEARCH_KINDS = ["Instruction", "Rule", "Judgment", "Shared clauses", "Finding", "Ruling",
                "Convention", "Section", "Clause", "Definition", "Declaration", "Augments"]


def short(name, prefix):
    """The name of a clause without the name of its rule."""
    return name[len(prefix) + 1:] if name.startswith(prefix + ".") else name


def plain(text, families=(), documents=()):
    """A string without its marks, from the same spans as the renderer takes: its words, the
    text of each code span whatever that holds, and of a link its label. No word changes."""
    return "".join(span[1] for span in spans(text, families, documents))


class Site:
    """The pages, from the data. Everything here assumes that the data has been checked."""

    def __init__(self, data, address, commit, base_url, notice, text):
        self.data = data
        self.address = address
        self.commit = commit
        self.base_url = base_url
        self.notice = notice
        self.fixed = text   # the texts of the text file, by name
        self.families = {f["id"] for f in data["families"]}
        self.clauses = {c["id"]: c for c in data["clauses"]}
        self.findings = {f["id"]: f for f in data["findings"]}
        self.headings = {(a["area"], a["heading"]): a["line"] for a in data["augments"]}
        self.by_line = {a["line"]: a for a in data["augments"]}
        self.sorted_findings = sorted(data["findings"], key=lambda f: natural(f["id"]))
        self.sorted_sections = sorted(data["sections"], key=lambda s: section_order(s["id"]))
        self.kinds = [k for k in FINDING_KINDS if any(f["kind"] == k for f in data["findings"])]
        self.files = []
        for record in data["definitions"] + data["declarations"]:
            if record["file"] not in self.files:
                self.files.append(record["file"])
        self.page = ""      # the page being rendered; links are relative to it
        self.here = set()   # the clauses shown on that page
        self.own = None     # the finding that the page is the page of, which it does not link to
        self.shared = {c: g["id"] for g in data["groups"] for c in g["clauses"]}
        self.pages = {}

    # Links

    def repo(self, path, view="blob"):
        path, _, fragment = path.partition("#")
        return (f"{REPOSITORY}/{view}/{self.commit}/{quote(path)}"
                + (f"#{fragment}" if fragment else ""))

    def to(self, label, target, fragment=""):
        """A link whose label is HTML already."""
        return f'<a href="{esc(relative(self.page, target, fragment))}">{label}</a>'

    def ref(self, kind, name, label=None):
        if label is None:
            label = f"§{esc(name)}" if kind == "sections" else esc(name)
            if kind in ("clauses", "definitions", "declarations", "families", "groups",
                        "judgments"):
                label = f"<code>{label}</code>"
        if kind == "clauses" and name in self.here:
            return self.to(label, self.page, name)
        return self.to(label, *self.address[kind, name])

    def any_ref(self, name, kinds):
        """A link to the record of that name in one of the collections, or the name alone if
        none has it (a reference outside the data)."""
        for kind in kinds:
            if (kind, name) in self.address:
                return self.ref(kind, name)
        return f"§{esc(name)}" if kinds == ("sections",) else code(name)

    def section(self, name):
        return self.any_ref(name, ("sections",))

    def text(self, value):
        """A string of the data: escaped, with its code spans and the one kind of link."""
        out = []
        for span in spans(value, self.families):
            if span[0] == "code":
                out.append(code(span[1]))
            elif span[0] == "rule":
                out.append(self.ref("families", span[2], esc(span[1])))
            else:
                out.append(esc(span[1]))
        return "".join(out)

    def say(self, name, at=None):
        """A text of the text file, or one string of a text that is a list: escaped, with its
        code spans and its links. A link whose label is its address is shown as code."""
        value = self.fixed[name] if at is None else self.fixed[name][at]
        out = []
        for span in spans(value, (), text_documents()):
            if span[0] == "code":
                out.append(code(span[1]))
            elif span[0] == "document":
                label = code(span[1]) if span[1] == span[2] else esc(span[1])
                file, _, fragment = span[2].partition("#")
                out.append(self.to(label, file, fragment) if file == DATA_FILE else
                           f'<a href="{esc(self.repo(span[2]))}">{label}</a>')
            else:
                out.append(esc(span[1]))
        return "".join(out)

    def pairs(self, name):
        """A text that is a list of pairs: of each, the words set in bold and the rest."""
        return [(self.say(name, n), self.say(name, n + 1)) for n in range(0, TEXT[name], 2)]

    def place(self, p):
        if p["kind"] == "standard":
            return f"{self.section(p['section'])}, {self.text(p['locator'])}"
        line = self.headings[p["area"], p["heading"]]
        out = (f"Augments, {self.text(p['area'])}, "
               f"“{self.ref('augments', line, self.text(p['heading']))}”")
        return out + (f", amending {self.section(p['section'])}" if p["kind"] == "augment" else "")

    def source(self, s):
        return self.place(s["place"]) if "place" in s else f"Finding {self.ref('findings', s['finding'])}"

    # The frame of a page

    def add(self, path, title, body, trail=(), side=""):
        """Wrap the body of the page being rendered and keep it. `side` is the column beside the
        text of a long page: what the page holds, in short, and its contents."""
        assert path == self.page
        name = TITLE if title == TITLE else f"{title} – {TITLE}"

        def asset(file):
            return esc(relative(path, "assets/" + file))

        def at(target):
            return esc(relative(path, target))

        missing = path == MISSING
        head = [
            '<meta charset="utf-8">',
            # The page for a missing address is served at any address, so it names its own
            # addresses from the site's. It comes before every address of the page.
            *([f'<base href="{esc(self.base_url)}">', '<meta name="robots" content="noindex">']
              if missing else []),
            '<meta name="viewport" content="width=device-width, initial-scale=1">',
            '<meta name="color-scheme" content="light dark">',
            f"<title>{esc(name)}</title>",
            f'<meta name="description" content="{esc(TAGLINE)}">',
            f'<link rel="stylesheet" href="{at(STYLESHEET)}">',
            f'<script src="{at(SCRIPT)}" defer></script>',
            f'<link rel="icon" type="image/svg+xml" sizes="any" href="{asset(FAVICON_SVG)}" '
            'media="(prefers-color-scheme: light)">',
            f'<link rel="icon" sizes="16x16 32x32 48x48" href="{asset(FAVICON)}" '
            'media="(prefers-color-scheme: light)">',
            f'<link rel="icon" sizes="16x16 32x32 48x48" href="{asset(FAVICON_DARK)}" '
            'media="(prefers-color-scheme: dark)">',
            f'<link rel="apple-touch-icon" href="{asset(TOUCH_ICON)}">',
            f'<meta property="og:site_name" content="{esc(TITLE)}">',
            f'<meta property="og:title" content="{esc(name)}">',
            f'<meta property="og:description" content="{esc(TAGLINE)}">',
            '<meta property="og:type" content="website">',
        ]
        if self.base_url and not missing:
            url = self.canonical(path)
            head += [
                f'<link rel="canonical" href="{esc(url)}">',
                f'<meta property="og:url" content="{esc(url)}">',
                f'<meta property="og:image" content="{esc(self.base_url)}assets/{PREVIEW}">',
                '<meta property="og:image:width" content="1200">',
                '<meta property="og:image:height" content="630">',
                f'<meta property="og:image:alt" content="{esc(TITLE)}">',
            ]
        current = NAV_OF.get(path.split("/")[0], (path, "")) if "/" in path else (path, "")
        nav = "".join(
            f'<li><a href="{esc(relative(path, target, fragment))}"'
            + (' aria-current="page"' if (target, fragment) == (path, "") else
               ' aria-current="true"' if (target, fragment) == current else "")
            + f">{label}</a></li>\n" for label, target, fragment in NAVIGATION)
        crumbs = ""
        if trail:
            crumbs = ('<p class="label trail">' + " / ".join(
                self.to(esc(step[0]), *step[1:]) for step in trail) + "</p>\n")
        links = [self.to("Notice", "notice.html"),
                 f'<a href="{esc(self.repo(LICENCE))}">Licence</a>']
        links += [f'<a href="{esc(self.repo(file))}">{label}</a>' for label, file in POLICIES]
        links += [self.to("The data of these pages", DATA_FILE),
                  f'<a href="{REPOSITORY}">The repository</a>']
        self.pages[path] = (
            '<!DOCTYPE html>\n<html lang="en">\n<head>\n' + "\n".join(head) + "\n</head>\n<body>\n"
            # A link to a place of the page itself would follow the base element.
            + ("" if missing else '<a class="skip" href="#main">Skip to the content</a>\n') +
            f'<p class="status"><span class="wrap"><strong>{STATUS_LABEL}</strong> {STATUS} '
            f'<a href="{esc(self.repo(STATUS_TARGET))}">Status, in the repository’s README</a>'
            "</span></p>\n"
            '<header class="wrap top">\n'
            f'<a class="logo" href="{at("index.html")}"><picture>'
            f'<source media="(prefers-color-scheme: dark)" srcset="{asset(LOGO_DARK)}">'
            f'<img src="{asset(LOGO)}" alt="{TITLE}" width="248" height="76"></picture></a>\n'
            + self.search("q", "Search the specification") +
            "</header>\n"
            f'<nav class="wrap nav" aria-label="Site">\n<ul>\n{nav}</ul>\n</nav>\n'
            f'<div class="wrap page{"" if side else " solo"}">\n{side}'
            f'<main id="main">\n{crumbs}{body}</main>\n</div>\n'
            '<footer class="wrap">\n'
            f'<p>{self.say("BUILT_FROM")} <a href="{REPOSITORY}/commit/{self.commit}">'
            f"<code>{self.commit[:12]}</code></a>.</p>\n"
            f"<p>{' · '.join(links)}</p>\n</footer>\n</body>\n</html>\n")

    def canonical(self, path):
        """The address of a page of the site, where the site's address is given."""
        return self.base_url + ("" if path == "index.html" else path)

    def search(self, name, placeholder, cls="search"):
        """The search box. It is a form that works without the script: it opens the page of
        identifiers with the words as a filter. With the script it lists what it finds."""
        return (f'<form class="{cls}" role="search" method="get" '
                f'action="{esc(relative(self.page, "identifiers.html"))}">'
                f'<label class="vh" for="{name}">Search the site</label>'
                f'<input id="{name}" name="q" type="search" autocomplete="off" spellcheck="false" '
                f'placeholder="{esc(placeholder)}">'
                '<div class="results" hidden></div></form>\n')

    def side(self, summary, contents, pager=""):
        """The column beside the text: a summary, the contents of the page as links to its
        places, and the pages before and after it. `contents` is (level, label, fragment)."""
        items = "".join(
            f'<li class="l{level}"><a href="#{esc(quote(fragment, safe=""))}">{label}</a></li>\n'
            for level, label, fragment in contents)
        return ('<aside class="side">\n' + summary +
                '<details open><summary class="label">On this page</summary>\n'
                f'<nav aria-label="On this page"><ol>\n{items}</ol></nav>\n</details>\n{pager}</aside>\n')

    def pager(self, kind, order, name):
        at = order.index(name)
        sign = "§" if kind == "sections" else ""
        before = (self.ref(kind, order[at - 1], "← " + sign + esc(order[at - 1]))
                  if at else "<span></span>")
        after = (self.ref(kind, order[at + 1], sign + esc(order[at + 1]) + " →")
                 if at + 1 < len(order) else "<span></span>")
        return f'<p class="pager">{before}{after}</p>\n'

    def render(self):
        """Every page, as a dictionary from address to HTML."""
        jobs = [("index.html", self.home, ()), ("rules/index.html", self.rules, ())]
        jobs += [(f"rules/{f['id']}.html", self.family, (f,)) for f in self.data["families"]]
        jobs += [(f"groups/{g['id']}.html", self.group, (g,)) for g in self.data["groups"]]
        jobs += [(f"judgments/{j['id']}.html", self.judgment, (j,))
                 for j in self.data["judgments"]]
        jobs += [("findings/index.html", self.finding_list, (None,))]
        jobs += [(f"findings/{k}.html", self.finding_list, (k,)) for k in self.kinds]
        jobs += [(f"findings/{f['id']}.html", self.finding, (f,)) for f in self.sorted_findings]
        jobs += [("rulings.html", self.rulings, ()), ("conventions.html", self.conventions, ())]
        jobs += [("definitions/index.html", self.definitions, ())]
        jobs += [(definition_page(file), self.definition_file, (file,)) for file in self.files]
        jobs += [("sections/index.html", self.sections, ())]
        jobs += [(f"sections/{s['id']}.html", self.one_section, (s,))
                 for s in self.sorted_sections]
        jobs += [("augments.html", self.augments, ()),
                 ("identifiers.html", self.identifiers, ()),
                 ("notice.html", self.notice_page, ())]
        if self.base_url:
            jobs.append((MISSING, self.missing, ()))
        for path, write, arguments in jobs:
            self.page = path
            self.here = set()
            self.own = None
            write(*arguments)
        return self.pages

    # Pieces that several pages share

    @staticmethod
    def h2(label, anchor, count=None):
        tail = f' <span class="count">{count}</span>' if count is not None else ""
        return f'<h2 id="{esc(anchor)}">{label}{tail}</h2>\n'

    def prose(self, value):
        """A string of the data as `text` gives it, and in its plain words each finding and
        each section that the data records is a link to its page. No word changes. Nothing is
        linked inside a code span or a link, nor between quotation marks: a quotation of the
        standard or of the augments document stays as it stands. Where the marks of a string do
        not pair up, nothing in it is linked."""
        parts = spans(value, self.families)
        if not marks_pair([s[1] for s in parts if s[0] == "text"]):
            return self.text(value)
        out, quoted = [], False
        for span in parts:
            if span[0] == "code":
                out.append(code(span[1]))
                continue
            if span[0] == "rule":
                out.append(self.ref("families", span[2], esc(span[1])))
                continue
            at = 0
            for m in PROSE_TOKEN.finditer(span[1]):
                token = m.group(0)
                if token in MARKS:
                    quoted = not quoted     # the marks are of one kind, and pair: `marks_pair`
                    continue
                kind, key = ("findings", token) if token[0] == "F" else ("sections", token[1:])
                if quoted or (kind, key) not in self.address or key == self.own:
                    continue
                out += [esc(span[1][at:m.start()]), self.ref(kind, key)]
                at = m.end()
            out.append(esc(span[1][at:]))
        return "".join(out)

    def cites(self, places):
        """Citations as rows: where, in a column of its own, and the passage. The words in
        quotation marks are set apart, and hold no link."""
        rows = []
        for p in places:
            if p["kind"] == "standard":
                passage = QUOTED.sub(lambda m: f'<span class="quoted">{m.group(0)}</span>',
                                     self.text(p["locator"]))
                rows.append(f'<li><span class="where">{self.section(p["section"])}</span>'
                            f"<span>{passage}</span></li>\n")
            else:
                line = self.headings[p["area"], p["heading"]]
                passage = (f"{self.text(p['area'])}, "
                           f"“{self.ref('augments', line, self.text(p['heading']))}”")
                if p["kind"] == "augment":
                    passage += f", amending {self.section(p['section'])}"
                rows.append(f'<li><span class="where label">Augments</span><span>{passage}</span>'
                            "</li>\n")
        return '<ul class="cites">\n' + "".join(rows) + "</ul>\n"

    def lean(self, text, links=None):
        """Lean text, one element for each line, so that a long line wraps with the rest of it
        set in and nothing scrolls sideways. A line that is the line of one clause of the page
        is a link to that clause. The text itself is unchanged."""
        out, comment = [], False
        lines = text.split("\n")
        for n, line in enumerate(lines):
            stripped = line.strip()
            indent = len(line) - len(line.lstrip(" "))
            cls = "l" + (f" i{min(indent - indent % 2, 8)}" if indent >= 2 else "")
            comment = comment or stripped.startswith("/-")
            target = None if comment else (links or {}).get(stripped)
            if comment:
                cls += " c"
            comment = comment and not stripped.endswith("-/")
            shown = esc(line) + ("\n" if n + 1 < len(lines) else "")
            if target:
                out.append(f'<a class="{cls}" href="#{esc(quote(target, safe=""))}">{shown}</a>')
            else:
                out.append(f'<span class="{cls}">{shown}</span>')
        return "<pre><code>" + "".join(out) + "</code></pre>\n"

    def clause_lines(self, ids, text):
        """The lines of a Lean text that are, each, the line of exactly one of the clauses."""
        lines = [line.strip() for line in text.split("\n")]
        found = {}
        for i in ids:
            own = self.clauses[i]["lean"].strip()
            if lines.count(own) == 1:
                found[own] = None if own in found else i
        return {line: i for line, i in found.items() if i}

    @staticmethod
    def mark_of(c):
        """What a clause is, as one word: its verdict if it is a condition, or its kind."""
        return c["verdict"] if c["kind"] == "requires" else c["kind"]

    @staticmethod
    def kind_of(c):
        if c["kind"] == "requires":
            return f"condition; <strong>{esc(VERDICTS[c['verdict']])}</strong> if it fails"
        if c["kind"] == "defines":
            return "defines part of the result" if c["line"] == "note" else "defines the result"
        return "records what is accepted"

    def badge(self, c):
        """The verdict of a condition, in words and in a form of its own: `invalid` is filled,
        `unverifiable` is outlined with a broken line. The two never look alike."""
        if c["kind"] == "requires":
            return self.verdict(c["verdict"], " if it fails")
        return f'<span class="badge plain">{self.kind_of(c)}</span>'

    @staticmethod
    def verdict(code, tail=""):
        """A verdict in its own word and its own form: `invalid` is filled, `unverifiable` is
        outlined with a broken line. Wherever a page shows a verdict, it is shown by this."""
        word = esc(VERDICTS[code])
        return f'<span class="badge {word}"><b>{word}</b>{tail}</span>'

    @staticmethod
    def basis(c):
        cls = BASES.get(c["basis"], "plain")
        return f'<span class="badge basis {cls}">rests on {esc(c["basis"])}</span>'

    def marks(self, ids, linked=True):
        """One small mark for each clause, in order: the shape of a rule at a glance."""
        out = []
        for i in ids:
            c = self.clauses[i]
            mark = (f'<span class="m {self.mark_of(c)}"></span>'
                    f'<span class="vh">{esc(i)}: {re.sub("<[^>]*>", "", self.kind_of(c))}</span>')
            out.append(f"<li>{self.ref('clauses', i, mark) if linked else mark}</li>")
        return '<ul class="marks">' + "".join(out) + "</ul>\n"

    def tally(self, ids):
        """How many clauses of each kind: counted here, from the clauses."""
        count = {}
        for i in ids:
            mark = self.mark_of(self.clauses[i])
            count[mark] = count.get(mark, 0) + 1
        return '<ul class="tally">' + "".join(
            f'<li><span class="m {mark}"></span><strong>{count[mark]}</strong> {words}</li>'
            for mark, words in TALLY if mark in count) + "</ul>\n"

    def stages(self, ids):
        """The clauses in runs that need the same clauses: a clause is checked only when every
        `bind` clause that it needs holds, so each run is checked under one condition."""
        out = []
        for i in ids:
            needs = tuple(self.clauses[i]["needs"])
            if not out or out[-1][0] != needs:
                out.append((needs, []))
            out[-1][1].append(i)
        return out

    def stage_title(self, needs, prefix):
        if not needs:
            return "Checked always"
        names = [code(short(n, prefix)) for n in needs]
        return ("Checked once " + (", ".join(names[:-1]) + " and " if len(names) > 1 else "")
                + names[-1] + (" hold" if len(names) > 1 else " holds"))

    def finding_chips(self, ids, mark):
        out = []
        for i in ids:
            f = self.findings[i]
            chip = self.ref("findings", i)
            if mark and f["couldReject"]:
                chip += f'<span class="rests" title="{esc(mark)}">●<span class="vh"> ({esc(mark)})</span></span>'
            if f["ruling"]:
                chip += " " + self.ref("rulings", f["ruling"])
            out.append(f"<li>{chip}</li>")
        return '<ul class="chips">' + "".join(out) + "</ul>"

    def clause(self, i, number, level, mark="", prefix="", pins=False, anchor=True):
        """One clause: its name, what it is, its statement beside its line of Lean, and where
        it comes from."""
        c = self.clauses[i]
        head, _, last = i.rpartition(".")

        def pin(n):
            return f'<span class="pin">{n}</span>' if pins else ""

        places = [s["place"] for s in c["sources"] if "place" in s]
        cited = [s["finding"] for s in c["sources"] if "finding" in s]
        rows = []
        if places:
            rows.append(("Sources", pin(5) + self.cites(places)))
        if cited:
            rows.append(("Findings", self.finding_chips(cited, mark)))
        if c["needs"]:
            rows.append(("Needs", ", ".join(self.ref("clauses", n) for n in c["needs"])))
        if c["leftOut"] is not None:
            rows.append(("Left out", self.prose(c["leftOut"])))
        shared = self.shared.get(i)
        tags = f'<span class="tag">{esc(c["line"])}</span>'
        if shared and self.page != f"groups/{shared}.html":
            tags += " " + self.ref("groups", shared, f'<span class="tag">shared: {esc(shared)}</span>')
        name = f"{esc(head)}.<b>{esc(last)}</b>" if head else f"<b>{esc(i)}</b>"
        return (
            f'<li class="clause {self.mark_of(c)}"' + (f' id="{esc(i)}"' if anchor else "")
            + f' data-kind="{self.mark_of(c)}" data-own="{"no" if shared else "yes"}"'
            f' data-left="{"yes" if c["leftOut"] is not None else "no"}">\n'
            f'<header><span class="no">{number:02d}</span>'
            f'<h{level} class="id">{pin(1)}{self.ref("clauses", i, name)}</h{level}> {tags}'
            f'<span class="badges">{pin(2)}{self.badge(c)} {pin(6)}{self.basis(c)}</span></header>\n'
            f'<div class="pair"><p class="says">{pin(3)}{self.prose(c["text"])}</p>\n'
            f'<div>{pin(4)}{self.lean(c["lean"])}</div></div>\n'
            + ("<dl>\n" + "".join(f"<dt>{k}</dt><dd>{v}</dd>\n" for k, v in rows) + "</dl>\n"
               if rows else "") + "</li>\n")

    def clause_list(self, ids, prefix, place, mark=""):
        """The clauses of a rule or of a tree, stage by stage. `place` begins the id of each
        stage, so that two trees of one page do not share one. Returns the HTML, and the
        contents of it for the column beside the text."""
        stages = self.stages(ids)
        out, contents, number = [], [], 0
        if len(stages) > 1:
            out.append('<ol class="stages">\n' + "".join(
                f'<li><a href="#{esc(place)}-{n}"><span class="label">Stage {n}</span>'
                f"<strong>{self.stage_title(needs, prefix)}</strong>"
                f"<span>{len(part)} clauses</span>{self.marks(part, linked=False)}</a></li>\n"
                for n, (needs, part) in enumerate(stages, 1)) + "</ol>\n")
        for n, (needs, part) in enumerate(stages, 1):
            level = 3
            if len(stages) > 1:
                level = 4
                out.append(f'<h3 class="stage" id="{esc(place)}-{n}"><span class="label">Stage {n}'
                           f"</span> {self.stage_title(needs, prefix)}</h3>\n")
                contents.append((2, f"Stage {n} <span class=\"count\">{len(part)}</span>",
                                 f"{place}-{n}"))
            out.append('<ol class="clauses">\n')
            for i in part:
                number += 1
                out.append(self.clause(i, number, level, mark, prefix))
                contents.append((3, f'<span class="m {self.mark_of(self.clauses[i])}"></span>'
                                    + esc(short(i, prefix)), i))
            out.append("</ol>\n")
        return "".join(out), contents

    def filters(self, target, facets, word=None):
        """A form that the script turns into filters of the elements that `target` selects.
        Without the script it is hidden, and every element is shown."""
        out = [f'<form class="filters" data-for="{esc(target)}" hidden>']
        for facet, legend, options in facets:
            out.append(f'<fieldset data-facet="{facet}"><legend class="label">{legend}</legend>'
                       + "".join(f'<label><input type="checkbox" value="{esc(v)}">{esc(w)}</label>'
                                 for v, w in options) + "</fieldset>")
        if word:
            out.append(f'<label class="vh" for="filter">{esc(word)}</label>'
                       f'<input id="filter" name="q" type="search" placeholder="{esc(word)}">')
        return "".join(out) + "<output></output></form>\n"

    def clause_filters(self, ids):
        kinds = [self.mark_of(self.clauses[i]) for i in ids]
        options = [(mark, FILTER_WORDS[mark]) for mark, _ in TALLY if mark in kinds]
        facets = [("kind", "Show", options)]
        if any(i in self.shared for i in ids) and self.page.startswith("rules/"):
            facets.append(("own", "Clauses", [("yes", "its own"), ("no", "shared")]))
        if any(self.clauses[i]["leftOut"] is not None for i in ids):
            facets.append(("left", "Left out", [("yes", "with a note of what is left out")]))
        return self.filters("li.clause", facets)

    def brief_clauses(self, ids):
        if not ids:
            return "<p>None.</p>\n"
        return '<ul class="brief">\n' + "".join(
            f'<li><span class="id">{self.ref("clauses", i)}</span>'
            f'<span class="badges">{self.badge(self.clauses[i])}</span>'
            f'<span class="says">{self.text(self.clauses[i]["text"])}</span></li>\n'
            for i in ids) + "</ul>\n"

    def names(self, links):
        links = list(links)
        return ('<ul class="names">\n' + "".join(f"<li>{x}</li>\n" for x in links) + "</ul>\n"
                if links else "<p>None.</p>\n")

    def used_by(self, name):
        return [d["id"] for d in self.data["declarations"] if name in d["usedBy"]]

    def uses(self, name):
        return self.names(self.ref("declarations", i) for i in self.used_by(name))

    def finding_table(self, label, ids, mark=""):
        """A table of findings. `mark` stands beside each finding that has a reading which
        could reject what the working choice accepts; the words are the generator's own."""
        return table(label, ["Finding", "Kind", "Working choice"], [
            (self.ref("findings", i) + (f" ({mark})" if mark and self.findings[i]["couldReject"]
                                        else ""),
             esc(FINDING_KINDS[self.findings[i]["kind"]]),
             self.prose(self.findings[i]["workingChoice"])) for i in ids])

    def finding_badges(self, f, linked=True):
        kind = esc(FINDING_KINDS[f["kind"]])
        out = [self.to(kind, f"findings/{f['kind']}.html").replace("<a ", '<a class="badge kind" ')
               if linked else f'<span class="badge kind">{kind}</span>']
        if f["ruling"]:
            out.append(self.ref("rulings", f["ruling"], f"ruled: {esc(f['ruling'])}")
                       .replace("<a ", '<a class="badge ruled" '))
        else:
            out.append('<span class="badge open">open: a working choice</span>')
        if f["convention"]:
            out.append(self.ref("conventions", f["convention"],
                                f"convention {esc(f['convention'])}")
                       .replace("<a ", '<a class="badge plain" '))
        return '<span class="badges">' + " ".join(out) + "</span>"

    # Home

    def example(self):
        """The clause that the landing page takes apart: the first condition of the data that
        has a passage, a finding and a note of what is left out; or the first clause of all."""
        for f in self.data["families"]:
            for i in f["clauses"]:
                c = self.clauses[i]
                kinds = {"place" if "place" in s else "finding" for s in c["sources"]}
                if c["kind"] == "requires" and len(kinds) == 2 and c["leftOut"] is not None:
                    return f, c
        f = next(f for f in self.data["families"] if f["clauses"])  # there is one: `build`
        return f, self.clauses[f["clauses"][0]]

    def figures(self):
        """The row of figures. Each is counted here from the data, under the data's own name
        for what is counted; none is written into the builder."""
        d = self.data
        parts = {}
        for s in d["sections"]:
            parts[s["id"].split(".")[0]] = parts.get(s["id"].split(".")[0], 0) + 1
        cells = [
            (len(d["families"]), "Families of instructions", "rules/index.html", "",
             f"{sum(len(f['forms']) for f in d['families'])} forms"),
            (len(d["judgments"]), "Judgments on a whole method", "rules/index.html", "judgments",
             f"{sum(len(j['trees']) for j in d['judgments'])} trees"),
            (len(d["clauses"]), "Clauses", "identifiers.html", "clauses",
             f"{sum(c['kind'] == 'requires' for c in d['clauses'])} conditions"),
            (len(d["findings"]), "Findings", "findings/index.html", "",
             f"{sum(f['ruling'] is not None for f in d['findings'])} ruled"),
            (len(d["sections"]), "Sections of the standard", "sections/index.html", "",
             " · ".join(f"{k}: {n}" for k, n in parts.items())),
            (len(d["definitions"]), "Shared definitions", "definitions/index.html", "",
             f"in {len({x['file'] for x in d['definitions']})} files"),
        ]
        return '<ul class="figures">\n' + "".join(
            f'<li><a href="{esc(relative(self.page, target, fragment))}">'
            f'<span class="n">{count}</span><span class="what">{label}</span>'
            f'<span class="more">{esc(more)}</span></a></li>\n'
            for count, label, target, fragment, more in cells) + "</ul>\n"

    def chart(self, family, c):
        """How a rule is read, as five boxes that can be chosen, each with its explanation. It
        works without the script: the boxes are the labels of five radio buttons."""
        place = next((s["place"] for s in c["sources"] if "place" in s), None)
        finding = next((s["finding"] for s in c["sources"] if "finding" in s), None)
        lines = "".join(f"<code>{esc(self.clauses[i]['lean'])}</code>" for i in family["clauses"][:4])
        boxes = [
            ("A rule", f'<span class="mono">{lines}</span>'),
            ("A verdict", self.verdict("invalid") + " " + self.verdict("unverifiable")),
            ("A source", esc(place["cite"]) if place else ""),
            ("A finding", (f"{esc(finding)}: {esc(FINDING_KINDS[self.findings[finding]['kind']])}"
                           if finding else "")),
            ("Your check", self.say("CHECK")),
        ]
        out = ['<div class="chart">\n']
        out += [f'<input class="vh" type="radio" name="part" id="part-{n}"'
                f'{" checked" if n == 1 else ""}>' for n in range(1, 6)]
        out.append('\n<div class="boxes">\n' + "".join(
            f'<label class="box b{n}" for="part-{n}"><span class="label">{n:02d} · {title}</span>'
            f"<span>{inside}</span></label>\n" for n, (title, inside) in enumerate(boxes, 1))
            + "</div>\n")
        out += [f'<div class="panel p{n}"><p><strong>{title}</strong> {words}</p></div>\n'
                for n, (title, words) in enumerate(self.pairs("CHART"), 1)]
        return "".join(out) + "</div>\n"

    def home(self):
        d = self.data
        family, c = self.example()

        tries = [self.ref("families", family["id"]), self.ref("clauses", c["id"])]
        tries += [self.ref("findings", f["id"]) for f in self.sorted_findings[:1]]
        tries += [self.ref("judgments", j["id"]) for j in d["judgments"][:1]]
        if "section" in family["describedIn"]:
            tries.append(self.section(family["describedIn"]["section"]))
        body = (
            '<div class="hero">\n<div>\n<p class="label">ECMA-335 / Lean 4</p>\n'
            f"<h1>{TAGLINE}</h1>\n</div>\n"
            f'<div>\n<p class="lead">{self.say("ABOUT")}</p>\n<p>{self.say("WHY")}</p>\n'
            "</div>\n</div>\n"
            '<div class="jump">\n'
            + self.search("jump", self.fixed["JUMP"], "search big")
            + '<p class="try"><span class="label">Try</span> ' + " ".join(tries) + "</p>\n</div>\n"
            + self.figures())

        self.here = set()
        body += self.h2("How a rule reads", "reading")
        body += (f"<p>{self.say('READING')}</p>\n"
                 '<div class="anatomy">\n<ol class="clauses">\n'
                 + self.clause(c["id"], 1, 3, pins=True, anchor=False)
                 + '</ol>\n<ol class="notes">\n'
                 + "".join(f'<li><span class="pin">{n}</span><strong>{head}</strong> {words}</li>\n'
                           for n, (head, words) in enumerate(self.pairs("NOTES"), 1))
                 + "</ol>\n</div>\n")
        body += self.h2("From a passage to a verdict", "chart")
        body += f"<p>{self.say('CHART_INTRO')}</p>\n" + self.chart(family, c)
        body += f"<p>{self.say('REPORT')}</p>\n"

        failed = [f for f in self.sorted_findings if f["kind"] == "failedLaw"]
        body += self.h2("Laws that do not hold, and rulings", "laws")
        if failed:
            body += (f'<h3 class="label">{esc(FINDING_KINDS["failedLaw"])}</h3>\n'
                     '<ul class="ledger">\n' + "".join(
                         f'<li><div class="key">{self.ref("findings", f["id"])}'
                         f"{self.finding_badges(f, linked=False)}</div>"
                         f'<div><p>{self.text(f["summary"])}</p>'
                         f'<p class="quiet"><strong>Working choice.</strong> '
                         f'{self.text(f["workingChoice"])}</p></div></li>\n'
                         for f in failed) + "</ul>\n")
        if d["rulings"]:
            body += ('<h3 class="label">Rulings</h3>\n<ul class="ledger">\n' + "".join(
                f'<li><div class="key">{self.ref("rulings", r["id"])}'
                f'<span class="quiet">{esc(r["date"])}</span>'
                f'<span class="quiet">on {self.ref("findings", r["finding"])}</span></div>'
                f'<div><p>{self.text(self.findings[r["finding"]]["summary"])}</p>'
                f'<p class="quiet"><strong>Chosen.</strong> {self.text(r["chosen"])}</p></div></li>\n'
                for r in d["rulings"]) + "</ul>\n")

        body += self.h2("Documents in the repository", "documents")
        body += self.names(f'<a href="{esc(self.repo(path, view))}">{code(path)}</a>'
                           for path, view in DOCUMENTS)
        body += f"<p>{self.say('DATA_NOTE')}</p>\n"
        self.add(self.page, TITLE, body)

    # Rules, groups and judgments

    def family_card(self, f):
        forms = [x for x in f["forms"] if x != f["id"]]
        return (f'<li><a href="{esc(relative(self.page, "rules/" + f["id"] + ".html"))}">'
                f'<span class="op">{esc(f["id"])}</span>'
                f'<span class="more">{esc(f["describedIn"]["cite"])}</span>'
                f'<span class="more">{len(f["clauses"])} clauses · {len(f["findings"])} findings'
                "</span>"
                + (f'<span class="forms">{esc(" · ".join(forms))}</span>' if forms else "")
                + self.marks(f["clauses"], linked=False) + "</a></li>\n")

    def rules(self):
        """The families under their subjects, in the order of the subjects and, within each, of
        its list: the data gives both. Then the groups of shared clauses and the judgments."""
        d = self.data
        family = {f["id"]: f for f in d["families"]}
        body = ('<div class="head">\n<h1>Families of instructions</h1>\n'
                f'<p class="lead">{self.say("SUBJECTS_NOTE")}</p>\n'
                + self.tally([c["id"] for c in d["clauses"]])
                + self.filters("ul.families > li", [], "Filter: an instruction or a section")
                + "</div>\n")
        contents = []
        for s in d["subjects"]:
            contents.append((1, self.text(s["title"]), s["id"]))
            body += ("<section data-empties>\n"
                     + self.h2(self.text(s["title"]), s["id"], len(s["families"]))
                     + ('<ul class="families">\n' + "".join(
                         self.family_card(family[x]) for x in s["families"]) + "</ul>\n"
                        if s["families"] else "<p>None.</p>\n") + "</section>\n")
        contents += [(1, "Groups of shared clauses", "groups"),
                     (1, "Judgments on a whole method", "judgments")]
        body += self.h2("Groups of shared clauses", "groups", len(d["groups"]))
        body += '<ul class="cards">\n' + "".join(
            f'<li><span class="title">{self.ref("groups", g["id"])}</span>'
            f'<p>{self.text(g["what"])}</p>{self.marks(g["clauses"], linked=False)}</li>\n'
            for g in d["groups"]) + "</ul>\n"
        body += self.h2("Judgments on a whole method", "judgments", len(d["judgments"]))
        body += '<ul class="cards">\n' + "".join(
            f'<li><span class="title">{self.ref("judgments", j["id"])}</span>'
            f'<p>{self.text(j["what"])}</p>'
            f'{self.marks([c for t in j["trees"] for c in t["clauses"]], linked=False)}</li>\n'
            for j in d["judgments"]) + "</ul>\n"
        self.add(self.page, "Rules", body, side=self.side("", contents))

    def summary(self, name, ids):
        return (f'<div class="summary"><p class="name">{code(name)}</p>'
                f"<p><strong>{len(ids)}</strong> clauses</p>{self.tally(ids)}</div>\n")

    def family(self, f):
        self.here = set(f["clauses"])
        ids = f["clauses"]
        subject = next((s for s in self.data["subjects"] if f["id"] in s["families"]), None)
        trail = [("Rules", "rules/index.html")]
        if subject:
            trail.append((subject["title"].replace("`", ""), "rules/index.html", subject["id"]))
        body = ('<div class="head">\n'
                f"<h1>{code(f['id'])}</h1>\n"
                '<ul class="forms" aria-label="Forms">'
                + "".join(f"<li>{code(x)}</li>" for x in f["forms"]) + "</ul>\n"
                '<dl class="meta">\n'
                f"<dt>Parameters</dt><dd>{self.text(f['parameters'])}</dd>\n"
                f"<dt>Described in</dt><dd>{self.place(f['describedIn'])}</dd>\n"
                f"<dt>Written by</dt><dd>{esc(WRITTEN_BY[f['writtenBy']])}</dd>\n</dl>\n"
                + self.marks(ids) + "</div>\n")
        listed, inner = self.clause_list(ids, f["id"], "stage", ACCEPTANCE_RESTS)
        body += self.h2("Clauses", "clauses", len(ids))
        body += (f'<p class="quiet">{self.say("CLAUSES_NOTE")} <span class="rests">●</span> '
                 f"{ACCEPTANCE_RESTS}. "
                 + self.to("How a rule reads", "index.html", "reading") + ".</p>\n"
                 + self.clause_filters(ids) + listed)
        body += self.h2("The rule in Lean", "lean")
        body += (f'<p class="quiet">{code(f["rule"]["id"])}. {self.say("LEAN_NOTE")}</p>\n'
                 + self.lean(f["rule"]["lean"], self.clause_lines(ids, f["rule"]["lean"])))
        contents = [(1, "Clauses", "clauses")] + inner + [(1, "The rule in Lean", "lean")]
        if f["crossVerdict"] or f["crossVerdictReason"] is not None:
            body += self.h2("Validity clauses that need a verifiability clause", "cross")
            body += table("Validity clauses that need a verifiability clause", ["Clause", "Needs"], [
                (self.ref("clauses", x["clause"]), self.ref("clauses", x["needs"]))
                for x in f["crossVerdict"]])
            if f["crossVerdictReason"] is not None:
                body += f"<p>{self.prose(f['crossVerdictReason'])}</p>\n"
            contents.append((1, "Validity clauses that need a verifiability clause", "cross"))
        body += self.h2("Open points", "open", len(f["openPoints"]))
        body += bullets(self.prose(p) for p in f["openPoints"])
        body += self.h2("Findings that its clauses cite", "findings", len(f["findings"]))
        body += self.finding_table("Findings that its clauses cite", f["findings"],
                                   ACCEPTANCE_RESTS)
        body += self.h2("Declarations that it uses", "declarations") + self.uses(f["id"])
        contents += [(1, "Open points", "open"), (1, "Findings that its clauses cite", "findings"),
                     (1, "Declarations that it uses", "declarations")]
        order = [x for s in self.data["subjects"] for x in s["families"]]
        self.add(self.page, f["id"], body, trail,
                 self.side(self.summary(f["id"], ids), contents,
                           self.pager("families", order, f["id"])))

    def group(self, g):
        self.here = set(g["clauses"])
        ids = g["clauses"]
        body = ('<div class="head">\n'
                f"<h1>Shared clauses: {code(g['id'])}</h1>\n"
                f'<p class="lead">{self.text(g["what"])}</p>\n' + self.marks(ids) + "</div>\n")
        listed, inner = self.clause_list(ids, g["id"], "stage")
        body += (self.h2("Clauses", "clauses", len(ids))
                 + f'<p class="quiet">{self.say("CLAUSES_NOTE")}</p>\n'
                 + self.clause_filters(ids) + listed)
        body += self.h2("Declarations that it uses", "declarations") + self.uses(g["id"])
        contents = [(1, "Clauses", "clauses")] + inner + [
            (1, "Declarations that it uses", "declarations")]
        self.add(self.page, f"Shared clauses: {g['id']}", body,
                 [("Rules", "rules/index.html"),
                  ("Groups of shared clauses", "rules/index.html", "groups")],
                 self.side(self.summary(g["id"], ids), contents))

    def judgment(self, j):
        self.here = {c for t in j["trees"] for c in t["clauses"]}
        every = [c for t in j["trees"] for c in t["clauses"]]
        # As the generator does: no acceptance rests on a judgment that states no condition.
        conditions = any(self.clauses[c]["kind"] != "defines" for c in self.here)
        mark = ACCEPTANCE_RESTS if conditions else WOULD_REJECT
        body = ('<div class="head">\n'
                f"<h1>Judgment: {code(j['id'])}</h1>\n"
                f'<p class="lead">{self.text(j["what"])}</p>\n'
                '<dl class="meta">\n'
                f"<dt>Written by</dt><dd>{esc(WRITTEN_BY[j['writtenBy']])}</dd>\n</dl>\n</div>\n")
        body += self.h2("Its trees", "trees", len(j["trees"]))
        body += '<ul class="cards">\n' + "".join(
            f'<li><span class="title">'
            f'{self.to(code(t["site"]), self.page, tree_anchor(t["site"]))}</span>'
            f'<p>{self.text(t["about"])}</p>{self.marks(t["clauses"])}</li>\n'
            for t in j["trees"]) + "</ul>\n"
        contents = [(1, "Its trees", "trees")]
        for t in j["trees"]:
            anchor = tree_anchor(t["site"])
            listed, inner = self.clause_list(t["clauses"], j["id"], f"stage-{t['site']}", mark)
            body += self.h2(f"The tree {code(t['site'])}", anchor, len(t["clauses"]))
            body += f"<p>{self.text(t['about'])}</p>\n" + listed
            body += (f'<h3>The tree in Lean</h3>\n<p class="quiet">{code(t["id"])}</p>\n'
                     + self.lean(t["lean"], self.clause_lines(t["clauses"], t["lean"])))
            contents += [(1, f"The tree {code(t['site'])}", anchor)] + inner
        body += self.h2("Definitions written with it", "definitions", len(j["definitions"]))
        body += self.names(self.ref("definitions", i) for i in j["definitions"])
        body += self.h2("Findings that its clauses cite", "findings", len(j["findings"]))
        body += self.finding_table("Findings that its clauses cite", j["findings"], mark)
        body += self.h2("Findings that no clause cites", "not-cited", len(j["notCited"]))
        body += self.finding_table("Findings that no clause cites", j["notCited"])
        body += self.h2("Declarations that it uses", "declarations") + self.uses(j["id"])
        contents += [(1, "Definitions written with it", "definitions"),
                     (1, "Findings that its clauses cite", "findings"),
                     (1, "Findings that no clause cites", "not-cited"),
                     (1, "Declarations that it uses", "declarations")]
        self.add(self.page, f"Judgment: {j['id']}", body,
                 [("Rules", "rules/index.html"),
                  ("Judgments on a whole method", "rules/index.html", "judgments")],
                 self.side(self.summary(j["id"], every), contents))

    # Findings, rulings and conventions

    def finding_list(self, kind):
        chosen = [f for f in self.sorted_findings if kind is None or f["kind"] == kind]
        label = "Findings" if kind is None else f"Findings: {FINDING_KINDS[kind]}"
        body = f'<div class="head">\n<h1>{esc(label)}</h1>\n<p class="lead">{self.say("FINDINGS_NOTE")}</p>\n'
        body += '<ul class="row">\n'
        for k in [None] + self.kinds:
            name = "all" if k is None else FINDING_KINDS[k]
            count = sum(k is None or f["kind"] == k for f in self.sorted_findings)
            target = f"findings/{'index' if k is None else k}.html"
            current = ' aria-current="page"' if k == kind else ""
            body += (f'<li><a href="{esc(relative(self.page, target))}"{current}>'
                     f"{esc(name)}</a> ({count})</li>\n")
        body += "</ul>\n"
        facets = [("kind", "Kind", [(k, FINDING_KINDS[k]) for k in self.kinds])] if kind is None else []
        facets += [("state", "State", [("ruled", "ruled"), ("open", "open")]),
                   ("effect", "A reading, against the working choice",
                    list(SHORT_EFFECTS.items()))]
        body += self.filters("ul.brief > li", facets, "Filter by a word") + "</div>\n"
        body += '<ul class="brief">\n' + "".join(
            f'<li data-kind="{f["kind"]}" data-state="{"ruled" if f["ruling"] else "open"}" '
            f'data-effect="{" ".join(sorted({r["effect"] for r in f["readings"]}))}">'
            f'<span class="id">{self.ref("findings", f["id"])}</span>'
            f"{self.finding_badges(f, linked=kind is None)}"
            f'<span class="says">{self.text(f["summary"])}</span></li>\n'
            for f in chosen) + "</ul>\n"
        self.add(self.page, label, body, [("Findings", "findings/index.html")] if kind else ())

    def finding(self, f):
        self.own = f["id"]
        depend = [d["id"] for d in self.data["definitions"] if f["id"] in d["findings"]]
        body = (f'<div class="head">\n<h1>{esc(f["id"])}</h1>\n'
                f"<p>{self.finding_badges(f)}</p>\n"
                f'<p class="lead">{self.prose(f["summary"])}</p>\n</div>\n')
        body += self.h2("Working choice", "choice")
        body += f'<div class="box chosen"><p>{self.prose(f["workingChoice"])}</p></div>\n'
        body += self.h2("Other readings", "readings", len(f["readings"]))
        if f["readings"]:
            body += '<ol class="readings">\n' + "".join(
                f'<li><span class="n">{n}</span><p>{self.prose(r["reading"])}</p>\n'
                f'<p class="effect"><span class="label">Effect</span> '
                f"{self.say(EFFECTS[r['effect']])}</p></li>\n"
                for n, r in enumerate(f["readings"], 1)) + "</ol>\n"
        else:
            body += "<p>None.</p>\n"
        body += self.h2("Passages it is about", "passages", len(f["about"]))
        body += self.cites(f["about"]) if f["about"] else "<p>None.</p>\n"
        body += self.h2("Clauses that cite it", "clauses", len(f["clauses"]))
        body += self.brief_clauses(f["clauses"])
        body += self.h2("Definitions that depend on it", "definitions", len(depend))
        body += self.names(self.ref("definitions", i) for i in depend)
        contents = [(1, "Working choice", "choice"), (1, "Other readings", "readings"),
                    (1, "Passages it is about", "passages"),
                    (1, "Clauses that cite it", "clauses"),
                    (1, "Definitions that depend on it", "definitions")]
        if f["pending"] is not None:
            body += self.h2("Pending", "pending") + f"<p>{self.prose(f['pending'])}</p>\n"
            contents.append((1, "Pending", "pending"))
        order = [x["id"] for x in self.sorted_findings]
        self.add(self.page, f["id"], body,
                 [("Findings", "findings/index.html"),
                  (FINDING_KINDS[f["kind"]], f"findings/{f['kind']}.html")],
                 self.side("", contents, self.pager("findings", order, f["id"])))

    def rulings(self):
        body = "<h1>Rulings</h1>\n"
        for r in self.data["rulings"]:
            pairs = [("Finding", self.ref("findings", r["finding"])), ("Date", esc(r["date"])),
                     ("Chosen", self.text(r["chosen"])), ("Basis", self.text(r["basis"]))]
            if r["observation"] is not None:
                pairs.append(("Observation", self.text(r["observation"])))
            pairs.append(("Note", self.text(r["note"])))
            body += (f'<section class="entry" id="{esc(r["id"])}">\n<h2>{esc(r["id"])}</h2>\n'
                     f"{facts(pairs)}</section>\n")
        contents = [(1, esc(r["id"]), r["id"]) for r in self.data["rulings"]]
        self.add(self.page, "Rulings", body, side=self.side("", contents))

    def conventions(self):
        body = "<h1>Conventions</h1>\n"
        for c in self.data["conventions"]:
            applied = [f["id"] for f in self.sorted_findings if f["convention"] == c["id"]]
            body += (f'<section class="entry" id="{esc(c["id"])}">\n<h2>{esc(c["id"])}</h2>\n'
                     f"<p>{self.text(c['statement'])}</p>\n<h3>Rests on</h3>\n"
                     + bullets([self.place(p) for p in c["restsOn"]])
                     + "<h3>Findings that apply it</h3>\n"
                     + (f"<p>{', '.join(self.ref('findings', i) for i in applied)}</p>\n"
                        if applied else "<p>None.</p>\n") + "</section>\n")
        contents = [(1, esc(c["id"]), c["id"]) for c in self.data["conventions"]]
        self.add(self.page, "Conventions", body, side=self.side("", contents))

    # Definitions

    def definitions(self):
        d = self.data
        body = ('<div class="head">\n<h1>Definitions</h1>\n'
                + self.filters("tbody tr", [], "Filter: a file or a definition") + "</div>\n"
                + "<section data-empties>\n" + self.h2("Files", "files", len(self.files)))
        body += table("Files", ["File", "Shared definitions", "Declarations that the rules use"], [
            (self.to(code(file), definition_page(file)),
             sum(x["file"] == file for x in d["definitions"]),
             sum(x["file"] == file for x in d["declarations"])) for file in self.files])
        body += ("</section>\n<section data-empties>\n"
                 + self.h2("Shared definitions", "shared", len(d["definitions"])))
        body += table("Shared definitions", ["Definition", "Defines", "Written by"], [
            (self.ref("definitions", x["id"]), self.text(x["defines"]),
             esc(WRITTEN_BY[x["writtenBy"]])) for x in d["definitions"]]) + "</section>\n"
        self.add(self.page, "Definitions", body, side=self.side("", [
            (1, "Files", "files"), (1, "Shared definitions", "shared")]))

    def lines_link(self, d):
        address = f"{self.repo(d['file'])}#L{d['first']}-L{d['last']}"
        return (f'<a href="{esc(address)}">{code(d["file"])}, lines {d["first"]} to '
                f'{d["last"]}</a>')

    def users(self, d):
        return ", ".join(self.any_ref(u, USERS) for u in d["usedBy"]) or "none"

    def definition_file(self, file):
        defined = [d for d in self.data["definitions"] if d["file"] == file]
        declared = {d["id"]: d for d in self.data["declarations"] if d["file"] == file}
        body = f"<h1>{code(file)}</h1>\n"
        body += f'<p><a href="{esc(self.repo(file))}">This file in the repository</a></p>\n'
        contents = []
        if defined:
            body += self.h2("Shared definitions", "shared", len(defined))
            contents.append((1, "Shared definitions", "shared"))
        for d in defined:
            same = declared.pop(d["id"], None)
            contents.append((3, esc(short(d["id"], "Codicil")), d["id"]))
            pairs = [("Defines", self.text(d["defines"])),
                     ("Written by", esc(WRITTEN_BY[d["writtenBy"]]))]
            if d["onFail"] is not None:
                pairs.append(("Verdict if it fails", self.verdict(d["onFail"])))
            if d["leftOut"] is not None:
                pairs.append(("Left out", self.text(d["leftOut"])))
            pairs.append(("Written from", bullets(self.place(p) for p in d["cites"])))
            pairs.append(("Depends on findings", ", ".join(
                self.ref("findings", i) for i in d["findings"]) or "none"))
            pairs.append(("Beside it", ", ".join(
                self.any_ref(i, ("definitions", "declarations")) for i in d["others"]) or "none"))
            if same:
                pairs.append(("Source", self.lines_link(same)))
                pairs.append(("Used by", self.users(same)))
            else:
                pairs.append(("Source", f'<a href="{esc(self.repo(file))}">{code(file)}</a>'))
            body += (f'<section class="entry" id="{esc(d["id"])}">\n<h3>{code(d["id"])}</h3>\n'
                     f"{facts(pairs)}{lean(d['lean'])}")
            # The Lean text of a definition holds that of the declaration of the same name; if
            # it ever does not, both are shown.
            if same and same["lean"] not in d["lean"]:
                body += f"<h4>The declaration</h4>\n{lean(same['lean'])}"
            body += "</section>\n"
        if declared:
            body += self.h2("Declarations that the rules use", "declarations", len(declared))
            contents.append((1, "Declarations that the rules use", "declarations"))
        for d in declared.values():
            contents.append((3, esc(short(d["id"], "Codicil")), d["id"]))
            body += (f'<section class="entry" id="{esc(d["id"])}">\n<h3>{code(d["id"])}</h3>\n'
                     + facts([("Source", self.lines_link(d)), ("Used by", self.users(d))])
                     + lean(d["lean"]) + "</section>\n")
        self.add(self.page, file, body, [("Definitions", "definitions/index.html")],
                 self.side("", contents) if contents else "")

    # Sections and augments

    def citing_clauses(self, section):
        """The clauses that cite a section, each with the places it cites there."""
        out = []
        for c in self.data["clauses"]:
            found = [s["place"] for s in c["sources"]
                     if "place" in s and s["place"].get("section") == section]
            if found:
                out.append((c, found))
        return out

    def about(self, section):
        return [f for f in self.sorted_findings
                if any(p.get("section") == section for p in f["about"])]

    def sections(self):
        """The sections that are cited, under their partitions."""
        parts = []
        for s in self.sorted_sections:
            part = s["id"].split(".")[0]
            if not parts or parts[-1][0] != part:
                parts.append((part, []))
            parts[-1][1].append(s)
        body = ('<div class="head">\n<h1>Sections of the standard</h1>\n'
                + self.filters("tbody tr", [], "Filter: a section or a rule") + "</div>\n")
        contents = []
        for part, sections in parts:
            anchor = f"partition-{part}"
            contents.append((1, f"Partition {esc(part)}", anchor))
            body += ("<section data-empties>\n"
                     + self.h2(f"Partition {esc(part)}", anchor, len(sections))
                     + table(f"Sections of Partition {part}",
                             ["Section", "Cited by", "Clauses that cite it", "Findings about it"], [
                                 (self.ref("sections", s["id"]), self.citers(s),
                                  len(self.citing_clauses(s["id"])), len(self.about(s["id"])))
                                 for s in sections]) + "</section>\n")
        self.add(self.page, "Sections of the standard", body, side=self.side("", contents))

    def citers(self, s):
        return ", ".join(self.any_ref(x, CITERS) for x in s["citedBy"]) or "none"

    def one_section(self, s):
        name = s["id"]
        citing = self.citing_clauses(name)
        body = (f"<h1>§{esc(name)}</h1>\n" + self.h2("Cited by", "cited-by")
                + f"<p>{self.citers(s)}</p>\n")
        body += self.h2("Clauses that cite it", "clauses", len(citing))
        body += table("Clauses that cite it", ["Clause", "Statement", "Places cited"], [
            (self.ref("clauses", c["id"]), self.text(c["text"]),
             "<br>".join(self.place(p) for p in found))
            for c, found in citing])
        body += self.h2("Findings about it", "findings", len(self.about(name)))
        body += table("Findings about it", ["Finding", "Kind", "Summary"], [
            (self.ref("findings", f["id"]), esc(FINDING_KINDS[f["kind"]]), self.text(f["summary"]))
            for f in self.about(name)])
        applied = [c["id"] for c in self.data["conventions"]
                   if any(p.get("section") == name for p in c["restsOn"])]
        body += self.h2("Conventions that rest on it", "conventions", len(applied))
        body += bullets([self.ref("conventions", i) for i in applied])
        body += self.h2("Headings of the augments document", "augments", len(s["augments"]))
        if not s["augments"]:
            body += "<p>None.</p>\n"
        for line in s["augments"]:
            a = self.by_line[line]
            body += (f"<h3>Line {line}: {self.text(a['area'])}, "
                     f"“{self.ref('augments', line, self.text(a['heading']))}”</h3>\n")
            # Notes that give the same reason are shown once, with every name they are for.
            reasons = {}
            for n in s["notes"]:
                if n["line"] == line:
                    reasons.setdefault(n["reason"], []).append(n["by"])
            body += table(f"Notes on line {line}", ["Note", "For"], [
                (self.text(reason), ", ".join(self.any_ref(x, CITERS) for x in names))
                for reason, names in reasons.items()]) if reasons else "<p>No note.</p>\n"
        contents = [(1, "Cited by", "cited-by"), (1, "Clauses that cite it", "clauses"),
                    (1, "Findings about it", "findings"),
                    (1, "Conventions that rest on it", "conventions"),
                    (1, "Headings of the augments document", "augments")]
        order = [x["id"] for x in self.sorted_sections]
        self.add(self.page, f"§{name}", body,
                 [("Sections of the standard", "sections/index.html")],
                 self.side("", contents, self.pager("sections", order, name)))

    def augments(self):
        rows, ids = [], []
        for a in self.data["augments"]:
            misprints = []
            for m in a["misprints"]:
                words = f"prints {self.text(m['printed'])} for {self.section(m['section'])}"
                if m["finding"] is not None:
                    words += f" (finding {self.ref('findings', m['finding'])})"
                misprints.append(words)
            rows.append((a["line"], self.text(a["area"]), self.text(a["heading"]),
                         "<br>".join(self.section(x) for x in a["amends"]),
                         "<br>".join(misprints), self.text(a["note"])))
            ids.append(f"line-{a['line']}")
        body = ('<div class="head">\n<h1>Headings of the augments document</h1>\n'
                + self.filters("tbody tr", [], "Filter: a heading or a section") + "</div>\n")
        body += table("Headings of the augments document",
                      ["Line", "Area", "Heading", "Amends", "Misprints", "Note"], rows, ids)
        self.add(self.page, "Headings of the augments document", body)

    # Identifiers

    def identifiers(self):
        lists = [("families", "Families"), ("groups", "Groups"), ("judgments", "Judgments"),
                 ("clauses", "Clauses"), ("findings", "Findings"), ("rulings", "Rulings"),
                 ("conventions", "Conventions"), ("definitions", "Definitions"),
                 ("declarations", "Declarations"), ("sections", "Sections of the standard")]
        body = ('<div class="head">\n<h1>Identifiers</h1>\n'
                + self.filters("ul.names > li", [], "Filter by a part of a name") + "</div>\n")
        contents = []
        for kind, label in lists:
            order = section_order if kind == "sections" else natural
            names = sorted((r["id"] for r in self.data[kind]), key=order)
            contents.append((1, label, kind))
            body += ("<section data-empties>\n" + self.h2(label, kind, len(names))
                     + '<ul class="names">\n'
                     + "".join(f"<li>{self.ref(kind, n)}</li>\n" for n in names)
                     + "</ul>\n</section>\n")
        contents.append((1, "Headings of the augments document", "augments"))
        body += ("<section data-empties>\n"
                 + self.h2("Headings of the augments document, by line", "augments",
                           len(self.data["augments"])) + '<ul class="names">\n'
                 + "".join("<li>" + self.ref("augments", a["line"], f"line {a['line']}") + "</li>\n"
                           for a in self.data["augments"]) + "</ul>\n</section>\n")
        self.add(self.page, "Identifiers", body, side=self.side("", contents))

    # The search file

    def search_items(self):
        """What the search finds: [kind, name, words, address] for each entry of this table,
        and nothing else of the data. The words are one field of the record, whole, without its
        marks, or nothing.

            Instruction     each form of a family but the family's own name     the family
            Rule            the family's name                                   its forms
            Judgment        its name                                            `what`
            Shared clauses  the group's name                                    `what`
            Finding         its identifier                                      `summary`
            Ruling          its identifier                                      `finding`
            Convention      its identifier                                      `statement`
            Section         its number, after the sign                          nothing
            Clause          its name                                            `text`
            Definition      its name                                            `defines`
            Declaration     its name, unless it shares a definition's entry     nothing
            Augments        the heading                                         `area`

        A subject and a tree of a judgment have an address and no entry: the families of the
        one and the judgment and the clauses of the other are found."""
        d, items = self.data, []

        def put(kind, name, words, collection, key):
            page, fragment = self.address[collection, key]
            items.append([SEARCH_KINDS.index(kind), name, plain(words, self.families),
                          page + ("#" + quote(fragment, safe="") if fragment else "")])

        for f in d["families"]:
            for form in f["forms"]:
                if form != f["id"]:
                    put("Instruction", form, f["id"], "families", f["id"])
            put("Rule", f["id"], " · ".join(f["forms"]), "families", f["id"])
        for j in d["judgments"]:
            put("Judgment", j["id"], j["what"], "judgments", j["id"])
        for g in d["groups"]:
            put("Shared clauses", g["id"], g["what"], "groups", g["id"])
        for f in self.sorted_findings:
            put("Finding", f["id"], f["summary"], "findings", f["id"])
        for r in d["rulings"]:
            put("Ruling", r["id"], r["finding"], "rulings", r["id"])
        for c in d["conventions"]:
            put("Convention", c["id"], c["statement"], "conventions", c["id"])
        for s in self.sorted_sections:
            put("Section", "§" + s["id"], "", "sections", s["id"])
        for c in d["clauses"]:
            put("Clause", c["id"], c["text"], "clauses", c["id"])
        for x in d["definitions"]:
            put("Definition", x["id"], x["defines"], "definitions", x["id"])
        # A declaration that shares the entry of a definition, having its name in its file, is
        # found as that definition. Any other has an entry of its own.
        for x in d["declarations"]:
            if self.address["declarations", x["id"]] != self.address.get(("definitions", x["id"])):
                put("Declaration", x["id"], "", "declarations", x["id"])
        for a in d["augments"]:
            put("Augments", plain(a["heading"], self.families), a["area"], "augments", a["line"])
        return items

    def search_file(self):
        """The search file: one assignment of one value, which is JSON. It carries the data's
        notice, since it repeats words of the data and can be fetched by itself. `<` is written
        as an escape, so that the file holds no tag."""
        value = {"notice": self.data["notice"], "none": self.fixed["NOTHING_FOUND"],
                 "kinds": SEARCH_KINDS, "items": self.search_items()}
        text = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
        return f"window.{SEARCH_NAME}=" + text.replace("<", "\\u003c") + ";\n"

    def notice_page(self):
        self.add(self.page, "Notice", render_notice(self.notice, self.repo("SOURCES.md")))

    # What is made only when the site's address is given

    def missing(self):
        """The page for an address that the site does not have: the search, and where to begin."""
        begin = [self.to(label, target, fragment) for label, target, fragment in NAVIGATION
                 if label in ("Home", "Rules", "Findings", "Identifiers")]
        body = ('<div class="head">\n<h1>No page at this address</h1>\n'
                f'<p class="lead">{self.say("MISSING")}</p>\n</div>\n<div class="jump">\n'
                + self.search("jump", self.fixed["JUMP"], "search big") + "</div>\n"
                '<ul class="row">\n' + "".join(f"<li>{link}</li>\n" for link in begin) + "</ul>\n")
        self.add(self.page, "No page at this address", body)

    def sitemap(self):
        """The addresses of the pages, each as the page gives it in its canonical link. The
        page for a missing address is not among them."""
        return ('<?xml version="1.0" encoding="UTF-8"?>\n'
                '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
                + "".join(f"<url><loc>{esc(self.canonical(page))}</loc></url>\n"
                          for page in self.pages if page != MISSING) + "</urlset>\n")


# ---------------------------------------------------------------------------
# The notice: exactly the Markdown that the notice file uses

class NoticeError(Exception):
    pass


NOTICE_SPAN = re.compile(
    r"`(?P<code>[^`]+)`"
    r"|\[(?P<label>`SOURCES\.md`|SOURCES\.md)\]\(SOURCES\.md\)"
    r"|\*\*(?P<bold>[^*`\[\]]+)\*\*"
    r"|\*(?P<italic>[^*`\[\]\s](?:[^*`\[\]]*[^*`\[\]\s])?)\*")
# A line that opens a construct of Markdown that the renderer does not know.
NOTICE_BLOCK = re.compile(r"\s|[-+*]\s|[0-9]+[.)]\s|```|~~~|\||#|>|([-*_=]\s*){3,}$")
NOTICE_INLINE = [
    (re.compile(r"[*`\[\]]"), "unmatched or unknown mark"),
    (re.compile(r"<[A-Za-z/!?]"), "HTML"),
    (re.compile(r"_|~~|\\"), "unknown mark"),
    (re.compile(r"&[#A-Za-z0-9]+;"), "character reference"),
    (re.compile(r"://"), "bare address"),
]


def notice_inline(text, sources):
    def plain(part):
        for pattern, what in NOTICE_INLINE:
            m = pattern.search(part)
            if m:
                raise NoticeError(f"{what} {m.group(0)!r} in {part.strip()[:60]!r}")
        return esc(part)

    out, at = [], 0
    for m in NOTICE_SPAN.finditer(text):
        out.append(plain(text[at:m.start()]))
        if m.group("code"):
            out.append(code(m.group("code")))
        elif m.group("label"):
            label = m.group("label")
            shown = code(label.strip("`")) if label.startswith("`") else esc(label)
            out.append(f'<a href="{esc(sources)}">{shown}</a>')
        elif m.group("bold"):
            out.append(f"<strong>{plain(m.group('bold'))}</strong>")
        else:
            out.append(f"<em>{plain(m.group('italic'))}</em>")
        at = m.end()
    out.append(plain(text[at:]))
    return "".join(out)


def notice_paragraphs(lines, sources):
    """The paragraphs of some lines of text, which blank lines part."""
    out, current = [], []
    for line in lines + [""]:
        if line:
            if NOTICE_BLOCK.match(line) or line.endswith("  "):
                raise NoticeError(f"a line that the renderer does not know: {line[:60]!r}")
            current.append(line)
        elif current:
            out.append(f"<p>{notice_inline(chr(10).join(current), sources)}</p>\n")
            current = []
    return "".join(out)


def notice_blocks(text):
    """Split the notice file into ("heading", level, text), ("quote", lines) and
    ("text", lines)."""
    blocks = []
    for line in text.split("\n"):
        heading = re.fullmatch(r"(#{1,3}) (\S.*)", line)
        if heading:
            blocks.append(("heading", len(heading.group(1)), heading.group(2)))
            continue
        quoted = line == ">" or line.startswith("> ")
        kind, content = ("quote", line[2:]) if quoted else ("text", line)
        if not blocks or blocks[-1][0] != kind:
            blocks.append((kind, []))
        blocks[-1][1].append(content)
    return blocks


def render_notice(text, sources):
    out = []
    for block in notice_blocks(text):
        if block[0] == "heading":
            out.append(f"<h{block[1]}>{notice_inline(block[2], sources)}</h{block[1]}>\n")
        elif block[0] == "quote":
            out.append(f"<blockquote>\n{notice_paragraphs(block[1], sources)}</blockquote>\n")
        else:
            out.append(notice_paragraphs(block[1], sources))
    return "".join(out)


def notice_quotes(text):
    """The text of each block quote of the notice file, in order, read without the renderer."""
    quotes, current = [], []
    for line in text.split("\n") + [""]:
        if line.startswith(">"):
            current.append(line[1:])
        elif current:
            quotes.append(" ".join(" ".join(current).split()))
            current = []
    return quotes


# ---------------------------------------------------------------------------
# The checks of the output

URL_ATTRIBUTES = ("href", "src", "srcset", "action")
ABSOLUTE = re.compile(r"\s*([A-Za-z][A-Za-z0-9+.-]*:|//)")
# Written so that this file does not hold the strings that it looks for.
MACHINE_PATHS = tuple(f"/{name}/" for name in ("data", "home", "tmp"))
TOOL = re.compile(rb"figma", re.I)
TOOL_ADDRESS = re.compile(rb"figma\.com", re.I)


# The elements that have no closing tag. The renderer closes every other element that it opens.
VOID = {"meta", "link", "img", "source", "br", "input", "base"}
# The address that an element is for.
NEEDED = {"a": "href", "link": "href", "img": "src", "source": "srcset", "script": "src"}


class Reader(HTMLParser):
    """What the checks need of a page: its ids, its addresses, the text of its block quotes,
    and the first fault in its tags or its links, if there is one."""

    def __init__(self, source):
        super().__init__(convert_charrefs=True)
        self.ids, self.addresses, self.quotes = [], [], []
        self.scripts = []   # the attributes of each script element
        self.bases = []     # the attributes of each base element
        self.handlers = []  # each attribute that names what to run when something happens
        self.open = []      # the elements that are open, the outermost first
        self.label = ""     # what the last link opened shows: text, or the words for an image
        self.fault = None
        self.feed(source)
        self.close()
        if self.open:
            self.found(f"<{self.open[-1]}> is never closed")

    def found(self, fault):
        self.fault = self.fault or fault

    def handle_starttag(self, tag, attributes):
        given = dict(attributes)
        if len(given) != len(attributes):
            self.found(f"<{tag}> has an attribute twice")
        if "id" in given:
            self.ids.append(given["id"] or "")
        if tag == "script":
            self.scripts.append(given)
        if tag == "base":
            self.bases.append(given)
        self.handlers += [f"<{tag} {name}>" for name in given if name.startswith("on")]
        for name in URL_ATTRIBUTES:
            if name in given or name == NEEDED.get(tag):
                value = given.get(name) or ""
                parts = value.split(",") if name == "srcset" else [value]
                if not all(part.strip() for part in parts):
                    self.found(f"<{tag}> has no address in its {name}")
                    continue
                self.addresses += [(tag, given, name, part.split()[0] if name == "srcset" else part)
                                   for part in parts]
        if tag == "a":
            if "a" in self.open:
                self.found("a link stands inside a link")
            self.label = ""
        if tag == "img":
            self.label += given.get("alt") or ""
        if tag == "blockquote":
            if "blockquote" in self.open:
                self.found("a block quote stands inside a block quote")
            self.quotes.append("")
        elif "blockquote" in self.open and tag not in ("a", "code", "strong", "em"):
            self.quotes[-1] += " "
        if tag not in VOID:
            self.open.append(tag)

    def handle_startendtag(self, tag, attributes):
        if tag in VOID:
            self.handle_starttag(tag, attributes)
        else:
            self.found(f"<{tag}/> closes itself, and is not an element that may")

    def handle_endtag(self, tag):
        if self.open[-1:] != [tag]:
            self.found(f"</{tag}> does not close the element that is open")
            return
        self.open.pop()
        if tag == "a" and not self.label.strip():
            self.found("a link shows no text and no image with a text for it")

    def handle_data(self, text):
        self.label += text
        if "blockquote" in self.open:
            self.quotes[-1] += text
        if self.open[-1:] == ["script"] and text.strip():
            self.found("a script is written into the page")


def check_html(files, readers, failures):
    """The tags of a page close in order; no link is empty or stands inside another; every link,
    image and stylesheet has an address; every id can be one, and none stands twice in a page."""
    for path, reader in readers.items():
        if reader.fault:
            failures.add("html", f"{path}: {reader.fault}")
        seen = set()
        for i in reader.ids:
            if not ANCHOR.fullmatch(i):
                failures.add("address", f"{path}: {i!r} cannot be an id")
            elif i in seen:
                failures.add("address", f"{path}: the id {i} stands twice in the page")
            seen.add(i)


def check_links(files, readers, failures):
    """Every relative address points to a file of the output and, where it has a fragment,
    to an id of that file."""
    ids = {path: set(r.ids) for path, r in readers.items()}
    for path, reader in readers.items():
        for tag, _, name, value in reader.addresses:
            if ABSOLUTE.match(value):
                continue
            if path == MISSING and value.startswith("#"):
                failures.add("link", f"{path}: {name}={value!r} is a place of the page itself; "
                             "the page has a base element, which would send it to another page")
                continue
            target, _, fragment = value.partition("#")
            target = posixpath.normpath(posixpath.join(posixpath.dirname(path), unquote(target))) \
                if target else path
            if target not in files:
                failures.add("link", f"{path}: {name}={value!r} points to no file of the output")
            elif fragment and unquote(fragment) not in ids.get(target, ()):
                failures.add("link", f"{path}: {name}={value!r} points to no id of {target}")


def check_content(files, readers, failures, base_url=""):
    """No machine path, no mention of the drawing tool, no script, nothing loaded from
    another site. `base_url` is the site's address, if the build was given one."""
    for path, content in files.items():
        for word in MACHINE_PATHS:
            if word.encode() in content:
                failures.add("content", f"{path}: contains the machine path {word}")
        # The PNG files that the assets are made of name the program that wrote them, in a
        # text chunk of the image; the assets are copied as they are. In those files only
        # the address of the program's site is refused.
        image = path.startswith("assets/") and path.endswith((".png", ".ico"))
        if (TOOL_ADDRESS if image else TOOL).search(content):
            failures.add("content", f"{path}: contains the word figma")
        if b"<script" in content.lower() and path not in readers:
            failures.add("content", f"{path}: contains a script")
    for path, reader in readers.items():
        # A page has one script element: the site's own script, by its relative address, to be
        # run after the page is read. Nothing else on a page runs anything.
        wanted = [{"src": relative(path, SCRIPT), "defer": None}]
        if reader.scripts != wanted:
            failures.add("content", f"{path}: its script elements are not the one that loads "
                         f"{SCRIPT}, {reader.scripts!r}")
        for handler in reader.handlers:
            failures.add("content", f"{path}: {handler} names something to run")
        # One page names its addresses from the site's own: the page for a missing address.
        # It has one base element, with the site's address and nothing else; no other page has
        # a base element at all.
        if reader.bases != ([{"href": base_url}] if path == MISSING else []):
            failures.add("content", f"{path}: its base elements are not as they must be, "
                         f"{reader.bases!r}")
        for tag, attributes, name, value in reader.addresses:
            if not ABSOLUTE.match(value) or tag == "base":
                continue
            if tag == "a" and name == "href":
                if value != REPOSITORY and not value.startswith(REPOSITORY + "/"):
                    failures.add("content", f"{path}: a link outside the repository, {value!r}")
            elif not (tag == "link" and attributes.get("rel") == "canonical"):
                failures.add("content", f"{path}: <{tag} {name}={value!r}> loads from another site")


PALETTE = {"#FAF4E9": "Paper", "#261E1A": "Ink", "#EDE5D8": "Board",
           "#92352D": "Wax red", "#F09B88": "Warm red"}
PALETTE_RGB = {tuple(int(h[i:i + 2], 16) for i in (1, 3, 5)) for h in PALETTE}
COLOUR_CALL = re.compile(r"(?<![\w-])(rgba|color-mix)\(((?:[^()]|\([^()]*\))*)\)", re.I)
RGBA = re.compile(r"([0-9]+)\s*,\s*([0-9]+)\s*,\s*([0-9]+)\s*,\s*(?:0|1|0?\.[0-9]+|1\.0+)")
PART = r"(#[0-9A-Fa-f]{6})(?:\s+(100|[0-9]{1,2}(?:\.[0-9]+)?)%)?"
MIX = re.compile(rf"in srgb\s*,\s*{PART}\s*,\s*{PART}")
# The other functions that a value may use. None of them can load a file or make a colour.
FUNCTIONS = {"var", "minmax", "calc", "repeat"}
# The plain words that a value may use: those that the stylesheet does use. None names a colour.
WORDS = set("""
absolute anywhere auto block border-box collapse dark flex grid hidden inline-block italic left light
max-content none nowrap solid top wrap normal
georgia serif ui-monospace sfmono-regular menlo consolas monospace palatino
auto-fill auto-fit baseline center dashed dotted inherit inline-flex pointer pre-wrap relative
space-between start static sticky uppercase
""".split())


class CssError(Exception):
    pass


def declarations(css):
    """Every declaration of the stylesheet. It may hold rules, and @media blocks that hold
    rules, and nothing else: no other at-rule, no rule inside a rule, no parenthesis without its
    other half, and no escape, which could hide a name. So every declaration is read, and nothing
    is imported.

    A string ends at the end of its line. A carriage return or a form feed ends a line too, so one
    that stands alone is refused: it could close a string that is taken here to go on."""
    css = css.replace("\r\n", "\n")
    if re.search(r"[\r\f]", css):
        raise CssError("a carriage return or a form feed that is not part of a line ending")
    css = re.sub(r"/\*.*?\*/|\"[^\"\n\\]*\"|'[^'\n\\]*'", " ", css, flags=re.S)
    stray = re.search(r"[\"'\\]|/\*", css)
    if stray:
        raise CssError(f"an escape, or a string or comment that is not closed, at {stray.group(0)}")
    blocks = []     # the blocks that are open: "@media" or "rule"
    for part, mark in re.findall(r"([^{};]*)([{};]|$)", css):
        words = " ".join(part.split())
        depth = 0
        for c in words:
            depth += (c == "(") - (c == ")")
            if depth < 0:
                break
        if depth:
            raise CssError(f"parentheses that do not balance: {words}")
        if mark == "{":
            media = re.match(r"@media(?![\w-])", words) and not blocks
            if not media and (words[:1] in ("", "@") or blocks not in ([], ["@media"])):
                raise CssError(f"a block that is not a rule, or not in its place: {words}")
            blocks.append("@media" if media else "rule")
            continue
        if words:
            if blocks[-1:] != ["rule"] or ":" not in words:
                raise CssError(f"not a declaration of a rule: {words}")
            yield words
        if mark == "}":
            if not blocks:
                raise CssError("a block is closed that is not open")
            blocks.pop()
    if blocks:
        raise CssError("a block is not closed")


def on_palette(call):
    """Whether an rgba() is a colour of the palette at an opacity from 0 to 1, or a color-mix() is
    of two of them, in sRGB, with no other argument than a percentage for each."""
    if call.group(1).lower() == "rgba":
        m = RGBA.fullmatch(call.group(2).strip())
        return bool(m) and tuple(map(int, m.groups())) in PALETTE_RGB
    m = MIX.fullmatch(call.group(2).strip())
    if not m or not {m.group(1).upper(), m.group(3).upper()} <= set(PALETTE):
        return False
    # Two percentages that come to nothing give no colour.
    return None in (m.group(2), m.group(4)) or float(m.group(2)) + float(m.group(4)) > 0


# The white space of CSS, and no other. Python's `\s` also takes the no-break space and more,
# none of which is white space in CSS; the no-break space is a letter of a name there.
SPACE = r"[ \t\n\r\f]"
# The one form in which the stylesheet may name a file: a face of the site's typeface, in a file
# of the folder of fonts. The block is read whole, and anything else in it is refused. Where
# white space may stand, the pattern is written with `_`.
FONT_FACE = (
    r'@font-face_\{_font-family:_"Newsreader";_font-style:_(?:normal|italic);_'
    r'font-weight:_[1-9]00(?: [1-9]00)?;_font-display:_swap;_'
    r'src:_url\("(?P<file>fonts/[A-Za-z0-9-]+\.woff2)"\)_format\("woff2"\);_\}'
).replace("_", SPACE + "*")
# The pieces of a stylesheet, as far as finding its font faces needs them: a comment and a
# string, which are the same two that `declarations` removes; a font face; a bracket of one of
# the three kinds; and any other character that is not white space. At each place the first
# that fits is taken, so what stands inside a comment or a string is never taken for anything
# else.
#
# CSS reads `/*` as the opening of a comment everywhere but in a string and in an address
# written without quotation marks, `url(/*)`. These patterns know the string and do not know
# the address. That is sound only because `check_stylesheet` refuses the text `url(` wherever
# it stands outside a font face that counts, and in such a face the address is in quotation
# marks.
PIECE = re.compile(
    r"(?P<comment>/\*.*?\*/)|(?P<string>\"[^\"\n\\]*\"|'[^'\n\\]*')"
    r"|(?P<face>" + FONT_FACE + r")|(?P<bracket>[{}\[\]()])|(?P<other>[^ \t\n\r\f])", re.S)
PAIRS = {"{": "}", "[": "]", "(": ")"}


# The licence that the font files come under. It stands with them, and is copied with them.
FONT_LICENCE = "OFL.txt"


def font_faces(css):
    """The stylesheet without its font faces, and the files that they name.

    A font face counts only where a browser reads one: as a statement of the stylesheet itself,
    of the one permitted form. So it stands outside every comment and every string; outside
    every block, an `@media` block too; and at the beginning of a statement, with nothing
    before it but white space and comments since the beginning of the stylesheet, or since the
    brace that closed the last statement. A brace closes a statement only if it closes a brace,
    and no brace, square bracket or parenthesis is then left open: in `p[{}` the square bracket
    is open, and no statement has ended. A closing bracket that does not fit the last one
    opened closes nothing, as in CSS. White space is CSS's own: a no-break space is a letter.

    What is written like a font face anywhere else is left in the stylesheet, and so is a font
    face of another form. `check_stylesheet` then fails on its `url(`."""
    named, out, at, opened, clean = [], [], 0, [], True
    for piece in PIECE.finditer(css):
        if piece.group("comment"):
            continue
        if piece.group("face") and clean:
            named.append(piece.group("file"))
            out += [css[at:piece.start()], " "]
            at = piece.end()
            continue
        bracket = piece.group("bracket")
        closes = bool(bracket) and bool(opened) and PAIRS[opened[-1]] == bracket
        if closes:
            opened.pop()
        elif bracket in PAIRS:
            opened.append(bracket)
        # A statement can begin here only after a brace that closes one, with nothing left open.
        clean = closes and bracket == "}" and not opened
    return "".join(out) + css[at:], named


def check_stylesheet(css, failures, fonts=None):
    """The font faces of the stylesheet name files that the site has, and the rest of it is as
    `check_rules` says.

    Before the rest is read, the text `url(`, in any case of its letters, must stand nowhere in
    it: not in a rule, not before a block, not in a comment and not in a string. It is looked
    for in the stylesheet as written, with only the font faces that count taken out. An address
    written without quotation marks is the one place, besides a string, where CSS does not read
    `/*` as the opening of a comment, so with such an address in the text a rule could stand
    where this builder sees a comment. Without one, the builder's comments are CSS's. If the
    text is found, the rest of the stylesheet is not read, since its comments cannot be
    trusted; a font file that is not among the site's is reported all the same."""
    rest, named = font_faces(css)
    for name in named:
        if fonts is not None and name not in fonts:
            failures.add("css", f"the stylesheet names the font file {name}, which is not among "
                         "the files of the site")
    stray = re.search(r"url\(", rest, flags=re.I)
    if stray:
        around = " ".join(rest[max(0, stray.start() - 24):stray.end() + 24].split())
        failures.add("css", f"url( stands where it may not, at: {around}. It may stand only in "
                     "a font face that is a statement of the stylesheet itself, and not in a "
                     "comment or a string")
        return
    check_rules(rest, failures)


def check_rules(css, failures):
    """The stylesheet has the form that `declarations` reads; every colour is one of the
    palette's five, or an rgba() or a color-mix() of them; and a value uses no other function than
    those of FUNCTIONS and no other word than those of WORDS, so that none loads a file or names a
    colour."""
    try:
        found = list(declarations(css))
    except CssError as e:
        failures.add("css", str(e))
        return
    for declaration in found:
        value = declaration.partition(":")[2]
        wrong = [c.group(0) for c in COLOUR_CALL.finditer(value) if not on_palette(c)]
        value = COLOUR_CALL.sub(" ", value)
        wrong += [h for h in re.findall(r"#[0-9A-Za-z]+", value) if h.upper() not in PALETTE]
        for colour in wrong:
            failures.add("palette", f"{colour} is not on the palette ({declaration})")
        # Each name, with the parenthesis after it if it is a function. A custom property, whose
        # name begins with two hyphens, is not looked for: its value is checked where it is set.
        # But a name of that form before a parenthesis is a function, and no function has one.
        names = re.findall(r"(?<![\w#-])(-?[^\W\d][\w-]*)(\(?)", value)
        functions = [n for n, call in names if call and n.lower() not in FUNCTIONS]
        functions += re.findall(r"(?<![\w#-])(--[\w-]*)\(", value)
        for name in functions:
            failures.add("css", f"{name}() is not a function that the stylesheet may use "
                         f"({declaration})")
        if not functions:       # what stands inside an unknown function says nothing more
            for name in [n for n, call in names if not call and n.lower() not in WORDS]:
                failures.add("css", f"{name} is not a word that the stylesheet may use "
                             f"({declaration})")


def check_notice(notice, page, failures):
    """The block quotes of the page are those of the notice file, one to one, in order and word
    for word."""
    wanted = notice_quotes(notice)
    shown = [" ".join(q.split()) for q in Reader(page).quotes]
    if not wanted:
        failures.add("notice", "the notice file has no block quote")
    for i in range(max(len(wanted), len(shown))):
        if wanted[i:i + 1] != shown[i:i + 1]:
            words = f"beginning {wanted[i][:40]!r}" if i < len(wanted) else "that is not in the file"
            failures.add("notice", f"block quote {i + 1}, {words}: notice.html does not have the "
                         "block quotes of the notice file, in order and word for word")
            break


def check_copies(files, originals, failures):
    """Every copied file, read back from the output folder, is byte for byte its original."""
    for path, original in originals.items():
        if files.get(path) != original:
            failures.add("copy", f"{path} differs from the file it is a copy of")


def check_same(first, second, failures):
    """Two renderings of the same data are the same."""
    for path in sorted(set(first) | set(second)):
        if first.get(path) != second.get(path):
            failures.add("determinism", f"{path}: two renderings differ")


# ---------------------------------------------------------------------------
# Assets

def read_assets(folder, wanted, failures, check="asset", last="pixels", to="assets/"):
    """The bytes of each file wanted of a folder, after checking its size and SHA-256 against
    the folder's manifest. By default the brand's assets; the font files are read the same
    way, under a check, a last column and a place in the output of their own."""
    manifest = {}
    lines = read_text(folder / "MANIFEST.tsv").splitlines()
    if not lines or lines[0].split("\t") != ["path", "bytes", "sha256", last]:
        failures.add(check, f"MANIFEST.tsv: its columns are not path, bytes, sha256, {last}")
        return {}
    for line in lines[1:]:
        fields = line.split("\t")
        if len(fields) != 4:
            failures.add(check, f"MANIFEST.tsv: a line of {len(fields)} fields")
            continue
        if not re.fullmatch(r"[0-9]+", fields[1]):
            failures.add(check, f"MANIFEST.tsv: the size of {fields[0]} is not a number")
        elif not re.fullmatch(r"[0-9a-f]{64}", fields[2]):
            failures.add(check, f"MANIFEST.tsv: the digest of {fields[0]} is not 64 "
                         "hexadecimal digits")
        elif fields[0] in manifest:
            failures.add(check, f"MANIFEST.tsv: {fields[0]} is on two lines")
        manifest.setdefault(fields[0], (fields[1], fields[2]))
    out = {}
    for name in wanted:
        if name not in manifest:
            failures.add(check, f"{name}: not in MANIFEST.tsv")
            continue
        try:
            content = (folder / name).read_bytes()
        except OSError:
            failures.add(check, f"{name}: cannot be read")
            continue
        size, digest = manifest[name]
        if str(len(content)) != size:
            failures.add(check, f"{name}: {len(content)} bytes, and MANIFEST.tsv says {size}")
        if hashlib.sha256(content).hexdigest() != digest:
            failures.add(check, f"{name}: its SHA-256 is not the one in MANIFEST.tsv")
        out[to + name] = content
    return out


# ---------------------------------------------------------------------------
# Writing

def resolve_out(given):
    """The folder that --out names, with every link on the way to it followed. Every later step
    uses this path and not the one given."""
    if ".." in given.parts:
        raise UsageError(f"--out {given}: has a '..' in it")
    if given.is_symlink():
        raise UsageError(f"--out {given}: is a link")
    return given.resolve()


def check_vacant(out):
    """The output folder must be missing or empty. Nothing in any other is touched."""
    if os.path.lexists(out) and (not out.is_dir() or any(out.iterdir())):
        raise UsageError(f"--out {out}: not an empty folder. Remove it, or name another; the "
                         "builder deletes nothing")


def check_unmoved(out):
    if out.resolve() != out:
        raise UsageError(f"--out {out}: a link has appeared on the way to it")


def make_folder(out):
    """Make the output folder, unless it is there and empty. This is decided now, since the pages
    took time to render: before any folder is made on the way to it, and again after.

    What the builder does not guard against is another process that puts a link in the place of a
    folder between one of these checks and the call that follows it, or while the files are being
    written. What it writes then goes where the link leads, though it still replaces nothing."""
    check_unmoved(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    check_unmoved(out)
    check_vacant(out)
    if not out.exists():
        out.mkdir()


def write_new(path, content):
    """Write a file that is not there yet. Nothing that stands in its place is opened: neither
    a file nor what a link leads to."""
    with open(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o666), "wb") as f:
        f.write(content)


def write_output(out, files):
    """Write the files into the empty folder `out`. Every folder and every file is new: if
    anything stands in the place of one, this fails."""
    made = {"."}
    for name, content in sorted(files.items()):
        for parent in map(str, reversed(Path(name).parents)):
            if parent not in made:
                (out / parent).mkdir()
                made.add(parent)
        write_new(out / name, content)


def read(path):
    try:
        return Path(path).read_bytes()
    except OSError as e:
        raise UsageError(f"{path}: {e.strerror}") from e


def read_text(path):
    try:
        return read(path).decode("utf-8")
    except UnicodeDecodeError as e:
        raise UsageError(f"{path}: not in UTF-8") from e


# ---------------------------------------------------------------------------
# The build

def render_files(data, address, commit, base_url, notice, text):
    """The pages, and the search file, which is made from the same data."""
    site = Site(data, address, commit, base_url, notice, text)
    files = {path: text.encode("utf-8") for path, text in site.render().items()}
    files[SEARCH_FILE] = site.search_file().encode("utf-8")
    if base_url:
        files[SITEMAP] = site.sitemap().encode("utf-8")
    return files


def check_output(files, notice, css, failures, base_url=""):
    readers = {path: Reader(content.decode("utf-8")) for path, content in files.items()
               if path.endswith(".html")}
    check_html(files, readers, failures)
    check_links(files, readers, failures)
    check_content(files, readers, failures, base_url)
    check_stylesheet(css, failures, {path for path in files if path.startswith("fonts/")})
    check_notice(notice, files["notice.html"].decode("utf-8"), failures)


def build(options, failures, css_path):
    try:
        out = resolve_out(options.out)
        check_vacant(out)       # so that a folder in use is refused before the work
    except OSError as e:
        raise UsageError(f"--out {options.out}: {e}") from e
    raw = read(options.data)
    try:
        data = json.loads(raw.decode("utf-8"))
    except ValueError as e:
        failures.add("data", f"not a JSON file in UTF-8: {e}")
        raise Stop() from e
    notice = read_text(options.notice)
    css = read_text(css_path)
    # The text file stands beside the stylesheet, as the script and the fonts do.
    raw_text = read(css_path.parent / TEXT_FILE)

    check_shape(data, SCHEMA, "", failures)
    failures.stop_if_any()
    for where in lone_surrogates(data):
        failures.add("data", f"{where}: half of a surrogate pair, which no page can hold")
    if not any(f["clauses"] for f in data["families"]):
        failures.add("data", "no family of instructions has a clause, and the first page takes "
                     "one clause apart as its example")
    check_markup(data, failures)
    text = check_text(raw_text, failures)
    check_notice_of_data(data, notice, failures)
    outside = check_references(data, failures)
    address = assign_addresses(data, failures)
    wanted = ASSETS + ([PREVIEW] if options.base_url else [])
    originals = read_assets(options.assets, wanted, failures)
    # The font files that the stylesheet names stand in the folder of fonts beside it, with
    # their licence and a manifest. Each is checked against the manifest and copied as it is;
    # nothing else of the folder is copied. A stylesheet that names no font file needs no folder.
    faces = [name.removeprefix("fonts/") for name in font_faces(css)[1]]
    if faces:
        originals.update(read_assets(css_path.parent / "fonts", faces + [FONT_LICENCE], failures,
                                     "font", "source", "fonts/"))
    failures.stop_if_any()

    originals[DATA_FILE] = raw
    originals[STYLESHEET] = css.encode("utf-8")
    # The script stands beside the stylesheet, and is copied as it is.
    originals[SCRIPT] = read(css_path.parent / SCRIPT)
    try:
        files = render_files(data, address, options.commit, options.base_url, notice, text)
        again = render_files(data, address, options.commit, options.base_url, notice, text)
    except NoticeError as e:
        failures.add("notice", str(e))
        raise Stop() from e
    check_same(files, again, failures)
    pages = sum(path.endswith(".html") for path in files)
    files.update(originals)
    check_output(files, notice, css, failures, options.base_url)
    failures.stop_if_any()

    try:
        make_folder(out)
    except OSError as e:
        raise UsageError(f"--out {out}: {e}") from e
    try:
        write_output(out, files)
        written = {name: (out / name).read_bytes() for name in originals}
    except OSError as e:
        raise UsageError(f"--out {out}: {e}. The folder is incomplete, and must be removed before "
                         "the next build") from e
    check_copies(written, originals, failures)
    failures.stop_if_any()
    return (f"Built {pages} pages and {len(originals)} copied files, "
            f"{sum(map(len, files.values()))} bytes, from commit {options.commit[:12]}; "
            f"{sum(outside.values())} references go outside the data.")


def parse(arguments):
    parser = argparse.ArgumentParser(
        prog="build.py", description="Build the documentation site of Codicil.")
    parser.add_argument("--data", required=True, type=Path, help="the data file, codicil.json")
    parser.add_argument("--assets", required=True, type=Path, help="the folder of brand assets")
    parser.add_argument("--notice", required=True, type=Path, help="the notice file, NOTICE.md")
    parser.add_argument("--out", required=True, type=Path, help="the folder to write")
    parser.add_argument("--commit", required=True, help="the full hash of the built commit")
    parser.add_argument("--base-url", default="",
                        help="the site's address: for link previews, for the page that the "
                             "host shows at a missing address, and for the sitemap")
    options = parser.parse_args(arguments)
    if not re.fullmatch(r"[0-9a-f]{40}", options.commit):
        parser.error("--commit: not a full commit hash (40 hexadecimal digits, small letters)")
    if options.base_url:
        if not re.fullmatch(r"https?://[A-Za-z0-9.-]+(:[0-9]+)?(/[A-Za-z0-9._~/-]*)?",
                            options.base_url):
            parser.error("--base-url: not an absolute http or https address")
        options.base_url = options.base_url.rstrip("/") + "/"
    return options


def main(arguments=None, css_path=Path(__file__).resolve().parent / STYLESHEET):
    options = parse(arguments)
    failures = Failures()
    try:
        print(build(options, failures, css_path))
    except Stop:
        print("\n".join(failures.lines))
        return 1
    except UsageError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(errors="backslashreplace")
    sys.exit(main())
