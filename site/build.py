#!/usr/bin/env python3
"""Build the documentation site of Codicil as static HTML.

    python3 site/build.py --data docs/generated/codicil.json --assets assets \\
        --notice NOTICE.md --out _site --commit SHA [--base-url URL]

The project data on the pages comes from the file given as --data and from nothing else.
Besides it, the builder reads the asset files that it copies and their manifest, the
stylesheet beside this file, and the notice file. Standard library only; no network.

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
# the data: what stands here is titles, headings and labels.

REPOSITORY = "https://github.com/pcshrosbree/codicil"
TITLE = "Codicil"
TAGLINE = "A formal reading of CIL verification"
STATUS = "Nothing here is yet a reference for any instruction."
STATUS_TARGET = "README.md#status-work-in-progress"

# Hand-written pages of the repository. They are linked at the built commit, never opened.
DOCUMENTS = [
    ("README.md", "blob"),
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
    ("Groups", "index.html", "groups"),
    ("Judgments", "index.html", "judgments"),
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
EFFECTS = {
    "acceptsMore": "accepts something the working choice rejects",
    "rejectsMore": "rejects something the working choice accepts",
    "verdictOnly": "changes only the verdict of a rejection (invalid or unverifiable)",
    "notEstablished": "has no established effect on a verdict",
}
# What `couldReject` means on the page of a rule or of a judgment that cites the finding. The
# generator's page of findings does not show the flag, and neither does a finding's page here.
ACCEPTANCE_RESTS = "an acceptance rests on it"
WOULD_REJECT = "a reading of it would reject more"
# What the index of the rules says of the subjects that it groups the families under.
SUBJECTS_NOTE = ("The families are grouped by subject, so that a rule can be found. The grouping is "
                 "the project’s own, and is no reading of the standard.")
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
BREAKS = re.compile("[\n\r\v\f\x85\u2028\u2029]")


class MarkupError(Exception):
    pass


def spans(text, families):
    """Split a string into ("text", s), ("code", s) and ("rule", label, family)."""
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
            if not rule or rule.group(1) not in families:
                raise MarkupError(f"unknown link {m.group(0)}")
            if not m.group(1).strip():
                raise MarkupError(f"link with an empty label {m.group(0)}")
            words(part[at:m.start()])
            out.append(("rule", m.group(1), rule.group(1)))
            at = m.end()
        words(part[at:])

    at = 0
    for m in SPAN.finditer(text):
        plain(text[at:m.start()])
        out.append(("code", m.group(1)))
        at = m.end()
    plain(text[at:])
    return [s for s in out if s[1]]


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
    # A subject has no page of its own: it is a heading of the index of the rules.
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


class Site:
    """The pages, from the data. Everything here assumes that the data has been checked."""

    def __init__(self, data, address, commit, base_url, notice):
        self.data = data
        self.address = address
        self.commit = commit
        self.base_url = base_url
        self.notice = notice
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

    def add(self, path, title, body, trail=()):
        """Wrap the body of the page being rendered and keep it."""
        assert path == self.page
        name = TITLE if title == TITLE else f"{title} – {TITLE}"

        def asset(name):
            return esc(relative(path, "assets/" + name))

        head = [
            '<meta charset="utf-8">',
            '<meta name="viewport" content="width=device-width, initial-scale=1">',
            '<meta name="color-scheme" content="light dark">',
            f"<title>{esc(name)}</title>",
            f'<meta name="description" content="{esc(TAGLINE)}">',
            f'<link rel="stylesheet" href="{esc(relative(path, STYLESHEET))}">',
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
        if self.base_url:
            url = self.base_url + ("" if path == "index.html" else path)
            head += [
                f'<link rel="canonical" href="{esc(url)}">',
                f'<meta property="og:url" content="{esc(url)}">',
                f'<meta property="og:image" content="{esc(self.base_url)}assets/{PREVIEW}">',
                '<meta property="og:image:width" content="1200">',
                '<meta property="og:image:height" content="630">',
                f'<meta property="og:image:alt" content="{esc(TITLE)}">',
            ]
        nav = "".join(
            "<li>" + (f'<a href="{esc(relative(path, target))}" aria-current="page">{label}</a>'
                      if target == path and not fragment else self.to(label, target, fragment))
            + "</li>\n" for label, target, fragment in NAVIGATION)
        crumbs = ""
        if trail:
            crumbs = ('<p class="trail">' + " / ".join(self.to(esc(label), target)
                                                       for label, target in trail) + "</p>\n")
        self.pages[path] = (
            '<!DOCTYPE html>\n<html lang="en">\n<head>\n' + "\n".join(head) + "\n</head>\n<body>\n"
            '<a class="skip" href="#main">Skip to the content</a>\n'
            "<header>\n"
            f'<a class="logo" href="{esc(relative(path, "index.html"))}"><picture>'
            f'<source media="(prefers-color-scheme: dark)" srcset="{asset(LOGO_DARK)}">'
            f'<img src="{asset(LOGO)}" alt="{TITLE}" width="248"></picture></a>\n'
            f'<nav aria-label="Site">\n<ul>\n{nav}</ul>\n</nav>\n'
            f'<p class="status">{STATUS} <a href="{esc(self.repo(STATUS_TARGET))}">'
            "Status, in the repository’s README</a></p>\n"
            f'</header>\n<main id="main">\n{crumbs}{body}</main>\n<footer>\n'
            f'<p>Built from commit <a href="{REPOSITORY}/commit/{self.commit}">'
            f"<code>{self.commit[:12]}</code></a>. {self.to('Notice', 'notice.html')}. "
            f"{self.to('The data of these pages', DATA_FILE)}. "
            f'<a href="{REPOSITORY}">The repository</a>.</p>\n</footer>\n</body>\n</html>\n')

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
        for path, write, arguments in jobs:
            self.page = path
            self.here = set()
            write(*arguments)
        return self.pages

    # Home

    def home(self):
        d = self.data
        rows = [
            (self.to("Families of instructions", "rules/index.html"), "families"),
            (self.to("Groups of shared clauses", "index.html", "groups"), "groups"),
            (self.to("Judgments on a whole method", "index.html", "judgments"), "judgments"),
            (self.to("Clauses of the rules, groups and judgments", "identifiers.html", "clauses"),
             "clauses"),
            (self.to("Findings", "findings/index.html"), "findings"),
            (self.to("Rulings", "rulings.html"), "rulings"),
            (self.to("Conventions", "conventions.html"), "conventions"),
            (self.to("Shared definitions, by file", "definitions/index.html"), "definitions"),
            (self.to("Declarations that the rules use, by file", "definitions/index.html"),
             "declarations"),
            (self.to("Sections of the standard", "sections/index.html"), "sections"),
            (self.to("Headings of the augments document", "augments.html"), "augments"),
        ]
        body = f"<h1>{TITLE}</h1>\n<p class=\"tagline\">{TAGLINE}</p>\n"
        body += "<h2>Lists</h2>\n"
        body += table("Lists", ["List", "Entries"], [(link, len(d[k])) for link, k in rows])
        body += "<h2>Findings by kind</h2>\n"
        body += table("Findings by kind", ["Kind", "Findings"], [
            (self.to(esc(FINDING_KINDS[k]), f"findings/{k}.html"),
             sum(f["kind"] == k for f in d["findings"])) for k in self.kinds])
        body += '<h2 id="groups">Groups of shared clauses</h2>\n'
        body += table("Groups of shared clauses", ["Group", "What it is", "Clauses"], [
            (self.ref("groups", g["id"]), self.text(g["what"]), len(g["clauses"]))
            for g in d["groups"]])
        body += '<h2 id="judgments">Judgments on a whole method</h2>\n'
        body += table("Judgments on a whole method", ["Judgment", "What it is", "Clauses"], [
            (self.ref("judgments", j["id"]), self.text(j["what"]),
             sum(len(t["clauses"]) for t in j["trees"])) for j in d["judgments"]])
        body += "<h2>Documents in the repository</h2>\n"
        body += bullets(f'<a href="{esc(self.repo(path, view))}">{code(path)}</a>'
                        for path, view in DOCUMENTS)
        body += "<h2>Data</h2>\n"
        body += bullets([self.to(f"{code(DATA_FILE)}, the data that these pages show", DATA_FILE)])
        self.add(self.page, TITLE, body)

    # Rules, groups and judgments

    def rules(self):
        """The families under their subjects, in the order of the subjects and, within each, of
        its list: the data gives both."""
        family = {f["id"]: f for f in self.data["families"]}
        body = f"<h1>Families of instructions</h1>\n<p>{SUBJECTS_NOTE}</p>\n"
        for s in self.data["subjects"]:
            label = f"Families of instructions: {s['title']}"
            body += f'<h2 id="{esc(s["id"])}">{self.text(s["title"])}</h2>\n'
            body += table(label, ["Family", "Forms", "Described in", "Clauses", "Open points",
                                  "Written by"], [
                (self.ref("families", f["id"]), ", ".join(map(code, f["forms"])),
                 self.place(f["describedIn"]), len(f["clauses"]), len(f["openPoints"]),
                 esc(WRITTEN_BY[f["writtenBy"]])) for f in map(family.get, s["families"])])
        self.add(self.page, "Rules", body)

    @staticmethod
    def kind_of(c):
        if c["kind"] == "requires":
            return f"condition; <strong>{esc(VERDICTS[c['verdict']])}</strong> if it fails"
        if c["kind"] == "defines":
            return "defines part of the result" if c["line"] == "note" else "defines the result"
        return "records what is accepted"

    def clause_table(self, label, ids):
        return table(label, ["Clause", "Line", "Kind", "Statement"], [
            (self.ref("clauses", i), esc(self.clauses[i]["line"]), self.kind_of(self.clauses[i]),
             self.text(self.clauses[i]["text"])) for i in ids])

    def clause_entries(self, ids, level):
        out = []
        for i in ids:
            c = self.clauses[i]
            pairs = [("Line", esc(c["line"])), ("Kind", self.kind_of(c))]
            if c["needs"]:
                pairs.append(("Needs", ", ".join(self.ref("clauses", n) for n in c["needs"])))
            if c["leftOut"] is not None:
                pairs.append(("Left out", self.text(c["leftOut"])))
            pairs.append(("Sources", bullets(self.source(s) for s in c["sources"])))
            pairs.append(("Rests on", self.text(c["basis"])))
            out.append(f'<section class="entry" id="{esc(i)}">\n<h{level}>{self.ref("clauses", i)}'
                       f"</h{level}>\n<p>{self.text(c['text'])}</p>\n{lean(c['lean'])}"
                       f"{facts(pairs)}</section>\n")
        return "".join(out)

    def used_by(self, name):
        return [d["id"] for d in self.data["declarations"] if name in d["usedBy"]]

    def uses(self, name):
        links = [self.ref("declarations", i) for i in self.used_by(name)]
        return f"<p>{', '.join(links)}</p>\n" if links else "<p>None.</p>\n"

    def finding_table(self, label, ids, mark=""):
        """A table of findings. `mark` stands beside each finding that has a reading which
        could reject what the working choice accepts; the words are the generator's own."""
        return table(label, ["Finding", "Kind", "Working choice"], [
            (self.ref("findings", i) + (f" ({mark})" if mark and self.findings[i]["couldReject"]
                                        else ""),
             esc(FINDING_KINDS[self.findings[i]["kind"]]),
             self.text(self.findings[i]["workingChoice"])) for i in ids])

    def family(self, f):
        self.here = set(f["clauses"])
        body = f"<h1>{code(f['id'])}</h1>\n"
        body += facts([
            ("Forms", ", ".join(map(code, f["forms"]))),
            ("Parameters", self.text(f["parameters"])),
            ("Described in", self.place(f["describedIn"])),
            ("Written by", esc(WRITTEN_BY[f["writtenBy"]])),
        ])
        body += "<h2>Clauses</h2>\n" + self.clause_table("Clauses", f["clauses"])
        body += "<h2>The rule in Lean</h2>\n"
        body += f"<p>{code(f['rule']['id'])}</p>\n" + lean(f["rule"]["lean"])
        body += "<h2>Each clause, with its sources</h2>\n" + self.clause_entries(f["clauses"], 3)
        if f["crossVerdict"] or f["crossVerdictReason"] is not None:
            body += "<h2>Validity clauses that need a verifiability clause</h2>\n"
            body += table("Validity clauses that need a verifiability clause", ["Clause", "Needs"], [
                (self.ref("clauses", x["clause"]), self.ref("clauses", x["needs"]))
                for x in f["crossVerdict"]])
            if f["crossVerdictReason"] is not None:
                body += f"<p>{self.text(f['crossVerdictReason'])}</p>\n"
        body += "<h2>Open points</h2>\n" + bullets(self.text(p) for p in f["openPoints"])
        body += "<h2>Findings that its clauses cite</h2>\n"
        body += self.finding_table("Findings that its clauses cite", f["findings"],
                                   ACCEPTANCE_RESTS)
        body += "<h2>Declarations that it uses</h2>\n" + self.uses(f["id"])
        self.add(self.page, f["id"], body, [("Rules", "rules/index.html")])

    def group(self, g):
        self.here = set(g["clauses"])
        body = f"<h1>Shared clauses: {code(g['id'])}</h1>\n<p>{self.text(g['what'])}</p>\n"
        body += "<h2>Clauses</h2>\n" + self.clause_table("Clauses", g["clauses"])
        body += "<h2>Each clause, with its sources</h2>\n" + self.clause_entries(g["clauses"], 3)
        body += "<h2>Declarations that it uses</h2>\n" + self.uses(g["id"])
        self.add(self.page, f"Shared clauses: {g['id']}", body, [("Home", "index.html")])

    def judgment(self, j):
        self.here = {c for t in j["trees"] for c in t["clauses"]}
        body = f"<h1>Judgment: {code(j['id'])}</h1>\n<p>{self.text(j['what'])}</p>\n"
        body += facts([
            ("Trees", ", ".join(self.to(code(t["site"]), self.page, tree_anchor(t["site"]))
                                for t in j["trees"])),
            ("Written by", esc(WRITTEN_BY[j["writtenBy"]])),
        ])
        for t in j["trees"]:
            label = f"Clauses of the tree {t['site']}"
            body += f'<h2 id="{esc(tree_anchor(t["site"]))}">The tree {code(t["site"])}</h2>\n'
            body += f"<p>{self.text(t['about'])}</p>\n" + self.clause_table(label, t["clauses"])
            body += f"<h3>The tree in Lean</h3>\n<p>{code(t['id'])}</p>\n" + lean(t["lean"])
            body += "<h3>Each clause, with its sources</h3>\n"
            body += self.clause_entries(t["clauses"], 4)
        body += "<h2>Definitions written with it</h2>\n"
        body += bullets(self.ref("definitions", i) for i in j["definitions"])
        body += "<h2>Findings that its clauses cite</h2>\n"
        # As the generator does: no acceptance rests on a judgment that states no condition.
        conditions = any(self.clauses[c]["kind"] != "defines" for c in self.here)
        body += self.finding_table("Findings that its clauses cite", j["findings"],
                                   ACCEPTANCE_RESTS if conditions else WOULD_REJECT)
        body += "<h2>Findings that no clause cites</h2>\n"
        body += self.finding_table("Findings that no clause cites", j["notCited"])
        body += "<h2>Declarations that it uses</h2>\n" + self.uses(j["id"])
        self.add(self.page, f"Judgment: {j['id']}", body, [("Home", "index.html")])

    # Findings, rulings and conventions

    def finding_list(self, kind):
        chosen = [f for f in self.sorted_findings if kind is None or f["kind"] == kind]
        label = "Findings" if kind is None else f"Findings: {FINDING_KINDS[kind]}"
        body = f"<h1>{esc(label)}</h1>\n<ul class=\"row\">\n"
        for k in [None] + self.kinds:
            name = "all" if k is None else FINDING_KINDS[k]
            count = sum(k is None or f["kind"] == k for f in self.sorted_findings)
            target = f"findings/{'index' if k is None else k}.html"
            current = ' aria-current="page"' if k == kind else ""
            body += (f'<li><a href="{esc(relative(self.page, target))}"{current}>'
                     f"{esc(name)}</a> ({count})</li>\n")
        body += "</ul>\n"
        body += table(label, ["Finding", "Kind", "Summary", "Clauses", "Ruling"], [
            (self.ref("findings", f["id"]), esc(FINDING_KINDS[f["kind"]]), self.text(f["summary"]),
             len(f["clauses"]), self.ref("rulings", f["ruling"]) if f["ruling"] else "none")
            for f in chosen])
        self.add(self.page, label, body,
                 [("Findings", "findings/index.html")] if kind else ())

    def finding(self, f):
        body = f"<h1>{esc(f['id'])}</h1>\n<p>{self.text(f['summary'])}</p>\n"
        body += facts([
            ("Kind", self.to(esc(FINDING_KINDS[f["kind"]]), f"findings/{f['kind']}.html")),
            ("Ruling", self.ref("rulings", f["ruling"]) if f["ruling"] else "none"),
            ("Convention", self.ref("conventions", f["convention"]) if f["convention"] else "none"),
        ])
        body += f"<h2>Working choice</h2>\n<p>{self.text(f['workingChoice'])}</p>\n"
        body += "<h2>Other readings</h2>\n"
        if f["readings"]:
            body += "<ol>\n" + "".join(
                f"<li><p>{self.text(r['reading'])}</p>\n<p>Effect: this reading "
                f"{esc(EFFECTS[r['effect']])}.</p></li>\n" for r in f["readings"]) + "</ol>\n"
        else:
            body += "<p>None.</p>\n"
        body += "<h2>Passages it is about</h2>\n" + bullets([self.place(p) for p in f["about"]])
        body += "<h2>Clauses that cite it</h2>\n"
        body += self.clause_table("Clauses that cite it", f["clauses"])
        body += "<h2>Definitions that depend on it</h2>\n"
        body += bullets([self.ref("definitions", d["id"]) for d in self.data["definitions"]
                         if f["id"] in d["findings"]])
        if f["pending"] is not None:
            body += f"<h2>Pending</h2>\n<p>{self.text(f['pending'])}</p>\n"
        self.add(self.page, f["id"], body, [("Findings", "findings/index.html")])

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
        self.add(self.page, "Rulings", body)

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
        self.add(self.page, "Conventions", body)

    # Definitions

    def definitions(self):
        body = "<h1>Definitions</h1>\n<h2>Files</h2>\n"
        d = self.data
        body += table("Files", ["File", "Shared definitions", "Declarations that the rules use"], [
            (self.to(code(file), definition_page(file)),
             sum(x["file"] == file for x in d["definitions"]),
             sum(x["file"] == file for x in d["declarations"])) for file in self.files])
        body += "<h2>Shared definitions</h2>\n"
        body += table("Shared definitions", ["Definition", "Defines", "Written by"], [
            (self.ref("definitions", x["id"]), self.text(x["defines"]),
             esc(WRITTEN_BY[x["writtenBy"]])) for x in d["definitions"]])
        self.add(self.page, "Definitions", body)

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
        if defined:
            body += "<h2>Shared definitions</h2>\n"
        for d in defined:
            same = declared.pop(d["id"], None)
            pairs = [("Defines", self.text(d["defines"])),
                     ("Written by", esc(WRITTEN_BY[d["writtenBy"]]))]
            if d["onFail"] is not None:
                pairs.append(("Verdict if it fails", esc(VERDICTS[d["onFail"]])))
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
            body += "<h2>Declarations that the rules use</h2>\n"
        for d in declared.values():
            body += (f'<section class="entry" id="{esc(d["id"])}">\n<h3>{code(d["id"])}</h3>\n'
                     + facts([("Source", self.lines_link(d)), ("Used by", self.users(d))])
                     + lean(d["lean"]) + "</section>\n")
        self.add(self.page, file, body, [("Definitions", "definitions/index.html")])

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
        body = "<h1>Sections of the standard</h1>\n"
        body += table("Sections of the standard",
                      ["Section", "Cited by", "Clauses that cite it", "Findings about it"], [
                          (self.ref("sections", s["id"]), self.citers(s),
                           len(self.citing_clauses(s["id"])), len(self.about(s["id"])))
                          for s in self.sorted_sections])
        self.add(self.page, "Sections of the standard", body)

    def citers(self, s):
        return ", ".join(self.any_ref(x, CITERS) for x in s["citedBy"]) or "none"

    def one_section(self, s):
        name = s["id"]
        body = f"<h1>§{esc(name)}</h1>\n<h2>Cited by</h2>\n<p>{self.citers(s)}</p>\n"
        body += "<h2>Clauses that cite it</h2>\n"
        body += table("Clauses that cite it", ["Clause", "Statement", "Places cited"], [
            (self.ref("clauses", c["id"]), self.text(c["text"]),
             "<br>".join(self.place(p) for p in found))
            for c, found in self.citing_clauses(name)])
        body += "<h2>Findings about it</h2>\n"
        body += table("Findings about it", ["Finding", "Kind", "Summary"], [
            (self.ref("findings", f["id"]), esc(FINDING_KINDS[f["kind"]]), self.text(f["summary"]))
            for f in self.about(name)])
        applied = [c["id"] for c in self.data["conventions"]
                   if any(p.get("section") == name for p in c["restsOn"])]
        body += "<h2>Conventions that rest on it</h2>\n"
        body += bullets([self.ref("conventions", i) for i in applied])
        body += "<h2>Headings of the augments document</h2>\n"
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
        self.add(self.page, f"§{name}", body,
                 [("Sections of the standard", "sections/index.html")])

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
        body = "<h1>Headings of the augments document</h1>\n"
        body += table("Headings of the augments document",
                      ["Line", "Area", "Heading", "Amends", "Misprints", "Note"], rows, ids)
        self.add(self.page, "Headings of the augments document", body)

    # Identifiers

    def identifiers(self):
        lists = [("families", "Families"), ("groups", "Groups"), ("judgments", "Judgments"),
                 ("clauses", "Clauses"), ("findings", "Findings"), ("rulings", "Rulings"),
                 ("conventions", "Conventions"), ("definitions", "Definitions"),
                 ("declarations", "Declarations"), ("sections", "Sections of the standard")]
        body = "<h1>Identifiers</h1>\n"
        for kind, label in lists:
            order = section_order if kind == "sections" else natural
            names = sorted((r["id"] for r in self.data[kind]), key=order)
            body += f'<h2 id="{kind}">{label}</h2>\n<ul class="names">\n'
            body += "".join(f"<li>{self.ref(kind, n)}</li>\n" for n in names) + "</ul>\n"
        body += '<h2 id="augments">Headings of the augments document, by line</h2>\n'
        body += '<ul class="names">\n'
        body += "".join("<li>" + self.ref("augments", a["line"], f"line {a['line']}") + "</li>\n"
                        for a in self.data["augments"]) + "</ul>\n"
        self.add(self.page, "Identifiers", body)

    def notice_page(self):
        self.add(self.page, "Notice", render_notice(self.notice, self.repo("SOURCES.md")))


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

URL_ATTRIBUTES = ("href", "src", "srcset")
ABSOLUTE = re.compile(r"\s*([A-Za-z][A-Za-z0-9+.-]*:|//)")
# Written so that this file does not hold the strings that it looks for.
MACHINE_PATHS = tuple(f"/{name}/" for name in ("data", "home", "tmp"))
TOOL = re.compile(rb"figma", re.I)
TOOL_ADDRESS = re.compile(rb"figma\.com", re.I)


# The elements that have no closing tag. The renderer closes every other element that it opens.
VOID = {"meta", "link", "img", "source", "br"}
# The address that an element is for.
NEEDED = {"a": "href", "link": "href", "img": "src", "source": "srcset"}


class Reader(HTMLParser):
    """What the checks need of a page: its ids, its addresses, the text of its block quotes,
    and the first fault in its tags or its links, if there is one."""

    def __init__(self, source):
        super().__init__(convert_charrefs=True)
        self.ids, self.addresses, self.quotes = [], [], []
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
            target, _, fragment = value.partition("#")
            target = posixpath.normpath(posixpath.join(posixpath.dirname(path), unquote(target))) \
                if target else path
            if target not in files:
                failures.add("link", f"{path}: {name}={value!r} points to no file of the output")
            elif fragment and unquote(fragment) not in ids.get(target, ()):
                failures.add("link", f"{path}: {name}={value!r} points to no id of {target}")


def check_content(files, readers, failures):
    """No machine path, no mention of the drawing tool, no script, nothing loaded from
    another site."""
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
        if b"<script" in content.lower():
            failures.add("content", f"{path}: contains a script")
    for path, reader in readers.items():
        for tag, attributes, name, value in reader.addresses:
            if not ABSOLUTE.match(value):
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
FUNCTIONS = {"var", "minmax"}
# The plain words that a value may use: those that the stylesheet does use. None names a colour.
WORDS = set("""
absolute anywhere auto block border-box collapse dark flex grid hidden inline-block italic left light
max-content none nowrap solid top wrap normal
georgia serif ui-monospace sfmono-regular menlo consolas monospace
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


def check_stylesheet(css, failures):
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

def read_assets(folder, wanted, failures):
    """The bytes of each asset, after checking its size and SHA-256 against the manifest."""
    manifest = {}
    lines = read_text(folder / "MANIFEST.tsv").splitlines()
    if not lines or lines[0].split("\t") != ["path", "bytes", "sha256", "pixels"]:
        failures.add("asset", "MANIFEST.tsv: its columns are not path, bytes, sha256, pixels")
        return {}
    for line in lines[1:]:
        fields = line.split("\t")
        if len(fields) != 4:
            failures.add("asset", f"MANIFEST.tsv: a line of {len(fields)} fields")
            continue
        if not re.fullmatch(r"[0-9]+", fields[1]):
            failures.add("asset", f"MANIFEST.tsv: the size of {fields[0]} is not a number")
        elif not re.fullmatch(r"[0-9a-f]{64}", fields[2]):
            failures.add("asset", f"MANIFEST.tsv: the digest of {fields[0]} is not 64 "
                         "hexadecimal digits")
        elif fields[0] in manifest:
            failures.add("asset", f"MANIFEST.tsv: {fields[0]} is on two lines")
        manifest.setdefault(fields[0], (fields[1], fields[2]))
    out = {}
    for name in wanted:
        if name not in manifest:
            failures.add("asset", f"{name}: not in MANIFEST.tsv")
            continue
        try:
            content = (folder / name).read_bytes()
        except OSError:
            failures.add("asset", f"{name}: cannot be read")
            continue
        size, digest = manifest[name]
        if str(len(content)) != size:
            failures.add("asset", f"{name}: {len(content)} bytes, and MANIFEST.tsv says {size}")
        if hashlib.sha256(content).hexdigest() != digest:
            failures.add("asset", f"{name}: its SHA-256 is not the one in MANIFEST.tsv")
        out["assets/" + name] = content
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

def render_files(data, address, commit, base_url, notice):
    pages = Site(data, address, commit, base_url, notice).render()
    return {path: text.encode("utf-8") for path, text in pages.items()}


def check_output(files, notice, css, failures):
    readers = {path: Reader(content.decode("utf-8")) for path, content in files.items()
               if path.endswith(".html")}
    check_html(files, readers, failures)
    check_links(files, readers, failures)
    check_content(files, readers, failures)
    check_stylesheet(css, failures)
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

    check_shape(data, SCHEMA, "", failures)
    failures.stop_if_any()
    check_markup(data, failures)
    check_notice_of_data(data, notice, failures)
    outside = check_references(data, failures)
    address = assign_addresses(data, failures)
    wanted = ASSETS + ([PREVIEW] if options.base_url else [])
    originals = read_assets(options.assets, wanted, failures)
    failures.stop_if_any()

    originals[DATA_FILE] = raw
    originals[STYLESHEET] = css.encode("utf-8")
    try:
        files = render_files(data, address, options.commit, options.base_url, notice)
        again = render_files(data, address, options.commit, options.base_url, notice)
    except NoticeError as e:
        failures.add("notice", str(e))
        raise Stop() from e
    check_same(files, again, failures)
    pages = len(files)
    files.update(originals)
    check_output(files, notice, css, failures)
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
    parser.add_argument("--base-url", default="", help="the site's address, for link previews")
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
