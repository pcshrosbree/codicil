import Lean
import Codicil

/-!
# The documentation generator

Run with `scripts/docs.sh`. Elaborating this file reads the rules out of the
built `Codicil` library and writes, under `docs/generated/`:

* `README.md` — the list of instruction families;
* `rules/<family>.md` — one page per family: its clause table, with what each
  clause needs, its verdict and its citations; its rule; and, as a secondary
  view, when each condition is reported as failed;
* `by-section.md` — an index by section of the standard;
* `by-finding.md` — an index by finding;
* `definitions.md` — every predicate, function, table and structure a rule uses.

Nothing in the output is written by hand. Each rule and each definition is
printed from the source text of its declaration, found through the position
Lean records for it. The tables are computed from the library's own data.

The checks on the form of the rules are theorems of the library, so they are
checked whenever the library is built. This tool fails only if it cannot find
the source of a rule.

This file is a tool, not part of the specification. It imports the `Lean`
compiler library that ships with the pinned toolchain.
-/

open Lean Meta Elab Command
open Codicil Codicil.Proposal

namespace Codicil.GenDocs

def clauseName (c : ClauseId) : String :=
  ((reprStr c).splitOn ".").getLast!

def kindText : ClauseKind → String
  | .requires .invalid => "condition; **invalid** if it fails"
  | .requires .unverifiable => "condition; **unverifiable** if it fails"
  | .defines => "defines the result"
  | .allows => "records what is accepted"

/-- How each clause appears in a shape: `bind`, `test`, `note` or `done`. -/
def lineKinds : Shape → List (ClauseId × String)
  | .done c => [(c, "done")]
  | .bind c rest => (c, "bind") :: lineKinds rest
  | .test c rest => (c, "test") :: lineKinds rest
  | .note c rest => (c, "note") :: lineKinds rest

/-- The family a clause belongs to: the first that has it. -/
def familyOf (c : ClauseId) : Option Family :=
  families.find? fun f => f.shape.clauses.contains c

/-- The clauses documented on a family's page. -/
def ownClauses (f : Family) : List (ClauseId × String) :=
  (lineKinds f.shape).filter fun (c, _) => (familyOf c).map (·.name) == some f.name

def clauseLink (fromRoot : Bool) (c : ClauseId) : String :=
  let dir := if fromRoot then "rules/" else ""
  match familyOf c with
  | some f => s!"[`{clauseName c}`]({dir}{f.name}.md)"
  | none => s!"`{clauseName c}`"

def findingAnchor (id : String) : String := id.toLower

/-- The file a library module is written in. -/
def fileOfModule (m : Name) : System.FilePath :=
  System.FilePath.mk ("/".intercalate (m.components.map fun part => part.toString) ++ ".lean")

/-- The source text of a declaration, doc comment included, with its module and
the lines it occupies. -/
def sourceOf (n : Name) : CommandElabM (Option (Name × Nat × Nat × String)) := do
  let env ← getEnv
  let some ranges ← findDeclarationRanges? n | return none
  let some idx := env.getModuleIdxFor? n | return none
  let module := env.header.moduleNames[idx.toNat]!
  let text ← IO.FS.readFile (fileOfModule module)
  let lines := text.splitOn "\n"
  let first := ranges.range.pos.line
  let last := ranges.range.endPos.line
  let body := (lines.drop (first - 1)).take (last - first + 1)
  return some (module, first, last, "\n".intercalate body)

/-- The modules whose definitions are printed. -/
def printedModules : List Name := [`Codicil.Proposal.Interface, `Codicil.Proposal.Predicates]

/-- Every declaration of the library that the given declarations use, directly
or through other declarations. -/
def usedBy (roots : List Name) : CommandElabM (List Name) := do
  let env ← getEnv
  let inLibrary (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx.toNat]!.getRoot == `Codicil
    | none => false
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n || !inLibrary n then continue
      seen := seen.insert n
      let some info := env.find? n | continue
      let mut next := info.type.getUsedConstants.toList
      if let some v := info.value? then next := next ++ v.getUsedConstants.toList
      match info with
      | .inductInfo iv => next := next ++ iv.ctors
      | .ctorInfo cv => next := cv.induct :: next
      | _ => pure ()
      -- A field or other member of a type brings the type with it.
      next := n.getPrefix :: next
      todo := next ++ todo
  return seen.toList

def partitionOrder : Partition → Nat
  | .I => 1 | .II => 2 | .III => 3

/-- Is one section number before another? -/
def sectLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => a < b || (a == b && sectLt as bs)

def sectionName (p : Partition) (sect : List Nat) : String :=
  "§" ++ p.numeral ++ String.join (sect.map fun n => "." ++ toString n)

def header : String :=
  "> Generated from the Lean source by `scripts/docs.sh`. Do not edit.\n\n"

end Codicil.GenDocs

open Codicil.GenDocs in
run_cmd do
  let mut problems : Array String := #[]
  let out : System.FilePath := "docs/generated"
  IO.FS.createDirAll (out / "rules")

  -- One page per family.
  let ruleDecl (f : Family) : Name := Name.mkStr `Codicil.Proposal (f.name ++ "Rule")
  for f in families do
    let mut md := s!"# {f.name}\n\n" ++ header
    md := md ++ "A worked rule, written to show [the rule format](../../rule-format.md). \
      It is not yet the project's reading of this instruction.\n\n"
    md := md ++ "| | |\n|---|---|\n"
    md := md ++ "| Forms covered | " ++ ", ".intercalate (f.forms.map fun x => s!"`{x}`") ++ " |\n"
    md := md ++ s!"| Parameterised by | {f.parameters} |\n"
    md := md ++ s!"| Described in | {f.describedIn.cite} |\n"
    let author := match f.authorship with
      | .blind => "Two blind authors: each drafted the rule from the sources without seeing \
          the other's draft, and the two drafts were reconciled."
      | .example => "One author, as an example of the format. It is shown to the authors of \
          the other rules, and is not the product of two independent readings."
      | .thirdDraft => "One author. It is a third draft: when two authors have each drafted \
          this rule without seeing it, it is to be compared with their drafts."
    md := md ++ s!"| Written by | {author} |\n\n"
    md := md ++ "## Clauses\n\n"
    md := md ++ "Each clause is one named condition or step of the rule. **Line** is how the \
      clause appears in the rule below. A `bind` line finds a value that later lines use. A \
      `test` line states a condition. A `note` line, where a rule has one, states something \
      that always holds. The `done` line gives the result. **Needs** lists the clauses that \
      must hold before this one is checked.\n\n"
    md := md ++ "| Clause | Line | Kind | Needs | Statement | Sources |\n|---|---|---|---|---|---|\n"
    for (c, line) in ownClauses f do
      let info := c.info
      let needs := match f.shape.needs.find? (fun (d, _) => d == c) with
        | some (_, ns) => ", ".intercalate (ns.map fun n => s!"`{clauseName n}`")
        | none => ""
      let sources := "<br>".intercalate (info.sources.map fun s => s.cite)
      let statement := match info.leftOut with
        | some what => info.text ++ "<br>**Left out.** " ++ what
        | none => info.text
      md := md ++ s!"| `{clauseName c}` | {line} | {kindText info.kind} | {needs} | \
        {statement} | {sources} |\n"
    md := md ++ "\n## Rule\n\n"
    md := md ++ "Read the rule from the top, one clause to a line. The names the rule uses are \
      defined in [the definitions](../definitions.md).\n\n"
    match ← sourceOf (ruleDecl f) with
    | some (_, _, _, text) => md := md ++ s!"```lean\n{text}\n```\n\n"
    | none => problems := problems.push s!"no source position for {ruleDecl f}"
    md := md ++ "## When the instruction is rejected\n\n"
    md := md ++ "This table is derived from the rule, not written separately. A condition is \
      reported as failed when it does not hold and every clause it needs does hold. If any \
      reported condition is marked *invalid* below, the verdict is *invalid*; if every \
      reported condition is marked *unverifiable*, the verdict is *unverifiable*.\n\n"
    md := md ++ "| Condition | If it fails | Reported only when these hold |\n|---|---|---|\n"
    for (c, _) in ownClauses f do
      match c.info.kind with
      | .requires v =>
        let needs := match f.shape.needs.find? (fun (d, _) => d == c) with
          | some (_, ns) =>
            if ns.isEmpty then "always" else ", ".intercalate (ns.map fun n => s!"`{clauseName n}`")
          | none => ""
        let verdict := match v with
          | .invalid => "invalid"
          | .unverifiable => "unverifiable"
        md := md ++ s!"| `{clauseName c}` | {verdict} | {needs} |\n"
      | _ => pure ()
    match openPoints.find? (fun (n, _) => n == f.name) with
    | some (_, points) =>
      md := md ++ "\n## Open points\n\n"
      md := md ++ "Points raised against this rule that are not settled. The rule is a \
        demonstration of the format and is to be replaced; each point is to be taken up when \
        the rule is drafted again.\n\n"
      for pt in points do
        md := md ++ s!"- {pt}\n"
    | none => pure ()
    md := md ++ "\n## Open choices\n\n"
    let open? := findings.filter fun fi =>
      fi.clauses.any fun c => (ownClauses f).any fun (d, _) => d == c
    if open?.isEmpty then
      md := md ++ "No clause of this family's rule carries the working choice of a finding.\n"
    else
      md := md ++ "A finding is an open question about how to read the sources. Its working \
        choice is the answer the rules use until the question is ruled on. Clauses of this \
        family's rule carry the working choices of the findings below. The list is made from \
        the rule's lines and not from an outcome, so it can name a finding that a given \
        accepted instruction does not depend on; section 14 of \
        [the rule format](../../rule-format.md) lists the change that will mend this. Each \
        entry lists the clauses that carry the choice:\n\n"
      for fi in open? do
        let cs := fi.clauses.filter fun c => (ownClauses f).any fun (d, _) => d == c
        md := md ++ s!"- [{fi.id}](../by-finding.md#{findingAnchor fi.id}), through "
          ++ ", ".intercalate (cs.map fun c => s!"`{clauseName c}`") ++ "\n"
    IO.FS.writeFile (out / "rules" / s!"{f.name}.md") md

  -- The index of families.
  let lockup := "<p>\n  <a href=\"../../README.md\">\n    <picture>\n      \
    <source media=\"(prefers-color-scheme: dark)\" \
    srcset=\"../../assets/logo/codicil-lockup-horizontal-dark.svg\">\n      \
    <img src=\"../../assets/logo/codicil-lockup-horizontal.svg\" alt=\"Codicil\" \
    width=\"248\">\n    </picture>\n  </a>\n</p>\n\n"
  let mut idx := lockup ++ "# Rules\n\n" ++ header
  idx := idx ++ "These are worked rules, written to show [the rule \
    format](../rule-format.md). They are not yet the project's reading of these \
    instructions.\n\n"
  idx := idx ++ "| Family | Forms covered | Section of ECMA-335 |\n|---|---|---|\n"
  for f in families do
    idx := idx ++ s!"| [{f.name}](rules/{f.name}.md) | "
      ++ ", ".intercalate (f.forms.map fun x => s!"`{x}`")
      ++ s!" | {match f.describedIn with
                | .standard p s _ => sectionName p s
                | other => other.cite} |\n"
  idx := idx ++ "\nOther indexes and reference pages:\n\n"
  idx := idx ++ "- [by section of the standard](by-section.md)\n"
  idx := idx ++ "- [by finding](by-finding.md): the open questions met in writing the rules, \
    and the working choices made for them\n"
  idx := idx ++ "- [the headings of the augments document](augments.md), the .NET runtime's \
    addendum to ECMA-335, with the sections each heading amends\n"
  idx := idx ++ "- [the definitions the rules use](definitions.md)\n"
  idx := idx ++ "- [the axiom audit](axiom-audit.txt): the axioms the proofs depend on\n\n"
  idx := idx ++ s!"{families.length} families of instructions and prefixes, \
    {ClauseId.all.length} clauses and {findings.length} findings. A clause is one named \
    condition or step of a rule.\n\n"
  idx := idx ++ "The following are proved as theorems whenever the library is built. They check \
    the form of the rules and of their records, not whether a rule reads the standard \
    correctly:\n\n"
  idx := idx ++ "- Every clause stands on exactly one line of the rules, where the lines \
    for `volatile.` are counted once, in front of the rule for `ldind`.\n"
  idx := idx ++ "- Each line of a rule carries a clause of the kind the line requires: a \
    condition on a `bind` or `test` line, a clause that cannot fail on a `note` line, and \
    the definition of the result on the last line.\n"
  idx := idx ++ "- Wherever a verifiability clause must hold before a validity clause is \
    checked, the dependency is listed with the reason. Section 5 of \
    [the rule format](../rule-format.md) gives the list.\n"
  idx := idx ++ "- Every clause that rests on a convention, a choice the sources do not \
    make, is listed under a finding.\n"
  idx := idx ++ "- Every finding names at least one clause, or says why it names none yet.\n"
  idx := idx ++ "- Every citation of the augments document names a heading in \
    [the table of headings](augments.md) and a section that heading amends.\n"
  idx := idx ++ "- Where the augments document amends a section that a family cites, a clause \
    of the family cites the amendment, or a note in [the index by section](by-section.md) \
    says why not. The same holds when the amended section lies within a section the family \
    cites, or contains one.\n\n"
  idx := idx ++ "Lean's type checker checks that every rule has exactly the shape declared \
    for it. The shape gives the clauses the rule uses, in order, each on the kind of line \
    declared.\n"
  IO.FS.writeFile (out / "README.md") idx

  -- The index by section of the standard.
  let mut cited : Array (Partition × List Nat) := #[]
  for c in ClauseId.all do
    for s in c.info.sources do
      if let .standard p sect _ := s then
        unless cited.contains (p, sect) do cited := cited.push (p, sect)
  for fi in findings do
    for s in fi.about do
      if let .standard p sect _ := s then
        unless cited.contains (p, sect) do cited := cited.push (p, sect)
  cited := cited.qsort fun (p1, s1) (p2, s2) =>
    partitionOrder p1 < partitionOrder p2 || (partitionOrder p1 == partitionOrder p2 && sectLt s1 s2)
  let mut bySec := "# Index by section of the standard\n\n" ++ header
  bySec := bySec ++ "This index lists each section of ECMA-335 that a clause or a finding \
    cites. Under each section it lists the clauses that cite it, with the place cited, and \
    the findings about it. A clause is one named condition or step of a rule. A finding is \
    an open question where the sources are silent, ambiguous or in conflict; see \
    [the index by finding](by-finding.md).\n\n"
  bySec := bySec ++ "Where headings of the augments document, the .NET runtime's addendum \
    to ECMA-335, amend the section, a section within it or a section containing it, the \
    entry also lists them, each with its line in [the table of headings](augments.md). A \
    family is the set of forms of an instruction or prefix that one rule covers. An \
    indented note under a heading says why a family whose clauses cite the section does not \
    cite that heading.\n\n"
  for (p, sect) in cited do
    bySec := bySec ++ s!"## {sectionName p sect}\n\n"
    for c in ClauseId.all do
      for s in c.info.sources do
        if let .standard p' sect' para := s then
          if p' == p && sect' == sect then
            bySec := bySec ++ s!"- {clauseLink true c}: {para}\n"
    for fi in findings do
      for s in fi.about do
        if let .standard p' sect' para := s then
          if p' == p && sect' == sect then
            bySec := bySec ++ s!"- Finding [{fi.id}](by-finding.md#{findingAnchor fi.id}): {para}\n"
    for a in augmentsOf p sect do
      let which := ", ".intercalate (a.amends.filterMap fun x =>
        if x.touches p sect then some (sectionName x.partition x.sect) else none)
      let citing := ClauseId.all.filter fun c => c.info.sources.any fun s =>
        match s with
        | .augment area heading _ _ => area == a.area && heading == a.title
        | _ => false
      let citingF := findings.filter fun fi => fi.about.any fun s =>
        match s with
        | .augment area heading _ _ => area == a.area && heading == a.title
        | _ => false
      bySec := bySec ++ s!"- **Augments document**, {a.area}, “{a.title}” \
        ([line {a.line}](augments.md)), which amends {which}."
      unless citing.isEmpty do
        bySec := bySec ++ " Cited by " ++ ", ".intercalate (citing.map (clauseLink true)) ++ "."
      unless citingF.isEmpty do
        bySec := bySec ++ " Cited by finding " ++ ", ".intercalate (citingF.map fun fi =>
          s!"[{fi.id}](by-finding.md#{findingAnchor fi.id})") ++ "."
      bySec := bySec ++ "\n"
      for n in augmentNotes do
        if n.line == a.line then
          if let some f := families.find? (·.name == n.family) then
            if f.cited.any fun (p', sect') => p' == p && sect' == sect then
              bySec := bySec ++ s!"  - Not cited by [{n.family}](rules/{n.family}.md): {n.reason}\n"
    bySec := bySec ++ "\n"
  IO.FS.writeFile (out / "by-section.md") bySec

  -- The table of the augments document's headings.
  let mut aug := "# The headings of the augments document\n\n" ++ header
  aug := aug ++ "Every heading of the pinned copy of the augments document, with the sections \
    of the standard that the text directly under it amends. It is transcribed once, in \
    `Codicil/Augments.lean`, and every citation of the document is checked against it. The \
    line is the line of the heading in the pinned copy; `SOURCES.md` gives its commit and \
    SHA-256.\n\n"
  aug := aug ++ "A heading amends a section when the text under it, down to the next heading, \
    changes the section's text or says the section is wrong. Where a heading states a \
    problem and a heading under it, “Proposed specification change”, gives the change, the \
    sections are listed once, under the heading that gives the change. A section the \
    document adds is listed under its new number. A section that is only referred to is not \
    listed.\n\n"
  aug := aug ++ "| Line | Feature area | Heading | Amends | Note |\n|---|---|---|---|---|\n"
  for a in augments do
    let amends := "<br>".intercalate (a.amends.map fun x =>
      sectionName x.partition x.sect
        ++ (match x.printedAs with
            | some pr => s!" (printed as {pr})"
            | none => "")
        ++ (match x.finding with
            | some id => s!", finding [{id}](by-finding.md#{findingAnchor id})"
            | none => ""))
    let cell := ((a.title.replace "|" "\\|").replace "<a " "&lt;a ").replace "</a>" "&lt;/a>"
    aug := aug ++ s!"| {a.line} | {a.area} | {cell} | {amends} | {a.note} |\n"
  aug := aug ++ s!"\n{augments.length} headings.\n"
  IO.FS.writeFile (out / "augments.md") aug

  -- The index by finding.
  let mut byF := "# Index by finding\n\n" ++ header
  byF := byF ++ "A finding is an open question: a place where the sources the project admits \
    are silent, ambiguous or in conflict. Its working choice is the answer the rules use until \
    the question is ruled on. A clause is one named condition or step of a rule; the clauses \
    listed for a finding are those that carry its working choice. Where the Clauses cell is \
    empty, no clause carries it yet, and the finding's entry says why. The About line gives \
    the passages the finding is about.\n\n"
  byF := byF ++ "| Finding | Kind | Clauses |\n|---|---|---|\n"
  let kindOf (fi : Finding ClauseId) : String := match fi.kind with
    | .silent => "silent"
    | .ambiguous => "ambiguous"
    | .conflict => "conflict"
    | .failedLaw => "failed law"
  for fi in findings do
    byF := byF ++ s!"| [{fi.id}](#{findingAnchor fi.id}) | {kindOf fi} | "
      ++ ", ".intercalate (fi.clauses.map (clauseLink true)) ++ " |\n"
  byF := byF ++ "\n"
  for fi in findings do
    byF := byF ++ s!"## {fi.id}\n\n*{kindOf fi}*\n\n{fi.summary}\n\n"
    byF := byF ++ s!"**Working choice.** {fi.workingChoice}\n\n"
    match fi.clauses, fi.pending with
    | [], some why => byF := byF ++ s!"**Clauses.** None yet. {why}\n\n"
    | cs, _ =>
      byF := byF ++ "**Clauses.** " ++ ", ".intercalate (cs.map (clauseLink true)) ++ "\n\n"
    byF := byF ++ "**About.** " ++ "; ".intercalate (fi.about.map fun s => s.cite) ++ "\n\n"
  let conventions := ClauseId.all.filter ClauseId.isConvention
  byF := byF ++ "## Open choices recorded on clauses\n\n"
  byF := byF ++ "Each of these clauses makes a choice the sources do not make, and records \
    it on the clause with the question it raises. Each is also listed under a finding above. \
    A clause that applies the adopted convention C-2 says so. The clauses that apply C-1 \
    are those listed under finding F-001, and do not yet name it; see \
    [conventions](../conventions.md). The others are single choices.\n\n"
  for c in conventions do
    for s in c.info.sources do
      if let .convention q := s then
        byF := byF ++ s!"- {clauseLink true c}: {q}\n"
  IO.FS.writeFile (out / "by-finding.md") byF

  -- The definitions the rules use.
  let mut defs := "# Definitions the rules use\n\n" ++ header
  defs := defs ++ "Every predicate, function, table and structure that a rule mentions, as it \
    is written in the library, found by following the rules' own references. How a rule is \
    read (when it accepts, which clauses fail, the verdict) is defined once, for every rule, \
    in `Codicil/Proposal/Tree.lean`.\n\n"
  let used ← usedBy (families.map ruleDecl)
  let mut found : Array (Name × Nat × Nat × String) := #[]
  for n in used do
    let isInst := match n with
      | .str _ last => last.startsWith "inst"
      | _ => false
    if n.isInternal || isInst then continue
    match (← getEnv).find? n with
    | some (.defnInfo _) | some (.inductInfo _) => pure ()
    | _ => continue
    let some entry ← sourceOf n | continue
    if printedModules.contains entry.1 then found := found.push entry
  let order (m : Name) : Nat := (printedModules.idxOf? m).getD 0
  found := found.qsort fun (m1, f1, l1, _) (m2, f2, l2, _) =>
    order m1 < order m2 || (order m1 == order m2 && (f1 < f2 || (f1 == f2 && l1 > l2)))
  -- A field of a structure lies inside the structure's own text; print each text once.
  let mut lastModule : Name := .anonymous
  let mut lastEnd := 0
  let mut count := 0
  for (m, first, last, text) in found do
    if m == lastModule && first ≤ lastEnd then continue
    lastModule := m
    lastEnd := last
    count := count + 1
    defs := defs ++ s!"```lean\n{text}\n```\n\n"
  defs := defs ++ "## Where a validity clause needs a verifiability clause\n\n"
  defs := defs ++ "If the verifiability clause fails, the validity clause is not checked, and \
    the verdict is *unverifiable* although the instruction might also have been *invalid*. The \
    theorem `crossVerdict_all_justified` proves that this table is complete.\n\n"
  defs := defs ++ "| Validity clause | needs | Why |\n|---|---|---|\n"
  for (c, b, why) in crossVerdictNotes do
    defs := defs ++ s!"| {clauseLink true c} | {clauseLink true b} | {why} |\n"
  IO.FS.writeFile (out / "definitions.md") defs

  IO.println s!"wrote {families.length} family pages, 2 indexes and {count} definitions to {out}"
  unless problems.isEmpty do
    for p in problems do
      IO.eprintln s!"PROBLEM: {p}"
    throwError "the documentation could not be generated"
