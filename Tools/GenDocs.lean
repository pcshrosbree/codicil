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
    md := md ++ "A worked rule of the format proposal. It shows the format; it is not yet the \
      project's reading of this instruction.\n\n"
    md := md ++ "| | |\n|---|---|\n"
    md := md ++ "| Forms covered | " ++ ", ".intercalate (f.forms.map fun x => s!"`{x}`") ++ " |\n"
    md := md ++ s!"| Parameterised by | {f.parameters} |\n"
    md := md ++ s!"| Described in | {f.describedIn.cite} |\n\n"
    md := md ++ "## Clauses\n\n"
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
    md := md ++ "Read from the top, one clause to a line. A `bind` line finds a value that later \
      lines use; a `test` line states a condition; a `note` line always holds; the `done` line \
      gives the result. The names it mentions are defined in \
      [the definitions](../definitions.md).\n\n"
    match ← sourceOf (ruleDecl f) with
    | some (_, _, _, text) => md := md ++ s!"```lean\n{text}\n```\n\n"
    | none => problems := problems.push s!"no source position for {ruleDecl f}"
    md := md ++ "## When it is rejected\n\n"
    md := md ++ "Derived from the rule; not written separately. A condition is reported as \
      failed when it does not hold although every clause it needs does. The verdict is \
      *invalid* if any reported condition is a validity condition, and *unverifiable* \
      otherwise.\n\n"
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
    md := md ++ "\n## Open choices\n\n"
    let open? := findings.filter fun fi =>
      fi.clauses.any fun c => (ownClauses f).any fun (d, _) => d == c
    if open?.isEmpty then
      md := md ++ "An accepted instruction of this family rests on no open choice.\n"
    else
      md := md ++ "An accepted instruction of this family rests on these findings' working \
        choices:\n\n"
      for fi in open? do
        let cs := fi.clauses.filter fun c => (ownClauses f).any fun (d, _) => d == c
        md := md ++ s!"- [{fi.id}](../by-finding.md#{findingAnchor fi.id}), through "
          ++ ", ".intercalate (cs.map fun c => s!"`{clauseName c}`") ++ "\n"
    IO.FS.writeFile (out / "rules" / s!"{f.name}.md") md

  -- The index of families.
  let mut idx := "# Rules\n\n" ++ header
  idx := idx ++ "These are the worked rules of the format proposal. They show the format; they \
    are not yet the project's reading of these instructions.\n\n"
  idx := idx ++ "| Family | Forms covered | Described in |\n|---|---|---|\n"
  for f in families do
    idx := idx ++ s!"| [{f.name}](rules/{f.name}.md) | "
      ++ ", ".intercalate (f.forms.map fun x => s!"`{x}`")
      ++ s!" | {sectionName .III (match f.describedIn with | .standard _ s _ => s | _ => [])} |\n"
  idx := idx ++ "\nOther views:\n\n"
  idx := idx ++ "- [by section of the standard](by-section.md)\n"
  idx := idx ++ "- [by finding](by-finding.md)\n"
  idx := idx ++ "- [the headings of the augments document](augments.md), with the sections \
    they amend\n"
  idx := idx ++ "- [the definitions the rules use](definitions.md)\n"
  idx := idx ++ "- [the axiom audit](axiom-audit.txt)\n\n"
  idx := idx ++ s!"{families.length} families, {ClauseId.all.length} clauses and \
    {findings.length} findings.\n\n"
  idx := idx ++ "Checked whenever the library is built, as theorems:\n\n"
  idx := idx ++ "- Every clause belongs to exactly one rule.\n"
  idx := idx ++ "- Each line of a rule carries a clause of the right kind.\n"
  idx := idx ++ "- Every validity clause that needs a verifiability clause is listed with \
    its reason.\n"
  idx := idx ++ "- Every convention is recorded by a finding.\n"
  idx := idx ++ "- Every finding names a clause or says why it names none.\n"
  idx := idx ++ "- Every citation of the augments document names a heading in the table and \
    a section that heading amends.\n"
  idx := idx ++ "- Where the augments document touches a section a family cites, a clause \
    cites the amendment or a note says why not.\n\n"
  idx := idx ++ "Checked by Lean's type checker: every rule has exactly the shape declared \
    for it.\n"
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
  bySec := bySec ++ "For each section of ECMA-335 that a clause or a finding cites: the clauses \
    that cite it, with the place cited, and the findings about it.\n\n"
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
      bySec := bySec ++ s!"- **Amended** by the augments document, {a.area}, “{a.title}” \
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
    changes the section's text or says the section is wrong. A section the document adds is \
    listed under its new number. A section that is only referred to is not listed.\n\n"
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
  byF := byF ++ "A finding is a place where the admitted sources are silent, ambiguous or in \
    conflict. Each is an open question. The working choice is what the rules do meanwhile, and \
    the clauses named are where they do it.\n\n"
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
  byF := byF ++ "## Conventions\n\n"
  byF := byF ++ "Clauses the sources do not supply, each with the question it raises.\n\n"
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
