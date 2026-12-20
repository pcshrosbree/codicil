import Lean
import Codicil

/-!
# The documentation generator

Run with `scripts/docs.sh`. Elaborating this file reads the rules out of the
built `Codicil` library and prints them as Markdown.

Nothing in the output is written by hand. Each rule and each definition is
printed from the source text of its declaration, found through the position
Lean records for it. The clause tables, what each clause needs, and the
conventions an accepted instruction rests on are computed from the library's
own data.

While it runs it also checks, and fails if a check fails:

1. every finding names clauses that exist, or says why it names none yet;
2. every clause that rests on a convention is named by some finding.

The other checks on the form of the rules are theorems of the library
(`every_clause_in_one_rule`, `shapes_wellKinded`, `crossVerdict_all_justified`),
so they are checked whenever the library is built.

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

/-- The file a library module is written in. -/
def fileOfModule (m : Name) : System.FilePath :=
  System.FilePath.mk ("/".intercalate (m.components.map fun part => part.toString) ++ ".lean")

/-- The source text of a declaration, doc comment included, with the position
it starts at. -/
def sourceOf (n : Name) : CommandElabM (Option (Name × Nat × String)) := do
  let env ← getEnv
  let some ranges ← findDeclarationRanges? n | return none
  let some idx := env.getModuleIdxFor? n | return none
  let module := env.header.moduleNames[idx.toNat]!
  let text ← IO.FS.readFile (fileOfModule module)
  let lines := text.splitOn "\n"
  let first := ranges.range.pos.line
  let last := ranges.range.endPos.line
  let body := (lines.drop (first - 1)).take (last - first + 1)
  return some (module, first, "\n".intercalate body)

/-- The modules whose definitions are printed beside the rules. -/
def printedModules : List Name := [`Codicil.Proposal.Interface, `Codicil.Proposal.Predicates]

/-- Every declaration of the printed modules that the given declarations use,
directly or through other declarations. -/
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

end Codicil.GenDocs

open Codicil.GenDocs in
run_cmd do
  let env ← getEnv
  let mut problems : Array String := #[]

  -- The rules, in the order they are documented.
  let groups : List (String × Shape × Name × Option Instr) :=
    [ ("ldloc", ldlocShape, ``ldlocRule, some ⟨[], .ldloc 0⟩)
    , ("stloc", stlocShape, ``stlocRule, some ⟨[], .stloc 0⟩)
    , ("add", addShape, ``addRule, some ⟨[], .add⟩)
    , ("call", callShape, ``callRule, some ⟨[], .call 0⟩)
    , ("leave", leaveShape, ``leaveRule, some ⟨[], .leave 0⟩)
    , ("ldind", ldindShape, ``ldindRule, some ⟨[], .ldind .i4⟩)
    , ("volatile. (prefix)", prefixShape [.volatile] (.done .ldind_result), ``prefixRule, none) ]

  let mut md := "# Rules\n\n"
  md := md ++ "> Generated from the Lean source by `scripts/docs.sh`. Do not edit.\n\n"
  md := md ++ "These are the six worked rules of the format proposal. They show the format; \
    they are not yet the project's reading of these instructions.\n\n"
  md := md ++ "A rule is read from the top, one clause to a line. `bind` lines find a value \
    that later lines use; `test` lines state a condition; `note` lines always hold; the `done` \
    line gives the result. A clause *needs* the `bind` clauses above it: if one of those \
    fails, the clause cannot be stated and is not reported.\n\n"

  for (title, shape, ruleName, instr?) in groups do
    md := md ++ s!"## {title}\n\n"
    let lines := lineKinds shape
    -- The prefix is documented by its own three clauses only.
    let lines := if instr?.isNone then lines.filter (fun (c, _) => clauseName c != "ldind_result")
      else lines
    md := md ++ "| Clause | Line | Kind | Needs | Statement | Sources |\n|---|---|---|---|---|---|\n"
    for (c, line) in lines do
      let info := c.info
      let needs := match shape.needs.find? (fun (d, _) => d == c) with
        | some (_, ns) => ", ".intercalate (ns.map fun n => s!"`{clauseName n}`")
        | none => ""
      let sources := "<br>".intercalate (info.sources.map fun s => s.cite)
      md := md ++ s!"| `{clauseName c}` | {line} | {kindText info.kind} | {needs} | \
        {info.text} | {sources} |\n"
    match ← sourceOf ruleName with
    | some (_, _, text) => md := md ++ s!"\n```lean\n{text}\n```\n\n"
    | none => problems := problems.push s!"no source position for {ruleName}"
    if let some i := instr? then
      let rests := i.restsOn
      if rests.isEmpty then
        md := md ++ "An accepted instruction rests on no convention.\n\n"
      else
        md := md ++ "An accepted instruction rests on these conventions: "
          ++ ", ".intercalate (rests.map fun c => s!"`{clauseName c}`") ++ ".\n\n"

  -- The definitions the rules use.
  md := md ++ "## Definitions the rules use\n\n"
  md := md ++ "Every predicate, function, table and structure that a rule above mentions, as \
    it is written in the library. How a rule is read (when it accepts, which clauses fail, \
    the verdict) is defined once, for every rule, in `Codicil/Proposal/Tree.lean`.\n\n"
  let used ← usedBy (groups.map fun (_, _, n, _) => n)
  let mut printed : Array (Name × Nat × String) := #[]
  for n in used do
    let isInst := match n with
      | .str _ last => last.startsWith "inst"
      | _ => false
    if n.isInternal || isInst then continue
    match env.find? n with
    | some (.defnInfo _) | some (.inductInfo _) => pure ()
    | _ => continue
    let some (module, line, text) ← sourceOf n | continue
    unless printedModules.contains module do continue
    unless printed.any (fun (m, l, _) => m == module && l == line) do
      printed := printed.push (module, line, text)
  let order (m : Name) : Nat := (printedModules.idxOf? m).getD 0
  printed := printed.qsort fun (m1, l1, _) (m2, l2, _) =>
    order m1 < order m2 || (order m1 == order m2 && l1 < l2)
  for (_, _, text) in printed do
    md := md ++ s!"```lean\n{text}\n```\n\n"

  -- Validity clauses that need a verifiability clause.
  md := md ++ "## Where a validity clause needs a verifiability clause\n\n"
  md := md ++ "If the verifiability clause fails, the validity clause is not checked, and the \
    verdict is *unverifiable* although the instruction might also have been *invalid*. The \
    theorem `crossVerdict_all_justified` proves that this table is complete.\n\n"
  md := md ++ "| Validity clause | needs | Why |\n|---|---|---|\n"
  for (c, b, why) in crossVerdictNotes do
    md := md ++ s!"| `{clauseName c}` | `{clauseName b}` | {why} |\n"
  md := md ++ "\n"

  -- Findings.
  md := md ++ "## Findings\n\n"
  md := md ++ "Places where the admitted sources are silent, ambiguous or in conflict. Each \
    is an open question. The working choice is what the rules do meanwhile, and the clauses \
    named are where they do it.\n\n"
  let names := ClauseId.all.map clauseName
  for f in findings do
    let kind := match f.kind with
      | .silent => "silent"
      | .ambiguous => "ambiguous"
      | .conflict => "conflict"
      | .failedLaw => "failed law"
    md := md ++ s!"### {f.id} ({kind})\n\n{f.summary}\n\n"
    md := md ++ s!"*Working choice:* {f.workingChoice}\n\n"
    match f.clauses, f.pending with
    | [], none => problems := problems.push s!"{f.id} names no clause and gives no reason"
    | [], some why => md := md ++ s!"*Clauses:* none yet. {why}\n\n"
    | cs, _ =>
      md := md ++ "*Clauses:* " ++ ", ".intercalate (cs.map fun c => s!"`{c}`") ++ "\n\n"
    for c in f.clauses do
      unless names.contains c do
        problems := problems.push s!"{f.id} names the clause {c}, which does not exist"
    md := md ++ "*About:* " ++ "; ".intercalate (f.about.map fun s => s.cite) ++ "\n\n"
  for c in ClauseId.all do
    if c.isConvention && !(findings.any fun f => f.clauses.contains (clauseName c)) then
      problems := problems.push s!"{clauseName c} rests on a convention that no finding records"

  md := md ++ "## Checks\n\n"
  md := md ++ s!"{groups.length} rules, {ClauseId.all.length} clauses and {findings.length} \
    findings were read. "
  if problems.isEmpty then
    md := md ++ "Every finding names clauses that exist or says why it names none, and every \
      convention is recorded by a finding. That every clause belongs to exactly one rule, that \
      each line of a rule carries a clause of the right kind, and that the table of validity \
      clauses needing verifiability clauses is complete, are theorems of the library.\n"
  else
    md := md ++ "The checks failed; the problems are listed below.\n"
  IO.print md
  unless problems.isEmpty do
    for p in problems do
      IO.eprintln s!"PROBLEM: {p}"
    throwError "the rules are not in the agreed form"
