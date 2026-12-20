import Lean
import Codicil

/-!
# The documentation generator

Run with `scripts/docs.sh`. Elaborating this file reads the rules out of the
built `Codicil` library and prints them as Markdown, with each clause's sources.
Nothing in the output is written by hand: the premises are the premises of the
rules as Lean holds them, and the sources are the data attached to the clauses.

While it reads the rules it also checks their form, and fails if a check fails:

1. every premise of every rule is tagged with a clause;
2. a failure rule has exactly one violated clause and concludes with that clause;
3. the success rules of an instruction, together, cite every clause of that
   instruction;
4. every clause is cited by some rule;
5. every condition has a failure rule, and no clause that only defines part of
   the result has one.

This file is a tool, not part of the specification. It imports the `Lean`
compiler library that ships with the pinned toolchain.
-/

open Lean Meta Elab Command
open Codicil Codicil.Proposal

namespace Codicil.GenDocs

/-- One premise of a rule, as read from the rule's type. -/
structure Premise where
  clause : Option ClauseId
  violated : Bool
  text : String

/-- One rule, as read from the library. -/
structure Rule where
  name : String
  premises : Array Premise
  conclusion : String
  /-- The clause in a conclusion of the form `fail c`. -/
  failClause : Option ClauseId
  isOk : Bool

def oneLine (s : String) : String :=
  " ".intercalate ((s.replace "\n" " ").splitOn " " |>.filter (· ≠ ""))

def clauseOfName (n : Name) : Option ClauseId :=
  ClauseId.all.find? fun c => reprStr c == n.toString

def clauseName (c : ClauseId) : String :=
  ((reprStr c).splitOn ".").getLast!

/-- The instruction a clause or rule belongs to: the part of its name before
the first underscore. -/
def group (name : String) : String := (name.splitOn "_").head!

def readClause (e : Expr) : MetaM ClauseId := do
  let .const n _ := e | throwError "a clause tag is not a constant: {e}"
  let some c := clauseOfName n | throwError "unknown clause {n}"
  return c

def readRule (ctor : Name) : MetaM Rule := do
  let info ← getConstInfoCtor ctor
  forallTelescope info.type fun xs concl => do
    let mut premises := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then
        match t.getAppFnArgs with
        | (``Codicil.Proposal.Clause, #[c, p]) =>
          premises := premises.push
            { clause := some (← readClause c), violated := false
              text := oneLine (toString (← ppExpr p)) }
        | (``Codicil.Proposal.Violated, #[c, p]) =>
          premises := premises.push
            { clause := some (← readClause c), violated := true
              text := oneLine (toString (← ppExpr p)) }
        | _ =>
          premises := premises.push
            { clause := none, violated := false, text := oneLine (toString (← ppExpr t)) }
    let outcome := concl.getAppArgs.back!
    let (isOk, failClause) ←
      match outcome.getAppFnArgs with
      | (``Codicil.Proposal.Outcome.ok, _) => pure (true, none)
      | (``Codicil.Proposal.Outcome.fail, args) =>
        match args.back! with
        | .const n _ => pure (false, clauseOfName n)
        | _ => pure (false, none)
      | _ => pure (false, none)
    return {
      name := ctor.getString!
      premises
      conclusion := oneLine (toString (← ppExpr concl))
      failClause, isOk }

def kindText : ClauseKind → String
  | .requires .invalid => "condition; **invalid** if it fails"
  | .requires .unverifiable => "condition; **unverifiable** if it fails"
  | .defines => "defines the result"

def renderRule (r : Rule) : String := Id.run do
  let width := r.premises.foldl (fun w p =>
    max w (match p.clause with | some c => (clauseName c).length | none => 0)) 0
  let mut out := s!"{r.name}\n"
  for p in r.premises do
    let tag := match p.clause with
      | some c => clauseName c
      | none => ""
    let pad := "".pushn ' ' (width - tag.length)
    let neg := if p.violated then "not: " else ""
    out := out ++ s!"  [{tag}]{pad}  {neg}{p.text}\n"
  out := out ++ "  " ++ "".pushn '─' 60 ++ "\n"
  out := out ++ s!"  {r.conclusion}\n"
  return out

end Codicil.GenDocs

open Codicil.GenDocs in
run_cmd do
  let rules ← liftTermElabM do
    let mut rules : Array Rule := #[]
    for ind in [``Codicil.Proposal.StepOp, ``Codicil.Proposal.Step] do
      let iv ← getConstInfoInduct ind
      for ctor in iv.ctors do
        rules := rules.push (← readRule ctor)
    return rules

  -- The checks on the form of the rules.
  let mut problems : Array String := #[]
  for r in rules do
    -- `plain` only passes an unprefixed instruction through; it states no clause.
    if r.name == "plain" then continue
    for p in r.premises do
      if p.clause.isNone then
        problems := problems.push s!"{r.name}: a premise carries no clause: {p.text}"
    let violated := r.premises.filterMap fun p => if p.violated then p.clause else none
    if r.isOk then
      unless violated.isEmpty do
        problems := problems.push s!"{r.name}: a success rule has a violated clause"
    else if r.name.endsWith "_inner" then
      -- A prefix rule that passes on the failure of the instruction it prefixes.
      pure ()
    else
      match violated.toList, r.failClause with
      | [c], some c' =>
        unless c == c' do
          problems := problems.push s!"{r.name}: violates {clauseName c} but concludes \
            {clauseName c'}"
      | _, _ =>
        problems := problems.push s!"{r.name}: a failure rule needs exactly one violated \
          clause and a conclusion that names it"
  let groups := (ClauseId.all.map fun c => group (clauseName c)).eraseDups
  for g in groups do
    let mine := ClauseId.all.filter fun c => group (clauseName c) == g
    let okRules := rules.filter fun r => r.isOk && group r.name == g
    let cited := okRules.foldl (init := #[]) fun acc r =>
      acc ++ r.premises.filterMap (·.clause)
    for c in mine do
      unless cited.contains c do
        problems := problems.push s!"{clauseName c}: no success rule of {g} cites it"
      let failRules := rules.filter fun r => !r.isOk && r.failClause == some c
      match c.info.kind with
      | .requires _ =>
        if failRules.isEmpty then
          problems := problems.push s!"{clauseName c}: a condition with no failure rule"
      | .defines =>
        unless failRules.isEmpty do
          problems := problems.push s!"{clauseName c}: defines a result but has a failure rule"

  -- The document.
  let mut md := "# Rules\n\n"
  md := md ++ "> Generated from the Lean source by `scripts/docs.sh`. Do not edit.\n\n"
  md := md ++ "These are the six worked rules of the format proposal. They show the format; \
    they are not yet the project's reading of these instructions.\n\n"
  md := md ++ "Each rule is printed as its premises, a line, and its conclusion. A premise \
    is tagged with the clause it states; `not:` marks the clause a failure rule violates. \
    The table before the rules gives each clause's kind and sources.\n\n"
  for g in groups do
    md := md ++ s!"## {g}\n\n"
    md := md ++ "| Clause | Kind | Statement | Sources |\n|---|---|---|---|\n"
    for c in ClauseId.all.filter (fun c => group (clauseName c) == g) do
      let info := c.info
      let sources := "<br>".intercalate (info.sources.map fun s => s.cite)
      md := md ++ s!"| `{clauseName c}` | {kindText info.kind} | {info.text} | {sources} |\n"
    md := md ++ "\n```text\n"
    let mine := rules.filter fun r => group r.name == g
    md := md ++ "\n".intercalate (mine.toList.map renderRule)
    md := md ++ "```\n\n"
  md := md ++ "## Findings\n\n"
  md := md ++ "Places where the admitted sources are silent, ambiguous or in conflict. Each \
    is an open question; the working choice is what the rules do meanwhile.\n\n"
  for f in findings do
    let kind := match f.kind with
      | .silent => "silent"
      | .ambiguous => "ambiguous"
      | .conflict => "conflict"
      | .failedLaw => "failed law"
    md := md ++ s!"### {f.id} ({kind})\n\n"
    md := md ++ s!"{f.summary}\n\n"
    md := md ++ s!"*Working choice:* {f.workingChoice}\n\n"
    md := md ++ "*About:* " ++ "; ".intercalate (f.about.map fun s => s.cite) ++ "\n\n"
  md := md ++ "## Checks on the form of the rules\n\n"
  md := md ++ s!"{rules.size} rules and {ClauseId.all.length} clauses were read. "
  if problems.isEmpty then
    md := md ++ "Every premise is tagged with a clause; every failure rule violates exactly \
      the clause it concludes with; the success rules of each instruction cite all of its \
      clauses; every condition has a failure rule.\n"
  else
    md := md ++ "The checks failed; the problems are listed below.\n"
  IO.print md
  unless problems.isEmpty do
    for p in problems do
      IO.eprintln s!"PROBLEM: {p}"
    throwError "the rules are not in the agreed form"
