import Lean
import Codicil
import Tools.Ids

/-!
# The documentation generator

Run with `scripts/docs.sh`. It works in two steps, kept apart.

1. **Data.** Elaborating this file reads the built `Codicil` library and writes
   one structured file, `docs/generated/codicil.json`, holding everything the
   pages show: the families, the groups of shared clauses, the judgments on a whole
   method, every clause with its kind, its sources and its Lean line, the findings with their readings, the
   rulings, the conventions, the shared definitions, every definition the rules
   use, the headings of the augments document, and the sections of the standard
   that are cited. It also holds a grouping of the families by subject, for an
   index, and the text of `NOTICE.md`, so that the notice goes wherever the file goes.
2. **Pages.** The file is read back, and every Markdown page under
   `docs/generated/`, and `RULINGS.md` at the root of the repository, is rendered
   from it and from nothing else.

Every family, clause, finding, ruling and cited section has an identifier that
does not depend on the page it is printed on: a family's name, a clause's dotted
name such as `callvirt.calls.method`, `method-flow.sameKinds` or `method-marks.constructs`, `F-006`, `R-001`, `III.3.19`. Links use them.

Each Lean line is the source text of the line that states the clause, found
through the position Lean records for the rule. This tool fails if it cannot find
the source line of a clause.

This file is a tool, not part of the specification. It imports the `Lean`
compiler library that ships with the pinned toolchain.
-/

open Lean Meta Elab Command
open Codicil
open Codicil.Tools (words clauseId libraryClauseId moduleOfFamily)

namespace Codicil.GenDocs

/-! ## Step 1: the data -/

/-- A section's identifier, for example `III.3.19`. -/
def sectionId (p : Partition) (sect : List Nat) : String :=
  p.numeral ++ String.join (sect.map fun n => "." ++ toString n)

def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray

/-- The families in groups by subject, for an index: an identifier, a title, and the
families in the order in which an index lists them. This is an aid for finding a rule. It
is the project's own grouping and no reading of the standard: no rule, clause or verdict
depends on it. Which families go together, and their order inside each group, are as in
`Follower.all` in `Codicil/Slice.lean`; the order of the groups is the README's. `collect`
fails unless every family stands in exactly one entry. -/
def subjects : List (String × String × List String) :=
  [ ("loads-stores", "Loads and stores",
      [ "ldarg", "ldarga", "starg", "ldloc", "ldloca", "stloc", "ldc.i4", "ldc.i8", "ldnull"
      , "ldstr", "dup", "pop", "nop" ])
  , ("numeric", "Numeric instructions",
      [ "add", "sub", "mul", "and", "or", "xor", "shl", "ceq", "conv" ])
  , ("objects", "Objects, fields, arrays and addresses",
      [ "box", "initobj", "isinst", "ldflda", "ldsfld", "stfld", "ldobj", "ldind", "stind"
      , "newarr", "newobj", "stelem", "ldtoken" ])
  , ("branches", "Branches and other transfers of control",
      [ "br", "brfalse", "brtrue", "beq", "bge", "bge.un", "bgt", "bgt.un", "ble", "ble.un"
      , "blt", "blt.un", "bne.un", "switch", "ret", "leave", "throw", "rethrow", "endfilter"
      , "endfinally" ])
  , ("calls", "Calls", [ "call", "callvirt" ]) ]

/-- What is wrong with a grouping by subject, given the names of all the families: a family
in no entry, a family in more than one place, a name that is no family, an identifier that
two entries share. Empty when every family stands in exactly one entry, once. -/
def subjectFaults (subjects : List (String × String × List String)) (families : List String) :
    List String :=
  let listed := subjects.flatMap fun (_, _, fs) => fs
  let ids := subjects.map fun (id, _, _) => id
  (families.filter fun f => !listed.contains f).map (fun f => s!"the family {f} is in no subject")
  ++ (listed.eraseDups.filter fun f => listed.count f > 1).map
      (fun f => s!"the family {f} is listed more than once")
  ++ (listed.eraseDups.filter fun f => !families.contains f).map
      (fun f => s!"{f} is listed and is no family")
  ++ (ids.eraseDups.filter fun i => ids.count i > 1).map
      (fun i => s!"two subjects have the identifier {i}")

-- `subjectFaults` on tables that are wrong, one fault each, and on one that is right. These
-- fail when this file is elaborated if the check stops finding the fault.
#guard subjectFaults [("a", "A", ["x"])] ["x", "y"] == ["the family y is in no subject"]
#guard subjectFaults [("a", "A", ["x", "x"])] ["x"] == ["the family x is listed more than once"]
#guard subjectFaults [("a", "A", ["x"]), ("b", "B", ["x"])] ["x"]
  == ["the family x is listed more than once"]
#guard subjectFaults [("a", "A", ["x", "z"])] ["x"] == ["z is listed and is no family"]
#guard subjectFaults [("a", "A", ["x"]), ("a", "B", ["y"])] ["x", "y"]
  == ["two subjects have the identifier a"]
#guard subjectFaults [("a", "A", ["x"]), ("b", "B", ["y"])] ["x", "y"] == []

/-- The file whose text the data file carries as its notice. -/
def noticeFile : System.FilePath := "NOTICE.md"

def placeJson : Place → Json
  | .standard p sect para =>
    Json.mkObj [("kind", "standard"), ("section", sectionId p sect), ("locator", para),
      ("cite", (Place.standard p sect para).cite)]
  | .augment area heading p sect =>
    Json.mkObj [("kind", "augment"), ("area", area), ("heading", heading),
      ("section", sectionId p sect), ("cite", (Place.augment area heading p sect).cite)]
  | .augmentHeading area heading =>
    Json.mkObj [("kind", "augmentHeading"), ("area", area), ("heading", heading),
      ("cite", (Place.augmentHeading area heading).cite)]

def sourceJson : Source FindingId → Json
  | .text place => Json.mkObj [("place", placeJson place)]
  | .finding f => Json.mkObj [("finding", (Findings.info f).id)]

def kindJson : ClauseKind → List (String × Json)
  | .requires .invalid => [("kind", "requires"), ("verdict", "invalid")]
  | .requires .unverifiable => [("kind", "requires"), ("verdict", "unverifiable")]
  | .defines => [("kind", "defines")]
  | .allows => [("kind", "allows")]

def authorshipId : Authorship → String
  | .blind => "blind" | .example => "example" | .thirdDraft => "thirdDraft"
  | .afterDecision => "afterDecision" | .joined => "joined" | .oneDraft => "oneDraft"

def effectId : Effect → String
  | .acceptsMore => "acceptsMore" | .rejectsMore => "rejectsMore" | .verdictOnly => "verdictOnly"
  | .notEstablished => "notEstablished"

def findingKindId : FindingKind → String
  | .silent => "silent" | .ambiguous => "ambiguous" | .conflict => "conflict"
  | .failedLaw => "failedLaw"

def opt (s : Option String) : Json := match s with | some x => Json.str x | none => Json.null

/-- The file a library module is written in. -/
def fileOfModule (m : Name) : System.FilePath :=
  System.FilePath.mk ("/".intercalate (m.components.map fun part => part.toString) ++ ".lean")

/-- A declaration as it is written: its module, the lines it occupies, and its
source text, doc comment included. -/
structure Decl where
  name : Name
  module : Name
  first : Nat
  last : Nat
  text : String

def declOf (n : Name) : CommandElabM (Option Decl) := do
  let env ← getEnv
  let some ranges ← findDeclarationRanges? n | return none
  let some idx := env.getModuleIdxFor? n | return none
  let module := env.header.moduleNames[idx.toNat]!
  let text ← IO.FS.readFile (fileOfModule module)
  let lines := text.splitOn "\n"
  let first := ranges.range.pos.line
  let last := ranges.range.endPos.line
  return some
    { name := n, module, first, last
      text := "\n".intercalate ((lines.drop (first - 1)).take (last - first + 1)) }

/-- The source text of a declaration, doc comment included. -/
def sourceOf (n : Name) : CommandElabM (Option String) := do
  return (← declOf n).map (·.text)

/-- A source text that begins with a doc comment, split after the comment's end; any other
text, with nothing before it. -/
def splitDoc (text : String) : String × String :=
  if text.startsWith "/--" then
    match text.splitOn "-/" with
    | doc :: rest@(_ :: _) => (doc ++ "-/", "-/".intercalate rest)
    | _ => ("", text)
  else ("", text)

/-- A declaration as the definitions page prints it: a definition whole, a theorem
without its proof. The proof begins at the first `:=` after the doc comment: a doc comment
can quote the standard's "S := T". -/
def statementOf (d : Decl) : CommandElabM String := do
  match (← getEnv).find? d.name with
  | some (.thmInfo _) =>
    let (doc, rest) := splitDoc d.text
    match rest.splitOn ":=" with
    | statement :: _ :: _ =>
      let kept := (statement.toList.reverse.dropWhile Char.isWhitespace).reverse
      return doc ++ String.ofList kept ++ "\n  -- proved in the file"
    | _ => return d.text
  | _ => return d.text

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

/-- The modules that hold the format itself and the lists over the library. Their
declarations are not definitions of any one rule, and are not printed as such. -/
def machinery : List Name :=
  [ `Codicil.Tree, `Codicil.Source, `Codicil.Family, `Codicil.Registry
  , `Codicil.Augments, `Codicil.Unowned ]

/-- The rule on the list of prefixes alone, beside the functions that put its lines
in front of another rule. -/
def prefixRoots : List Name := [ `Codicil.Prefixes.rule ]

/-- The definitions, structures and inductive types that the given declarations
use, as written. The types of clause and finding identifiers are left out: the
clause table shows them. -/
def definitionsUsedBy (roots : List Name) (keepRoots : Bool) : CommandElabM (List Decl) := do
  let env ← getEnv
  let mut found : List Decl := []
  for n in (← usedBy roots) do
    if !keepRoots && roots.contains n then continue
    let isInst := match n with
      | .str _ last => last.startsWith "inst"
      | _ => false
    if n.isInternal || isInst then continue
    if n.components.any fun c => c == `Clause || c == `FindingId then continue
    match env.find? n with
    | some (.inductInfo _) => pure ()
    | some (.defnInfo dv) =>
      -- The list of a rule's lines is shown by the clause table.
      if dv.type.getForallBody.getAppFn.isConstOf ``Codicil.Shape then continue
    | _ => continue
    let some d ← declOf n | continue
    if machinery.contains d.module then continue
    -- What Lean generates for a type is recorded at the type's own position: the
    -- type is printed, not its generated members.
    if let some owner ← declOf n.getPrefix then
      if owner.module == d.module && owner.first == d.first && owner.last == d.last then
        continue
    found := d :: found
  return found

/-- Does the line hold the token, not followed by a letter or digit? -/
def hasToken (line token : String) : Bool :=
  match line.splitOn token with
  | _ :: rest :: _ => rest.isEmpty || !(rest.front.isAlphanum || rest.front == '_')
  | _ => false

/-- The first line of a rule in the text that holds the token, without its
indentation. A line of a rule begins `.bind`, `.test`, `.note` or `.done`; the
signature of a function that builds shared lines names the clause too, and is
not such a line. -/
def lineWith (text token : String) : Option String :=
  let trimmed := (text.splitOn "\n").map fun l => String.ofList (l.toList.dropWhile (· == ' '))
  trimmed.find? fun l => hasToken l token && l.startsWith "."

/-- The declarations whose lines state the clauses of a shared group. -/
def builders (group : String) : List Name :=
  match group with
  | "calls" =>
    [ `Codicil.Calls.beforeLines, `Codicil.Calls.methodLines, `Codicil.Calls.stackLines
    , `Codicil.Calls.resultLine ]
  | "prefixes" => [`Codicil.Prefixes.kindLines, `Codicil.Prefixes.lines]
  | _ => []

/-- Where a clause is stated: the declarations to search, and the token that
marks its line. -/
def whereStated (c : Clause) : List Name × String :=
  match words c with
  | ["prefixes", "record"] => (prefixRoots, "Clause.record")
  | ["prefixes", ctor, _] => (builders "prefixes", s!"(emb (.{ctor} k))")
  | ["prefixes", ctor] => (builders "prefixes", s!"(emb .{ctor})")
  | [_, "calls", ctor] => (builders "calls", s!"(emb .{ctor})")
  | [family, ctor] => ([Name.mkStr (Name.mkStr `Codicil (moduleOfFamily family)) "rule"], s!"Clause.{ctor}")
  | _ => ([], "")

/-- The Lean line that states the clause. A clause of the group for calls is
stated by one of the group's functions; the line shown is from the function that
the family's own rule uses, since two of them state the same clause. -/
def leanLine (c : Clause) : CommandElabM String := do
  let (found, token) := whereStated c
  let decls ← match words c with
    | [family, "calls", _] => do
      let used ← usedBy [Name.mkStr (Name.mkStr `Codicil (moduleOfFamily family)) "rule"]
      pure (found.filter used.contains)
    | _ => pure found
  for d in decls do
    if let some text ← sourceOf d then
      if let some line := lineWith text token then
        return line
  throwError "no source line found for clause {clauseId c}"

/-- One clause of the library, as data: the kind of line it stands on, the clauses it needs, and its
Lean line. -/
def libraryClauseJson (c : LibraryClause) (line : String) (needs : List LibraryClause)
    (lean : String) : Json :=
  let info := Clauses.info c
  Json.mkObj <|
    [ ("id", Json.str (libraryClauseId c)), ("line", Json.str line), ("text", Json.str info.text)
    , ("leftOut", opt info.leftOut)
    , ("sources", Json.arr (info.sources.map sourceJson).toArray)
    , ("needs", strs (needs.map libraryClauseId))
    , ("basis", Json.str (Clauses.basis c).describe)
    , ("lean", Json.str lean) ] ++ kindJson info.kind

/-- One clause of an instruction, as data. `line` and `needs` are given for a clause on a line of a
family's rule. -/
def clauseJson (c : Clause) (line : String) (needs : List Clause) : CommandElabM Json := do
  return libraryClauseJson (.instr c) line (needs.map .instr) (← leanLine c)

/-- The declaration of one of the trees of a judgment on a whole method, whose module's namespace is
`space`. -/
def treeName (space : Name) (site : String) : Name := Name.mkStr space site

/-- The lines of a tree that state a clause, put on one line: from the line that holds the token to
the one before the next line of the tree. A condition there can go over several lines. -/
def treeLine (text token : String) : Option String :=
  let trimmed := (text.splitOn "\n").map fun l => String.ofList (l.toList.dropWhile (· == ' '))
  match trimmed.dropWhile fun l => !(hasToken l token && l.startsWith ".") with
  | [] => none
  | l :: rest => some (" ".intercalate (l :: rest.takeWhile fun r => r != "" && !r.startsWith "."))

def partitionOrder : Partition → Nat
  | .I => 1 | .II => 2 | .III => 3

/-- Is one section number before another? -/
def sectLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => a < b || (a == b && sectLt as bs)

/-- A judgment on a whole method, as data: the judgment itself, and its clauses, with those of each tree
in order. `space` is the namespace of its trees, `toLibrary` names a clause of it as one of the library,
`what` says what the judgment states, `definitions` are the names of its definitions, and `own` are the
findings of its module. -/
def judgmentJson {C : Type} [Repr C] [DecidableEq C] {F : Type} [Clauses C F]
    (judgment : Method.Judgment C) (space : Name) (toLibrary : C → LibraryClause) (what : String)
    (definitions : List String) (own : List FindingId) : CommandElabM (Json × Array Json) := do
  let mut clauses : Array Json := #[]
  let mut trees : Array Json := #[]
  for part in judgment.parts do
    let some text ← sourceOf (treeName space part.site)
      | throwError "no source found for the tree {treeName space part.site}"
    let needs := part.shape.needs
    for (c, line) in part.shape.lines do
      let ns := ((needs.find? fun (d, _) => d == c).map (·.2)).getD []
      let token := "Clause." ++ ".".intercalate (words c)
      let some lean := treeLine text token
        | throwError "no source line found for clause {libraryClauseId (toLibrary c)}"
      clauses := clauses.push (libraryClauseJson (toLibrary c) line (ns.map toLibrary) lean)
    trees := trees.push <| Json.mkObj
      [ ("site", part.site), ("about", part.about)
      , ("clauses", strs (part.shape.clauses.map fun c => libraryClauseId (toLibrary c)))
      , ("id", toString (treeName space part.site)), ("lean", text) ]
  unless judgment.crossVerdict.isEmpty do
    throwError "{judgment.name}: a validity clause needs a verifiability clause, and no page says so"
  let json := Json.mkObj
    [ ("id", judgment.name)
    , ("what", what)
    , ("writtenBy", authorshipId judgment.authorship)
    , ("trees", Json.arr trees)
    , ("definitions", strs definitions)
    , ("findings", strs ((judgment.clauses.flatMap fun c =>
        Clauses.findingsOf (toLibrary c)).eraseDups.map fun x => (Findings.info x).id))
    , ("notCited", strs ((own.filter fun x => (Findings.info x).pending.isSome).map fun x =>
        (Findings.info x).id)) ]
  return (json, clauses)

/-- Everything the pages show, as one value. -/
def collect : CommandElabM Json := do
  let mut clauses : Array Json := #[]
  let mut fams : Array Json := #[]
  -- Each definition found, with the families and groups whose rules use it.
  let mut used : Array (Decl × List String) := #[]
  let note (used : Array (Decl × List String)) (ds : List Decl) (user : String) :
      Array (Decl × List String) := Id.run do
    let mut used := used
    for d in ds do
      match used.findIdx? fun (e, _) => e.name == d.name with
      | some i => used := used.modify i fun (e, us) => (e, us ++ [user])
      | none => used := used.push (d, [user])
    return used
  for f in families do
    let space := Name.mkStr `Codicil (moduleOfFamily f.name)
    let ruleName := Name.mkStr space "rule"
    let some ruleText ← sourceOf ruleName
      | throwError "no source found for the rule {ruleName}"
    used := note used (← definitionsUsedBy [ruleName] false) f.name
    let cross := f.shape.crossVerdict
    let doc : Option String ← findDocString? (← getEnv) (Name.mkStr space "crossVerdict")
    let reason : Option String := if cross.isEmpty then none else doc
    if !cross.isEmpty && reason.isNone then
      throwError "{f.name}: a validity clause needs a verifiability clause, with no reason given"
    let needs := f.shape.needs
    for (c, line) in f.shape.lines do
      let ns := ((needs.find? fun (d, _) => d == c).map (·.2)).getD []
      clauses := clauses.push (← clauseJson c line ns)
    let points := ((openPoints.find? fun np => np.1 == f.name).map (·.2)).getD []
    fams := fams.push <| Json.mkObj
      [ ("id", f.name), ("forms", strs f.forms), ("parameters", f.parameters)
      , ("describedIn", placeJson f.describedIn), ("writtenBy", authorshipId f.authorship)
      , ("clauses", strs (f.shape.clauses.map clauseId))
      , ("rule", Json.mkObj [("id", toString ruleName), ("lean", ruleText)])
      , ("crossVerdict", Json.arr (cross.map fun (c, b) =>
          Json.mkObj [("clause", clauseId c), ("needs", clauseId b)]).toArray)
      , ("crossVerdictReason", opt (reason.map fun (s : String) => " ".intercalate
          ((s.splitOn "\n").map fun l => String.ofList (l.toList.dropWhile (· == ' ')))))
      , ("openPoints", strs points)
      , ("findings", strs ((f.shape.clauses.flatMap Clauses.findingsOf).eraseDups.map fun x =>
          (Findings.info x).id)) ]
  -- The lines on the list of prefixes, as they stand in the rule for the list alone.
  let prefixed := Prefixes.shape.map Clause.prefixes
  for c in prefixClauses do
    let line := ((prefixed.lines.find? fun (d, _) => d == c).map (·.2)).getD ""
    let ns := (((prefixed.needs.find? fun (d, _) => d == c).map (·.2)).getD []).filter
      prefixClauses.contains
    clauses := clauses.push (← clauseJson c line ns)
  used := note used (← definitionsUsedBy (builders "prefixes" ++ prefixRoots) true) "prefixes"
  used := note used (← definitionsUsedBy (builders "calls") true) "calls"
  -- The judgments on a whole method: the trees of each, each with its clauses in order.
  let (flowJ, flowClauses) ← judgmentJson Method.Flow.judgment `Codicil.Method.Flow .methodFlow
    "What the standard asks of a method beyond the rule of each of its instructions, as far as it \
      concerns the flow of control and the evaluation stack."
    (Method.Flow.flowStated.map fun d => d.toDefinition.name)
    ((Findings.all (F := Method.Flow.FindingId)).map .methodFlow)
  let (marksJ, marksClauses) ← judgmentJson Method.Marks.judgment `Codicil.Method.Marks .methodMarks
    "What is kept of `this` along the paths of a method, beside the state of the stack: in a \
      constructor, whether another constructor has still to be called on it and which values are that \
      uninitialized `this`; and which values are the result of `ldarg 0`."
    (Method.Marks.marksStated.map fun d => d.toDefinition.name)
    ((Findings.all (F := Method.Marks.FindingId)).map .methodMarks)
  clauses := clauses ++ flowClauses ++ marksClauses
  used := note used (← definitionsUsedBy
    (Method.Flow.judgment.parts.map fun part => treeName `Codicil.Method.Flow part.site) false)
    Method.Flow.judgment.name
  used := note used (← definitionsUsedBy
    (Method.Marks.judgment.parts.map fun part => treeName `Codicil.Method.Marks part.site) false)
    Method.Marks.judgment.name
  let judgments : Array Json := #[flowJ, marksJ]
  -- In file order. A field of a structure lies inside the structure's own text,
  -- so a declaration that starts inside the one before it is not printed again.
  let sorted := used.qsort fun (a, _) (b, _) =>
    let (ma, mb) := (toString a.module, toString b.module)
    ma < mb || (ma == mb && (a.first < b.first || (a.first == b.first && a.last > b.last)))
  let mut decls : Array Json := #[]
  let mut lastModule : Name := .anonymous
  let mut lastEnd := 0
  for (d, users) in sorted do
    if d.module == lastModule && d.first ≤ lastEnd then continue
    lastModule := d.module
    lastEnd := d.last
    decls := decls.push <| Json.mkObj
      [ ("id", toString d.name), ("file", (fileOfModule d.module).toString)
      , ("first", toJson d.first), ("last", toJson d.last), ("lean", d.text)
      , ("usedBy", strs users.eraseDups) ]
  let callsClauses := (families.filter fun f => f.name == "callvirt").flatMap fun f =>
    f.shape.clauses.filter fun c => c.ofGroup
  let groups : Array Json := #[
    Json.mkObj [("id", "prefixes"),
      ("what", "The lines that the list of prefixes on an instruction adds to its rule."),
      ("clauses", strs (prefixClauses.map clauseId))],
    Json.mkObj [("id", "calls"),
      ("what", "A clause is one named condition or step of a rule. These are the clauses \
        shared by the rules for calls, shown as the rule for callvirt states them, since it \
        uses all of them."),
      ("clauses", strs (callsClauses.map clauseId))] ]
  let findings := (Findings.all (F := FindingId)).map fun x =>
    let fi := Findings.info x
    let citing := (Clauses.all (C := LibraryClause)).filter fun c =>
      (Clauses.findingsOf c).contains x
    Json.mkObj
      [ ("id", fi.id), ("number", toJson fi.number), ("kind", findingKindId fi.kind)
      , ("about", Json.arr (fi.about.map placeJson).toArray)
      , ("summary", fi.summary), ("workingChoice", fi.workingChoice)
      , ("convention", opt (fi.convention.map (·.name)))
      , ("readings", Json.arr (fi.alternatives.map fun a =>
          Json.mkObj [("reading", a.reading), ("effect", effectId a.effect)]).toArray)
      , ("couldReject", toJson fi.couldReject)
      , ("ruling", opt (fi.ruling.map (·.id)))
      , ("pending", opt fi.pending)
      , ("clauses", strs (citing.map libraryClauseId)) ]
  -- In the order of their numbers, whatever the order of the findings they are on.
  let byNumber := (rulings.toArray.qsort fun a b => a.2.number < b.2.number).toList
  let rulingsJ := byNumber.map fun (x, r) =>
    let fi := Findings.info x
    let chosen := if r.chosen == 0 then fi.workingChoice
      else ((fi.alternatives[r.chosen - 1]?).map (·.reading)).getD ""
    Json.mkObj
      [ ("id", r.id), ("date", r.date), ("finding", fi.id), ("chosen", chosen)
      , ("basis", (Basis.ruling r.basis).describe), ("observation", opt r.observation)
      , ("note", r.note) ]
  let conventions := [Convention.C1, Convention.C2, Convention.C3].map fun c =>
    Json.mkObj [("id", c.name), ("statement", c.statement),
      ("restsOn", Json.arr (c.restsOn.map placeJson).toArray)]
  let augmentsJ := augments.map fun a =>
    Json.mkObj
      [ ("line", toJson a.line), ("area", a.area), ("heading", a.title)
      , ("amends", strs (a.amends.map fun x => sectionId x.partition x.sect))
      , ("misprints", Json.arr (a.misprints.map fun m =>
          Json.mkObj [("printed", m.printed), ("section", sectionId m.partition m.sect),
            ("finding", opt (m.finding.bind fun n =>
              ((Findings.all (F := FindingId)).find? fun x =>
                (Findings.info x).number == n).map fun x => (Findings.info x).id))]).toArray)
      , ("note", a.note) ]
  let mut defs : Array Json := #[]
  for d in definitions do
    let mut texts : Array String := #[]
    let mut file := ""
    for n in d.name :: d.others do
      let some decl ← declOf n.toName
        | throwError "no source found for the declaration {n} of the definition {d.name}"
      if file == "" then file := (fileOfModule decl.module).toString
      texts := texts.push (← statementOf decl)
    let mut findingIds : Array String := #[]
    for n in d.findings do
      match (Findings.all (F := FindingId)).find? fun x => (Findings.info x).number == n with
      | some x => findingIds := findingIds.push (Findings.info x).id
      | none => throwError "the definition {d.name} names finding {n}, which is not listed"
    let onFail := d.onFail.map fun
      | .invalid => "invalid"
      | .unverifiable => "unverifiable"
    defs := defs.push <| Json.mkObj
      [ ("id", d.name), ("others", strs d.others), ("file", file), ("defines", d.defines)
      , ("cites", Json.arr (d.cites.map placeJson).toArray)
      , ("findings", strs findingIds.toList), ("onFail", opt onFail)
      , ("leftOut", opt d.leftOut)
      , ("writtenBy", authorshipId d.authorship)
      , ("lean", "\n\n".intercalate texts.toList) ]
  let all := (citing.flatMap fun u => u.sections).eraseDups
  let sorted := all.toArray.qsort fun (p, s) (q, t) =>
    partitionOrder p < partitionOrder q || (p == q && sectLt s t)
  let sections := sorted.map fun (p, sect) =>
    let users := citing.filter fun u => u.sections.contains (p, sect)
    let touching := augmentsOf p sect
    let notes := touching.flatMap fun a => users.flatMap fun u =>
      (augmentNotes.filter fun n => n.name == u.name && n.line == a.line).map fun n =>
        Json.mkObj [("by", u.name), ("line", toJson a.line), ("reason", n.reason)]
    Json.mkObj
      [ ("id", sectionId p sect), ("citedBy", strs (users.map (·.name)))
      , ("augments", Json.arr (touching.map fun a => toJson a.line).toArray)
      , ("notes", Json.arr notes.toArray) ]
  -- The index by subject: every family in exactly one entry.
  let faults := subjectFaults subjects (families.map (·.name))
  unless faults.isEmpty do
    throwError "the grouping of the families by subject is wrong: {faults}"
  let subjectsJ := subjects.map fun (id, title, fs) =>
    Json.mkObj [("id", id), ("title", title), ("families", strs fs)]
  -- The notice travels with the file: the text of NOTICE.md as it stands, unchanged.
  let notice ← IO.FS.readFile noticeFile
  return Json.mkObj
    [ ("notice", Json.mkObj [("file", noticeFile.toString), ("text", notice)])
    , ("subjects", Json.arr subjectsJ.toArray)
    , ("families", Json.arr fams), ("groups", Json.arr groups), ("judgments", Json.arr judgments)
    , ("clauses", Json.arr clauses)
    , ("findings", Json.arr findings.toArray), ("rulings", Json.arr rulingsJ.toArray)
    , ("conventions", Json.arr conventions.toArray), ("definitions", Json.arr defs)
    , ("declarations", Json.arr decls)
    , ("augments", Json.arr augmentsJ.toArray)
    , ("sections", Json.arr sections) ]

/-! ## Step 2: the pages, from the data alone -/

def S (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | .ok (.num n) => toString n
  | _ => ""

def O (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

def A (j : Json) (k : String) : List Json :=
  match j.getObjVal? k with
  | .ok (.arr xs) => xs.toList
  | _ => []

def SS (j : Json) (k : String) : List String :=
  (A j k).filterMap fun v => match v with | .str s => some s | _ => none

def B (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => false

def J (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null

def header : String :=
  "> Generated from the Lean source by `scripts/docs.sh`. Do not edit.\n\n"

def up (depth : Nat) : String := String.join (List.replicate depth "../")

def findingLink (depth : Nat) (id : String) : String :=
  s!"[{id}]({up depth}by-finding.md#{id.toLower})"

def sectionLink (depth : Nat) (id : String) : String :=
  s!"[§{id}]({up depth}by-section.md#{id})"

/-- The sections that a page would link to with `sectionLink` and that have no entry
on the page by section. A source of a clause and a citation of a shared definition are
printed with such a link. The page by section has an entry for each section that a
family, a group, a judgment or a shared definition cites in the standard itself; a citation of the
augments document names the section it amends, and that section has an entry only if
something cites it in the standard as well. -/
def missingSections (data : Json) : List String :=
  let known := (A data "sections").map fun s => S s "id"
  let fromClauses := (A data "clauses").flatMap fun c =>
    (A c "sources").filterMap fun s => O (J s "place") "section"
  let fromDefinitions := (A data "definitions").flatMap fun d =>
    (A d "cites").filterMap fun p => O p "section"
  (fromClauses ++ fromDefinitions).eraseDups.filter fun id => !known.contains id

/-- What is wrong with the clauses in the data: a clause of the library (`ids`, their identifiers)
that has no entry or more than one, or that no family, no group and no tree of a judgment lists, so
that no page would print it. -/
def clauseFaults (data : Json) (ids : List String) : List String := Id.run do
  let mut entries : Std.HashMap String Nat := {}
  for c in A data "clauses" do
    entries := entries.insert (S c "id") (entries.getD (S c "id") 0 + 1)
  let owners := A data "families" ++ A data "groups"
    ++ (A data "judgments").flatMap fun j => A j "trees"
  let printed := Std.HashSet.ofList (owners.flatMap fun o => SS o "clauses")
  let mut seen : Std.HashSet String := {}
  let mut faults : List String := []
  for id in ids do
    if entries.getD id 0 != 1 then
      faults := s!"{id}: {entries.getD id 0} entries" :: faults
    if !printed.contains id then faults := s!"{id}: on no page" :: faults
    if seen.contains id then faults := s!"{id}: the identifier of two clauses" :: faults
    seen := seen.insert id
  return faults.reverse

/-- The page a clause is printed on, from its identifier. The identifier begins with the name of a
judgment on a whole method (`method-flow.sameKinds`, `method-marks.constructs`), which has a hyphen,
as no other first word does; with `prefixes`; or with
the name of the family's module, with a small first letter (`ldcI4.result`). The page of a family
has the family's name (`rules/ldc.i4.md`). `families` holds the names of the families. -/
def clausePage (families : List String) (id : String) : String :=
  match id.splitOn "." with
  | "prefixes" :: _ => "groups/prefixes.md"
  | word :: _ =>
    if word.contains '-' then s!"judgments/{word}.md" else
    let family := (families.find? fun f => (moduleOfFamily f).decapitalize == word).getD word
    s!"rules/{family}.md"
  | [] => ""

def clauseLink (families : List String) (depth : Nat) (id : String) : String :=
  s!"[`{id}`]({up depth}{clausePage families id}#{id})"

/-- A link to a definition on the definitions page. -/
def declLink (depth : Nat) (id : String) : String :=
  let short := if id.startsWith "Codicil." then (id.drop 8).toString else id
  s!"[`{short}`]({up depth}definitions.md#{id})"

/-- The definitions that a family's or a group's rule uses, as links. -/
def usesLine (depth : Nat) (data : Json) (user : String) : String :=
  let uses := (A data "declarations").filter fun d => (SS d "usedBy").contains user
  ", ".intercalate (uses.map fun d => declLink depth (S d "id"))

def kindText (c : Json) : String :=
  match S c "kind", S c "verdict" with
  | "requires", v => s!"condition; **{v}** if it fails"
  | "defines", _ =>
    if S c "line" == "note" then "defines part of the result" else "defines the result"
  | _, _ => "records what is accepted"

def sourceText (depth : Nat) (s : Json) : String :=
  match O s "finding" with
  | some id => "Finding " ++ findingLink depth id
  | none =>
    let p := J s "place"
    match O p "section" with
    | some sec => S p "cite" ++ s!" ({sectionLink depth sec})"
    | none => S p "cite"

def authorText (what : String) : String → String
  | "blind" => s!"Two blind authors: each drafted the {what} from the sources without \
      seeing the other's draft, and the two drafts were reconciled."
  | "example" => s!"One author, as an example of the format. It is shown to the authors of \
      the other {what}s, and is not the product of two independent readings."
  | "afterDecision" => s!"One author, after a decision of the maintainer. The reader who \
      reconciled the two blind authors' drafts wrote this {what} afterwards, to carry out \
      the decision. It is not the product of two independent readings."
  | "oneDraft" => s!"One of the two blind authors. Each drafted from the sources without \
      seeing the other's draft. For this purpose the two drafted different things, and both \
      are kept: this {what} is one author's. It is not the product of two independent \
      readings."
  | "joined" => s!"One author, joining the two drafts. The reader who reconciled the two \
      blind authors' drafts wrote this {what} to put together what the drafts state. It \
      adds no reading of the sources: what it states is proved from the drafts. It is not \
      the product of two independent readings."
  | _ => s!"One author, so far. Two further authors are each to draft this {what} without \
      seeing it or each other's draft. This one is then compared with their two drafts, as \
      a third draft with no more weight than either."

def effectText : String → String
  | "acceptsMore" => "accepts something the working choice rejects"
  | "rejectsMore" => "rejects something the working choice accepts"
  | "notEstablished" => "has no established effect on a verdict"
  | _ => "changes only the verdict of a rejection (invalid or unverifiable)"

def findingKindText : String → String
  | "failedLaw" => "a law that does not hold"
  | k => k

/-- A line of Lean as a cell of a Markdown table. -/
def cell (line : String) : String := "`" ++ line.replace "|" "\\|" ++ "`"

def lookup (xs : List Json) (id : String) : Json :=
  (xs.find? fun x => S x "id" == id).getD Json.null

/-- The rows of a clause table. -/
def clauseRows (depth : Nat) (data : Json) (ids : List String) : String := Id.run do
  let all := A data "clauses"
  let mut md := "| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |\n\
    |---|---|---|---|---|---|---|---|\n"
  for id in ids do
    let c := lookup all id
    let needs := ", ".intercalate ((SS c "needs").map fun n => s!"`{n}`")
    let left := match O c "leftOut" with
      | some why => "<br>**Left out.** " ++ why
      | none => ""
    let sources := "<br>".intercalate ((A c "sources").map (sourceText depth))
    md := md ++ s!"| <a id=\"{id}\"></a>`{id}` | {S c "line"} | {kindText c} | {needs} | \
      {S c "text"}{left} | {sources} | {S c "basis"} | {cell (S c "lean")} |\n"
  return md

def familyPage (data f : Json) : String := Id.run do
  let mut md := s!"# {S f "id"}\n\n" ++ header
  md := md ++ "| | |\n|---|---|\n"
  md := md ++ "| Forms covered | " ++ ", ".intercalate ((SS f "forms").map fun x => s!"`{x}`")
    ++ " |\n"
  md := md ++ s!"| Parameterised by | {S f "parameters"} |\n"
  md := md ++ s!"| Described in | {S (J f "describedIn") "cite"} |\n"
  md := md ++ s!"| Written by | {authorText "rule" (S f "writtenBy")} |\n\n"
  if S f "writtenBy" != "blind" then
    md := md ++ "This is a worked rule, written to show [the rule format](../../rule-format.md). \
      It is not yet the project's reading of the instruction.\n\n"
  md := md ++ "## Clauses\n\n"
  md := md ++ "One row for each clause of the rule (a clause is one named condition or step), \
    in the order of the rule. **Line** is how \
    the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` \
    line states a condition, a `note` line states something that always holds, and the \
    `done` line gives the result. **Needs** lists the clauses that must hold before this one \
    is checked. If several conditions fail, the verdict is **invalid** if any of them is \
    marked invalid, and **unverifiable** otherwise (section 5 of \
    [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the \
    clause's sources; a working choice is the reading the rules use while a finding is \
    open, and findings are explained under **Findings** below. **Lean** is \
    the line that states the clause; a clause shared with other rules is stated in its \
    group.\n\n"
  md := md ++ clauseRows 1 data (SS f "clauses")
  md := md ++ "\nThe limit on the depth of the stack (§III.1.7.4) is not a clause of this \
    rule. The judgment on control flow in a whole method states it, in its clause "
    ++ clauseLink [] 1 "method-flow.maxStack" ++ ".\n"
  md := md ++ "\n## The rule as written\n\n"
  md := md ++ "Each row of the table is a line of this rule. Where the rule uses a group of \
    shared clauses, one line below may stand for several rows: the group's own lines \
    state them.\n\n"
  md := md ++ "```lean\n" ++ S (J f "rule") "lean" ++ "\n```\n"
  let uses := usesLine 1 data (S f "id")
  if uses != "" then
    md := md ++ "\n## Definitions the rule uses\n\n"
    md := md ++ "Found by following the rule's own references: " ++ uses ++ ".\n"
  let cross := A f "crossVerdict"
  if !cross.isEmpty then
    md := md ++ "\n## Where a validity clause needs a verifiability clause\n\n"
    md := md ++ "If the verifiability clause fails, the validity clause is not checked, and \
      the verdict can be *unverifiable* although the instruction is also \
      *invalid*. A theorem of the family's module proves that this list is complete.\n\n"
    for x in cross do
      md := md ++ s!"- `{S x "clause"}` needs `{S x "needs"}`.\n"
    md := md ++ "\n" ++ S f "crossVerdictReason" ++ "\n"
  let points := SS f "openPoints"
  if !points.isEmpty then
    md := md ++ "\n## Open points\n\n"
    md := md ++ "Points raised against this rule that are not settled. Each is to be taken up \
      when the rule is drafted again.\n\n"
    for pt in points do
      md := md ++ s!"- {pt}\n"
  md := md ++ "\n## Findings\n\n"
  let cited := SS f "findings"
  if cited.isEmpty then
    md := md ++ "No clause of this rule cites a finding.\n"
  else
    md := md ++ "A finding records a question about how to read the sources, with the reading \
      used meanwhile and, where the maintainer has ruled, the ruling. The clauses of \
      this rule cite these findings. A rejection rests on the findings of the clauses that \
      failed. An acceptance rests on those marked, which have a reading that would reject \
      more.\n\n"
    for id in cited do
      let fi := lookup (A data "findings") id
      let mark := if B fi "couldReject" then " (an acceptance rests on it)" else ""
      md := md ++ s!"- {findingLink 1 id}{mark}: {S fi "workingChoice"}\n"
  return md

/-- What the page of a judgment says of the component of a frame that is kept beside the stack. -/
def componentText : String → String
  | "method-flow" => "one more component that this judgment carries and does not read, and whose \
      contents the judgment [method-marks](method-marks.md) states"
  | _ => "one more component, whose contents this judgment states"

/-- What the page of a judgment says that it does not state. `openFindings` are links to the findings of
its module that no clause cites. -/
def notStatedText (openFindings : String) : String → String
  | "method-flow" => "**What this page does not state.** This page gives the conditions at each place. \
    It does not say how the trees are put together to follow a method: which instructions are looked \
    at, in which order, how often an instruction is looked at again when control arrives there once \
    more, and when the method as a whole is accepted. `Codicil/Method/Whole.lean` states that, over a \
    scheme for following a method (`Codicil/Method/Follow.lean`) which carries no reading of the \
    standard. It takes what the rule of each instruction gives as something supplied. \
    `Codicil/Method/Joined.lean` supplies it from the rules of this library, with what the judgment \
    [method-marks](method-marks.md) keeps, and states there what it is for a method of real \
    instructions to be accepted. Findings " ++ openFindings ++ " record the open questions.\n\n"
  | _ => "**What this page does not state.** This judgment states no condition, and no method is \
    rejected by a clause of it. The conditions that read what it keeps are those of the rules of the \
    instructions: when a constructor may return ([ret](../rules/ret.md)), what may be done with an \
    uninitialized `this` ([stloc](../rules/stloc.md), [dup](../rules/dup.md) and others), and what the \
    `this` pointer of a call has to be ([call](../rules/call.md)). A rule takes what it asks of `this` \
    as given, and the last of the definitions below give it, as functions of what is kept. Where a \
    whole method is followed, `Codicil/Method/Joined.lean` gives the rules the answers of those \
    functions, and states what it is for a method of real instructions to be accepted. How a method \
    is followed is stated in `Codicil/Method/Whole.lean`, for \
    any component; that the trees of this judgment meet what it asks of one is proved in \
    `Codicil/Method/Marks/Laws.lean`. No clause cites findings " ++ openFindings ++ ": they are about what \
    the body of a method contains, and about what is not kept.\n\n"

/-- The page of a judgment on a whole method. -/
def judgmentPage (data j : Json) : String := Id.run do
  let trees := A j "trees"
  let clauses := A data "clauses"
  -- Does some clause state a condition, or does every one define a part of a result?
  let conditions := trees.any fun t => (SS t "clauses").any fun id =>
    S (lookup clauses id) "kind" != "defines"
  let mut md := s!"# Judgment on a whole method: {S j "id"}\n\n" ++ header
  md := md ++ S j "what" ++ "\n\n"
  md := md ++ "| | |\n|---|---|\n"
  md := md ++ s!"| Clause trees | " ++ ", ".intercalate (trees.map fun t => s!"`{S t "site"}`") ++ " |\n"
  md := md ++ s!"| Written by | {authorText "judgment" (S j "writtenBy")} |\n\n"
  if conditions then
    md := md ++ "A rule says what the standard asks of one instruction. A judgment on a whole method \
      says what it asks of the method: of its instructions taken together, of its exception table and \
      of the paths through it. "
  else
    md := md ++ "A rule says what the standard asks of one instruction. A judgment on a whole method \
      is about its instructions taken together and the paths through it. "
  md := md ++ "What is kept for an instruction as a method is followed is a *frame*: \
    the state of the stack, and " ++ componentText (S j "id") ++ ". An *arrival* is control reaching an \
    instruction with a \
    frame. The judgment has the form of a rule, a list of clauses with their sources, and it \
    has one list, a *tree*, for each kind of place where it is checked:\n\n"
  for t in trees do
    md := md ++ s!"- [`{S t "site"}`](#the-tree-{S t "site"}): {S t "about"}\n"
  md := md ++ "\n"
    ++ notStatedText (" and ".intercalate ((SS j "notCited").map (findingLink 1))) (S j "id")
  md := md ++ "## Clauses\n\n"
  if conditions then
    md := md ++ "One table for each tree, with one row for each clause (a clause is one named condition \
      or step), in the order of the tree. **Line** is how the clause stands in the tree: a `bind` line \
      finds a value that later lines use, a `test` line states a condition, a `note` line states \
      something that always holds, and the `done` line gives the result. **Needs** lists the clauses \
      that must hold before this one is checked. If several conditions fail, the verdict is **invalid** \
      if any of them is marked invalid, and **unverifiable** otherwise (section 5 of \
      [the rule format](../../rule-format.md)). "
  else
    md := md ++ "One table for each tree, with one row for each clause (a clause is one named step), in \
      the order of the tree. **Line** is how the clause stands in the tree: a `note` line states \
      something that always holds, and the `done` line gives the result. No clause is a condition: each \
      defines a part of the result, and no tree fails. **Needs** is empty, since no clause waits for \
      another to hold. "
  md := md ++ "**Rests on** is the weakest ground among the clause's \
    sources; a working choice is the reading used while a finding is open, and findings are explained \
    under **Findings** below. **Lean** is the line that states the clause.\n\n"
  for t in trees do
    md := md ++ s!"### The tree `{S t "site"}`\n\nChecked for: {S t "about"}.\n\n"
    md := md ++ clauseRows 1 data (SS t "clauses") ++ "\n"
  md := md ++ "## The trees as written\n\nEach row of a table above is a line of its tree.\n\n"
  for t in trees do
    md := md ++ "```lean\n" ++ S t "lean" ++ "\n```\n\n"
  md := md ++ "## Named definitions\n\n"
  if conditions then
    md := md ++ "The conditions use these definitions, which are written with the judgment. "
  else
    md := md ++ "These definitions are written with the judgment. The trees use some of them, and the \
      others give what the rules of the instructions take as given. "
  md := md ++ "Each has its \
    sources, and the findings it depends on, on [the definitions page](../definitions.md).\n\n"
  for id in SS j "definitions" do
    md := md ++ s!"- {declLink 1 id}: {S (lookup (A data "definitions") id) "defines"}\n"
  md := md ++ "\nEvery definition that the trees use, found by following their own references: "
    ++ usesLine 1 data (S j "id") ++ ".\n\n"
  md := md ++ "## Findings\n\n"
  md := md ++ "A finding records a question about how to read the sources, with the reading used \
    meanwhile and, where the maintainer has ruled, the ruling. The clauses of this \
    judgment cite these findings. "
  if conditions then
    md := md ++ "A rejection rests on the findings of the clauses that failed. An \
      acceptance rests on those marked, which have a reading that would reject more.\n\n"
  else
    md := md ++ "No clause of it fails, so that a verdict can rest on them only through a rule of an \
      instruction that reads what is kept. Those marked have a reading that would reject more. The \
      library does not carry them to the acceptance of a method: `Codicil/Method/Joined.lean`, \
      which gives the rules what is kept, states which methods are accepted, and does not list the \
      findings that an acceptance rests on.\n\n"
  for id in SS j "findings" do
    let fi := lookup (A data "findings") id
    let mark :=
      if B fi "couldReject" then
        if conditions then " (an acceptance rests on it)" else " (a reading of it would reject more)"
      else ""
    md := md ++ s!"- {findingLink 1 id}{mark}: {S fi "workingChoice"}\n"
  return md

def findingsPage (data : Json) : String := Id.run do
  let mut md := "# Findings\n\n" ++ header
  md := md ++ "A finding is a place where the sources the project admits are silent, \
    ambiguous or in conflict. Each gives the working choice the rules use meanwhile, and \
    every other reading the sources allow, with what that reading would change. A working \
    choice may apply a [convention](../conventions.md), a choice adopted for a whole class of \
    findings. A ruling is the maintainer's decision on one finding, and gives the reading \
    chosen. **Clauses** lists the clauses that cite the finding, a clause being one named \
    condition or step of a rule or of a judgment on a whole method; where there are none, the entry says why. **Shared \
    definitions** lists the [shared definitions](definitions.md) whose statement depends on \
    the finding.\n\n"
  for fi in A data "findings" do
    md := md ++ s!"## {S fi "id"}\n\n"
    md := md ++ s!"**Kind.** {findingKindText (S fi "kind")}\n\n"
    md := md ++ "**About.** " ++ "; ".intercalate ((A fi "about").map fun p => S p "cite")
      ++ "\n\n"
    md := md ++ S fi "summary" ++ "\n\n"
    md := md ++ s!"**Working choice.** {S fi "workingChoice"}"
    if let some conv := O fi "convention" then
      md := md ++ s!" This applies convention [{conv}](../conventions.md)."
    md := md ++ "\n\n**Other readings.**\n\n"
    for a in A fi "readings" do
      md := md ++ s!"- {S a "reading"} *Effect: it {effectText (S a "effect")}.*\n"
    md := md ++ "\n"
    match O fi "ruling" with
    | some r => md := md ++ s!"**Ruling.** [{r}](../../RULINGS.md#{r.toLower}).\n\n"
    | none => md := md ++ "**Ruling.** None yet.\n\n"
    match SS fi "clauses", O fi "pending" with
    | [], some why => md := md ++ s!"**Clauses.** None yet. {why}\n\n"
    | cs, _ =>
      let families := (A data "families").map fun f => S f "id"
      md := md ++ "**Clauses.** " ++ ", ".intercalate (cs.map (clauseLink families 0)) ++ "\n\n"
    let deps := (A data "definitions").filter fun d => (SS d "findings").contains (S fi "id")
    if !deps.isEmpty then
      md := md ++ "**Shared definitions.** "
        ++ ", ".intercalate (deps.map fun d => declLink 0 (S d "id")) ++ "\n\n"
  return md

def rulingsPage (data : Json) : String := Id.run do
  let mut md := "# Rulings\n\n" ++ header
  md := md ++ "A ruling is the project maintainer's decision on a \
    [finding](docs/generated/by-finding.md), a place where the sources admitted by \
    [SOURCES.md](SOURCES.md) are silent, ambiguous or in conflict. Each ruling gives the \
    reading chosen and what it \
    rests on: the text, an observed behaviour, or a choice where the sources are silent.\n\n"
  let rs := A data "rulings"
  if rs.isEmpty then
    md := md ++ "No ruling has been made yet.\n"
  for r in rs do
    let f := S r "finding"
    md := md ++ s!"## {S r "id"}\n\n{S r "date"}. On \
      [{f}](docs/generated/by-finding.md#{f.toLower}). Chosen: \
      {S r "chosen"} It rests on {S r "basis"}."
    if let some o := O r "observation" then md := md ++ s!" Observation {o}."
    md := md ++ s!" {S r "note"}\n\n"
  return md

def augmentsPage (data : Json) : String := Id.run do
  let mut md := "# The augments document, by heading\n\n" ++ header
  md := md ++ "Every heading of the augments document, in order, with the sections of the \
    standard that the text directly under it amends. Where a heading states a problem and a \
    heading under it, “Proposed specification change”, gives the change, the sections are \
    listed once, under the heading that gives the change.\n\n"
  md := md ++ "| Line | Feature area | Heading | Amends | Misprints | Note |\n\
    |---|---|---|---|---|---|\n"
  for a in A data "augments" do
    let amends := "<br>".intercalate ((SS a "amends").map fun s => "§" ++ s)
    let mis := "<br>".intercalate ((A a "misprints").map fun m =>
      let f := match O m "finding" with
        | some id => s!" (finding {findingLink 0 id})"
        | none => ""
      s!"prints {S m "printed"} for §{S m "section"}{f}")
    -- A `|` in a heading would end the cell of the table.
    let bar (s : String) : String := s.replace "|" "\\|"
    md := md ++ s!"| {S a "line"} | {bar (S a "area")} | {bar (S a "heading")} | {amends} | {mis} | \
      {bar (S a "note")} |\n"
  return md

def sectionsPage (data : Json) : String := Id.run do
  let mut md := "# The rules, by section of the standard\n\n" ++ header
  md := md ++ "Each section that a family, a group of shared clauses, a judgment on a whole \
    method or a shared definition cites, with what cites it, the headings of the \
    [augments document](augments.md) that amend it, a section within it or a section \
    containing it, and the note that says why an amendment is not cited. "
  md := md ++ "In **Cited by**, a name such as `call` is a family, the forms of an \
    instruction that one rule covers; `prefixes` and `calls` are groups of shared clauses; \
    `method-flow` is the [judgment on control flow in a whole method](judgments/method-flow.md), and \
    `method-marks` the [judgment on what is kept of `this` along its \
    paths](judgments/method-marks.md); a \
    name that begins `Codicil.` is a shared definition, listed on \
    [the definitions page](definitions.md). Each note under a heading begins with the \
    family, group, judgment or definition it is about. Where a heading has no note for a name under \
    **Cited by**, that name cites the heading itself. The findings the notes name are listed \
    in [the index by finding](by-finding.md).\n\n"
  let augs := A data "augments"
  for s in A data "sections" do
    md := md ++ s!"<a id=\"{S s "id"}\"></a>\n\n## §{S s "id"}\n\n"
    md := md ++ "Cited by: " ++ ", ".intercalate (SS s "citedBy") ++ ".\n\n"
    for line in A s "augments" do
      let a := (augs.find? fun a => J a "line" == line).getD Json.null
      md := md ++ s!"- Augments, line {S a "line"}, {S a "area"}, “{S a "heading"}”.\n"
      -- Notes that give the same reason are printed once, with every name they are for.
      let notes := (A s "notes").filter fun n => J n "line" == line
      for reason in (notes.map fun n => S n "reason").eraseDups do
        let who := (notes.filter fun n => S n "reason" == reason).map fun n => S n "by"
        md := md ++ s!"  - {", ".intercalate who}: {reason}\n"
    md := md ++ "\n"
  return md

def definitionsPage (data : Json) : String := Id.run do
  let decls := A data "declarations"
  let mut md := "# Definitions\n\n" ++ header
  md := md ++ "## Shared definitions, with their sources\n\n"
  md := md ++ "A shared definition is a table, predicate or function that rules use, or \
    will use, and that is more than a lookup of what the instruction or the method supplies. \
    Each records the places in the sources it is written from. These are checked, as a \
    rule's are, so that no amendment made by the [augments document](augments.md), the .NET \
    runtime's addendum to ECMA-335, is overlooked. A definition may also record the \
    findings its statement depends on (the open questions listed in \
    [the index by finding](by-finding.md)), what a failure of the condition makes the code, \
    and what it leaves out. A theorem is printed without its proof. The definitions are \
    grouped by the file they are written in.\n\n"
  let short := fun (id : String) =>
    if id.startsWith "Codicil." then (id.drop 8).toString else id
  let mut defFile := ""
  for d in A data "definitions" do
    if S d "file" != defFile then
      defFile := S d "file"
      md := md ++ s!"### Shared definitions in `{defFile}`\n\n"
    let declared := decls.any fun x => S x "id" == S d "id"
    if !declared then
      md := md ++ s!"<a id=\"{S d "id"}\"></a>\n\n"
    md := md ++ s!"#### {if declared then declLink 0 (S d "id") else "`" ++ short (S d "id") ++ "`"}\n\n"
    if !(SS d "others").isEmpty then
      md := md ++ "**With.** "
        ++ ", ".intercalate ((SS d "others").map fun n => "`" ++ short n ++ "`") ++ ".\n\n"
    md := md ++ s!"**Defines.** {S d "defines"}.\n\n"
    md := md ++ "**Written from.**\n\n"
    for p in A d "cites" do
      match O p "section" with
      | some sec => md := md ++ s!"- {S p "cite"} ({sectionLink 0 sec})\n"
      | none => md := md ++ s!"- {S p "cite"}\n"
    md := md ++ "\n"
    if !(SS d "findings").isEmpty then
      md := md ++ "**Depends on.** "
        ++ ", ".intercalate ((SS d "findings").map fun id => findingLink 0 id) ++ ".\n\n"
    match O d "onFail" with
    | some v => md := md ++ s!"**If it fails.** The code is {v}.\n\n"
    | none => pure ()
    match O d "leftOut" with
    | some x => md := md ++ s!"**Left out.** {x}\n\n"
    | none => pure ()
    md := md ++ s!"**Written by.** {authorText "definition" (S d "writtenBy")}\n\n"
    if !declared then
      md := md ++ "```lean\n" ++ S d "lean" ++ "\n```\n\n"
  md := md ++ "## Every definition the rules use\n\n"
  md := md ++ "A clause is one named condition or step of a rule, and a rule's shape gives \
    the clauses it uses, in order, and the kind of line each stands on (`bind`, `test`, \
    `note` or `done`). Below is every predicate, function, table and structure that a rule, \
    a group of shared clauses or a judgment on a whole method mentions, as it is written in the library, found by \
    following their own references. How a rule is \
    read (when it accepts, which clauses fail, the verdict) is defined once, for every \
    rule, in `Codicil/Tree.lean`.\n\n"
  let mut file := ""
  for d in decls do
    if S d "file" != file then
      file := S d "file"
      md := md ++ s!"### `{file}`\n\n"
    md := md ++ s!"<a id=\"{S d "id"}\"></a>\n\n"
    md := md ++ "```lean\n" ++ S d "lean" ++ "\n```\n\n"
  return md

def indexPage (data : Json) : String := Id.run do
  let mut md := "<p>\n  <a href=\"../../README.md\">\n    <picture>\n      \
    <source media=\"(prefers-color-scheme: dark)\" \
    srcset=\"../../assets/logo/codicil-lockup-horizontal-dark.svg\">\n      \
    <img src=\"../../assets/logo/codicil-lockup-horizontal.svg\" alt=\"Codicil\" \
    width=\"248\">\n    </picture>\n  </a>\n</p>\n\n"
  md := md ++ "# Rules\n\n" ++ header
  let allBlind := (A data "families").all fun f => S f "writtenBy" == "blind"
  if allBlind then
    md := md ++ "Every rule here was drafted twice, by two blind authors, who did not see each \
      other's draft, and then reconciled; the column *Written by* says so for each. A rule is \
      the project's reading of its instructions so far, and rests on working choices where the \
      standard leaves a question open. "
  else
    md := md ++ "The rules here are of two kinds, and the column *Written by* tells them apart. \
      A rule by two blind authors was drafted twice, by authors who did not see each other's \
      draft, and then reconciled. It is the project's reading of its instructions so far, and \
      rests on working choices where the standard leaves a question open. A rule by one author \
      is a worked rule, written to show [the rule format](../rule-format.md). It is not yet the \
      project's reading of its instructions. "
  md := md ++ "No rule here is yet a reference for any \
    instruction. Each rule page says who wrote the rule and lists any open points against it: \
    points raised that are not yet settled.\n\n"
  md := md ++ "| Family | Forms covered | Written by |\n|---|---|---|\n"
  for f in A data "families" do
    let who := match S f "writtenBy" with
      | "blind" => "two blind authors"
      | "example" => "one author, as an example"
      | _ => "one author so far; to be compared with two independent drafts"
    md := md ++ s!"| [{S f "id"}](rules/{S f "id"}.md) | "
      ++ ", ".intercalate ((SS f "forms").map fun x => s!"`{x}`") ++ s!" | {who} |\n"
  md := md ++ "\nA clause is one named condition or step of a rule. Clauses that several rules \
    share, each group written once:\n\n"
  for g in A data "groups" do
    md := md ++ s!"- [{S g "id"}](groups/{S g "id"}.md)\n"
  md := md ++ "\nA judgment on a whole method is about a method's instructions taken together and the \
    paths through it. There are two. The second states no condition: it says what is kept along the \
    paths for the rules of the instructions to read.\n\n"
  for j in A data "judgments" do
    md := md ++ s!"- [{S j "id"}](judgments/{S j "id"}.md): {S j "what"}\n"
  md := md ++ "\nHow a method is followed with the clause trees of the first is stated in \
    `Codicil/Method/Whole.lean`, and not on its page. That module takes the operations on the second's \
    component as given, and `Codicil/Method/Marks/Laws.lean` gives them.\n"
  md := md ++ "\nOther indexes and reference pages:\n\n"
  md := md ++ "- [by section of the standard](by-section.md)\n"
  md := md ++ "- [by finding](by-finding.md): the open questions met in writing the rules, the \
    working choice made for each, and the other readings the sources allow\n"
  md := md ++ "- [rulings](../../RULINGS.md): the maintainer's decisions on findings\n"
  md := md ++ "- [the headings of the augments document](augments.md), the .NET runtime's \
    addendum to ECMA-335, with the sections each heading amends\n"
  md := md ++ "- [the definitions the rules use](definitions.md)\n"
  md := md ++ "- [the axiom audit](axiom-audit.txt): the axioms the proofs depend on\n\n"
  md := md ++ s!"{(A data "families").length} families of instructions, \
    {(A data "groups").length} groups of shared clauses, {(A data "judgments").length} judgments on a \
    whole method, {(A data "clauses").length} clauses \
    and {(A data "findings").length} findings.\n\n"
  md := md ++ "Section 10 of [the rule format](../rule-format.md) lists what is proved about \
    the form of the rules whenever the library is built. Those proofs check the form of the \
    rules and of what is recorded about them, such as their sources and findings, not \
    whether a rule reads the standard correctly.\n\n"
  md := md ++ "The Markdown pages in this folder and under it, and `RULINGS.md`, are rendered \
    from one data file, [`codicil.json`](codicil.json), which the generator writes first.\n"
  return md

end Codicil.GenDocs

open Codicil.GenDocs in
run_cmd do
  let out : System.FilePath := "docs/generated"
  IO.FS.createDirAll (out / "rules")
  IO.FS.createDirAll (out / "groups")
  IO.FS.createDirAll (out / "judgments")
  -- Step 1: the data file.
  let collected ← collect
  IO.FS.writeFile (out / "codicil.json") (collected.pretty 100 ++ "\n")
  -- Step 2: the pages, from the file as written.
  let text ← IO.FS.readFile (out / "codicil.json")
  let data ← match Json.parse text with
    | .ok j => pure j
    | .error e => throwError "docs/generated/codicil.json does not parse: {e}"
  -- No page may link to a section that the page by section does not have.
  let missing := missingSections data
  unless missing.isEmpty do
    throwError "a page would link to a section that by-section.md has no entry for: {missing}. \
      Cite the section in the standard as well as in the augments document."
  -- Every clause of the library has one entry, an identifier of its own, and a page.
  let faults := clauseFaults data ((Clauses.all (C := LibraryClause)).map Codicil.Tools.libraryClauseId)
  unless faults.isEmpty do
    throwError "clauses that no page would print, or that share an identifier: {faults}"
  for f in A data "families" do
    IO.FS.writeFile (out / "rules" / s!"{S f "id"}.md") (familyPage data f)
  for g in A data "groups" do
    -- The sentence on a family's page is true of these pages, so it is added here and is
    -- not in the data, which other renderings read. It names one page: a family that cites
    -- no finding has a page that does not explain what a finding is.
    let md := s!"# Shared clauses: {S g "id"}\n\n" ++ header ++ S g "what"
      ++ " The page of [callvirt](../rules/callvirt.md) explains the columns of the table \
        and what a finding and a working choice are.\n\n"
      ++ clauseRows 1 data (SS g "clauses")
      ++ "\n## Definitions the group uses\n\n"
      ++ "Found by following the references of the group's own lines: "
      ++ usesLine 1 data (S g "id") ++ ".\n"
    IO.FS.writeFile (out / "groups" / s!"{S g "id"}.md") md
  for j in A data "judgments" do
    IO.FS.writeFile (out / "judgments" / s!"{S j "id"}.md") (judgmentPage data j)
  IO.FS.writeFile (out / "by-finding.md") (findingsPage data)
  -- The rulings page is the file the charter names, at the root of the repository.
  IO.FS.writeFile "RULINGS.md" (rulingsPage data)
  IO.FS.writeFile (out / "augments.md") (augmentsPage data)
  IO.FS.writeFile (out / "by-section.md") (sectionsPage data)
  IO.FS.writeFile (out / "definitions.md") (definitionsPage data)
  IO.FS.writeFile (out / "README.md") (indexPage data)
  logInfo m!"wrote the data file, {(A data "families").length} family pages, \
    {(A data "groups").length} group pages, {(A data "judgments").length} pages of judgments on a \
    whole method and 5 indexes to {out}, and RULINGS.md"
