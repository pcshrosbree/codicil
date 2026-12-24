import Lean
import Codicil
import Tools.Height
import Tools.Rows

/-!
# The audit

Run with `scripts/audit.sh`. Elaborating this file checks the built `Codicil`
library and fails, with a non-zero exit code, if any check fails.

1. **Axioms.** For every theorem and definition declared in a `Codicil` module,
   compiler-generated ones included, the axioms it depends on are collected by
   the function behind `#print axioms`. Only `propext`, `Classical.choice` and
   `Quot.sound` are allowed. For every theorem written in the source, the
   `#print axioms` command itself is also run and its output printed.
2. **Declarations.** No `Codicil` module may declare an axiom, an opaque
   constant, or an unsafe or partial definition, or attach a compiled
   replacement or a foreign implementation to a definition. The one exception
   is what the Lean compiler generates by itself for every inductive type and
   every recursive definition; `ALLOWED.md` lists it, and the report names each
   such declaration.
3. **Source text.** No `.lean` file of the library may contain any of the
   constructs the project does not allow, as a whole word, anywhere, comments
   included. Every `.lean` file under `Codicil/` must be imported by the
   library, so that no file escapes the first two checks.

Two modules of the tools are checked in the same three ways: `Tools/Height.lean`,
which holds a proof that the command-line driver hands to the library, and
`Tools/Rows.lean`, which holds the proof that a "no" of the driver rests on.

This file is a tool, not part of the specification. It imports the `Lean`
compiler library that ships with the pinned toolchain.
-/

open Lean Elab Command

namespace Codicil.Audit

/-- The only axioms a declaration may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Constructs that may not appear in the library's source text. -/
def forbiddenWords : List String :=
  [ "sorry", "axiom", "partial", "unsafe", "native_decide", "implemented_by"
  , "extern", "opaque", "csimp", "ofReduceBool", "trustCompiler" ]

def flagUnsafe := "is unsafe"
def flagPartial := "is partial"
def flagReplaced := "has a compiled replacement"
def flagForeign := "has a foreign implementation"

/-- Is the module part of the specification library, or one of the two modules of the tools
that are checked with it? -/
def isCheckedModule (m : Name) : Bool :=
  m.getRoot == `Codicil || m == `Tools.Height || m == `Tools.Rows

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- Does `word` occur in `text` with no word character on either side? -/
def containsWord (text word : String) : Bool := Id.run do
  let parts := text.splitOn word
  if parts.length < 2 then return false
  let mut before := parts.head!
  for after in parts.tail! do
    let leftOk := before.isEmpty || !isWordChar before.back
    let rightOk := after.isEmpty || !isWordChar after.front
    if leftOk && rightOk then return true
    before := after
  return false

/-- Every `.lean` file of the library, and the two of the tools that are checked with it, relative to
the repository root. -/
def libraryFiles : IO (Array System.FilePath) := do
  let mut files := #[System.FilePath.mk "Codicil.lean", System.FilePath.mk "Tools/Height.lean",
    System.FilePath.mk "Tools/Rows.lean"]
  for f in (← System.FilePath.walkDir "Codicil") do
    if f.extension == some "lean" then files := files.push f
  return files.qsort (fun a b => a.toString < b.toString)

/-- The declarations the Lean compiler generates by itself, which `ALLOWED.md`
lists. Anything else that is unsafe, partial or replaced at compile time is a
problem. The caller first confirms that Lean records no source position for the
declaration, which is true of what the compiler generates and false of anything
written in a file.

* `T.ctorIdx`, for an inductive type `T` of the library: the number of a value's
  constructor. Lean attaches a compiled replacement, `T.ctorIdx._impl`, which it
  marks unsafe.
* `f._unsafe_rec`, for a recursive definition `f` of the library: the copy of
  `f` that Lean compiles. Lean marks it partial. -/
def generatedKind (env : Environment) (name : Name) (flags : Array String) : Option String :=
  let isInductive (n : Name) : Bool :=
    match env.find? n with
    | some (.inductInfo _) => true
    | _ => false
  let isDefinition (n : Name) : Bool :=
    match env.find? n with
    | some (.defnInfo _) => true
    | _ => false
  -- A generated declaration is excused only for the marks Lean itself gives it.
  -- Any other mark on a declaration of the same name is still a problem.
  --
  -- Each case also checks a link that Lean itself reports: that the constructor
  -- index is replaced by exactly its `_impl`, and that Lean recognises the name
  -- as the compiled copy of that definition.
  match name with
  | .str t "ctorIdx" =>
    if isInductive t && flags == #[flagReplaced]
        && Compiler.getImplementedBy? env name == some (name ++ `_impl) then
      some "constructor index, with a compiled replacement"
    else none
  | .str (.str t "ctorIdx") "_impl" =>
    if isInductive t && flags == #[flagUnsafe]
        && Compiler.getImplementedBy? env (t ++ `ctorIdx) == some name then
      some "the compiled replacement of a constructor index, unsafe"
    else none
  | .str f "_unsafe_rec" =>
    if isDefinition f && flags.all (fun x => x == flagUnsafe || x == flagPartial)
        && Compiler.isUnsafeRecName? name == some f then
      some "the compiled copy of a recursive definition, partial"
    else none
  | _ => none

/-- The module a library file must be imported as: `Codicil/A/B.lean` is
`Codicil.A.B`. -/
def moduleOfFile (f : System.FilePath) : Name :=
  let parts := (f.withExtension "").components
  parts.foldl (fun n part => Name.str n part) Name.anonymous

end Codicil.Audit

open Codicil.Audit in
run_cmd do
  let env ← getEnv
  let mut problems : Array String := #[]
  let mut declared : Array (Name × ConstantInfo) := #[]
  for (name, info) in env.constants.toList do
    match env.getModuleIdxFor? name with
    | some idx =>
      if isCheckedModule env.header.moduleNames[idx.toNat]! then
        declared := declared.push (name, info)
    | none => pure ()
  declared := declared.qsort (fun a b => a.1.toString < b.1.toString)

  -- 1. Axioms, for every declaration.
  let mut written : Array Name := #[]
  let mut theorems := 0
  for (name, info) in declared do
    let axioms ← collectAxioms name
    for a in axioms do
      unless allowedAxioms.contains a do
        problems := problems.push s!"{name} depends on the axiom {a}"
    if let .thmInfo _ := info then
      theorems := theorems + 1
      if (← findDeclarationRanges? name).isSome && !name.isInternal then
        written := written.push name

  -- 2. Declarations.
  let mut generated : Array String := #[]
  for (name, info) in declared do
    match info with
    | .axiomInfo _ => problems := problems.push s!"{name} is declared as an axiom"
    | .opaqueInfo _ => problems := problems.push s!"{name} is an opaque constant"
    | _ => pure ()
    let mut flags : Array String := #[]
    if info.isUnsafe then flags := flags.push flagUnsafe
    if info.isPartial then flags := flags.push flagPartial
    if (Compiler.getImplementedBy? env name).isSome then flags := flags.push flagReplaced
    if isExtern env name then flags := flags.push flagForeign
    unless flags.isEmpty do
      -- A declaration written in a source file has a source position; one the
      -- compiler generated has none. The name alone is never enough.
      let inSource := (← findDeclarationRanges? name).isSome
      match (if inSource then none else generatedKind env name flags) with
      | some kind =>
        -- Generated by the Lean compiler, not written in the source; see ALLOWED.md.
        generated := generated.push s!"{name}: {kind}"
      | none =>
        for flag in flags do
          problems := problems.push s!"{name} {flag}"

  -- 3. Source text.
  let files ← libraryFiles
  for f in files do
    -- A file that is not imported would escape the checks on declarations.
    unless env.header.moduleNames.contains (moduleOfFile f) do
      problems := problems.push s!"{f} is not imported by the library, so its \
        declarations were not checked"
    let text ← IO.FS.readFile f
    for w in forbiddenWords do
      if containsWord text w then
        problems := problems.push s!"{f} contains `{w}`"

  -- The report.
  IO.println "Codicil audit"
  IO.println s!"Lean {Lean.versionString}"
  IO.println ""
  IO.println s!"Declarations checked: {declared.size} ({theorems} theorems, \
    compiler-generated ones included)."
  IO.println s!"Source files scanned: {files.size}."
  IO.println s!"Allowed axioms: {allowedAxioms}."
  IO.println ""
  IO.println s!"#print axioms, for each of the {written.size} theorems written in the source:"
  IO.println ""
  for name in written do
    let before := (← get).messages
    modify fun st => { st with messages := {} }
    elabCommand (← `(#print axioms $(mkIdent name)))
    for msg in (← get).messages.toList do
      IO.println (← msg.data.toString)
    modify fun st => { st with messages := before }
  IO.println ""
  IO.println s!"Generated by the Lean compiler and listed in ALLOWED.md ({generated.size}):"
  IO.println ""
  for g in generated do
    IO.println s!"  {g}"
  IO.println ""
  if problems.isEmpty then
    IO.println "RESULT: PASS. No declaration depends on any axiom other than the allowed three, \
      and no disallowed construct was found beyond those listed in ALLOWED.md."
  else
    IO.println s!"RESULT: FAIL. {problems.size} problem(s):"
    for p in problems do
      IO.println s!"  - {p}"
    throwError "the audit failed"
