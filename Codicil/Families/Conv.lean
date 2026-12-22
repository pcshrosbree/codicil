import Codicil.Families.Numeric

/-!
# conv.<to type> — data conversion (§III.3.27), forms conv.i, conv.i8, conv.u, conv.u2, conv.u8

The rule asks for a value on the stack that is neither an uninitialized `this` nor a
controlled-mutability managed pointer, of one of the six types the operand type tables name. It
then reads Table III.8 in the row of the form's target type: a box marked ✗ makes the
instruction invalid, and a shaded one makes it unverifiable. It pushes the intermediate type of
the target type.

The section covers eight more forms: `conv.i1`, `conv.i2`, `conv.i4`, `conv.r4`, `conv.r8`,
`conv.u1`, `conv.u4` and `conv.r.un`. No rule for them is written yet. The table is
transcribed for all of them.

What is left out: the value computed. The mark of the uninitialized `this` is an input.
-/

namespace Codicil.Conv

open Codicil Codicil.Types Codicil.Numeric
open Codicil.LoadsStores (controlled)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## The forms -/

/-- The forms the rule covers: conv.i, conv.i8, conv.u, conv.u2 and conv.u8. -/
inductive Form where
  | i | i8 | u | u2 | u8
  deriving DecidableEq, Repr

/-- `Destination form row target`: the form converts to `target`, and `row` is the row of Table
III.8 for it. From the table of formats of §III.3.27: "Convert to native int", "Convert to
int64", "Convert to native unsigned int", "Convert to unsigned int16" and "Convert to unsigned
int64". -/
def Destination (form : Form) (row : ConvertRow) (target : Ty) : Prop :=
  match form with
  | .i => row = .nativeInt ∧ target = .integer .native false
  | .i8 => row = .int64 ∧ target = .integer .w64 false
  | .u => row = .nativeUnsignedInt ∧ target = .integer .native true
  | .u2 => row = .short ∧ target = .integer .w16 true
  | .u8 => row = .unsignedInt64 ∧ target = .integer .w64 true

/-- The executable form of `Destination`. -/
def destination : Form → ConvertRow × Ty
  | .i => (.nativeInt, .integer .native false)
  | .i8 => (.int64, .integer .w64 false)
  | .u => (.nativeUnsignedInt, .integer .native true)
  | .u2 => (.short, .integer .w16 true)
  | .u8 => (.unsignedInt64, .integer .w64 true)

theorem destination_iff (form : Form) (row : ConvertRow) (target : Ty) :
    Destination form row target ↔ destination form = (row, target) := by
  cases form <;> simp [Destination, destination, eq_comm]

/-! ## Clauses -/

inductive Clause where
  | pop | initialized | notControlled | operand | table | verifiable | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Numeric.FindingId
  | .pop =>
    { kind := requires invalid
      text := "the stack holds a value"
      sources :=
        [ .text (std .III [3, 27] "Stack Transition")
        , .text (std .III [3, 27] "Correctness (\"Correct CIL has at least one value, of a type specified in Table 8: Conversion Operations, on the stack.\")")
        , .text LoadsStores.diagram
        , .text LoadsStores.stackHolds ] }
  | .initialized =>
    { kind := requires unverifiable
      text := "value is not an uninitialized this"
      sources := initializedSources
      leftOut := some marksLeftOut }
  | .notControlled =>
    { kind := requires invalid
      text := "value is not a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses ] }
  | .operand =>
    { kind := requires invalid
      text := "value has one of the six types tracked by the CLI (int32, int64, native int, F, \
               &, O); a type of a location counts as the type that loading it gives"
      sources := kindSources ++ objectSources }
  | .table =>
    { kind := requires invalid
      text := "the box of Table III.8 in the row of the form's target type and the column of \
               value's type is not marked ✗"
      sources :=
        [ .text (std .III [3, 27] "Correctness (\"Correct CIL has at least one value, of a type specified in Table 8: Conversion Operations, on the stack.\")")
        , .text (std .III [3, 27] "Description, paragraph 4")
        , .text (std .III [3, 27] "the table of formats")
        , .text (std .III [1, 5] "the paragraph before Table III.8 (\"Used for the conv.<to type>, conv.ovf.<to type>, and conv.ovf.<to type>.un instructions.\"; \"boxes marked ✗ indicate invalid CIL sequences\") and Table III.8, printed pages 304-305")
        , .text (std .III [1, 1, 4] "sentence 3 (\"There are no conversion operations defined on object references.\")")
        , .text (std .III [1, 1, 5, 2] "the items on converting a managed pointer, and the cases a to d")
        , .text (.augment "Ref Fields" "III.1.1.5.2" .III [1, 1, 5, 2])
        , .finding .objectConversion
        , .finding .managedConversion ] }
  | .verifiable =>
    { kind := requires unverifiable
      text := "that box of Table III.8 is not shaded"
      sources :=
        [ .text (std .III [3, 27] "Verifiability (\"The table Table 8: Conversion Operations specifies a restricted set of types that are acceptable in verified code.\")")
        , .text (std .III [1, 5] "the paragraph before Table III.8 (\"The shaded uses are not verifiable\"), Table III.8 and footnote 4, printed pages 304-305")
        , .text (std .III [1, 1, 5, 2] "the item \"Managed pointers that do not point to managed memory can be converted (using conv.u or conv.ovf.u) into unmanaged pointers, but this is not verifiable.\"")
        , .text (.augment "Ref Fields" "III.1.1.5.2" .III [1, 1, 5, 2])
        , .text (std .I [12, 3, 2, 1] "last item (\"A managed pointer (type &) can be explicitly converted to an unmanaged pointer (type native unsigned int ), although this is not verifiable and might produce a runtime exception.\")")
        , .finding .objectConversion
        , .finding .managedConversion ]
      leftOut := some "Whether the managed pointer points to managed memory, or the memory is \
        pinned while the converted address is in use (§III.1.1.5.2, cases a to d). These are \
        facts about values, and every such use is shaded, and so unverifiable already. Whether \
        the conversion can throw is finding F-137." }
  | .result =>
    { kind := defines
      text := "value is popped, the intermediate type of the target type is pushed (native int \
               for conv.i and conv.u, int64 for conv.i8 and conv.u8, int32 for conv.u2), and \
               control falls through"
      sources :=
        [ .text (std .III [3, 27] "Stack Transition")
        , .text (std .III [3, 27] "the table of formats (\"pushing native int on stack\", \"pushing int64 on stack\", \"pushing int32 on stack\")")
        , .text (std .III [3, 27] "Description, paragraph 1 (\"The verification type on the stack is as specified in §III.1.8.1.2.1 for the target type.\")")
        , .text (std .III [1, 8, 1, 2, 1] "the informative table, column \"Verification Type (in stack state)\"")
        , .text (std .I [8, 7] "Definitions, \"The intermediate type of a type T\", rules 1-3")
        , .text LoadsStores.fallsThrough ]
      leftOut := some ("The value computed. An integer is truncated or extended as Table III.8 and \
        its footnote 1 say; the Description says otherwise of the extension of a short unsigned \
        result (finding F-132). A floating-point number is truncated toward zero, and \"the value \
        returned is unspecified\" on overflow or for a NaN (§III.3.27, Description). The value of \
        a managed pointer or an object reference is no longer reported to the garbage collector \
        (footnote 4)." ++ marksAfter) }

instance : Clauses Clause Numeric.FindingId where
  info := Clause.info
  all := [.pop, .initialized, .notControlled, .operand, .table, .verifiable, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .bind .pop <|
  .test .initialized <|
  .test .notControlled <|
  .bind .operand <|
  .bind .table <|
  .test .verifiable <|
  .done .result

/-- `rd`: the reading of the shared definitions in force; `form`: the form of the instruction;
`topIsUninitThis`: the value on top of the stack is an uninitialized `this`; `s`: the state
before the instruction. -/
def rule (rd : Reading) (form : Form) (topIsUninitThis : Bool) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.pop (top1 s.stack) fun (value, rest) =>
  .test Clause.initialized (topIsUninitThis = false) <|
  .test Clause.notControlled (controlled value = false) <|
  .bind Clause.operand (kindOf value) fun k =>
  .bind Clause.table (conversionTable (destination form).1 k) fun box =>
  .test Clause.verifiable (box.shaded = false) <|
  .done Clause.result (.fallThrough (s.withStack (intermediateIn rd (destination form).2 :: rest)))

def family : Family Clause where
  name := "conv"
  forms := ["conv.i", "conv.i8", "conv.u", "conv.u2", "conv.u8"]
  parameters := "the target type of the conversion"
  describedIn := std .III [3, 27] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      [ .uninitThis, .untrackedOperand, .methodPointer, .unmanagedKind, .genericOperand
      , .objectConversion, .managedConversion ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## What each form pushes -/

/-- Under every reading of the shared definitions, each form pushes what the table of formats of
§III.3.27 says: "pushing native int", "pushing int64", "pushing native int", "pushing int32" and
"pushing int64". So the result rests on no finding of those definitions. -/
theorem pushes (rd : Reading) :
    intermediateIn rd (destination .i).2 = nativeInt ∧
    intermediateIn rd (destination .i8).2 = int64 ∧
    intermediateIn rd (destination .u).2 = nativeInt ∧
    intermediateIn rd (destination .u2).2 = int32 ∧
    intermediateIn rd (destination .u8).2 = int64 := by
  obtain ⟨a, c, d⟩ := rd
  cases a <;> cases c <;> cases d <;> decide

/-- What the forms' target types and the theorem `pushes` rest on. -/
def convStated : List (Stated Numeric.FindingId) :=
  [ { declarations :=
        [ "Codicil.Conv.Destination", "Codicil.Conv.destination", "Codicil.Conv.destination_iff"
        , "Codicil.Conv.Form", "Codicil.Conv.pushes" ]
      defines := "the target type of each form of conv, and its row of Table III.8"
      cites :=
        [ std .III [3, 27] "the table of formats"
        , std .III [1, 5] "Table III.8, column \"Convert-To\"" ] } ]

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. A stack is written top first. -/

namespace Examples

open Numeric.Examples

/-- The rule on a stack, under the working choices, with the value not marked as an uninitialized
`this`. -/
def run (form : Form) (stack : List Ty) : Result Clause (Succ Ty) :=
  (rule .working form false ⟨stack⟩).run

/-- The outcomes of a form for a value of type int32, int64, native int, F, & and O. -/
def convRow (form : Form) : List Outcome := columns.map fun t => outcome (run form [t])

-- Table III.8 as the rule reads it: the five rows of the forms.
example : convRow .i = [ni, ni, ni, ni, unv, unv] := by decide
example : convRow .i8 = [i8, i8, i8, i8, unv, unv] := by decide
example : convRow .u = [ni, ni, ni, ni, unv, unv] := by decide
example : convRow .u2 = [i4, i4, i4, i4, inv, inv] := by decide
example : convRow .u8 = [i8, i8, i8, i8, unv, unv] := by decide

-- What is beneath the value stays.
example : run .i [int32, .null] = .ok (.fallThrough ⟨[nativeInt, .null]⟩) := by decide
example : run .u2 [.floating, .null] = .ok (.fallThrough ⟨[int32, .null]⟩) := by decide

-- The target types.
example : destination .u = (.nativeUnsignedInt, .integer .native true) := by decide
example : destination .u8 = (.unsignedInt64, .integer .w64 true) := by decide

-- The depth of the stack, on both sides: none is too few, one is enough.
example : (run .i []).failed = [.pop] := by decide
example : (run .i []).verdict? = some .invalid := by decide
example : (rule .working .i true ⟨[]⟩).run.failed = [.pop] := by decide
example : run .i [int32] = .ok (.fallThrough ⟨[nativeInt]⟩) := by decide

-- An uninitialized this (F-120): unverifiable. It is an object reference, so the shaded box is
-- reported too, and for conv.u2 the box is marked ✗. With a value of another type, only to
-- show the clause alone.
example : (rule .working .i true ⟨[cls]⟩).run.failed = [.initialized, .verifiable] := by decide
example : (rule .working .u2 true ⟨[cls]⟩).run.failed = [.initialized, .table] := by decide
example : (rule .working .i true ⟨[int32]⟩).run.failed = [.initialized] := by decide
example : (rule .working .i true ⟨[int32]⟩).run.verdict? = some .unverifiable := by decide

-- A controlled-mutability managed pointer: invalid.
example : (run .u [readonlyPtr]).failed = [.notControlled, .verifiable] := by decide
example : (run .u [readonlyPtr]).verdict? = some .invalid := by decide

-- A managed pointer (F-131) and an object reference (F-130).
example : (run .u [ptr]).failed = [.verifiable] := by decide
example : (run .i8 [ptr]).verdict? = some .unverifiable := by decide
example : (run .u2 [ptr]).failed = [.table] := by decide
example : (run .u2 [ptr]).verdict? = some .invalid := by decide
example : (run .i [.null]).failed = [.verifiable] := by decide
example : (run .i [.null]).restsOn shape = [.objectConversion, .managedConversion] := by decide

-- An unmanaged pointer kept as its own type counts as native int (F-122).
example : run .u [star] = .ok (.fallThrough ⟨[nativeInt]⟩) := by decide

-- A method pointer (F-121), a value type and a typed reference (F-007), and a generic
-- parameter (F-129) have no kind: invalid.
example : (run .u [ftn]).failed = [.operand] := by decide
example : (run .u [ftn]).verdict? = some .invalid := by decide
example : (run .i [value]).failed = [.operand] := by decide
example : (run .i [.typedref]).failed = [.operand] := by decide
example : (run .i [.param 0]).failed = [.operand] := by decide

-- A float64 and a char count as F and int32, the types the CLI tracks for them.
example : run .i [.f64] = .ok (.fallThrough ⟨[nativeInt]⟩) := by decide
example : run .u2 [.character] = .ok (.fallThrough ⟨[int32]⟩) := by decide

-- The boxed form of a class is not a type any instruction pushes, and has no kind.
example : (run .i [.boxed cls]).failed = [.operand] := by decide
example : (run .i [.boxed cls]).verdict? = some .invalid := by decide

end Examples

end Codicil.Conv
