import Codicil.Families.Objects

/-!
# stelem.<type> — store an element of an array (§III.4.27)

The rule covers the form `stelem.ref`. It asks for a value, beneath it an index and beneath that an
array: the array is a vector of a reference type, or null; the index is an int32 or a native int;
and the value is an object reference. For verification the value has a reference type that is
array-element-compatible-with the element type, or is null. A null array is accepted, and nothing
is then compared with its element type.
-/

namespace Codicil.Stelem

open Codicil Codicil.Types Codicil.Objects

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## The array -/

/-- `t` is a vector, a zero-based array of rank one, with the element type `v`. -/
def Vector (t v : Ty) : Prop := t = .array .vector v

/-- The executable form of `Vector`. -/
def vectorElement : Ty → Option Ty
  | .array .vector v => some v
  | _ => none

theorem vectorElement_iff (t v : Ty) : Vector t v ↔ vectorElement t = some v := by
  cases t with
  | array s w => cases s <;> simp [Vector, vectorElement]
  | _ => simp [Vector, vectorElement]

/-- The variant table names no type for `stelem.ref`: it stores "the ref value on the stack". -/
theorem ref_from_table : typeOf stelemVariants "stelem.ref" = some none := by decide

/-! ## Clauses -/

inductive Clause where
  | stack | initialized | array | index | object | element | reference | compatible | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .stack =>
    { kind := requires invalid
      text := "the stack holds at least three items: array, above it index, and above that value"
      sources := .text (std .III [4, 27] "Stack Transition") :: stackSources }
  | .initialized =>
    { kind := requires unverifiable
      text := "neither array nor value is an uninitialized this"
      sources := initializedSources
      leftOut := some Numeric.marksLeftOut }
  | .array =>
    { kind := requires invalid
      text := "array is a vector or null"
      sources :=
        [ .text (std .III [4, 27] "Correctness (\"Correct CIL requires that array be a zero-based, one-dimensional array\")")
        , .text (std .III [4, 27] "Verifiability, item 1 (\"the tracked type of array is T[], for some T\")")
        , .text (std .III [4, 27] "Exceptions (\"System.NullReferenceException is thrown if array is null.\")")
        , .text (std .III [1, 8, 1, 2, 1] "paragraph 3")
        , .finding (.own .nullArray) ] }
  | .index =>
    { kind := requires invalid
      text := "index is an int32 or a native int"
      sources :=
        [ .text (std .III [4, 27] "Description, sentence 1 (\"zero-based index index (of type int32 or native int)\")")
        , .text (std .III [4, 27] "Verifiability, item 4 (\"the type of index is int32 or native int.\")")
        , .finding (.own .operandKind)
        , .finding (.numeric .genericOperand) ] ++ nativeSources }
  | .object =>
    { kind := requires invalid
      text := "value is an object reference or null"
      sources :=
        [ .text (std .III [4, 27] "the instruction variant table, stelem.ref (\"Replace array element at index with the ref value on the stack.\"), printed page 425")
        , .finding (.own .operandKind) ] ++ referenceSources }
  | .element =>
    { kind := requires invalid
      text := "where array is a vector of T, T is a reference type"
      sources :=
        [ .text (std .III [4, 27] "Correctness (\"and that the type in the instruction is array-element-compatible-with its declared element type\")")
        , .text (std .I [8, 7] "Definitions, \"A type T is a reference type if and only if\", rules 1-2")
        , .finding (.own .refElement)
        , .finding (.types .referenceTypes) ] }
  | .reference =>
    { kind := requires unverifiable
      text := "the type of value is a reference type, or value is null"
      sources :=
        [ .text (std .III [4, 27] "Verifiability, item 2 (\"for stelem.ref the tracked type of value is a reference type\")")
        , .text (std .I [8, 7] "Definitions, \"A type T is a reference type if and only if\", rules 1-2, and the note after them")
        , .text (std .III [1, 8, 1, 2, 1] "paragraph 3")
        , .finding (.own .boxedElement)
        , .finding (.types .referenceTypes) ] }
  | .compatible =>
    { kind := requires unverifiable
      text := "where array is a vector of T, the type of value is array-element-compatible-with T, \
        or value is null"
      sources :=
        [ .text (std .III [4, 27] "Verifiability, item 2 (\"and is (array-element-)compatible-with T\")")
        , .text (std .I [8, 7, 1] "array-element-compatible-with, rules 1-2")
        , .text (std .III [1, 8, 1, 2, 1] "paragraph 3")
        , .finding (.own .boxedElement) ]
        ++ elementFindings.map .finding }
  | .result =>
    { kind := defines
      text := "array, index and value are popped, and control falls through"
      sources :=
        [ .text (std .III [4, 27] "Stack Transition")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "\"Note that stelem.ref implicitly casts value to the element type of array \
        before assigning the value to the array element. This cast can fail, even for verified \
        code.\" (Description, paragraph 4.) That is a matter of execution, and so are the bounds of \
        the array and the exception for a null one." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .stack, .initialized, .array, .index, .object, .element, .reference, .compatible, .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  .bind .stack <|
  .test .initialized <|
  .test .array <|
  .test .index <|
  .test .object <|
  .test .element <|
  .test .reference <|
  .test .compatible <|
  .done .result

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `topIsUninitThis`: value
is an uninitialized `this`; `arrayIsUninitThis`: array, the third item, is one; `s`: the state
before the instruction; `d`: a decision of array-element-compatible-with for the value and the
element type of the array. -/
def rule (p : Program) (rd : Reading) (topIsUninitThis arrayIsUninitThis : Bool) (s : State Ty)
    [d : Decides p rd .elem s.stack[0]? (s.stack[2]?.bind vectorElement)] :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.stack (top3 s.stack).attach fun ⟨(value, index, array, rest), hs⟩ =>
  letI : Decidable (∀ t ∈ vectorElement array, Holds p rd (.elem value t)) :=
    onFound (vectorElement array) fun ⟨t, ht⟩ =>
      d ⟨value, (first3 hs).1⟩ ⟨t, found (first3 hs).2.2 ht⟩
  .test Clause.initialized (topIsUninitThis = false ∧ arrayIsUninitThis = false) <|
  .test Clause.array (array = .null ∨ (vectorElement array).isSome = true) <|
  .test Clause.index (count index = true) <|
  .test Clause.object (Numeric.kindOf value = some .object) <|
  .test Clause.element ((vectorElement array).all reference = true) <|
  .test Clause.reference (value = .null ∨ reference value = true) <|
  .test Clause.compatible
    (value = .null ∨ ∀ t ∈ vectorElement array, Holds p rd (.elem value t)) <|
  .done Clause.result (.fallThrough (s.withStack rest))

def family : Family Clause where
  name := "stelem"
  forms := ["stelem.ref"]
  parameters := "the type named by the instruction"
  describedIn := std .III [4, 27] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .uninitThis, .own .nullArray, .own .operandKind, .own .refElement
       , .own .boxedElement, .types .referenceTypes, .numeric .methodPointer
       , .numeric .unmanagedKind, .numeric .genericOperand ] ++ elementFindings) = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker on the program `Siblings.program` of `Codicil/Types/Laws.lean`, in which two
classes, `left` and `right`, extend System.Object, here `root`. Each decision of a relation is
built from a proof: `pair` takes one from the procedures of `Codicil/Types/Decide.lean`. Lean's
kernel checks each example by evaluation. A passing example shows only that the checker agrees
with what its author expected. A stack is written top first. -/

namespace Examples

open Siblings Objects.Examples
open Codicil.Numeric (int32 int64 nativeInt)
open Codicil.Numeric.Examples (ftn value)

/-- stelem.ref of the value `v` at an index of type `i` into `a`, over a null. -/
def run (v i a : Ty)
    (d : Decides program .working .elem (some v) ((some a).bind vectorElement) := by exact pair)
    (valueUninit arrayUninit : Bool := false) : Result Clause (Succ Ty) :=
  (@rule program .working valueUninit arrayUninit ⟨[v, i, a, .null]⟩ d).run

/-- An accepted store. -/
def stored : Result Clause (Succ Ty) := .ok (.fallThrough ⟨[.null]⟩)

/-- `left[]`. -/
def lefts : Ty := .array .vector left
/-- `System.Object[]`. -/
def objects : Ty := .array .vector root

/-- `left` is not array-element-compatible-with `right`. -/
theorem left_right : ¬ Holds program .working (.elem left right) :=
  not_element (Decide.decide_doesNotHold (fuel := 40) (by decide)) (by decide)

/-- A boxed int32 is not array-element-compatible-with System.Object. -/
theorem boxed_object : ¬ Holds program .working (.elem (.boxed int32) root) :=
  not_element (Decide.decide_doesNotHold (fuel := 40) (by decide)) (by decide)

-- A class into an array of it and of its base class, with either kind of index; null.
example : run left int32 lefts = stored := by decide
example : run left nativeInt objects = stored := by decide
example : run .null int32 lefts (apart (not_element (Decide.decide_doesNotHold (fuel := 40)
    (by decide)) (by decide))) = stored := by decide

-- The depth of the stack: two items are too few, three are enough.
example : (@rule program .working true true ⟨[left, int32]⟩ noSecond).run.failed = [.stack] := by
  decide
example : (@rule program .working false false ⟨[left, int32]⟩ noSecond).run.verdict?
    = some .invalid := by decide
example : (@rule program .working false false ⟨[left, int32, lefts]⟩ pair).run
    = .ok (.fallThrough ⟨[]⟩) := by decide

-- An uninitialized this (F-140), as the value and as the array.
example : (run left int32 lefts (valueUninit := true)).failed = [.initialized] := by decide
example : (run left int32 lefts (valueUninit := true)).verdict? = some .unverifiable := by decide
example : (run left int32 .null noSecond (arrayUninit := true)).failed = [.initialized] := by decide

-- A general array, and an object that is no array: invalid.
example : (run left int32 (.array (.general 0) left) noSecond).failed = [.array] := by decide
example : (run left int32 left noSecond).failed = [.array] := by decide
example : (run left int32 left noSecond).verdict? = some .invalid := by decide

-- A null array (F-173): accepted. The index and the value are still tested.
example : run left int32 .null noSecond = stored := by decide
example : (run left int64 .null noSecond).failed = [.index] := by decide
example : (run int32 int32 .null noSecond).failed = [.object, .reference] := by decide
example : (run (.boxed int32) int32 .null noSecond).failed = [.reference] := by decide

-- An index of another kind. A short one counts by its kind.
example : (run left int64 lefts).failed = [.index] := by decide
example : (run left int64 lefts).verdict? = some .invalid := by decide
example : (run left (.param 0) lefts).failed = [.index] := by decide
example : run left uint32 lefts = stored := by decide

-- A value that is no object reference, and one of a generic parameter (F-129): invalid.
example : (run int32 int32 (.array .vector int32)).failed = [.object, .element, .reference] := by
  decide
example : (run (.param 0) int32 (.array .vector (.param 0))).failed
    = [.object, .element, .reference] := by decide
example : (run (.param 0) int32 (.array .vector (.param 0))).verdict? = some .invalid := by decide

-- An element type that is no reference type (F-172): invalid.
example : (run .null int32 (.array .vector int32) (apart (not_element (Decide.decide_doesNotHold
    (fuel := 40) (by decide)) (by decide)))).failed = [.element] := by decide
example : (run .null int32 (.array .vector int32) (apart (not_element (Decide.decide_doesNotHold
    (fuel := 40) (by decide)) (by decide)))).verdict? = some .invalid := by decide

-- A value of an unrelated class: unverifiable.
example : (run left int32 (.array .vector right) (apart left_right)).failed = [.compatible] := by
  decide
example : (run left int32 (.array .vector right) (apart left_right)).verdict?
    = some .unverifiable := by decide

-- A boxed value into an array of object (F-174): unverifiable.
example : (run (.boxed int32) int32 objects (apart boxed_object)).failed
    = [.reference, .compatible] := by decide
example : (run (.boxed int32) int32 objects (apart boxed_object)).verdict?
    = some .unverifiable := by decide

end Examples

end Codicil.Stelem
