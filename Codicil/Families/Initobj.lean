import Codicil.Families.Objects

/-!
# initobj — initialize the value at an address (§III.4.5)

The rule asks that `typeTok` name a type that is neither `void` nor an enumeration, and that the
address on the stack be a managed pointer to a type that `typeTok` is assignable-to. A native int
address is correct and unverifiable. A controlled-mutability managed pointer is invalid.

What is left out: whether the location is one that may be written, and what is written to it.

The conditions on the operand alone stand above the lookup of the token, and are stated for the
item on the stack, if there is one: they are reported even where the token names nothing.
-/

namespace Codicil.Initobj

open Codicil Codicil.Types Codicil.Objects
open Codicil.LoadsStores (controlled)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Enumerations -/

/-- The type is an enumeration (§II.14.3). -/
def Enumeration (t : Ty) : Prop :=
  (∃ n w u, t = .enumeration n w u) ∨ (∃ n, t = .boolEnum n) ∨ ∃ n, t = .charEnum n

/-- The executable form of `Enumeration`. -/
def enumeration : Ty → Bool
  | .enumeration _ _ _ | .boolEnum _ | .charEnum _ => true
  | _ => false

theorem enumeration_iff (t : Ty) : Enumeration t ↔ enumeration t = true := by
  cases t <;> simp [Enumeration, enumeration]

/-! ## Clauses -/

inductive Clause where
  | token | address | notControlled | type | notVoid | notEnumeration | stack | managed
  | assignable | dereference | origin | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .token =>
    { kind := requires invalid
      text := "typeTok is a typedef, typeref or typespec token"
      sources :=
        .text (std .III [4, 5] "Correctness (\"typeTok shall be a valid typedef, typeref, or typespec metadata token.\")")
          :: typeTokenSources }
  | .type =>
    { kind := requires invalid
      text := "typeTok names a type"
      sources := [ .text (std .III [4, 5] "Correctness") ]
      leftOut := some tokenLeftOut }
  | .notVoid =>
    { kind := requires invalid
      text := "the type is not void"
      sources :=
        [ .text (std .I [8, 7] "paragraph 1 (\"No location or value shall have type System.Void.\")") ] }
  | .notEnumeration =>
    { kind := requires invalid
      text := "the type is not an enumeration"
      sources :=
        [ .text (std .II [14, 3] "the paragraph \"Enums obey additional restrictions beyond those on other value types.\", last clause (\"and they shall not be initialized with the initobj instruction\")")
        , .finding (.own .enumInit) ]
      leftOut := some "That the location is declared as an enumeration is not tested: the address of \
        one is tracked as a pointer to its verification type." }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds an item, dest"
      sources := .text (std .III [4, 5] "Stack Transition") :: stackSources }
  | .address =>
    { kind := requires invalid
      text := "dest is a native int or a managed pointer"
      sources :=
        [ .text (std .III [4, 5] "Description, sentence 3 (\"dest is an unmanaged pointer (native int), or a managed pointer (&).\")")
        , .finding (.ldind .addressKind) ] ++ nativeSources }
  | .notControlled =>
    { kind := requires invalid
      text := "dest is not a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses ] }
  | .managed =>
    { kind := requires unverifiable
      text := "dest is a managed pointer, to some type destType"
      sources :=
        [ .text (std .III [4, 5] "Verifiability, sentence 1 (\"The type of the destination value on top of the stack shall be a managed pointer to some type destType\")")
        , .text (std .III [1, 1, 5, 1] "the item \"Verifiable code cannot use unmanaged pointers to reference memory.\"") ] }
  | .assignable =>
    { kind := requires unverifiable
      text := "the type is assignable-to destType"
      sources :=
        [ .text (std .III [4, 5] "Verifiability, sentence 1 (\"and typeTok shall be assignable-to destType\")")
        , .text (std .I [8, 7, 3] "rules 1-5")
        , .finding (.own .width) ]
        ++ assignFindings.map .finding }
  | .dereference =>
    { kind := allows
      text := "whether dest is past the end of an object or an array is not tested"
      sources := dereferenceSources
      leftOut := some dereferenceLeftOut }
  | .origin =>
    { kind := allows
      text := "whether dest is a byref parameter, or the address of an init-only field outside the \
        initializer that may write to it, is not tested"
      sources := parameterSources ++ initOnlyHomeSources
      leftOut := some originLeftOut }
  | .result =>
    { kind := defines
      text := "dest is popped, and control falls through"
      sources :=
        [ .text (std .III [4, 5] "Stack Transition")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "The state does not record that the location was initialized." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .token, .address, .notControlled, .type, .notVoid, .notEnumeration, .stack, .managed
    , .assignable, .dereference, .origin, .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .token <|
  .test .address <|
  .test .notControlled <|
  .bind .type <|
  .test .notVoid <|
  .test .notEnumeration <|
  .bind .stack <|
  .bind .managed <|
  .test .assignable <|
  .note .dereference <|
  .note .origin <|
  .done .result

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `kind`: the kind of the
token; `typeTok`: the type it names; `s`: the state before the instruction; `d`: a decision of
assignable-to for the type and what the address points to. -/
def rule (p : Program) (rd : Reading) (kind : TokenKind) (typeTok : Option Ty) (s : State Ty)
    [d : Decides p rd .assign typeTok (s.stack.head?.bind points)] :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind.isType = true) <|
  .test Clause.address (∀ dest ∈ s.stack.head?, address dest = true) <|
  .test Clause.notControlled (∀ dest ∈ s.stack.head?, controlled dest = false) <|
  .bind Clause.type typeTok.attach fun ⟨t, ht⟩ =>
  .test Clause.notVoid (t ≠ .void) <|
  .test Clause.notEnumeration (enumeration t = false) <|
  .bind Clause.stack s.stack.head?.attach fun ⟨dest, hd⟩ =>
  .bind Clause.managed (points dest).attach fun ⟨destType, hp⟩ =>
  letI := d ⟨t, ht⟩ ⟨destType, found hd hp⟩
  .test Clause.assignable (Holds p rd (.assign t destType)) <|
  .note Clause.dereference <|
  .note Clause.origin <|
  .done Clause.result (.fallThrough (s.withStack s.stack.tail))

def family : Family Clause where
  name := "initobj"
  forms := ["initobj typeTok"]
  parameters := "the type token typeTok"
  describedIn := std .III [4, 5] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .enumInit, .own .width, .own .pastEnd, .own .byrefParameter, .own .initOnlyStore, .ldind .addressKind, .numeric .methodPointer
       , .numeric .unmanagedKind ] ++ assignFindings) = true := by decide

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

/-- initobj `t` at the address `dest`, over a null. -/
def run (t dest : Ty)
    (d : Decides program .working .assign (some t) ((some dest).bind points) := by exact pair) :
    Result Clause (Succ Ty) :=
  (@rule program .working .typeDef (some t) ⟨[dest, .null]⟩ d).run

-- A value type, a class at a location of its base class, a generic parameter.
example : run value (.byref value) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : run left (.byref root) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : run (.param 0) (.byref (.param 0)) = .ok (.fallThrough ⟨[.null]⟩) := by decide

-- A token of another kind, and one that names nothing.
example : (@rule program .working .methodRef (some value) ⟨[.byref value]⟩ pair).run.failed
    = [.token] := by decide
example : (@rule program .working .typeDef none ⟨[.byref value]⟩ noFirst).run.failed = [.type] := by
  decide
example : (@rule program .working .typeSpec (some value) ⟨[.byref value]⟩ pair).run
    = .ok (.fallThrough ⟨[]⟩) := by decide

-- A bad token and a bad operand are both reported.
example : (@rule program .working .typeDef none ⟨[int32]⟩ noFirst).run.failed
    = [.address, .type] := by decide
example : (@rule program .working .typeDef none ⟨[.controlled value]⟩ noFirst).run.failed
    = [.notControlled, .type] := by decide

-- An accepted initobj rests on what is said of a byref parameter (F-146), and of the address of an
-- init-only field (F-161).
example : (run value (.byref value)).restsOn shape |>.contains (.own .byrefParameter) := by decide
example : (run value (.byref value)).restsOn shape |>.contains (.own .initOnlyStore) := by decide

-- void, and an enumeration (F-143): invalid. At the address of a location declared as an
-- enumeration, which is tracked as int32&, the underlying type is accepted.
example : (run .void (.byref .void)).failed = [.notVoid] := by decide
example : (run (.enumeration 10 .w32 false) (.byref int32)).failed = [.notEnumeration] := by decide
example : (run (.boolEnum 10) (.byref int8)).failed = [.notEnumeration] := by decide
example : (run (.charEnum 10) (.byref (.integer .w16 false))).failed = [.notEnumeration] := by decide
example : (run (.enumeration 10 .w32 false) (.byref int32)).verdict? = some .invalid := by decide
example : (run (.enumeration 10 .w32 false) (.byref int32)).restsOn shape
    = [.own .enumInit] := by decide
example : run int32 (.byref int32) = .ok (.fallThrough ⟨[.null]⟩) := by decide

-- The depth of the stack: none is too few, one is enough.
example : (@rule program .working .typeDef (some value) ⟨[]⟩ noSecond).run.failed = [.stack] := by
  decide
example : (@rule program .working .typeDef (some value) ⟨[.byref value]⟩ pair).run
    = .ok (.fallThrough ⟨[]⟩) := by decide

-- An object reference is no address. A native int is one, and is unverifiable; so are an unsigned
-- one and an unmanaged pointer that is kept as a type of its own.
example : (run left left noSecond).failed = [.address, .managed] := by decide
example : (run left left noSecond).verdict? = some .invalid := by decide
example : (run value int32 noSecond).failed = [.address, .managed] := by decide
example : (run value ftn noSecond).failed = [.address, .managed] := by decide
example : (run value nativeInt noSecond).failed = [.managed] := by decide
example : (run value nativeInt noSecond).verdict? = some .unverifiable := by decide
example : (run value nativeUInt noSecond).failed = [.managed] := by decide
example : (run value (.unmanaged value) noSecond).failed = [.managed] := by decide

-- A controlled-mutability managed pointer.
example : (run value (.controlled value)).failed = [.notControlled] := by decide
example : (run value (.controlled value)).verdict? = some .invalid := by decide

-- The type is not assignable-to destType. The direction counts: a class at a location of a
-- derived class.
example : (run right (.byref left)).failed = [.assignable] := by decide
example : (run root (.byref left)).failed = [.assignable] := by decide
example : (run right (.byref left)).verdict? = some .unverifiable := by decide

-- How wide an initialization may be (F-144). Each is accepted: unsigned int32 at an int32&, bool at
-- the address of a bool local variable, which is an int8&, int32 at an int8&, and float64 at a
-- float32&. The first other reading rejects the last two, and the second all four.
example : run uint32 (.byref int32) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : run .boolean (.byref int8) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : run int32 (.byref int8) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : run .f64 (.byref .f32) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : (run int64 (.byref int32)).failed = [.assignable] := by decide

end Examples

end Codicil.Initobj
