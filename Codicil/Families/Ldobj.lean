import Codicil.Families.Objects

/-!
# ldobj — copy a value from an address to the stack (§III.4.13)

The rule asks that `typeTok` name a type other than `void`, and that the address on the stack be a
managed pointer, ordinary or controlled-mutability, to a type that is assignable-to it. A native
int address is correct and unverifiable. The rule pushes the intermediate type of `typeTok`.

The conditions on the operand alone stand above the lookup of the token, and are stated for the
item on the stack, if there is one: they are reported even where the token names nothing.
-/

namespace Codicil.Ldobj

open Codicil Codicil.Types Codicil.Objects

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | token | address | type | notVoid | stack | managed | assignable | dereference | origin
  | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .token =>
    { kind := requires invalid
      text := "typeTok is a typedef, typeref or typespec token"
      sources :=
        .text (std .III [4, 13] "Correctness (\"typeTok shall be a valid typedef, typeref, or typespec metadata token.\")")
          :: typeTokenSources }
  | .type =>
    { kind := requires invalid
      text := "typeTok names a type"
      sources := [ .text (std .III [4, 13] "Correctness") ]
      leftOut := some tokenLeftOut }
  | .notVoid =>
    { kind := requires invalid
      text := "the type is not void"
      sources :=
        [ .text (std .I [8, 7] "paragraph 1 (\"No location or value shall have type System.Void.\")") ] }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds an item, src"
      sources := .text (std .III [4, 13] "Stack Transition") :: stackSources }
  | .address =>
    { kind := requires invalid
      text := "src is a native int or a managed pointer"
      sources :=
        [ .text (std .III [4, 13] "Description, sentence 3 (\"src is an unmanaged pointer (native int), or a managed pointer (&).\")")
        , .finding (.ldind .addressKind) ] ++ nativeSources }
  | .managed =>
    { kind := requires unverifiable
      text := "src is a managed pointer, ordinary or controlled-mutability, to some type srcType"
      sources :=
        [ .text (std .III [4, 13] "Verifiability, sentence 1 (\"The tracked type of the source value on top of the stack shall be a managed pointer to some type srcType\")")
        , .text (std .III [1, 1, 5, 1] "the item \"Verifiable code cannot use unmanaged pointers to reference memory.\"")
        , .text (std .III [1, 8, 1, 2, 2] "paragraph 2, item 2 (\"As the pointer parameter to a ldind.* or ldobj instruction.\")") ] }
  | .assignable =>
    { kind := requires unverifiable
      text := "srcType is assignable-to the type"
      sources :=
        [ .text (std .III [4, 13] "Verifiability, sentence 1 (\"and srcType shall be a assignable-to the type typeTok\")")
        , .text (std .I [8, 7, 3] "rules 1-5")
        , .finding (.own .width) ]
        ++ assignFindings.map .finding }
  | .dereference =>
    { kind := allows
      text := "whether src is past the end of an object or an array is not tested"
      sources := dereferenceSources
      leftOut := some dereferenceLeftOut }
  | .origin =>
    { kind := allows
      text := "whether src is a byref parameter is not tested"
      sources := parameterSources
      leftOut := some originLeftOut }
  | .result =>
    { kind := defines
      text := "src is popped, the intermediate type of the type is pushed, and control falls through"
      sources :=
        [ .text (std .III [4, 13] "Stack Transition")
        , .text (std .III [4, 13] "Verifiability, sentence 2 (\"Verification tracks the type of the result val as the intermediate type of typeTok.\")")
        , .text LoadsStores.fallsThrough ]
        ++ pushedFindings.map .finding
      leftOut := some "Where a value that is itself an address came from is not in the state." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .token, .address, .type, .notVoid, .stack, .managed, .assignable, .dereference, .origin
    , .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .token <|
  .test .address <|
  .bind .type <|
  .test .notVoid <|
  .bind .stack <|
  .bind .managed <|
  .test .assignable <|
  .note .dereference <|
  .note .origin <|
  .done .result

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `kind`: the kind of the
token; `typeTok`: the type it names; `s`: the state before the instruction; `d`: a decision of
assignable-to for what the address points to and the type. -/
def rule (p : Program) (rd : Reading) (kind : TokenKind) (typeTok : Option Ty) (s : State Ty)
    [d : Decides p rd .assign (s.stack.head?.bind points) typeTok] :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind.isType = true) <|
  .test Clause.address (∀ src ∈ s.stack.head?, address src = true) <|
  .bind Clause.type typeTok.attach fun ⟨t, ht⟩ =>
  .test Clause.notVoid (t ≠ .void) <|
  .bind Clause.stack s.stack.head?.attach fun ⟨src, hs⟩ =>
  .bind Clause.managed (points src).attach fun ⟨srcType, hp⟩ =>
  letI := d ⟨srcType, found hs hp⟩ ⟨t, ht⟩
  .test Clause.assignable (Holds p rd (.assign srcType t)) <|
  .note Clause.dereference <|
  .note Clause.origin <|
  .done Clause.result (.fallThrough (s.withStack (intermediateIn rd t :: s.stack.tail)))

def family : Family Clause where
  name := "ldobj"
  forms := ["ldobj typeTok"]
  parameters := "the type token typeTok"
  describedIn := std .III [4, 13] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .width, .own .pastEnd, .own .byrefParameter, .ldind .addressKind, .numeric .methodPointer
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

/-- ldobj `t` at the address `src`, over a null. -/
def run (t src : Ty)
    (d : Decides program .working .assign ((some src).bind points) (some t) := by exact pair) :
    Result Clause (Succ Ty) :=
  (@rule program .working .typeSpec (some t) ⟨[src, .null]⟩ d).run

-- A value type; a class as its base class; a generic parameter; a bool, which gives an int32;
-- through a controlled-mutability managed pointer.
example : run value (.byref value) = .ok (.fallThrough ⟨[value, .null]⟩) := by decide
example : run root (.byref left) = .ok (.fallThrough ⟨[root, .null]⟩) := by decide
example : run (.param 0) (.byref (.param 0)) = .ok (.fallThrough ⟨[.param 0, .null]⟩) := by decide
example : run .boolean (.byref int8) = .ok (.fallThrough ⟨[int32, .null]⟩) := by decide
example : run value (.controlled value) = .ok (.fallThrough ⟨[value, .null]⟩) := by decide

-- A token of another kind, one that names nothing, and void.
example : (@rule program .working .fieldDef (some value) ⟨[.byref value]⟩ pair).run.failed
    = [.token] := by decide
example : (@rule program .working .typeDef none ⟨[.byref value]⟩ noSecond).run.failed = [.type] := by
  decide
example : (run .void (.byref .void)).failed = [.notVoid] := by decide
example : (run .void (.byref .void)).verdict? = some .invalid := by decide

-- A bad token and a bad operand are both reported.
example : (@rule program .working .typeDef none ⟨[left]⟩ noSecond).run.failed
    = [.address, .type] := by decide

-- An accepted ldobj rests on what is said of a byref parameter (F-146).
example : (run value (.byref value)).restsOn shape |>.contains (.own .byrefParameter) := by decide

-- The depth of the stack: none is too few, one is enough.
example : (@rule program .working .typeDef (some value) ⟨[]⟩ noFirst).run.failed = [.stack] := by
  decide
example : (@rule program .working .typeDef (some value) ⟨[.byref value]⟩ pair).run
    = .ok (.fallThrough ⟨[value]⟩) := by decide

-- An object reference is no address. A native int is one, and is unverifiable.
example : (run left left noFirst).failed = [.address, .managed] := by decide
example : (run left left noFirst).verdict? = some .invalid := by decide
example : (run value nativeInt noFirst).failed = [.managed] := by decide
example : (run value nativeInt noFirst).verdict? = some .unverifiable := by decide

-- srcType is not assignable-to the type. The direction counts.
example : (run left (.byref right)).failed = [.assignable] := by decide
example : (run left (.byref root)).failed = [.assignable] := by decide
example : (run left (.byref right)).verdict? = some .unverifiable := by decide

-- How wide a load may be (F-144): ldobj int32 through an int8&, and float64 through a float32&, are
-- accepted.
example : run int32 (.byref int8) = .ok (.fallThrough ⟨[int32, .null]⟩) := by decide
example : run .f64 (.byref .f32) = .ok (.fallThrough ⟨[.floating, .null]⟩) := by decide
example : (run int64 (.byref int32)).failed = [.assignable] := by decide

end Examples

end Codicil.Ldobj
