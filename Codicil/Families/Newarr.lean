import Codicil.Families.Objects

/-!
# newarr — create a zero-based, one-dimensional array (§III.4.20)

The rule asks that `etype` name a type that an array may have as its element type, and that the
count on the stack be an int32 or a native int. It pushes the vector of the type. A byref-like
type, and a generic parameter that allows one, may not be the element type.
-/

namespace Codicil.Newarr

open Codicil Codicil.Types Codicil.Objects

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | token | type | element | notByrefLike | stack | count | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .token =>
    { kind := requires invalid
      text := "etype is a typeref, typedef or typespec token"
      sources :=
        .text (std .III [4, 20] "Correctness (\"Correct CIL ensures that etype is a valid typeref, typedef or typespec token.\")")
          :: typeTokenSources }
  | .type =>
    { kind := requires invalid
      text := "etype names a type"
      sources := [ .text (std .III [4, 20] "Correctness") ]
      leftOut := some tokenLeftOut }
  | .element =>
    { kind := requires invalid
      text := "the type is not a managed pointer type, a typed reference or void"
      sources :=
        [ .text (std .I [8, 2, 1, 1] "paragraph 1 (\"they cannot be used for field signatures (§I.8.6.1.2), as the element type of an array (§I.8.9.1)\")")
        , .text (.augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1])
        , .text (.augment "Ref Fields" "I.8.6.1.1" .I [8, 6, 1, 1])
        , .text (std .I [8, 7] "paragraph 1 (\"No location or value shall have type System.Void.\")") ] }
  | .notByrefLike =>
    { kind := requires invalid
      text := "the type is not byref-like, nor a generic parameter that allows byref-like types"
      sources :=
        [ .text (.augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1])
        , .text (std .II [10, 1, 7] "the production GenParAttribs and the meaning of each special constraint, none of which is about byref-like types; the augments document adds one")
        , .text (.augment "ByRefLike types in generics" "II.10.1.7" .II [10, 1, 7])
        , .text (std .I [8, 2, 1, 1] "last paragraph")
        , .finding (.own .byrefLikeElement) ]
      leftOut := some "Which value types are byref-like, and which generic parameters allow such a \
        type, are declarations of the program, and are input." }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds an item, numElems"
      sources := .text (std .III [4, 20] "Stack Transition") :: stackSources }
  | .count =>
    { kind := requires invalid
      text := "numElems is an int32 or a native int"
      sources :=
        [ .text (std .III [4, 20] "Description, sentence 2 (\"numElems (of type native int or int32) specifies the number of elements in the array.\")")
        , .text (std .III [4, 20] "Verifiability (\"numElems shall be of type native int or int32.\")")
        , .finding (.own .operandKind)
        , .finding (.numeric .genericOperand) ] ++ nativeSources }
  | .result =>
    { kind := defines
      text := "numElems is popped, a vector of the type is pushed, and control falls through"
      sources :=
        [ .text (std .III [4, 20] "Stack Transition")
        , .text (std .III [4, 20] "Description, sentence 1 (\"The newarr instruction pushes a reference to a new zero-based, one-dimensional array whose elements are of type etype\")")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "The length of the array, and that a negative count throws an exception, are \
        matters of execution." }

instance : Clauses Clause Cited where
  info := Clause.info
  all := [.token, .type, .element, .notByrefLike, .stack, .count, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .token <|
  .bind .type <|
  .test .element <|
  .test .notByrefLike <|
  .bind .stack <|
  .test .count <|
  .done .result

/-- `byrefLike t`: `t` is byref-like, or a generic parameter that allows byref-like types; `kind`:
the kind of the token; `etype`: the type it names; `s`: the state before the instruction. -/
def rule (byrefLike : Ty → Bool) (kind : TokenKind) (etype : Option Ty) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind.isType = true) <|
  .bind Clause.type etype fun t =>
  .test Clause.element (points t = none ∧ t ≠ .typedref ∧ t ≠ .void) <|
  .test Clause.notByrefLike (byrefLike t = false) <|
  .bind Clause.stack (top1 s.stack) fun (numElems, rest) =>
  .test Clause.count (count numElems = true) <|
  .done Clause.result (.fallThrough (s.withStack (.array .vector t :: rest)))

def family : Family Clause where
  name := "newarr"
  forms := ["newarr etype"]
  parameters := "the type token etype"
  describedIn := std .III [4, 20] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .byrefLikeElement, .own .operandKind, .numeric .methodPointer
       , .numeric .unmanagedKind, .numeric .genericOperand ]) = true := by decide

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

/-- The value type 9 is byref-like, and so is a typed reference (the augments document,
§I.8.2.1.1). The generic parameter 9 allows byref-like types. -/
def byrefLike : Ty → Bool
  | .named .value 9 _ | .typedref | .param 9 => true
  | _ => false

/-- newarr `t` with a count of type `n`, over a null. -/
def run (t n : Ty) : Result Clause (Succ Ty) :=
  (rule byrefLike .typeRef (some t) ⟨[n, .null]⟩).run

example : run int32 int32 = .ok (.fallThrough ⟨[.array .vector int32, .null]⟩) := by decide
example : run left nativeInt = .ok (.fallThrough ⟨[.array .vector left, .null]⟩) := by decide
example : run (.param 0) int32 = .ok (.fallThrough ⟨[.array .vector (.param 0), .null]⟩) := by decide
example : run (.unmanaged int32) int32
    = .ok (.fallThrough ⟨[.array .vector (.unmanaged int32), .null]⟩) := by decide

-- A token of another kind, and one that names nothing.
example : (rule byrefLike .methodDef (some int32) ⟨[int32]⟩).run.failed = [.token] := by decide
example : (rule byrefLike .typeDef none ⟨[int32]⟩).run.failed = [.type] := by decide

-- A managed pointer type, a typed reference and void: invalid. A typed reference is byref-like as
-- well.
example : (run (.byref int32) int32).failed = [.element] := by decide
example : (run .typedref int32).failed = [.element, .notByrefLike] := by decide
example : (run .void int32).failed = [.element] := by decide
example : (run .void int32).verdict? = some .invalid := by decide

-- A byref-like type, and a generic parameter that allows one (F-163): invalid.
example : (run value int32).failed = [.notByrefLike] := by decide
example : (run (.param 9) int32).failed = [.notByrefLike] := by decide
example : (run (.param 9) int32).verdict? = some .invalid := by decide

-- The depth of the stack: none is too few, one is enough.
example : (rule byrefLike .typeDef (some int32) ⟨[]⟩).run.failed = [.stack] := by decide
example : (rule byrefLike .typeDef (some int32) ⟨[int32]⟩).run
    = .ok (.fallThrough ⟨[.array .vector int32]⟩) := by decide

-- The kinds of a count. An int64, an object reference, a managed pointer, a method pointer (F-121)
-- and a value of a generic parameter (F-129) are none.
example : (run left int64).failed = [.count] := by decide
example : (run left int64).verdict? = some .invalid := by decide
example : (run left left).failed = [.count] := by decide
example : (run left (.byref int32)).failed = [.count] := by decide
example : (run left ftn).failed = [.count] := by decide
example : (run left (.param 0)).failed = [.count] := by decide

-- Types that a load does not leave on the stack count by their kind: an unsigned int32 and a bool,
-- which newobj of a constructor of the type leaves there, an enumeration, an unsigned native int,
-- and an unmanaged pointer that is kept as a type of its own.
example : run left uint32 = .ok (.fallThrough ⟨[.array .vector left, .null]⟩) := by decide
example : run left .boolean = .ok (.fallThrough ⟨[.array .vector left, .null]⟩) := by decide
example : run left (.enumeration 10 .w32 false)
    = .ok (.fallThrough ⟨[.array .vector left, .null]⟩) := by decide
example : run left nativeUInt = .ok (.fallThrough ⟨[.array .vector left, .null]⟩) := by decide
example : run left (.unmanaged int32) = .ok (.fallThrough ⟨[.array .vector left, .null]⟩) := by decide

end Examples

end Codicil.Newarr
