import Codicil.Families.Objects

/-!
# box — convert a boxable value to its boxed form (§III.4.1)

The rule asks that `typeTok` name a boxable type that is not byref-like, and that the value on the
stack be verifier-assignable-to it. It pushes the boxed form of the type; for a reference type
that is the type itself.

Whether a type is an instantiation of `System.Nullable`, and whether a type is byref-like, are
declarations of the program, and are inputs. So is the mark for an uninitialized `this`.

The token is looked up before the stack. Neither lookup depends on the other; the format puts one
above the other, so an empty stack is not reported where the token names no type.
The conditions on the operand alone stand above the lookup of the token, and are stated for the
item on the stack, if there is one: they are reported even where the token names nothing.
-/

namespace Codicil.Box

open Codicil Codicil.Types Codicil.Objects
open Codicil.LoadsStores (controlled)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | token | notControlled | initialized | type | boxable | byrefLike | stack | assignable
  | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .token =>
    { kind := requires invalid
      text := "typeTok is a typedef, typeref or typespec token"
      sources :=
        .text (std .III [4, 1] "Correctness, sentence 1 (\"typeTok shall be a valid typedef, typeref, or typespec metadata token.\")")
          :: typeTokenSources }
  | .type =>
    { kind := requires invalid
      text := "typeTok names a type"
      sources := [ .text (std .III [4, 1] "Correctness, sentence 1") ]
      leftOut := some tokenLeftOut }
  | .boxable =>
    { kind := requires invalid
      text := "the type is boxable: a value type other than a typed reference, a reference type, or \
        a generic parameter"
      sources :=
        [ .text (std .III [4, 1] "Correctness, sentence 2 (\"The type operand typeTok shall represent a boxable type (§I.8.2.4).\")")
        , .text (std .I [8, 2, 4] "the list of boxable types, and the sentence after it (\"The type System.Void is never boxable.\")")
        , .text (.augment "Ref Fields" "I.8.6.1.1" .I [8, 6, 1, 1])
        , .finding (.types .referenceTypes)
        , .finding (.types .boxedForm) ] }
  | .byrefLike =>
    { kind := requires unverifiable
      text := "the type is not byref-like, nor a generic parameter that allows byref-like types"
      sources :=
        [ .text (std .III [4, 1] "Verifiability, last sentence (\"The type operand typeTok shall not be a byref-like type.\")")
        , .text (std .I [8, 2, 4] "the list of boxable types, item 1 (\"Boxing a byref-like type is not verifiable (§I.8.2.1.1).\")")
        , .text (.augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1])
        , .text (std .II [10, 1, 7] "the production GenParAttribs and the meaning of each special constraint, none of which is about byref-like types; the augments document adds one")
        , .text (.augment "ByRefLike types in generics" "II.10.1.7" .II [10, 1, 7])
        , .finding (.own .byrefLikeBox) ]
      leftOut := some "Which value types are byref-like, and which generic parameters allow such a \
        type, are declarations of the program, and are input." }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds a value, val"
      sources := .text (std .III [4, 1] "Stack Transition") :: stackSources }
  | .notControlled =>
    { kind := requires invalid
      text := "val is not a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses, .finding (.loads .controlledUse) ] }
  | .initialized =>
    { kind := requires unverifiable
      text := "val is not an uninitialized this"
      sources := initializedSources
      leftOut := some Numeric.marksLeftOut }
  | .assignable =>
    { kind := requires unverifiable
      text := "val is verifier-assignable-to the type"
      sources :=
        [ .text (std .III [4, 1] "Verifiability, sentence 1 (\"The top-of-stack shall be verifier-assignable-to the type represented by typeTok.\")")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9")
        , .finding (.own .boxReference) ]
        ++ relationFindings.map .finding }
  | .result =>
    { kind := defines
      text := "val is popped, and control falls through. Pushed is boxed typeTok for a value type or \
        a generic parameter, boxed T for Nullable<T>, and typeTok itself for a reference type"
      sources :=
        [ .text (std .III [4, 1] "Stack Transition")
        , .text (std .III [4, 1] "Verifiability, sentences 2-3")
        , .text (std .III [4, 1] "Description, paragraph 3, last sentence (\"the type tracked by verification is always “boxed” typeTok for generic parameters\")")
        , .text (std .I [8, 2, 4] "the paragraph \"All value types have an operation called box.\" (nullable types)")
        , .text (std .III [1, 8, 1, 1] "the paragraph \"In the verification semantics\"")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "The copy of the value, and that box of a nullable type without a value gives \
        null, are matters of execution." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .token, .notControlled, .initialized, .type, .boxable, .byrefLike, .stack, .assignable
    , .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .token <|
  .test .notControlled <|
  .test .initialized <|
  .bind .type <|
  .test .boxable <|
  .test .byrefLike <|
  .bind .stack <|
  .test .assignable <|
  .done .result

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `nullable t`: `some a`
where `t` is `System.Nullable<a>`; `byrefLike t`: `t` is byref-like, or a generic parameter that
allows byref-like types; `kind`: the kind of the token; `typeTok`: the type it names;
`topIsUninitThis`: the value is an uninitialized `this`; `s`: the state before the instruction;
`d`: a decision of verifier-assignable-to for the value and the type. -/
def rule (p : Program) (rd : Reading) (nullable : Ty → Option Ty) (byrefLike : Ty → Bool)
    (kind : TokenKind) (typeTok : Option Ty) (topIsUninitThis : Bool) (s : State Ty)
    [d : Decides p rd (verifies rd) s.stack.head? typeTok] : Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind.isType = true) <|
  .test Clause.notControlled (∀ v ∈ s.stack.head?, controlled v = false) <|
  .test Clause.initialized (s.stack.head?.isSome = true → topIsUninitThis = false) <|
  .bind Clause.type typeTok.attach fun ⟨t, ht⟩ =>
  .test Clause.boxable (boxable t = true) <|
  .test Clause.byrefLike (byrefLike t = false) <|
  .bind Clause.stack s.stack.head?.attach fun ⟨v, hv⟩ =>
  letI : Decidable (VerifierIn p rd v t) := d ⟨v, hv⟩ ⟨t, ht⟩
  .test Clause.assignable (VerifierIn p rd v t) <|
  .done Clause.result (.fallThrough (s.withStack (boxedForm nullable t :: s.stack.tail)))

def family : Family Clause where
  name := "box"
  forms := ["box typeTok"]
  parameters := "the type token typeTok"
  describedIn := std .III [4, 1] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .byrefLikeBox, .own .uninitThis, .own .boxReference, .types .referenceTypes
       , .types .boxedForm, .loads .controlledUse ] ++ relationFindings) = true := by decide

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

/-- box `t` of the value `v`, over a null. -/
def run (t v : Ty) (d : Decides program .working (verifies .working) (some v) (some t) := by exact pair)
    (topIsUninitThis : Bool := false) : Result Clause (Succ Ty) :=
  (@rule program .working nullable byrefLike .typeRef (some t) topIsUninitThis ⟨[v, .null]⟩ d).run

/-- `System.Nullable<int32>`. -/
def nullableInt32 : Ty := .named .value 8 (.cons int32 .nil)

-- A value type, a nullable type, a generic parameter, a reference type and its base class.
example : run int32 int32 = .ok (.fallThrough ⟨[.boxed int32, .null]⟩) := by decide
example : run nullableInt32 nullableInt32 = .ok (.fallThrough ⟨[.boxed int32, .null]⟩) := by decide
example : run (.param 0) (.param 0) = .ok (.fallThrough ⟨[.boxed (.param 0), .null]⟩) := by decide
example : run left left = .ok (.fallThrough ⟨[left, .null]⟩) := by decide
example : run root left = .ok (.fallThrough ⟨[root, .null]⟩) := by decide

-- A token of another kind, and one that names nothing: nothing below it is checked.
example : (@rule program .working nullable byrefLike .fieldDef (some int32) false ⟨[int32]⟩ pair).run.failed
    = [.token] := by decide
example : (@rule program .working nullable byrefLike .typeDef none false ⟨[]⟩ noSecond).run.failed
    = [.type] := by decide
example : (@rule program .working nullable byrefLike .typeDef none false ⟨[]⟩ noSecond).run.verdict?
    = some .invalid := by decide

-- A bad token and a bad operand are both reported.
example : (@rule program .working nullable byrefLike .typeDef none true ⟨[.controlled int32]⟩
    noSecond).run.failed = [.notControlled, .initialized, .type] := by decide

-- Types that are not boxable: a managed pointer, a typed reference, void, an unmanaged pointer. A
-- typed reference is byref-like as well.
example : (run (.byref int32) (.byref int32)).failed = [.boxable] := by decide
example : (run .typedref .typedref).failed = [.boxable, .byrefLike] := by decide
example : (run .typedref .typedref).restsOn shape
    = [.types .referenceTypes, .types .boxedForm, .own .byrefLikeBox] := by decide
example : (run .void .void).failed = [.boxable] := by decide
example : (run (.unmanaged int32) nativeInt).failed = [.boxable] := by decide
example : (run (.unmanaged int32) nativeInt).verdict? = some .invalid := by decide

-- A byref-like type, and a generic parameter that allows one (F-142): unverifiable.
example : (run value value).failed = [.byrefLike] := by decide
example : (run (.param 9) (.param 9)).failed = [.byrefLike] := by decide
example : (run (.param 9) (.param 9)).verdict? = some .unverifiable := by decide
example : (run (.param 9) (.param 9)).restsOn shape = [.own .byrefLikeBox] := by decide

-- The depth of the stack: one item is enough, none is too few.
example : (@rule program .working nullable byrefLike .typeDef (some int32) true ⟨[]⟩ noFirst).run.failed
    = [.stack] := by decide
example : (@rule program .working nullable byrefLike .typeDef (some int32) false ⟨[int32]⟩ pair).run
    = .ok (.fallThrough ⟨[.boxed int32]⟩) := by decide

-- A controlled-mutability managed pointer as the value (F-116): invalid.
example : (run int32 (.controlled int32) (apart (controlled_not_int32 _))).failed
    = [.notControlled, .assignable] := by decide
example : (run int32 (.controlled int32) (apart (controlled_not_int32 _))).verdict?
    = some .invalid := by decide

-- An uninitialized this (F-140). Without the mark the same box is accepted.
example : (run left left (topIsUninitThis := true)).failed = [.initialized] := by decide
example : (run left left (topIsUninitThis := true)).verdict? = some .unverifiable := by decide
example : (run left left (topIsUninitThis := true)).restsOn shape = [.own .uninitThis] := by decide

-- A value that does not suit: unverifiable (C-1). So is an object for a type that is no
-- reference type (F-141).
example : (run right left).failed = [.assignable] := by decide
example : (run right left).verdict? = some .unverifiable := by decide
example : (run int32 left leftApart).failed = [.assignable] := by decide
example : (run int32 left leftApart).verdict? = some .unverifiable := by decide

-- box of the generic parameter 0 of a boxed parameter 1 that is constrained to it: accepted
-- (F-141).
example : (@rule generic .working nullable byrefLike .typeSpec (some (.param 0)) false
      ⟨[.boxed (.param 1)]⟩ pair).run
    = .ok (.fallThrough ⟨[.boxed (.param 0)]⟩) := by decide

end Examples

end Codicil.Box
