import Codicil.Families.Objects

/-!
# ldflda — load field address (§III.4.11)

The rule asks that the token name a field that is not literal and not of a managed pointer type,
and that the obj on the stack be an object reference, a managed pointer or a native int that
suits the class of the field. For verification the field is not init-only, not an overlapped
object reference, and accessible; obj is not a native int, is not an uninitialized `this`, and has
the field. The rule pushes a managed pointer to the verification type of the field.

What the token names is input: the class, the type and the attributes of the field, and whether it
and the fields that overlap it are accessible. So is the mark for an uninitialized `this`.

The conditions on the operand alone stand above the lookup of the token, and are stated for the
item on the stack, if there is one: they are reported even where the token names nothing.
-/

namespace Codicil.Ldflda

open Codicil Codicil.Types Codicil.Objects

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | token | initialized | objKind | notNative | field | notLiteral | notReference | notInitOnly
  | notOverlapped | accessible | stack | suits | has | origin | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .token =>
    { kind := requires invalid
      text := "field is a fieldref or fielddef token"
      sources :=
        [ .text (std .III [4, 11] "Description, paragraph 2 (\"field is a metadata token (a fieldref or fielddef; see Partition II)\")")
        , .text (std .III [4, 11] "Correctness (\"Correct CIL ensures that field is a valid fieldref token\")")
        , .finding (.own .fieldToken) ] }
  | .field =>
    { kind := requires invalid
      text := "field names a field"
      sources :=
        [ .text (std .III [4, 11] "Description, paragraph 2 (\"that shall refer to a field member\")")
        , .text (std .III [4, 11] "Correctness") ]
      leftOut := some (tokenLeftOut ++ " A value type that has a size and no information on its \
        members has no field that a token could name; the sentence of §I.12.1.6.3 that the field \
        instructions \"shall not be used to access their contents\" is informative, and gets no \
        clause.") }
  | .notLiteral =>
    { kind := requires invalid
      text := "the field is not literal"
      sources :=
        [ .text (std .II [16, 1, 2] "the paragraph on literal (\"literal fields become part of the metadata, but cannot be accessed by the code.\")")
        , .text (std .I [8, 7] "Definitions, the note after item iv (\"fields so marked cannot be referenced from CIL\")") ] }
  | .notReference =>
    { kind := requires invalid
      text := "the type of the field is not a managed pointer type"
      sources :=
        [ .text (std .III [1, 1, 5, 2] "the item beginning \"A managed pointer cannot point to another managed pointer\"")
        , .text (.augment "Ref Fields" "I.8.6.1.2" .I [8, 6, 1, 2])
        , .text (.augmentHeading "Ref Fields" "Ref Fields")
        , .finding (.own .refFieldAddress)
        , .finding (.loads .methodPointerSlot)
        , .finding (.loads .typedrefSlot) ] }
  | .notInitOnly =>
    { kind := requires unverifiable
      text := "the field is not init-only"
      sources :=
        [ .text (std .III [4, 11] "Verifiability, sentence 3 (\"For verifiable code, field cannot be init-only.\")")
        , .text (std .II [16, 1, 2] "the note on initonly (\"The use of ldflda or ldsflda on an initonly field makes code unverifiable.\")") ] }
  | .notOverlapped =>
    { kind := requires unverifiable
      text := "the field is not an object reference field that another field overlaps"
      sources :=
        [ .text (std .III [4, 11] "Verifiability, sentence 4 (\"It is not verifiable to access an overlapped object reference field.\")") ] }
  | .accessible =>
    { kind := requires unverifiable
      text := "the field is accessible, and so is every field that overlaps it"
      sources :=
        .text (std .III [4, 11] "Verifiability, sentence 5 (\"A field is accessible only if every field that overlaps it is also accessible.\")")
          :: accessSources
      leftOut := some "What makes a field accessible (§I.8.5.3) is input. For family access \
        §I.8.5.3.2 asks more of verifiable code: \"the reference shall be made through an item whose \
        exact type supports the exact type of the referent\". That is not part of the input, and \
        is not tested. No judgment of the library states it." }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds an item, obj"
      sources := .text (std .III [4, 11] "Stack Transition") :: stackSources }
  | .initialized =>
    { kind := requires unverifiable
      text := "obj is not an uninitialized this"
      sources := [ .text LoadsStores.uninitThis, .finding (.own .addressUninitThis) ]
      leftOut := some Numeric.marksLeftOut }
  | .objKind =>
    { kind := requires invalid
      text := "obj is an object reference, a managed pointer or a native int"
      sources :=
        [ .text (std .III [4, 11] "Description, sentence 2 (\"obj is either an object, type O, a managed pointer, type &, or an unmanaged pointer, type native int.\")")
        , .finding (.own .operandKind) ] ++ nativeSources ++ referenceSources }
  | .suits =>
    { kind := requires invalid
      text := "the type of obj, or what it points to for a managed pointer, is compatible-with the \
        class of the field; null suits a class that is a reference type"
      sources :=
        [ .text (std .III [4, 11] "Correctness (\"and that the type of obj is compatible-with the Class of field\")")
        , .text (std .I [8, 7, 1] "rules 1-9")
        , .text (std .III [1, 8, 1, 2, 1] "paragraph 3")
        , .text (std .III [1, 8, 1, 2, 2] "paragraph 2, item 1")
        , .finding (.own .fieldObject)
        , .finding (.types .leastRelation) ]
      leftOut := some "What a native int points to is not in the state, and is not tested." }
  | .notNative =>
    { kind := requires unverifiable
      text := "obj is not a native int"
      sources :=
        [ .text (std .III [4, 11] "Verifiability, sentence 1 (\"For verifiable code, obj shall not be an unmanaged pointer.\")")
        , .text (std .III [4, 11] "Description, sentence 3")
        , .finding (.own .nativeTarget) ] }
  | .has =>
    { kind := requires unverifiable
      text := "obj, or what it points to, has the field: an instance field by the class that \
        declares it and the types verifier-assignable-to that, a static field by that class only"
      sources :=
        [ .text (std .III [4, 11] "Verifiability, sentence 2 (\"The tracked type of obj shall have, or be a managed pointer to a type which has, a static or instance field.\")")
        , .text (std .I [8, 10, 1] "paragraph 1 (\"A derived object type inherits all of the non-static fields of its base object type.\"; \"Static fields are not inherited.\")")
        , .finding (.own .fieldHolder) ]
        ++ ownerFindings.map .finding }
  | .origin =>
    { kind := allows
      text := "whether obj is a byref parameter is not tested"
      sources := parameterSources
      leftOut := some originLeftOut }
  | .result =>
    { kind := defines
      text := "obj is popped, a managed pointer to the verification type of the field is pushed, \
        and control falls through"
      sources :=
        [ .text (std .III [4, 11] "Stack Transition")
        , .text (std .III [4, 11] "Verifiability, last sentence (\"tracks the type of the value loaded onto the stack as a managed pointer to the verification type (§I.8.7) of field\")")
        , .text LoadsStores.fallsThrough
        , .finding (.own .controlledField) ]
        ++ pushedFindings.map .finding
      leftOut := some "The state does not record where the address came from, nor that it may be the \
        address of an init-only field. That a null obj throws for an instance field is a matter of \
        execution. So is it that the value is a native int where obj is one: that use is \
        unverifiable, and the rule then pushes nothing." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .token, .initialized, .objKind, .notNative, .field, .notLiteral, .notReference
    , .notInitOnly, .notOverlapped, .accessible, .stack, .suits, .has, .origin, .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .token <|
  .test .initialized <|
  .test .objKind <|
  .test .notNative <|
  .bind .field <|
  .test .notLiteral <|
  .test .notReference <|
  .test .notInitOnly <|
  .test .notOverlapped <|
  .test .accessible <|
  .bind .stack <|
  .test .suits <|
  .test .has <|
  .note .origin <|
  .done .result

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `kind`: the kind of the
token; `field`: the field it names; `topIsUninitThis`: obj is an uninitialized `this`; `s`: the
state before the instruction; `c` and `d`: decisions of compatible-with and of
verifier-assignable-to for the type that obj reaches and the class of the field. -/
def rule (p : Program) (rd : Reading) (kind : TokenKind) (field : Option Field)
    (topIsUninitThis : Bool) (s : State Ty)
    [c : Decides p rd .sig (s.stack.head?.map holder) (field.map Field.owner)]
    [d : Decides p rd (verifies rd) (s.stack.head?.map holder) (field.map Field.owner)] :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind.isField = true) <|
  .test Clause.initialized (s.stack.head?.isSome = true → topIsUninitThis = false) <|
  .test Clause.objKind
    (∀ obj ∈ s.stack.head?, Numeric.kindOf obj = some .object ∨ address obj = true) <|
  .test Clause.notNative (∀ obj ∈ s.stack.head?, Numeric.kindOf obj ≠ some .nativeInt) <|
  .bind Clause.field field.attach fun ⟨f, hf⟩ =>
  .test Clause.notLiteral (f.literal = false) <|
  .test Clause.notReference (points f.type = none) <|
  .test Clause.notInitOnly (f.initOnly = false) <|
  .test Clause.notOverlapped (f.overlappedObjectRef = false) <|
  .test Clause.accessible (f.accessible = true ∧ f.overlapsAccessible = true) <|
  .bind Clause.stack s.stack.head?.attach fun ⟨obj, ho⟩ =>
  letI : Decidable (ObjectSuits p rd obj f.owner) := decideSuits (c ⟨_, mapped ho⟩ ⟨_, mapped hf⟩)
  letI : Decidable (HasField p rd obj f) := decideHasField (d ⟨_, mapped ho⟩ ⟨_, mapped hf⟩)
  .test Clause.suits (ObjectSuits p rd obj f.owner) <|
  .test Clause.has (HasField p rd obj f) <|
  .note Clause.origin <|
  .done Clause.result
    (.fallThrough (s.withStack (.byref (verificationIn rd f.type) :: s.stack.tail)))

def family : Family Clause where
  name := "ldflda"
  forms := ["ldflda field"]
  parameters := "the field token field"
  describedIn := std .III [4, 11] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .fieldToken, .own .refFieldAddress, .own .fieldAccess, .own .addressUninitThis
       , .own .operandKind, .own .fieldObject, .own .nativeTarget, .own .fieldHolder
       , .own .controlledField, .own .byrefParameter, .loads .methodPointerSlot
       , .loads .typedrefSlot, .numeric .methodPointer
       , .numeric .unmanagedKind, .numeric .genericOperand ]
        ++ ownerFindings ++ pushedFindings) = true := by decide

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

/-- An instance field of the class `left`, of type int32, with nothing against it. -/
def plain : Field :=
  { owner := left, type := int32, isStatic := false, literal := false, initOnly := false
    overlappedObjectRef := false, accessible := true, overlapsAccessible := true }

/-- ldflda of the field `f` of the value `v`, over a null. -/
def run (f : Field) (v : Ty)
    (c : Decides program .working .sig (some (holder v)) (some f.owner) := by exact pair)
    (d : Decides program .working (verifies .working) (some (holder v)) (some f.owner) := by
      exact pair) (topIsUninitThis : Bool := false) : Result Clause (Succ Ty) :=
  (@rule program .working .fieldRef (some f) topIsUninitThis ⟨[v, .null]⟩ c d).run

-- Through an object, a managed pointer to a location that holds one, and a controlled-mutability
-- pointer to a value type, which gives an ordinary pointer (F-156); a field of a base class; null.
example : run plain left = .ok (.fallThrough ⟨[.byref int32, .null]⟩) := by decide
example : run plain (.byref left) = .ok (.fallThrough ⟨[.byref int32, .null]⟩) := by decide
example : run { plain with owner := value } (.controlled value)
    = .ok (.fallThrough ⟨[.byref int32, .null]⟩) := by decide
example : run { plain with owner := root } left = .ok (.fallThrough ⟨[.byref int32, .null]⟩) := by
  decide
example : run plain .null = .ok (.fallThrough ⟨[.byref int32, .null]⟩) := by decide

-- The pointer is to the verification type of the field: int8 for a bool, native int for an int32*.
-- The address of a field of method pointer type may be taken (F-106), and so may that of a field of
-- type typedref (F-107).
example : run { plain with type := .boolean } left
    = .ok (.fallThrough ⟨[.byref int8, .null]⟩) := by decide
example : run { plain with type := .unmanaged int32 } left
    = .ok (.fallThrough ⟨[.byref nativeInt, .null]⟩) := by decide
example : run { plain with type := ftn } left = .ok (.fallThrough ⟨[.byref ftn, .null]⟩) := by decide
example : run { plain with type := .typedref } left
    = .ok (.fallThrough ⟨[.byref .typedref, .null]⟩) := by decide

-- A fielddef is allowed as well (F-151); a token of another kind, and one that names nothing.
example : (@rule program .working .fieldDef (some plain) false ⟨[left]⟩ pair pair).run
    = .ok (.fallThrough ⟨[.byref int32]⟩) := by decide
example : (@rule program .working .typeRef (some plain) false ⟨[left]⟩ pair pair).run.failed
    = [.token] := by decide
example : (@rule program .working .fieldRef none false ⟨[left]⟩ noSecond noSecond).run.failed
    = [.field] := by decide

-- A bad token and a bad operand are both reported.
example : (@rule program .working .fieldRef none true ⟨[int32]⟩ noSecond noSecond).run.failed
    = [.initialized, .objKind, .field] := by decide
example : (@rule program .working .fieldRef none false ⟨[nativeInt]⟩ noSecond noSecond).run.failed
    = [.notNative, .field] := by decide

-- An accepted ldflda rests on what is said of a byref parameter (F-146).
example : (run plain (.byref left)).restsOn shape |>.contains (.own .byrefParameter) := by decide

-- A literal field, and a field of managed pointer type (F-157): invalid.
example : (run { plain with literal := true } left).failed = [.notLiteral] := by decide
example : (run { plain with literal := true } left).verdict? = some .invalid := by decide
example : (run { plain with type := .byref int32 } left).failed = [.notReference] := by decide
example : (run { plain with type := .byref int32 } left).verdict? = some .invalid := by decide

-- An init-only field, an overlapped object reference, a field that is not accessible, and one
-- that a field that is not accessible overlaps: unverifiable.
example : (run { plain with initOnly := true } left).failed = [.notInitOnly] := by decide
example : (run { plain with initOnly := true } left).verdict? = some .unverifiable := by decide
example : (run { plain with overlappedObjectRef := true } left).failed = [.notOverlapped] := by decide
example : (run { plain with accessible := false } left).failed = [.accessible] := by decide
example : (run { plain with overlapsAccessible := false } left).failed = [.accessible] := by decide
example : (run { plain with accessible := false } left).verdict? = some .unverifiable := by decide

-- The depth of the stack: none is too few. One is enough, above.
example : (@rule program .working .fieldRef (some plain) true ⟨[]⟩ noFirst noFirst).run.failed
    = [.stack] := by decide

-- An uninitialized this (F-154).
example : (run plain left (topIsUninitThis := true)).failed = [.initialized] := by decide
example : (run plain left (topIsUninitThis := true)).verdict? = some .unverifiable := by decide
example : (run plain left (topIsUninitThis := true)).restsOn shape
    = [.own .addressUninitThis] := by decide

-- A value that is neither an object nor an address: a value of the value type that declares the
-- field, and one of a generic parameter (F-129).
example : (run { plain with owner := value } value).failed = [.objKind] := by decide
example : (run { plain with owner := value } value).verdict? = some .invalid := by decide
example : (run { plain with owner := .param 0 } (.param 0)).failed = [.objKind] := by decide

/-- An enumeration over int32. -/
def enum : Ty := .enumeration 3 .w32 false

-- A controlled-mutability pointer to an enumeration, and one to int32: what an array of the enumeration
-- gives after readonly. under the working choice of F-032, and under its other readings. The field of the
-- enumeration is reached through the first only, and a field that int32 declares through the second only.
-- The field that int32 declares is supposed, to show what the rule does: it has the type int32 itself, and
-- no valid declaration of a value type has an instance field of its own type (§II.13).
example : run { plain with owner := enum } (.controlled enum)
    = .ok (.fallThrough ⟨[.byref int32, .null]⟩) := by decide
example : (run { plain with owner := enum } (.controlled int32)).failed = [.suits] := by decide
example : (run { plain with owner := enum } (.controlled int32)).verdict? = some .invalid := by decide
example : (run { plain with owner := int32 } (.controlled enum)).failed = [.suits] := by decide
example : run { plain with owner := int32 } (.controlled int32)
    = .ok (.fallThrough ⟨[.byref int32, .null]⟩) := by decide

-- For one stack ldflda gives one answer under both readings. So F-032 is a question of what is pushed, and
-- no outcome of ldflda rests on it.
example : (@rule program .controlledAsOrdinary .fieldRef (some { plain with owner := enum }) false
    ⟨[.controlled enum, .null]⟩ pair pair).run = .ok (.fallThrough ⟨[.byref int32, .null]⟩) := by decide
example : (run { plain with owner := enum } (.controlled int32)).restsOn shape
    = [.own .fieldObject, .types .leastRelation] := by decide
example : ((run { plain with owner := enum } (.controlled enum)).restsOn shape).contains
    (.types .controlledPointers) = false := by decide

-- A native int: unverifiable, whatever it points to (F-150). It has no field either.
example : (run plain nativeInt pair
    (apart LoadsStores.Examples.native_not_left)).failed = [.notNative, .has] := by decide
example : (run plain nativeInt pair
    (apart LoadsStores.Examples.native_not_left)).verdict? = some .unverifiable := by decide

-- An object of an unrelated class: invalid.
example : (run plain right).failed = [.suits, .has] := by decide
example : (run plain right).verdict? = some .invalid := by decide
example : (run plain (.byref right)).failed = [.suits, .has] := by decide

-- A boxed value type, for a field of that value type (F-152): invalid. Null for a field of a value
-- type: invalid.
example : (run { plain with owner := value } (.boxed value) pair apartValue).verdict? = some .invalid := by decide
example : (run { plain with owner := value } .null pair apartValue).failed = [.suits, .has] := by decide

/-- A boxed generic parameter 2, constrained to the class `left`, that declares the field. -/
def boxedParameter : Result Clause (Succ Ty) :=
  (@rule generic .working .fieldRef (some plain) false ⟨[.boxed (.param 2)]⟩ pair pair).run

-- It is verifier-assignable-to the class, and not compatible-with it: invalid (F-152, whose second
-- other reading accepts it).
example : boxedParameter.failed = [.suits] := by decide
example : boxedParameter.verdict? = some .invalid := by decide

-- A static field (F-153): had by the class that declares it, and not by a class derived from it.
example : run { plain with isStatic := true } left
    = .ok (.fallThrough ⟨[.byref int32, .null]⟩) := by decide
example : (run { plain with isStatic := true, owner := root } left).failed = [.has] := by decide
example : (run { plain with isStatic := true, owner := root } left).verdict?
    = some .unverifiable := by decide
example : (run { plain with isStatic := true, owner := root } (.byref left)).failed = [.has] := by
  decide
example : run { plain with isStatic := true } .null
    = .ok (.fallThrough ⟨[.byref int32, .null]⟩) := by decide

end Examples

end Codicil.Ldflda
