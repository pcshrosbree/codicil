import Codicil.Families.Objects

/-!
# stfld — store into a field of an object (§III.4.28)

The rule asks of the field and of obj what `ldflda` asks, with three differences: the field may
have a managed pointer type, an init-only field may be stored to in the initializer that §II.16.1.2
names and nowhere else, and an uninitialized `this` may be the obj for an instance field. The value
is to fit the type of the field, in two clauses, as for `starg`: a value that does not fit is
invalid, and the store of a native int to a managed pointer is correct and unverifiable.

What the token names is input, as for `ldflda`. So are where the instruction stands and the marks
for an uninitialized `this`.

The conditions on one operand alone stand above the lookup of the token, and are stated for the
item in its place on the stack, if there is one: they are reported even where the token names
nothing. The mark for an uninitialized `this` as obj is about a value that the instruction takes. So
its test, `objInitialized`, stands below the lookup that finds value and obj. It reads the field
too, since a store to an instance field through that value is allowed.
-/

namespace Codicil.Stfld

open Codicil Codicil.Types Codicil.Objects

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | token | valueInitialized | objKind | notNative | field | notLiteral | initializer
  | notOverlapped | accessible | stack | objInitialized | suits | correct | has | verifiable
  | dereference | origin | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .token =>
    { kind := requires invalid
      text := "field is a fieldref or fielddef token"
      sources :=
        [ .text (std .III [4, 28] "Description, sentence 2 (\"field is a metadata token (a fieldref or fielddef; see Partition II) that refers to a field member reference.\")")
        , .text (std .III [4, 28] "Correctness") ] }
  | .field =>
    { kind := requires invalid
      text := "field names a field"
      sources :=
        [ .text (std .III [4, 28] "Correctness (\"Correct CIL ensures that field is a valid token referring to a field\")") ]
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
  | .initializer =>
    { kind := requires invalid
      text := "a static init-only field is stored to only in the type initializer of the type that \
        declares it, and an instance init-only field only in an instance constructor of that type"
      sources :=
        [ .text (std .II [16, 1, 2] "the paragraph on initonly (\"If the field is a static field, then it shall be mutated only inside the type initializer of the type in which it was declared. If it is an instance field, then it shall be mutated only in one of the instance constructors of the type in which it was defined.\")")
        , .text (std .III [4, 28] "Verifiability, the note")
        , .text (.augment "Init-only static fields" "Init-only static fields" .III [4, 28])
        , .finding (.own .initOnlyStore) ]
      leftOut := some "Which method holds the instruction is input, in two parts." }
  | .notOverlapped =>
    { kind := requires unverifiable
      text := "the field is not an object reference field that another field overlaps"
      sources :=
        [ .text (std .III [4, 28] "Verifiability, sentence 3 (\"It is not verifiable to access an overlapped object reference field.\")") ] }
  | .accessible =>
    { kind := requires unverifiable
      text := "the field is accessible, and so is every field that overlaps it"
      sources :=
        .text (std .III [4, 28] "Verifiability, sentence 4 (\"A field is accessible only if every field that overlaps it is also accessible.\")")
          :: accessSources
      leftOut := some "What makes a field accessible (§I.8.5.3) is input. For family access \
        §I.8.5.3.2 asks more of verifiable code: \"the reference shall be made through an item whose \
        exact type supports the exact type of the referent\". That is not part of the input, and \
        is not tested. No judgment of the library states it." }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds at least two items, obj and above it value"
      sources := .text (std .III [4, 28] "Stack Transition") :: stackSourcesOfTwo }
  | .objInitialized =>
    { kind := requires unverifiable
      text := "obj is not an uninitialized this, unless the field is an instance field"
      sources := [ .text LoadsStores.uninitThis, .finding (.own .storeUninitThis) ]
      leftOut := some Numeric.marksLeftOut }
  | .valueInitialized =>
    { kind := requires unverifiable
      text := "value is not an uninitialized this"
      sources := [ .text LoadsStores.uninitThis, .finding (.own .storeUninitThis) ]
      leftOut := some Numeric.marksLeftOut }
  | .objKind =>
    { kind := requires invalid
      text := "obj is an object reference, a managed pointer or a native int"
      sources :=
        [ .text (std .III [4, 28] "Description, sentence 1 (\"The stfld instruction replaces the value of a field of an obj (an O) or via a pointer (type native int, or &) with value.\")")
        , .finding (.own .operandKind) ] ++ nativeSources ++ referenceSources }
  | .suits =>
    { kind := requires invalid
      text := "the type of obj, or what it points to for a managed pointer, is compatible-with the \
        class of the field; null suits a class that is a reference type"
      sources :=
        [ .text (std .III [4, 28] "Correctness (\"and that obj and value will always have types appropriate for the assignment being performed\")")
        , .text (std .III [1, 8, 1, 2, 1] "paragraph 3")
        , .text (std .III [1, 8, 1, 2, 2] "paragraph 2, item 1")
        , .finding (.own .fieldObject)
        , .finding (.own .controlledField)
        , .finding (.types .leastRelation) ]
      leftOut := some "The relation is the one that §III.4.11 names for ldflda; this section names \
        none. What a native int points to is not in the state, and is not tested." }
  | .correct =>
    { kind := requires invalid
      text := "value is verifier-assignable-to the type of the field, or is a native int and the \
        field has a managed pointer type"
      sources :=
        [ .text (std .III [4, 28] "Correctness (\"types appropriate for the assignment being performed, subject to implicit conversion as specified in §III.1.6\")")
        , .text (std .III [1, 6] "paragraph 2 (\"Correct CIL also allows a native int to be passed as a byref (&)\")")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9")
        , .text (.augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1])
        , .text LoadsStores.controlledUses
        , .finding (.own .storedValue)
        , .finding (.own .refFieldStore) ]
        ++ relationFindings.map .finding }
  | .notNative =>
    { kind := requires unverifiable
      text := "obj is not a native int"
      sources :=
        [ .text (std .III [4, 28] "Verifiability, sentence 1 (\"For verifiable code, obj shall not be an unmanaged pointer.\")")
        , .finding (.own .nativeTarget) ] }
  | .has =>
    { kind := requires unverifiable
      text := "obj, or what it points to, has the field: an instance field by the class that \
        declares it and the types verifier-assignable-to that, a static field by that class only"
      sources :=
        [ .text (std .III [4, 28] "Verifiability, sentence 2 (\"The tracked type of obj shall have, or be a managed pointer to a type which has, a static or instance field.\")")
        , .text (std .I [8, 10, 1] "paragraph 1 (\"A derived object type inherits all of the non-static fields of its base object type.\"; \"Static fields are not inherited.\")")
        , .finding (.own .fieldHolder) ]
        ++ ownerFindings.map .finding }
  | .verifiable =>
    { kind := requires unverifiable
      text := "value is verifier-assignable-to the type of the field"
      sources :=
        [ .text (std .III [4, 28] "Verifiability, last sentence (\"Verification also checks that the type of value is verifier-assignable-to the type of the field.\")")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9")
        , .finding (.own .storedValue) ]
        ++ relationFindings.map .finding }
  | .dereference =>
    { kind := allows
      text := "whether a pointer obj is past the end of an object or an array is not tested"
      sources := dereferenceSources
      leftOut := some dereferenceLeftOut }
  | .origin =>
    { kind := allows
      text := "whether obj is a byref parameter is not tested"
      sources := parameterSources
      leftOut := some originLeftOut }
  | .result =>
    { kind := defines
      text := "obj and value are popped, and control falls through"
      sources :=
        [ .text (std .III [4, 28] "Stack Transition")
        , .text (std .III [4, 28] "Description, sentence 3")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "The state does not record that the field was written, nor where an address \
        stored in it came from. The truncation and rounding of the value are matters of execution, \
        and so is the exception for a null obj." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .token, .valueInitialized, .objKind, .notNative, .field, .notLiteral, .initializer
    , .notOverlapped, .accessible, .stack, .objInitialized, .suits, .correct, .has, .verifiable
    , .dereference, .origin, .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .token <|
  .test .valueInitialized <|
  .test .objKind <|
  .test .notNative <|
  .bind .field <|
  .test .notLiteral <|
  .test .initializer <|
  .test .notOverlapped <|
  .test .accessible <|
  .bind .stack <|
  .test .objInitialized <|
  .test .suits <|
  .test .correct <|
  .test .has <|
  .test .verifiable <|
  .note .dereference <|
  .note .origin <|
  .done .result

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `kind`: the kind of the
token; `field`: the field it names; `inTypeInitializer`: the instruction stands in the type
initializer of the type that declares the field; `inInstanceConstructor`: it stands in an instance
constructor of that type; `topIsUninitThis`: value is an uninitialized `this`;
`belowIsUninitThis`: obj is one; `s`: the state before the instruction; `c` and `d`: decisions of
compatible-with and of verifier-assignable-to for the type that obj reaches and the class of the
field; `e`: a decision of verifier-assignable-to for the value and the type of the field. -/
def rule (p : Program) (rd : Reading) (kind : TokenKind) (field : Option Field)
    (inTypeInitializer inInstanceConstructor topIsUninitThis belowIsUninitThis : Bool)
    (s : State Ty)
    [c : Decides p rd .sig (s.stack[1]?.map holder) (field.map Field.owner)]
    [d : Decides p rd (verifies rd) (s.stack[1]?.map holder) (field.map Field.owner)]
    [e : Decides p rd (verifies rd) s.stack[0]? (field.map Field.type)] :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind.isField = true) <|
  .test Clause.valueInitialized (s.stack[0]?.isSome = true → topIsUninitThis = false) <|
  .test Clause.objKind
    (∀ obj ∈ s.stack[1]?, Numeric.kindOf obj = some .object ∨ address obj = true) <|
  .test Clause.notNative (∀ obj ∈ s.stack[1]?, Numeric.kindOf obj ≠ some .nativeInt) <|
  .bind Clause.field field.attach fun ⟨f, hf⟩ =>
  .test Clause.notLiteral (f.literal = false) <|
  .test Clause.initializer (f.initOnly = false ∨
    (if f.isStatic then inTypeInitializer else inInstanceConstructor) = true) <|
  .test Clause.notOverlapped (f.overlappedObjectRef = false) <|
  .test Clause.accessible (f.accessible = true ∧ f.overlapsAccessible = true) <|
  .bind Clause.stack (top2 s.stack).attach fun ⟨(value, obj, rest), hs⟩ =>
  letI : Decidable (ObjectSuits p rd obj f.owner) :=
    decideSuits (c ⟨_, mapped (first2 hs).2⟩ ⟨_, mapped hf⟩)
  letI : Decidable (HasField p rd obj f) :=
    decideHasField (d ⟨_, mapped (first2 hs).2⟩ ⟨_, mapped hf⟩)
  letI : Decidable (VerifierIn p rd value f.type) := e ⟨value, (first2 hs).1⟩ ⟨_, mapped hf⟩
  .test Clause.objInitialized (belowIsUninitThis = false ∨ f.isStatic = false) <|
  .test Clause.suits (ObjectSuits p rd obj f.owner) <|
  .test Clause.correct (VerifierIn p rd value f.type ∨
    (Numeric.kindOf value = some .nativeInt ∧ managed rd f.type = true)) <|
  .test Clause.has (HasField p rd obj f) <|
  .test Clause.verifiable (VerifierIn p rd value f.type) <|
  .note Clause.dereference <|
  .note Clause.origin <|
  .done Clause.result (.fallThrough (s.withStack rest))

def family : Family Clause where
  name := "stfld"
  forms := ["stfld field"]
  parameters := "the field token field"
  describedIn := std .III [4, 28] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .initOnlyStore, .own .fieldAccess, .own .storeUninitThis, .own .operandKind
       , .own .fieldObject, .own .controlledField, .own .storedValue, .own .refFieldStore
       , .own .nativeTarget, .own .fieldHolder, .own .pastEnd, .own .byrefParameter, .numeric .methodPointer
       , .numeric .unmanagedKind, .numeric .genericOperand ]
        ++ ownerFindings ++ relationFindings) = true := by decide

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

/-- stfld of the value `v` to the field `f` of `obj`, over a null. `inType`, `inInstance`: where the
instruction stands. `valueUninit`, `objUninit`: which operand is an uninitialized `this`. -/
def run (f : Field) (v obj : Ty)
    (c : Decides program .working .sig (some (holder obj)) (some f.owner) := by exact pair)
    (d : Decides program .working (verifies .working) (some (holder obj)) (some f.owner) := by
      exact pair)
    (e : Decides program .working (verifies .working) (some v) (some f.type) := by exact pair)
    (inType inInstance valueUninit objUninit : Bool := false) : Result Clause (Succ Ty) :=
  (@rule program .working .fieldRef (some f) inType inInstance valueUninit objUninit
    ⟨[v, obj, .null]⟩ c d e).run

/-- An accepted store. -/
def stored : Result Clause (Succ Ty) := .ok (.fallThrough ⟨[.null]⟩)

-- Through an object, a managed pointer, a controlled-mutability pointer; a field of a base class;
-- null; a class to a field of its base class; an int32 to a bool.
example : run plain int32 left = stored := by decide
example : run plain int32 (.byref left) = stored := by decide
example : run { plain with owner := value } int32 (.controlled value) = stored := by decide
example : run { plain with owner := root } int32 left = stored := by decide
example : run plain int32 .null = stored := by decide
example : run { plain with type := root } left left = stored := by decide
example : run { plain with type := .boolean } int32 left = stored := by decide

/-- An enumeration over int32. -/
def enum : Ty := .enumeration 3 .w32 false

-- A controlled-mutability pointer to an enumeration, and one to int32: what an array of the enumeration
-- gives after readonly. under the working choice of F-032, and under its other readings. The field of the
-- enumeration is reached through the first only, and a field that int32 declares through the second only.
-- The field that int32 declares is supposed, to show what the rule does: it has the type int32 itself, and
-- no valid declaration of a value type has an instance field of its own type (§II.13).
example : run { plain with owner := enum } int32 (.controlled enum) = stored := by decide
example : (run { plain with owner := enum } int32 (.controlled int32)).failed = [.suits] := by decide
example : (run { plain with owner := enum } int32 (.controlled int32)).verdict? = some .invalid := by
  decide
example : (run { plain with owner := int32 } int32 (.controlled enum)).failed = [.suits] := by decide
example : run { plain with owner := int32 } int32 (.controlled int32) = stored := by decide

-- For one stack stfld gives one answer under both readings, and no outcome of stfld rests on F-032.
example : (@rule program .controlledAsOrdinary .fieldRef (some { plain with owner := enum }) false false
    false false ⟨[int32, .controlled enum, .null]⟩ pair pair pair).run = stored := by decide
example : (run { plain with owner := enum } int32 (.controlled int32)).restsOn shape
    = [.own .fieldObject, .own .controlledField, .types .leastRelation] := by decide
example : ((run { plain with owner := enum } int32 (.controlled enum)).restsOn shape).contains
    (.types .controlledPointers) = false := by decide

-- A token of another kind, and one that names nothing.
example : (@rule program .working .methodDef (some plain) false false false false ⟨[int32, left]⟩
    pair pair pair).run.failed = [.token] := by decide
example : (@rule program .working .fieldDef none false false false false ⟨[int32, left]⟩
    noSecond noSecond noSecond).run.failed = [.field] := by decide

-- A bad token and a bad operand are both reported.
example : (@rule program .working .fieldDef none false false true false ⟨[left, int32]⟩
    noSecond noSecond noSecond).run.failed = [.valueInitialized, .objKind, .field] := by decide
example : (@rule program .working .fieldDef none false false false false ⟨[int32, nativeInt]⟩
    noSecond noSecond noSecond).run.failed = [.notNative, .field] := by decide

-- An accepted stfld rests on what is said of a byref parameter (F-146).
example : (run plain int32 (.byref left)).restsOn shape |>.contains (.own .byrefParameter) := by decide

-- A literal field.
example : (run { plain with literal := true } int32 left).failed = [.notLiteral] := by decide
example : (run { plain with literal := true } int32 left).verdict? = some .invalid := by decide

/-- An init-only instance field. -/
def initOnly : Field := { plain with initOnly := true }
/-- An init-only static field. -/
def initOnlyStatic : Field := { plain with initOnly := true, isStatic := true }

-- A store to an init-only field (F-161): invalid, except in an instance constructor for an instance
-- field and in the type initializer for a static one. The two places are kept apart.
example : (run initOnly int32 left).failed = [.initializer] := by decide
example : (run initOnly int32 left).verdict? = some .invalid := by decide
example : (run initOnly int32 left).restsOn shape = [.own .initOnlyStore] := by decide
example : run initOnly int32 left (inInstance := true) = stored := by decide
example : (run initOnly int32 left (inType := true)).failed = [.initializer] := by decide
example : (run initOnlyStatic int32 left).failed = [.initializer] := by decide
example : run initOnlyStatic int32 left (inType := true) = stored := by decide
example : (run initOnlyStatic int32 left (inInstance := true)).failed = [.initializer] := by decide

-- An overlapped object reference, and access: unverifiable.
example : (run { plain with overlappedObjectRef := true } int32 left).failed = [.notOverlapped] := by
  decide
example : (run { plain with accessible := false } int32 left).failed = [.accessible] := by decide
example : (run { plain with overlapsAccessible := false } int32 left).failed = [.accessible] := by
  decide
example : (run { plain with accessible := false } int32 left).verdict? = some .unverifiable := by
  decide

-- The depth of the stack: one item is too few, two are enough. The one item is still the value.
example : (@rule program .working .fieldRef (some plain) false false true true ⟨[int32]⟩
    noFirst noFirst pair).run.failed = [.valueInitialized, .stack] := by decide
example : (@rule program .working .fieldRef (some plain) false false true true ⟨[]⟩
    noFirst noFirst noFirst).run.failed = [.stack] := by decide
example : (@rule program .working .fieldRef (some plain) false false false false ⟨[int32, left]⟩
    pair pair pair).run = .ok (.fallThrough ⟨[]⟩) := by decide

-- An uninitialized this (F-159): accepted as the obj of an instance field, and unverifiable as the
-- obj of a static field and as the value.
example : run plain int32 left (objUninit := true) = stored := by decide
example : (run { plain with isStatic := true } int32 left (objUninit := true)).failed
    = [.objInitialized] := by decide
example : (run { plain with isStatic := true } int32 left (objUninit := true)).verdict?
    = some .unverifiable := by decide
example : (run { plain with type := left } left left (valueUninit := true)).failed
    = [.valueInitialized] := by decide
example : (run { plain with type := left } left left (valueUninit := true)).verdict?
    = some .unverifiable := by decide

-- An obj that is neither an object nor an address, and one of an unrelated class: invalid.
example : (run { plain with owner := value } int32 value).failed = [.objKind] := by decide
example : (run { plain with owner := value } int32 value).verdict? = some .invalid := by decide
example : (run { plain with owner := .param 0 } int32 (.param 0)).failed = [.objKind] := by decide
example : (run plain int32 right).failed = [.suits, .has] := by decide
example : (run plain int32 (.byref right)).failed = [.suits, .has] := by decide
example : (run { plain with owner := value } int32 .null pair apartValue).failed
    = [.suits, .has] := by decide
example : (run plain int32 right).verdict? = some .invalid := by decide
example : (run { plain with owner := value } int32 (.boxed value) pair apartValue).verdict? = some .invalid := by
  decide

/-- A boxed generic parameter 2, constrained to the class `left`, that declares the field. -/
def boxedParameter : Result Clause (Succ Ty) :=
  (@rule generic .working .fieldRef (some plain) false false false false
    ⟨[int32, .boxed (.param 2)]⟩ pair pair pair).run

-- It is verifier-assignable-to the class, and not compatible-with it (F-152).
example : boxedParameter.failed = [.suits] := by decide

-- A native int as obj: unverifiable.
example : (run plain int32 nativeInt pair
    (apart LoadsStores.Examples.native_not_left)).failed = [.notNative, .has] := by decide
example : (run plain int32 nativeInt pair
    (apart LoadsStores.Examples.native_not_left)).verdict? = some .unverifiable := by decide

-- A static field (F-153).
example : run { plain with isStatic := true } int32 left = stored := by decide
example : (run { plain with isStatic := true, owner := root } int32 left).failed = [.has] := by
  decide
example : run { plain with isStatic := true } int32 .null = stored := by decide

-- A value that does not suit (F-160): invalid.
example : (run { plain with type := left } right left).failed = [.correct, .verifiable] := by decide
example : (run { plain with type := left } right left).verdict? = some .invalid := by decide
example : (run plain (.controlled int32) left (e := apart (controlled_not_int32 _))).verdict?
    = some .invalid := by decide

-- A managed pointer to a field that may hold one (F-158), and a native int to it: correct, and
-- unverifiable. A native int has no such permission for a field of a class, nor has a managed
-- pointer to another type for a field of managed pointer type.
example : (run { plain with type := .byref int32 } (.byref int64) left
    (e := apart (LoadsStores.Examples.byref_not_byref (by decide)))).failed
    = [.correct, .verifiable] := by decide
example : run { plain with type := .byref int32 } (.byref int32) left = stored := by decide
example : (run { plain with type := .byref int32 } nativeInt left
    (e := apart (LoadsStores.Examples.native_not_byref _))).failed = [.verifiable] := by decide
example : (run { plain with type := .byref int32 } nativeInt left
    (e := apart (LoadsStores.Examples.native_not_byref _))).verdict? = some .unverifiable := by decide
example : (run { plain with type := left } nativeInt left
    (e := apart LoadsStores.Examples.native_not_left)).failed = [.correct, .verifiable] := by decide

end Examples

end Codicil.Stfld
