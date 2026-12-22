import Codicil.Family
import Codicil.State
import Codicil.Stack

/-!
# ldind.<type> — load value indirect onto the stack (§III.3.42)

Written by one reader before the two authors' drafts, and not shown to them. It
is compared with their drafts as a third reading.
-/

namespace Codicil.Ldind

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-- The type named by the suffix of an `ldind.<type>` instruction (§III.3.42,
format table). `ldind.u8` is an alias of `ldind.i8` and decodes to `i8`. -/
inductive IndType where
  | i1 | u1 | i2 | u2 | i4 | u4 | i8 | i | r4 | r8 | ref
  deriving DecidableEq, Repr

/-- What the rule reads from the definitions of types. Each field is a question
about a type that the shared definitions answer; nothing here says what the
answer is. -/
structure Reads (Ty : Type) where
  /-- For a managed pointer type `T&`, `T`. -/
  pointee : Ty → Option Ty
  /-- Is the type the stack type native int? -/
  isNativeInt : Ty → Bool
  /-- Is the type a generic parameter? -/
  isGenericParam : Ty → Bool
  /-- Is the type a reference type (§I.8.7)? -/
  isReference : Ty → Bool
  /-- The built-in type named by an `ldind` suffix other than `ref`. -/
  ofInd : IndType → Ty
  /-- The intermediate type of a type (§I.8.7). -/
  intermediate : Ty → Ty
  /-- The verification type of a type (§I.8.7). -/
  verification : Ty → Ty
  /-- `AssignableTo t u`: `t` is assignable-to `u` (§I.8.7.3). -/
  AssignableTo : Ty → Ty → Prop
  decAssignable : DecidableRel AssignableTo

attribute [instance] Reads.decAssignable

/-! ## Findings -/

inductive FindingId where
  | unmanagedPointer | addressKind | consistentUse
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .unmanagedPointer =>
    { number := 11
      kind := .ambiguous
      about :=
        [ std .III [3, 42] "Description, paragraph 1"
        , std .III [3, 62] "Description, paragraph 1"
        , std .I [12, 1, 1, 1] "last paragraph"
        , std .I [8, 7] "the definitions of reduced type and verification type"
        , std .I [8, 7, 2] "paragraph 3 (pointer-element-compatible-with)"
        , std .III [3, 44] "Verifiability, sentence 1"
        , std .III [1, 1] "paragraph 1, the list of basic CLI types (\"Pointer types ( native unsigned int and &)\")"
        , std .III [1, 1, 5, 1] "paragraphs 1-2 (unmanaged pointers \"can be used in any way that an integer can be used\")"
        , std .I [12, 3, 2, 1] "paragraph 3 (what the evaluation stack holds)"
        , .augment "Transient pointers" "Transient pointers" .I [12, 3, 2, 1]
        , std .III [1, 1, 5] "paragraph 1 and the sentence after its list (\"None of these operations is allowed in verifiable code.\")"
        , std .III [1, 8] "the paragraph beginning \"It is perfectly acceptable to generate correct CIL code that is not verifiable\"" ]
      summary := "The description of ldind gives addr as \"an unmanaged pointer, native int, \
        or managed pointer, &\", as if an unmanaged pointer and a native int were different \
        stack types. The description of stind gives it as \"an unmanaged pointer, type native \
        int, or managed pointer, type &\". §I.12.1.1.1 says of the unmanaged pointer types \
        of the metadata that \"these types are translated into type native unsigned int for \
        use by the VES\", and §I.8.7 gives native unsigned int the reduced type native int, \
        which is also its verification type."
      workingChoice := "An unmanaged pointer on the stack has type native int, as stind says and as \
        §I.12.1.1.1 and §I.8.7 together imply. ldind accepts as an address a managed pointer or \
        a native int. Native int is the verification type of an unmanaged pointer type, and \
        native int& is that of a managed pointer to one. The second of these follows a \
        decision of the maintainer of 2026-12-21 on this working choice. Its ground: \
        §I.12.1.1.1 translates an unmanaged pointer type into native unsigned int \"for use by \
        the VES\"; rule 1 of the verification type (§I.8.7) gives native unsigned int the \
        verification type native int; and rule 2 gives native int& for a managed pointer whose \
        element has the reduced type native int. The letter of rule 2 does not give it. That \
        rule is for \"a managed pointer type S&\" where the reduced type of S is one of the types \
        it lists, and int32* is not one of them, so without the decision rule 3 applies, \
        \"Otherwise, the verification type is itself\", and int32*& is its own verification type. \
        The decision does not touch the reduced type, and so not the element type of an array. \
        On the loads and stores: ldloca pushes a managed pointer to \"the verification type \
        (§I.8.7) of the local variable\" (§III.3.44), which for a local variable of type int32* \
        is native int&. That address may be stored to a local variable of type int32*& and to \
        one of type native int&. ldarga and starg behave alike. A consequence of the decision: \
        int32*& and int64*& have the same verification type, so a managed pointer to one \
        unmanaged pointer type is pointer-element-compatible-with (§I.8.7.2) a managed pointer \
        to any other (`unmanaged_byref_pointer`), and may be stored where the other is expected. \
        The unmanaged pointer types themselves are related in the same way under this choice \
        (`unmanaged_native_both`). The finding stays open for observation. Request OR-021 has \
        cases on the stores, and request OR-016 has one on arithmetic. What follows about the \
        other readings is said of a program in which no type is declared to implement, as an \
        interface, an unmanaged pointer type or a managed pointer to one. The library's type \
        of programs admits such a declaration, and no interface is such a type. There is one \
        exception besides: where a generic parameter X is constrained to an unmanaged pointer \
        type, or to a managed pointer to one, another reading may accept a store that this \
        choice rejects. An example: take X whose only constraint is \
        int32*, and a store of boxed X to a slot of type int32*. Under each other reading int32* \
        is its own verification type, and rule 8 of verifier-assignable-to takes boxed X to it. \
        Under this choice the slot has the verification type native int, and no rule takes \
        boxed X to that (`boxed_param_unmanaged_constraint`). Whether a program may declare \
        such a constraint is not settled; finding F-031 gives the passages of §II.9.11."
      alternatives :=
        [ { reading := "An unmanaged pointer is a stack type of its own, distinct from native int, and \
              ldind accepts an address of that type as correct CIL. This reading rests on the \
              letter of §I.8.7, whose rule 3 of the verification type, \"Otherwise, the \
              verification type is itself\", leaves an unmanaged pointer type as it is, and \
              on the punctuation of the description of ldind (§III.3.42). Against it are \
              §I.12.1.1.1, §III.1.1 and §III.1.1.5.1, which treat an unmanaged pointer as an \
              unsigned integer of native size, and §I.12.3.2.1, whose list of what the \
              evaluation stack holds names no unmanaged pointer type but the transient \
              pointer, which the augments document deletes. Its effect on arithmetic: under the working choice a value loaded \
              from a location of unmanaged pointer type is a native int, and adding an int32 or \
              a native int to it is verifiable (Table III.2). Under this reading a rule can \
              tell that the operand is a pointer, and §III.1.1.5 says of adding an integer to a \
              pointer that \"None of these operations is allowed in verifiable code\"; §III.1.8 \
              names \"the pointer arithmetic versions of add\" among the uses that are not \
              verifiable. So this reading makes unverifiable an add that the working choice \
              accepts. The rules for add and sub state the condition, for an operand whose type \
              is an unmanaged pointer type: the clauses `add.addresses` and `sub.addresses`, \
              under finding F-123. Its effect on the loads \
              and stores (`Reading.unmanagedAsOwnType`): ldarg of an int32* argument pushes \
              int32*, and ldarga and ldloca of an int32* slot push int32*&. The store of a \
              native int to a slot of type int32*, which the working choice accepts, is \
              rejected, and so is the store of an int32*& that ldloca pushed to a slot of type \
              native int&. The store of that address to a slot of type int32*& is accepted, as \
              under the working choice. A managed pointer to one unmanaged pointer type may not \
              be stored as a managed pointer to another. So the reading rejects some stores that \
              the working choice accepts. It accepts none that the working choice rejects, in a \
              program of the kind that the working choice above names and with the exception \
              given there (`verifier_working_of_other` and `pushed_alike`)."
            effect := .rejectsMore }
        , { reading := "An unmanaged pointer type is its own verification type, by rule 3 of the \
              definition in §I.8.7, and only its intermediate type is native int \
              (`Reading.unmanagedNativeAtIntermediate`). ldarg of an int32* argument then \
              pushes native int, as under the working choice, and a native int may be stored to \
              an int32* slot. ldarga and ldloca of an int32* slot push int32*& and not native \
              int&. The store of that address to a slot of type int32*& is accepted, as under \
              the working choice, and its store to a slot of type native int&, which the working \
              choice accepts, is rejected. A managed pointer to one unmanaged pointer type may \
              not be stored as a managed pointer to another. So this reading too rejects some \
              stores that the working choice accepts. It accepts none that the working choice \
              rejects, in a program of the same kind and with the same exception \
              (`verifier_working_of_other` and `pushed_alike`)."
            effect := .rejectsMore } ] }
  | .addressKind =>
    { number := 22
      kind := .ambiguous
      about :=
        [ std .III [3, 42] "Description, paragraph 1"
        , std .III [1, 8] "paragraph 5" ]
      summary := "The Description of ldind says what addr is. It is not a Correctness \
        paragraph, and the standard does not say whether an addr of another type, such as an \
        object reference, makes the instruction invalid or only unverifiable."
      workingChoice := "An addr that is neither a managed pointer nor a native int makes the \
        instruction invalid: the Description names the types, among those tracked by the CLI, \
        that the operand must have."
      convention := some .C1
      alternatives :=
        [ { reading := "Only the Correctness paragraph states conditions of validity. An addr \
              of another type makes the instruction unverifiable, by the Verifiability \
              paragraph, and not invalid."
            effect := .verdictOnly } ] }
  | .consistentUse =>
    { number := 27
      kind := .ambiguous
      about :=
        [ std .III [3, 42] "Correctness, sentence 1"
        , std .III [3, 42] "Verifiability, paragraph 2"
        , std .III [1, 8] "paragraph 5" ]
      summary := "The Correctness paragraph of ldind asks that the instruction be used \"in a \
        manner consistent with the type of the pointer\". It does not say at which level of \
        type that is stated, or by what relation. The Verifiability paragraph names a \
        relation, assignable-to, but for verification only."
      workingChoice := "A pointer to a type that is not assignable-to the type the instruction \
        names makes ldind unverifiable. The requirement of the Correctness paragraph has no \
        clause of its own, so such an ldind is reported as unverifiable even where another \
        reading would call it invalid."
      convention := some .C1
      alternatives :=
        [ { reading := "The Correctness sentence is a condition of validity, over a relation \
              on types that the standard does not name, and which holds at least wherever \
              the type pointed to is assignable-to the type the instruction names: an ldind \
              through a pointer whose type fails it is invalid."
            effect := .verdictOnly }
        , { reading := "The Correctness sentence is a condition of validity, over a relation \
              narrower than assignable-to: for example, the type pointed to must be the type \
              the instruction names. An ldind through a pointer to a type that is \
              assignable-to the type the instruction names, without being consistent with it \
              in that sense, is then invalid, where the working choice accepts it. Against \
              this reading, §III.1.8 says that verification tests the requirements for \
              correct CIL as well, and the Verifiability paragraph of ldind tests only \
              assignable-to."
            effect := .rejectsMore } ] }

instance : Findings FindingId where
  info := FindingId.info
  all := [.unmanagedPointer, .addressKind, .consistentUse]

/-! ## Clauses -/

inductive Clause where
  | stack | address | managed | refNotGeneric | refReference | assignable | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo FindingId
  | .stack =>
    { kind := requires invalid
      text := "the stack holds at least one item, addr"
      sources :=
        [ .text (std .III [3, 42] "Stack Transition")
        , .text (std .III [1, 8] "paragraph 5 (\"Correct CIL generation always requires \
            guaranteeing that the top items on the stack correspond to the types shown in the \
            stack transition diagram.\")") ] }
  | .address =>
    { kind := requires invalid
      text := "addr is a managed pointer or a native int"
      sources :=
        [ .text (std .III [3, 42] "Description, paragraph 1")
        , .finding .unmanagedPointer
        , .finding .addressKind ] }
  | .managed =>
    { kind := requires unverifiable
      text := "addr is a managed pointer, T&"
      sources := [.text (std .III [3, 42] "Verifiability, both paragraphs")] }
  | .refNotGeneric =>
    { kind := requires invalid
      text := "for ldind.ref, T is not a generic parameter"
      sources := [.text (std .III [3, 42] "Correctness, sentence 2")] }
  | .refReference =>
    { kind := requires unverifiable
      text := "for ldind.ref, T is a reference type"
      sources := [.text (std .III [3, 42] "Verifiability, paragraph 1")] }
  | .assignable =>
    { kind := requires unverifiable
      text := "for the other variants, T is assignable-to the type named by the instruction"
      sources :=
        [ .text (std .III [3, 42] "Verifiability, paragraph 2")
        , .text (std .III [3, 42] "Correctness, sentence 1")
        , .finding .consistentUse ]
      leftOut := some "The Correctness paragraph of §III.3.42 asks that ldind be used \"in a \
        manner consistent with the type of the pointer\". No clause states that as a \
        condition of validity: the standard gives no relation in which to state it, and the \
        finding this clause cites records the question. The Description also asks that the \
        address be aligned for the type; the state these rules read records no alignment, so \
        no clause states that either." }
  | .result =>
    { kind := defines
      text := "addr is popped; ldind.ref pushes the verification type of T, and the other \
               variants push the intermediate type of the type named by the instruction"
      sources :=
        [ .text (std .III [3, 42] "Stack Transition")
        , .text (std .III [3, 42] "Verifiability, both paragraphs") ] }

instance : Clauses Clause FindingId where
  info := Clause.info
  all := [.stack, .address, .managed, .refNotGeneric, .refReference, .assignable, .result]

/-! ## The rule -/

/-- `IsAddress R addr`: addr is a managed pointer or a native int. -/
def IsAddress {Ty : Type} (R : Reads Ty) (addr : Ty) : Prop :=
  (∃ t, R.pointee addr = some t) ∨ R.isNativeInt addr = true

/-- The executable form of `IsAddress`. -/
def isAddress {Ty : Type} (R : Reads Ty) (addr : Ty) : Bool :=
  (R.pointee addr).isSome || R.isNativeInt addr

theorem isAddress_iff {Ty : Type} (R : Reads Ty) (addr : Ty) :
    isAddress R addr = true ↔ IsAddress R addr := by
  unfold isAddress IsAddress
  cases h : R.pointee addr <;> simp

instance {Ty : Type} (R : Reads Ty) (addr : Ty) : Decidable (IsAddress R addr) :=
  decidable_of_iff _ (isAddress_iff R addr)

/-- `Pushes R type t result`: `ldind.<type>`, through a pointer to `t`, pushes a
value of type `result`. -/
inductive Pushes {Ty : Type} (R : Reads Ty) : IndType → Ty → Ty → Prop
  /-- `ldind.ref` pushes the verification type of `t`. -/
  | ref (t : Ty) : Pushes R .ref t (R.verification t)
  /-- The other variants push the intermediate type of the type the instruction
  names, whatever `t` is. -/
  | named (type : IndType) (t : Ty) : type ≠ .ref → Pushes R type t (R.intermediate (R.ofInd type))

/-- The executable form of `Pushes`. -/
def pushed {Ty : Type} (R : Reads Ty) (type : IndType) (t : Ty) : Ty :=
  match type with
  | .ref => R.verification t
  | ty => R.intermediate (R.ofInd ty)

theorem pushed_iff {Ty : Type} (R : Reads Ty) (type : IndType) (t result : Ty) :
    pushed R type t = result ↔ Pushes R type t result := by
  constructor
  · rintro rfl
    cases type <;> first | exact .ref t | exact .named _ t (by decide)
  · intro h
    cases h with
    | ref => rfl
    | named type t hne => cases type <;> first | rfl | exact absurd rfl hne

def shape : Shape Clause :=
  .bind .stack <|
  .test .address <|
  .bind .managed <|
  .test .refNotGeneric <|
  .test .refReference <|
  .test .assignable <|
  .done .result

def rule {Ty : Type} (R : Reads Ty) (type : IndType) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .bind Clause.stack (top1 s.stack) fun (addr, rest) =>
  .test Clause.address (IsAddress R addr) <|
  .bind Clause.managed (R.pointee addr) fun t =>
  .test Clause.refNotGeneric (type = .ref → R.isGenericParam t = false) <|
  .test Clause.refReference (type = .ref → R.isReference t = true) <|
  .test Clause.assignable (type ≠ .ref → R.AssignableTo t (R.ofInd type)) <|
  .done Clause.result (.fallThrough (s.withStack (pushed R type t :: rest)))

def family : Family Clause where
  name := "ldind"
  forms :=
    [ "ldind.i1", "ldind.u1", "ldind.i2", "ldind.u2", "ldind.i4", "ldind.u4"
    , "ldind.i8", "ldind.u8", "ldind.i", "ldind.r4", "ldind.r8", "ldind.ref" ]
  parameters := "the type named by the instruction"
  describedIn := std .III [3, 42] "whole section"
  shape := shape
  authorship := .thirdDraft

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited : family.findingsCited = true := by decide
theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

/-- One validity clause of this rule needs a verifiability clause. The condition
that T is not a generic parameter is about T, the type addr points to. T exists
only when addr is a managed pointer; for a native int address there is no T to
test. So when addr is a native int the instruction is reported as unverifiable,
and this condition is not checked. -/
theorem crossVerdict : shape.crossVerdict = [(.refNotGeneric, .managed)] := by decide

/-! ## Examples

These run the checker on a toy type system, and Lean's kernel checks each by
evaluation. A passing example shows only that the checker agrees with what its
author expected. -/

namespace Examples

inductive Toy where
  | int32 | int64 | nativeInt | float | object | string | param
  | byref (pointee : Toy)
  deriving DecidableEq, Repr

def R : Reads Toy where
  pointee
    | .byref t => some t
    | _ => none
  isNativeInt t := t == .nativeInt
  isGenericParam t := t == .param
  isReference t := t == .object || t == .string
  ofInd
    | .i8 => .int64
    | .i => .nativeInt
    | .r4 | .r8 => .float
    | .ref => .object
    | _ => .int32
  intermediate := id
  verification := id
  AssignableTo t u := t = u
  decAssignable := fun t u => inferInstanceAs (Decidable (t = u))

def run (type : IndType) (stack : List Toy) : Result Clause (Succ Toy) :=
  (rule R type ⟨stack⟩).run

example : run .i4 [.byref .int32] = .ok (.fallThrough ⟨[.int32]⟩) := by decide
example : run .ref [.byref .string, .int32] = .ok (.fallThrough ⟨[.string, .int32]⟩) := by
  decide

-- A native int address is correct CIL but not verifiable.
example : (run .i4 [.nativeInt]).failed = [.managed] := by decide
example : (run .i4 [.nativeInt]).verdict? = some .unverifiable := by decide

-- An object reference is not an address at all, and so not a managed pointer either.
example : (run .i4 [.object]).failed = [.address, .managed] := by decide
example : (run .i4 [.object]).verdict? = some .invalid := by decide

-- ldind.ref through a pointer to a generic parameter: invalid, and not a reference type.
example : (run .ref [.byref .param]).failed = [.refNotGeneric, .refReference] := by decide
example : (run .ref [.byref .param]).verdict? = some .invalid := by decide

-- ldind.i4 through a pointer to an int64: the pointed-to type is not assignable-to int32.
example : (run .i4 [.byref .int64]).failed = [.assignable] := by decide

example : (run .i4 []).failed = [.stack] := by decide

-- The rejection of an object reference rests on two findings; the rejection of a
-- native int address rests on the text alone.
example : (run .i4 [.object]).restsOn shape = [.unmanagedPointer, .addressKind] := by decide
example : (run .i4 [.nativeInt]).restsOn shape = [] := by decide

-- An accepted load rests on the finding about "consistent with the type of the
-- pointer": under one of its readings that relation is narrower than assignable-to.
-- It also rests on the finding about unmanaged pointers, which the clause on the kind
-- of address cites. What an acceptance rests on is computed clause by clause: each
-- other reading of that finding rejects some code that the working choice accepts
-- (such as arithmetic on an unmanaged pointer, under the first), though not this load.
example : (run .i4 [.byref .int32]).restsOn shape = [.unmanagedPointer, .consistentUse] := by
  decide

end Examples

end Codicil.Ldind
