import Codicil.Types.Types

/-!
# The functions on types of §I.8.7

The definitions that §I.8.7 gives "used in defining assignment compatibility": the
underlying, reduced, verification and intermediate types, the direct base class, the
interfaces directly implemented, and the reference types.

Each is written twice: as a relation that reads like the standard's text (`Underlying`,
`Reduced`, …), and as a function that computes (`underlying`, `reduced`, …), with a
theorem `…_iff` that the two agree. The verification and intermediate types take a
`Reading`, because findings F-032 and F-011 bear on them.

The base draft is author 2's. Changed from it, for the working choices:

* the verification type of a controlled-mutability managed pointer is itself (finding
  F-032); author 2's reading is `Reading.controlledAsOrdinary`;
* the verification type of an unmanaged pointer is native int (the library's finding
  F-011, in `Codicil/Families/Ldind.lean`); the reading of both authors is
  `Reading.unmanagedAsOwnType`, and a third, in which only the intermediate type is
  native int, is `Reading.unmanagedNativeAtIntermediate`;
* the verification type of a managed pointer to an unmanaged pointer type is native
  int&, by a decision of the maintainer of 2026-12-21 on the working choice of F-011;
  under the two other readings of F-011 it is the pointer type itself;
* a boxed type whose content is not a value type has no base class (finding F-033).

The augments document amends §I.8.7 under "Function Pointer Type Identity" and "Ref
Fields". Neither bears on these functions: the first is about which part of a calling
convention belongs to a function pointer type, the second about where the byref
constraint is defined. Both are cited with the model of types.

The examples at the end are checked by Lean's kernel. They show what the definitions
compute, not that they read the standard correctly.
-/

namespace Codicil.Types

open Codicil

/-! ## Underlying type -/

/-- "The underlying type of a type T is the following:
1. If T is an enumeration type, then its underlying type is the underlying type
   declared in the enumeration's definition.
2. Otherwise, the underlying type is itself." (§I.8.7, Definitions) -/
def Underlying (t u : Ty) : Prop :=
  match t with
  | .boolEnum _ => u = .boolean
  | .charEnum _ => u = .character
  | .enumeration _ w s => u = .integer w s
  | _ => u = t

def underlying (t : Ty) : Ty :=
  match t with
  | .boolEnum _ => .boolean
  | .charEnum _ => .character
  | .enumeration _ w s => .integer w s
  | _ => t

theorem underlying_iff (t u : Ty) : Underlying t u ↔ u = underlying t := by
  cases t <;> rfl

/-! ## Reduced type -/

/-- "The reduced type of a type T is the following:
1. If the underlying type of T is: a. int8, or unsigned int8, then its reduced type is
   int8. […] e. native int, or unsigned native int, then its reduced type is native int.
2. Otherwise, the reduced type is itself." (§I.8.7, Definitions)

"Itself" in rule 2 is the underlying type of T (finding F-037), so that an
enumeration over `bool` or `char` reduces to `bool` or `char`. -/
def Reduced (t u : Ty) : Prop :=
  ∃ v, Underlying t v ∧ match v with
    | .integer w _ => u = .integer w false
    | _ => u = v

def reduced (t : Ty) : Ty :=
  match underlying t with
  | .integer w _ => .integer w false
  | v => v

theorem reduced_iff (t u : Ty) : Reduced t u ↔ u = reduced t := by
  simp only [Reduced, underlying_iff, exists_eq_left]
  cases t <;> rfl

/-! ## Verification type -/

/-- The table that rules 1 and 2 of the verification type share: "a. int8 or bool,
then … int8. b. int16 or character, then … int16. c. int32 … d. int64 … e. native
int". It is applied to a reduced type, so the integer types here are signed. -/
def Scalar (t u : Ty) : Prop :=
  match t with
  | .boolean => u = .integer .w8 false
  | .character => u = .integer .w16 false
  | .integer w _ => u = .integer w false
  | _ => u = t

def scalar (t : Ty) : Ty :=
  match t with
  | .boolean => .integer .w8 false
  | .character => .integer .w16 false
  | .integer w _ => .integer w false
  | _ => t

theorem scalar_iff (t u : Ty) : Scalar t u ↔ u = scalar t := by
  cases t <;> rfl

/-- What a managed pointer to `s` points to in its verification type, under a reading.
Rule 2 of the verification type gives it from the reduced type of `s`, with the table
that rule 1 uses. The case of an unmanaged pointer type follows a decision of the
maintainer on the working choice of finding F-011; the comment on `Verification` gives
the reason. -/
def Pointee (rd : Reading) (s u : Ty) : Prop :=
  match s with
  | .unmanaged _ =>
    if rd.unmanaged = .atVerification then u = .integer .native false else u = s
  | _ => ∃ r, Reduced s r ∧ Scalar r u

/-- The executable form of `Pointee`. -/
def pointee (rd : Reading) (s : Ty) : Ty :=
  match s, rd.unmanaged with
  | .unmanaged _, .atVerification => .integer .native false
  | s, _ => scalar (reduced s)

theorem pointee_iff (rd : Reading) (s u : Ty) : Pointee rd s u ↔ u = pointee rd s := by
  obtain ⟨a, c, d⟩ := rd
  cases d <;> cases s <;> simp [Pointee, reduced_iff, scalar_iff, pointee] <;> rfl

/-- "The verification type (§III.1.8.1.2.1) of a type T is the following:
1. If the reduced type of T is: a. int8 or bool, then its verification type is int8.
   […] e. native int, then its verification type is native int.
2. If T is a managed pointer type S& and the reduced type of S is: a. int8 or bool,
   then its verification type is int8&. […] e. native int, then its verification type
   is native int&.
3. Otherwise, the verification type is itself." (§I.8.7, Definitions)

Three further cases depend on the reading in force.

* A controlled-mutability managed pointer: under the working choice of finding F-032
  rule 2 is for ordinary managed pointers only, so by rule 3 the verification type is
  the pointer itself. Under `Reading.controlledAsOrdinary` its element is reduced as
  rule 2 says, and the pointer stays controlled.
* An unmanaged pointer type (the library's finding F-011, in
  `Codicil/Families/Ldind.lean`). §I.12.1.1.1, last paragraph: "The metadata allows
  unmanaged pointers to be represented in a strongly typed manner, but these types are
  translated into type native unsigned int for use by the VES." §III.1.1 lists among
  the basic CLI types "Pointer types ( native unsigned int and &) without distinction
  as to the type pointed to", and §III.1.1.5.1 says that marking locations that hold
  unmanaged pointers as unsigned integers "is, in fact, how they are treated by the
  CLI", and that unmanaged pointers "can be used in any way that an integer can be
  used". §I.12.3.2.1 lists what the evaluation stack holds, and names no unmanaged
  pointer type other than the transient pointer, which the augments document deletes.
  The verification type of native unsigned int is native int, by rule 1. Under the
  working choice that is the verification type of an unmanaged pointer type. The
  standard does not say whether the translation happens at the verification type or
  only at the intermediate type: under `Reading.unmanagedNativeAtIntermediate` the
  pointer type is its own verification type, by rule 3, and only its intermediate type
  is native int; under `Reading.unmanagedAsOwnType` it is its own verification and
  intermediate type.
* A managed pointer to an unmanaged pointer type, `T*&`. This case follows a decision
  of the maintainer of 2026-12-21 on the working choice of F-011: the verification type
  is native int&. §I.12.1.1.1 translates an unmanaged pointer type into native unsigned
  int "for use by the VES". Rule 1 gives native unsigned int the verification type
  native int, and rule 2 gives native int& for a managed pointer whose element has the
  reduced type native int. So the translation is applied to the element of a managed
  pointer as it is to the type alone. The letter of rule 2 does not give this. An
  unmanaged pointer type is its own reduced type, and is not on the list of rule 2, so
  without the decision rule 3 leaves `T*&` as it is. That is its verification type under
  the two other readings of F-011, which take an unmanaged pointer type to be its own
  verification type. The decision is on the verification type only: the reduced type of
  an unmanaged pointer type is still itself, so an array of them is not affected. A
  controlled-mutability pointer to an unmanaged pointer type is its own verification
  type under the working choice of F-032; under `Reading.controlledAsOrdinary` its
  element is treated as that of an ordinary managed pointer. -/
def Verification (rd : Reading) (t u : Ty) : Prop :=
  match t with
  | .byref s => ∃ v, Pointee rd s v ∧ u = .byref v
  | .controlled s =>
    if rd.controlledAsManaged = true then ∃ v, Pointee rd s v ∧ u = .controlled v
    else u = .controlled s
  | .unmanaged s =>
    if rd.unmanaged = .atVerification then u = .integer .native false else u = .unmanaged s
  | _ => ∃ r, Reduced t r ∧ Scalar r u

/-- The executable form of the verification type, under a reading. -/
def verificationIn (rd : Reading) (t : Ty) : Ty :=
  match t, rd.controlledAsManaged, rd.unmanaged with
  | .byref s, _, _ => .byref (pointee rd s)
  | .controlled s, true, _ => .controlled (pointee rd s)
  | .controlled s, false, _ => .controlled s
  | .unmanaged _, _, .atVerification => .integer .native false
  | .unmanaged s, _, _ => .unmanaged s
  | t, _, _ => scalar (reduced t)

theorem verification_iff (rd : Reading) (t u : Ty) :
    Verification rd t u ↔ u = verificationIn rd t := by
  obtain ⟨a, c, d⟩ := rd
  cases c <;> cases d <;> cases t <;>
    simp [Verification, reduced_iff, scalar_iff, pointee_iff, verificationIn]

/-- The verification type under the working choices. -/
abbrev verification : Ty → Ty := verificationIn Reading.working

/-- Author 2's reading of the verification type (finding F-032): a
controlled-mutability pointer has its element reduced. -/
abbrev verificationControlledReduced : Ty → Ty := verificationIn Reading.controlledAsOrdinary

/-- A reading on the question of finding F-011 in which an unmanaged pointer type is
its own verification type (and only its intermediate type is native int, or, under
`Reading.unmanagedAsOwnType`, neither is). -/
abbrev verificationUnmanagedOwn : Ty → Ty := verificationIn Reading.unmanagedNativeAtIntermediate

/-- The verification type of a verification type is itself, under every reading. -/
theorem verification_fixed (rd : Reading) (t : Ty) :
    verificationIn rd (verificationIn rd t) = verificationIn rd t := by
  obtain ⟨a, c, d⟩ := rd
  cases c <;> cases d <;> cases t <;> first | rfl | (rename_i s; cases s <;> rfl)

/-! ## Intermediate type -/

/-- "The intermediate type of a type T is the following:
1. If the verification type of T is int8, int16, or int32, then its intermediate type
   is int32.
2. If the verification type of T is a floating-point type then its intermediate type
   is F (§III.1.1.1).
3. Otherwise, the intermediate type is the verification type of T." (§I.8.7,
Definitions)

The informative table of §III.1.8.1.2.1 gives float64 as the stack type of float32
and float64; the numbered definition gives F, which is followed (finding F-042). Under
`Reading.unmanagedNativeAtIntermediate` an unmanaged pointer type, which is then its
own verification type, has the intermediate type native int (finding F-011). -/
def Intermediate (rd : Reading) (t u : Ty) : Prop :=
  ∃ v, Verification rd t v ∧ match v with
    | .integer .w8 _ | .integer .w16 _ | .integer .w32 _ => u = .integer .w32 false
    | .f32 | .f64 | .floating => u = .floating
    | .unmanaged _ =>
      if rd.unmanaged = .atIntermediate then u = .integer .native false else u = v
    | _ => u = v

/-- The executable form of the intermediate type, under a reading. -/
def intermediateIn (rd : Reading) (t : Ty) : Ty :=
  match verificationIn rd t with
  | .integer .w8 _ | .integer .w16 _ | .integer .w32 _ => .integer .w32 false
  | .f32 | .f64 | .floating => .floating
  | .unmanaged s => if rd.unmanaged = .atIntermediate then .integer .native false else .unmanaged s
  | v => v

theorem intermediate_iff (rd : Reading) (t u : Ty) :
    Intermediate rd t u ↔ u = intermediateIn rd t := by
  simp only [Intermediate, verification_iff, exists_eq_left, intermediateIn]
  split <;> first | rfl | (split <;> simp_all)

/-- The intermediate type under the working choices. -/
abbrev intermediate : Ty → Ty := intermediateIn Reading.working

/-- A reading on the question of finding F-011: an unmanaged pointer type is its own
verification type, and only its intermediate type is native int. -/
abbrev intermediateUnmanagedAtIntermediate : Ty → Ty :=
  intermediateIn Reading.unmanagedNativeAtIntermediate

/-- The reading of both authors on the question of finding F-011: an unmanaged pointer
type is its own intermediate type. -/
abbrev intermediateUnmanagedOwn : Ty → Ty := intermediateIn Reading.unmanagedAsOwnType

/-! ## Direct base class -/

/-- "The direct base class of a type T is the following:
1. If T is an array type (zero-based single-dimensional, or general) then its direct
   base class is System.Array.
2. If T is an interface type, then its direct base class is System.Object.
3. If T is of the form N<{Xi ← Ti}>, and N is declared to extend a type U of the form
   M<{Yj ← Sj}>, then the direct base class of T is U with any occurrence of
   X1,...,Xn in S1,...,Sm replaced by the corresponding T1,...,Tn.
4. For any other form of type T, there is no direct base class." (§I.8.7,
Definitions)

The note after rule 4 says that "only System.Object itself, the unboxed form of a value
type, and generic parameters have no direct base class". An unboxed value type is
given none. The boxed form of a value type has the base that §I.8.9.10 gives it:
"Boxed value types shall inherit directly from System.ValueType unless they are
enumerations, in which case, they shall inherit from System.Enum" (finding F-045). A
boxed generic parameter has none. No other type has a boxed form, a typed reference
included, and `boxed` of such a type is given none (finding F-033, ruled). -/
def DirectBase (p : Program) (t : Ty) (u : Option Ty) : Prop :=
  match t with
  | .array .. => u = some (.named .classType p.arrayName .nil)
  | .named .iface _ _ => u = some (.named .classType p.objectName .nil)
  | .named .classType n a | .named .delegate n a => u = p.extendsAt n a
  | .boxed (.enumeration ..) | .boxed (.boolEnum _) | .boxed (.charEnum _) =>
    u = some (.named .classType p.enumName .nil)
  | .boxed v =>
    BoxableValue v ∧ u = some (.named .classType p.valueName .nil) ∨ ¬ BoxableValue v ∧ u = none
  | _ => u = none

def directBase (p : Program) (t : Ty) : Option Ty :=
  match t with
  | .array .. => some (.named .classType p.arrayName .nil)
  | .named .iface _ _ => some (.named .classType p.objectName .nil)
  | .named .classType n a | .named .delegate n a => p.extendsAt n a
  | .boxed (.enumeration ..) | .boxed (.boolEnum _) | .boxed (.charEnum _) =>
    some (.named .classType p.enumName .nil)
  | .boxed v => if boxableValue v then some (.named .classType p.valueName .nil) else none
  | _ => none

theorem directBase_iff (p : Program) (t : Ty) (u : Option Ty) :
    DirectBase p t u ↔ u = directBase p t := by
  cases t with
  | named k n a => cases k <;> rfl
  | boxed v =>
    cases v <;> simp [DirectBase, directBase, BoxableValue, boxableValue, ValueType, valueType] <;>
      (try (rename_i k _ _; cases k <;> simp))
  | _ => rfl

/-! ## Interfaces directly implemented -/

/-- "The interfaces directly implemented by a type T are the following:
1. If T is of the form N<{Xi ← Ti}> and is declared to implement (or require
   implementation of, if N is an interface) interfaces U1,…,Um of the form
   Mj<{Yj,k ← Sj.k}>, then the interfaces directly implemented by T are U1, …,Um with
   any occurrence of Xi in Sj,k replaced by the corresponding Ti.
2. For any other form of type T, there are no directly implemented interfaces."
(§I.8.7, Definitions)

An enumeration has none: enums "shall not implement any interfaces" (§II.14.3). -/
def Interfaces (p : Program) (t : Ty) (u : List Ty) : Prop :=
  match t with
  | .named .. | .integer .. | .boolean | .character | .typedref | .f32 | .f64 => u = p.implementsAt t
  | _ => u = []

def interfaces (p : Program) (t : Ty) : List Ty :=
  match t with
  | .named .. | .integer .. | .boolean | .character | .typedref | .f32 | .f64 => p.implementsAt t
  | _ => []

theorem interfaces_iff (p : Program) (t : Ty) (u : List Ty) :
    Interfaces p t u ↔ u = interfaces p t := by
  cases t <;> rfl

/-! ## Reference types -/

/-- "A type T is a reference type if and only if one of the following holds.
1. T is a possibly-instantiated object, delegate or interface of the form N<T1,…,Tn>
   (n ≥ 0)
2. T is an array type" (§I.8.7, Definitions)

Pointer types, boxed types, generic parameters and the null type are not reference
types in this sense (finding F-036). -/
def Reference : Ty → Prop
  | .named k _ _ => k ≠ .value
  | .array .. => True
  | _ => False

def reference : Ty → Bool
  | .named k _ _ => decide (k ≠ .value)
  | .array .. => true
  | _ => false

theorem reference_iff (t : Ty) : Reference t ↔ reference t = true := by
  cases t <;> simp [Reference, reference]

/-! ## Examples -/

section Examples

-- An enumeration over `bool` reduces to `bool` (F-037), and its verification type is int8.
example : reduced (.boolEnum 0) = .boolean := by decide
example : verification (.boolEnum 0) = .integer .w8 false := by decide
example : verification (.byref (.boolEnum 0)) = .byref (.integer .w8 false) := by decide
example : intermediate .f32 = .floating := by decide
example : intermediate (.integer .native true) = .integer .native false := by decide

-- Finding F-032: a controlled-mutability pointer to unsigned int32 is its own
-- verification type under the working choice; author 2's reading reduces its element.
example : verification (.controlled (.integer .w32 true)) = .controlled (.integer .w32 true) := by
  decide
example : verificationControlledReduced (.controlled (.integer .w32 true))
    = .controlled (.integer .w32 false) := by decide

-- Finding F-011: an unmanaged pointer is native int on the stack under the working
-- choice, and its own type under the reading of both authors. A managed pointer to one has
-- the verification type native int& under the working choice, by the maintainer's decision
-- of 2026-12-21. An array of unmanaged pointers is not affected.
example : verification (.array .vector (.unmanaged (.integer .w32 false)))
    = .array .vector (.unmanaged (.integer .w32 false)) := by decide
example : reduced (.unmanaged (.integer .w32 false)) = .unmanaged (.integer .w32 false) := by decide
example : verification (.unmanaged (.integer .w32 false)) = .integer .native false := by decide
example : verification (.byref (.unmanaged (.integer .w32 false))) = .byref (.integer .native false) := by
  decide
example : verificationUnmanagedOwn (.byref (.unmanaged (.integer .w32 false)))
    = .byref (.unmanaged (.integer .w32 false)) := by decide
example : verificationControlledReduced (.controlled (.unmanaged (.integer .w32 false)))
    = .controlled (.integer .native false) := by decide
example : verification (.controlled (.unmanaged (.integer .w32 false)))
    = .controlled (.unmanaged (.integer .w32 false)) := by decide
example : intermediate (.unmanaged (.integer .w32 false)) = .integer .native false := by decide
example : verificationUnmanagedOwn (.unmanaged (.integer .w32 false))
    = .unmanaged (.integer .w32 false) := by decide
example : intermediateUnmanagedAtIntermediate (.unmanaged (.integer .w32 false))
    = .integer .native false := by decide
example : intermediateUnmanagedOwn (.unmanaged (.integer .w32 false))
    = .unmanaged (.integer .w32 false) := by decide

end Examples

/-! ## Sources -/

/-- What the functions of §I.8.7 rest on. The augments document amends §I.8.7 under
"Function Pointer Type Identity" and "Ref Fields"; neither bears on these functions
(the first is about which part of a calling convention belongs to a function pointer
type, the second about where the byref constraint is defined), and both are cited with
the model of types in `typesStated`. -/
def functionsStated : List (Stated FindingId) :=
  [ { declarations := [ "Codicil.Types.Underlying", "Codicil.Types.underlying", "Codicil.Types.underlying_iff" ]
      defines := "the underlying type of a type"
      cites :=
        [ .standard .I [8, 7] "Definitions, \"The underlying type of a type T\", rules 1-2"
        , .standard .II [14, 3] "paragraph 1 (the underlying integer types, bool and char among them)" ] }
  , { declarations := [ "Codicil.Types.Reduced", "Codicil.Types.reduced", "Codicil.Types.reduced_iff" ]
      defines := "the reduced type of a type"
      cites :=
        [ .standard .I [8, 7] "Definitions, \"The reduced type of a type T\", rules 1a-1e and 2, and the note after them"
        , .standard .I [8, 7] "Informative text, \"reduced types\" (\"The reduced types are a subset of the underlying types\")" ]
      findings := [ .reducedItself ] }
  , { declarations := [ "Codicil.Types.Pointee", "Codicil.Types.pointee", "Codicil.Types.pointee_iff" ]
      defines := "what a managed pointer points to in its verification type, under each reading; for an unmanaged pointer type it is native int under the working choice of finding F-011, by a decision of the maintainer of 2026-12-21"
      cites :=
        [ .standard .I [8, 7] "Definitions, \"The verification type (§III.1.8.1.2.1) of a type T\", rules 1a-1e, 2a-2e and 3"
        , .standard .I [12, 1, 1, 1] "last paragraph (\"these types are translated into type native unsigned int for use by the VES\")" ]
      findings := [ .reducedItself ]
      elsewhere := [11]
      authorship := .afterDecision }
  , { declarations := [ "Codicil.Types.Verification", "Codicil.Types.verificationIn", "Codicil.Types.verification_iff", "Codicil.Types.Scalar", "Codicil.Types.scalar", "Codicil.Types.scalar_iff", "Codicil.Types.verification", "Codicil.Types.verificationControlledReduced", "Codicil.Types.verificationUnmanagedOwn", "Codicil.Types.verification_fixed" ]
      defines := "the verification type of a type, under each reading"
      cites :=
        [ .standard .I [8, 7] "Definitions, \"The verification type (§III.1.8.1.2.1) of a type T\", rules 1a-1e, 2a-2e and 3, and the note after them"
        , .standard .III [1, 8, 1, 2, 1] "the informative table, columns \"Verification Type\" and \"Managed Pointer to Type\""
        , .standard .III [1, 8, 1, 2, 2] "paragraph 1 (\"Unlike ordinary managed pointer types\")"
        , .standard .I [12, 1, 1, 1] "last paragraph (\"these types are translated into type native unsigned int for use by the VES\")"
        , .standard .III [1, 1] "paragraph 1, the list of basic CLI types (\"Pointer types ( native unsigned int and &)\")"
        , .standard .III [1, 1, 5, 1] "paragraphs 1-2 (unmanaged pointers \"can be used in any way that an integer can be used\")"
        , .standard .I [12, 3, 2, 1] "paragraph 3 (what the evaluation stack holds)"
        , .augment "Transient pointers" "Transient pointers" .I [12, 3, 2, 1] ]
      findings := [ .reducedItself, .controlledPointers ]
      elsewhere := [11] }
  , { declarations := [ "Codicil.Types.Intermediate", "Codicil.Types.intermediateIn", "Codicil.Types.intermediate_iff", "Codicil.Types.intermediate", "Codicil.Types.intermediateUnmanagedAtIntermediate", "Codicil.Types.intermediateUnmanagedOwn" ]
      defines := "the intermediate type of a type, under each reading"
      cites :=
        [ .standard .I [8, 7] "Definitions, \"The intermediate type of a type T\", rules 1-3, and the note after them"
        , .standard .I [8, 7] "\"Treatment of floating-point types\", paragraph 1"
        , .standard .III [1, 8, 1, 2, 1] "the informative table, column \"Verification Type (in stack state)\""
        , .standard .I [12, 1, 1, 1] "last paragraph" ]
      findings := [ .floatStackType ]
      elsewhere := [11] }
  , { declarations := [ "Codicil.Types.DirectBase", "Codicil.Types.directBase", "Codicil.Types.directBase_iff" ]
      defines := "the direct base class of a type, and the base class of a boxed type"
      cites :=
        [ .standard .I [8, 7] "Definitions, \"The direct base class of a type T\", rules 1-4, and the note after them"
        , .standard .I [8, 9, 10] "paragraph 1 (\"Boxed value types shall inherit directly from System.ValueType unless they are enumerations\")"
        , .standard .I [8, 9, 7] "items 2 and 3"
        , .standard .I [8, 2, 4] "paragraph 1, sentence 1"
        , .standard .III [1, 8, 1, 2, 3] "rule 6" ]
      findings := [ .immediateBaseClass, .boxedForm ] }
  , { declarations := [ "Codicil.Types.Interfaces", "Codicil.Types.interfaces", "Codicil.Types.interfaces_iff" ]
      defines := "the interfaces directly implemented by a type"
      cites :=
        [ .standard .I [8, 7] "Definitions, \"The interfaces directly implemented by a type T\", rules 1-2"
        , .standard .II [14, 3] "the paragraph beginning \"Enums obey additional restrictions\" (\"they shall not implement any interfaces\")" ] }
  , { declarations := [ "Codicil.Types.Reference", "Codicil.Types.reference", "Codicil.Types.reference_iff" ]
      defines := "whether a type is a reference type"
      cites :=
        [ .standard .I [8, 7] "Definitions, \"A type T is a reference type if and only if\", rules 1-2, and the note after them" ]
      findings := [ .referenceTypes ] } ]

end Codicil.Types
