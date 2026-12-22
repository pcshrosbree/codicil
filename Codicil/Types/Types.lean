import Codicil.Types.Findings

/-!
# Types, and what a program declares

The types that the verification rules of ECMA-335 speak of: the types of §I.8.7,
and the types that §III.1.8.1.2 adds, which occur only on the evaluation stack
(boxed types, controlled-mutability managed pointers and the null type). The model
has as much structure as the functions of §I.8.7, the relations of §I.8.7.1 to
§I.8.7.3 and §III.1.8.1.2.3, and the merge of §III.1.8.1.3 need, and no more.

What a program declares is input. `Program` gives, for each declared name, the type
it extends and the interfaces it implements, the variance of its generic parameters,
and the constraints on each generic parameter. No program's types are built into the
model.

The text is reconciled from the drafts of two authors, who worked from the
standard without seeing each other's draft. It follows author 2's draft. Where the
standard can be read in more than one way, the reading in force is chosen by a
`Reading` (below), and the findings in `Codicil/Types/Findings.lean` record each
question.

What is left out:

* Custom modifiers (`modopt`, `modreq`, `pinned`): §I.8.7, "For the purpose of type
  compatibility", item iii, says that they are ignored.
* Array bounds: "array types are only distinguished by the type of their elements and
  their rank" (§I.8.9.1), and a vector is distinct from a general array of rank 1.
* Whether a type may occur where it is used (a byref nested in a byref, a pointer to a
  byref, a field of byref-like type, and the like). The augments document, "Ref
  Fields", changes where managed pointers may occur; it does not touch the relations.
  The constructors do not check that a type is legal.
* The instantiation of a generic declaration. §I.8.7 gives the direct base class and
  the interfaces of an instantiated type as those declared, "with any occurrence of
  X1,...,Xn in S1,...,Sm replaced by the corresponding T1,...,Tn". Here that
  substitution is taken as input, already applied (`Program.extendsAt`,
  `Program.implementsAt`), and the library does not check it. Author 1 computed the
  instantiation from the declaration; that is not brought in. The check that a generic
  type is used with as many arguments as it declares is given as a separate
  definition, `ArityOk`, and no other definition uses it.
-/

namespace Codicil.Types

open Codicil

/-- The width of a built-in integer type (Table I.1, §I.8.2.2). -/
inductive Width where
  | w8 | w16 | w32 | w64 | native
  deriving DecidableEq, Repr

/-- The kind of a declared type that is named: a class, a delegate, an interface,
or a value type (§I.8.9). Enumerations have their own constructors of `Ty`. -/
inductive TypeKind where
  | classType | delegate | iface | value
  deriving DecidableEq, Repr

/-- An array type is a vector, one of the "single dimensional, zero-based arrays
(also known as vectors)", or a general array of some rank (§I.8.9.1). The rank of a
general array is `rankMinusOne + 1`: "Zero-dimensional arrays are not supported"
(§I.8.9.1). -/
inductive ArrayShape where
  | vector
  | general (rankMinusOne : Nat)
  deriving DecidableEq, Repr

/-- What a method signature type records of its calling convention: whether it is
managed (the augments document, "Function Pointer Type Identity": "the only important
bit is whether the calling convention is managed or unmanaged"), the number of generic
parameters, and where a variable argument list starts, if it has one. Author 2 kept
the last two as parts of the signature (finding F-044). -/
structure ConventionKey where
  managed : Bool
  genericArity : Nat
  varargAfter : Option Nat
  deriving DecidableEq, Repr

/-- How a method signature carries `this` (§I.8.7.1, method-signature
compatible-with, rule 1 and its note). `included`: the signature is for an instance
method and its first parameter is the type of `this`. `explicitVariable`: a variable
whose signature has HASTHIS with EXPLICITTHIS, which the note says is "unsupported by
method-signature compatible-with" (finding F-046). `missing`: the type of `this` is not
known. -/
inductive Receiver where
  | staticMethod | included | missing | explicitVariable
  deriving DecidableEq, Repr

mutual
/-- The types. Names are resolved: a declared type is identified by a number. A
built-in type and its name in the class library (Table I.1) are written the same way.
`void` marks a method that returns no value; no location or value has it (§I.8.7,
paragraph 1). -/
inductive Ty where
  /-- A built-in integer type; `unsigned` for the unsigned ones. -/
  | integer (width : Width) (unsigned : Bool)
  /-- An enumeration over an integer type (§II.14.3). -/
  | enumeration (name : Nat) (width : Width) (unsigned : Bool)
  /-- An enumeration over `bool` (§II.14.3). -/
  | boolEnum (name : Nat)
  /-- An enumeration over `char` (§II.14.3). -/
  | charEnum (name : Nat)
  | boolean | character | f32 | f64
  /-- The floating-point type F (§I.8.7, "Treatment of floating-point types"). It is
  an intermediate type and not a storage type. -/
  | floating
  | typedref
  /-- A possibly instantiated class, delegate, interface or value type. -/
  | named (kind : TypeKind) (name : Nat) (args : Args)
  /-- A generic parameter. The number identifies the parameter with its binder. -/
  | param (id : Nat)
  | array (shape : ArrayShape) (elem : Ty)
  /-- An unmanaged pointer type `T*` (§I.8.9.2). -/
  | unmanaged (elem : Ty)
  /-- A managed pointer type `T&` (§I.8.2.1.1). -/
  | byref (elem : Ty)
  /-- A controlled-mutability managed pointer to `elem` (§III.1.8.1.2.2). -/
  | controlled (elem : Ty)
  /-- The boxed form of `elem` (§I.8.2.4, §III.1.8.1.1). It is defined for a value
  type other than a typed reference, and for a generic parameter, only (`HasBoxedForm`,
  finding F-033). -/
  | boxed (elem : Ty)
  /-- The null type (§III.1.8.1.2.1). -/
  | null
  | void
  /-- A method signature type: the type of a method pointer. -/
  | method (key : ConventionKey) (receiver : Receiver) (params : Args) (result : Ty)
  deriving DecidableEq
/-- A list of types. -/
inductive Args where
  | nil
  | cons (head : Ty) (tail : Args)
  deriving DecidableEq
end

/-- The number of types in a list. -/
def Args.length : Args → Nat
  | .nil => 0
  | .cons _ a => a.length + 1

/-- The variance declared on a generic parameter (§I.8.7.1, rule 8; §II.9.5). -/
inductive Variance where
  | invariant | covariant | contravariant
  deriving DecidableEq, Repr

/-- What a program declares. The base type and the interfaces are given already
instantiated: `extendsAt n a` is the type that `n` applied to the arguments `a`
extends, "with any occurrence of X1,...,Xn in S1,...,Sm replaced by the corresponding
T1,...,Tn" (§I.8.7, direct base class, rule 3), and `implementsAt t` the interfaces
that `t` is declared to implement, or to require if it is an interface, likewise
instantiated (§I.8.7, interfaces directly implemented, rule 1). `implementsAt` also
gives the interfaces of the built-in value types, from their declarations in the class
library. `variance n` lists the declared generic parameters of `n` with their variance,
and `constraints x` the type constraints declared on the generic parameter `x`. -/
structure Program where
  objectName : Nat
  arrayName : Nat
  valueName : Nat
  enumName : Nat
  listName : Nat
  extendsAt : Nat → Args → Option Ty
  implementsAt : Ty → List Ty
  variance : Nat → List Variance
  constraints : Nat → List Ty

/-- "T is of the form N<{Xi ← Ti}>" asks that "N is declared with generic parameters
X1,...,Xn" (§I.8.7, Notation): a named type has as many arguments as its declaration
has generic parameters. Author 1 checked this; no other definition here uses it. -/
def ArityOk (p : Program) : Ty → Prop
  | .named _ n a => a.length = (p.variance n).length
  | _ => True

/-- The executable form of `ArityOk`. -/
def arityOk (p : Program) : Ty → Bool
  | .named _ n a => a.length == (p.variance n).length
  | _ => true

theorem arityOk_iff (p : Program) (t : Ty) : ArityOk p t ↔ arityOk p t = true := by
  cases t <;> simp [ArityOk, arityOk]

/-- Is the type a value type? The built-in value types of Table I.1, the
enumerations, and the declared value types. F is not: it is not a storage type
(§I.8.7, informative text, "intermediate types"). -/
def ValueType : Ty → Prop
  | .integer .. | .enumeration .. | .boolEnum _ | .charEnum _ | .boolean | .character
  | .f32 | .f64 | .typedref => True
  | .named k _ _ => k = .value
  | _ => False

/-- The executable form of `ValueType`. -/
def valueType : Ty → Bool
  | .integer .. | .enumeration .. | .boolEnum _ | .charEnum _ | .boolean | .character
  | .f32 | .f64 | .typedref => true
  | .named k _ _ => k == .value
  | _ => false

theorem valueType_iff (t : Ty) : ValueType t ↔ valueType t = true := by
  cases t <;> simp [ValueType, valueType]

/-- The value types that can be boxed: every value type except a typed reference.
§I.8.2.4 lists the boxable types, and the first is "A value type (including
instantiations of generic value types) excluding typed references". §I.8.6.1.3 says of
the typed reference type that "It shall not be boxed", and the augments document,
under "Ref Fields", moves that sentence to §I.8.6.1.1 and keeps those words. The
maintainer ruled on finding F-033 that a typed reference has no boxed form (R-002). -/
def BoxableValue : Ty → Prop
  | .typedref => False
  | t => ValueType t

/-- The executable form of `BoxableValue`. -/
def boxableValue : Ty → Bool
  | .typedref => false
  | t => valueType t

theorem boxableValue_iff (t : Ty) : BoxableValue t ↔ boxableValue t = true := by
  cases t <;> simp [BoxableValue, boxableValue, ValueType, valueType]

/-- A boxable value type is a value type. -/
theorem BoxableValue.valueType {t : Ty} (h : BoxableValue t) : ValueType t := by
  cases t <;> first | exact h | cases h

/-- The types whose boxed form is defined: "For every value type, the CTS defines a
corresponding reference type called the boxed type" (§I.8.2.4, paragraph 1), and
"This notion of boxed type is extended to generic parameters" (§III.1.8.1.1). By the
ruling on finding F-033 (R-002) no other type has a boxed form, and a typed reference,
although it is a value type, has none either (`BoxableValue`).

This is not the standard's notion of a *boxable* type, the types the box instruction
can be applied to (§I.8.2.4): that includes the reference types other than managed
pointers, whose boxing gives the same type (§III.4.1). -/
def HasBoxedForm (t : Ty) : Prop := BoxableValue t ∨ ∃ x, t = .param x

/-- The executable form of `HasBoxedForm`. -/
def hasBoxedForm (t : Ty) : Bool :=
  boxableValue t || match t with
    | .param _ => true
    | _ => false

theorem hasBoxedForm_iff (t : Ty) : HasBoxedForm t ↔ hasBoxedForm t = true := by
  cases t <;> simp [HasBoxedForm, hasBoxedForm, BoxableValue, boxableValue, ValueType, valueType]

/-! ## Readings

Three of the questions this batch raises change the relations themselves. A
`Reading` says which answer is in force for each; the relations take it as a
parameter. `Reading.working` gives the working choices, and the rest of the library
uses it. Each other reading is a named value, so that a ruling changes one line. -/

/-- Where an unmanaged pointer type becomes native int, if it does (the library's
finding F-011). §I.12.1.1.1 says that unmanaged pointer types "are translated into type
native unsigned int for use by the VES"; the standard does not say whether that happens
at the verification type or only at the intermediate type.

* `atVerification`: the verification type of an unmanaged pointer type is native int,
  and so its intermediate type is too (the working choice). By a decision of the
  maintainer of 2026-12-21 the verification type of a managed pointer to an unmanaged
  pointer type is then native int&.
* `atIntermediate`: the verification type is the pointer type itself, by rule 3 of the
  verification type, and only the intermediate type is native int.
* `never`: the pointer type is its own verification and intermediate type (the reading
  of both authors). -/
inductive UnmanagedReading where
  | atVerification | atIntermediate | never
  deriving DecidableEq, Repr

/-- The answers to the questions that change the relations.

* `rule6Vectors`: does rule 6 of compatible-with relate vectors as well as general
  arrays (finding F-030)?
* `controlledAsManaged`: do the rules of §I.8.7 for managed pointers apply to
  controlled-mutability managed pointers (finding F-032)?
* `unmanaged`: where does an unmanaged pointer type become native int (the library's
  finding F-011)?

Finding F-031 (is a boxed generic parameter assignable-to its constraints?) does not
appear here: its other reading is stated as a separate rule, `BoxedConstraintRule`, in
`Codicil/Types/Relations.lean`. -/
structure Reading where
  rule6Vectors : Bool
  controlledAsManaged : Bool
  unmanaged : UnmanagedReading
  deriving DecidableEq, Repr

/-- The working choices: rule 6 does not relate vectors; the rules of §I.8.7 for
managed pointers do not apply to controlled-mutability pointers; an unmanaged pointer
type has the verification type native int. -/
def Reading.working : Reading :=
  { rule6Vectors := false, controlledAsManaged := false, unmanaged := .atVerification }

/-- Author 2's reading of finding F-030: rule 6 relates every two arrays of the same
rank, vectors included. -/
def Reading.vectorsInRule6 : Reading := { Reading.working with rule6Vectors := true }

/-- Author 2's reading of finding F-032: a controlled-mutability pointer has its
element reduced as for an ordinary managed pointer, and counts as a managed pointer
type for §I.8.7.2. -/
def Reading.controlledAsOrdinary : Reading :=
  { Reading.working with controlledAsManaged := true }

/-- A reading of the question of finding F-011: an unmanaged pointer type is its own
verification type, and only its intermediate type is native int. -/
def Reading.unmanagedNativeAtIntermediate : Reading :=
  { Reading.working with unmanaged := .atIntermediate }

/-- The reading of both authors on the question of finding F-011: an unmanaged pointer
type is a type of its own on the stack. -/
def Reading.unmanagedAsOwnType : Reading :=
  { Reading.working with unmanaged := .never }

/-! ## Sources -/

/-- What the model of types rests on. The augments document amends §I.8.7 under
"Function Pointer Type Identity" (what of a calling convention is part of a function
pointer type) and under "Ref Fields" (where the byref constraint is defined), and
§I.8.2.1.1 and §I.8.9.2 under "Ref Fields" (where managed and unmanaged pointers may
occur); all are cited. It amends §I.8.7.1 under "Covariant Return Types", by adding a
relation for overriding that the model does not need; that heading is cited with the
relations (`relationsStated`). The record of the readings cites §I.8.7, §I.8.7.1 and
§I.8.7.2 for the questions it answers; none of the amendments bears on them. -/
def typesStated : List (Stated FindingId) :=
  [ { declarations := [ "Codicil.Types.Ty", "Codicil.Types.Args", "Codicil.Types.Width", "Codicil.Types.TypeKind", "Codicil.Types.ArrayShape", "Codicil.Types.ConventionKey", "Codicil.Types.Receiver", "Codicil.Types.Variance", "Codicil.Types.Program", "Codicil.Types.Args.length" ]
      defines := "the types, and what a program declares about them"
      cites :=
        [ .standard .I [8, 7] "Notation (\"T is of the form N<{Xi ← Ti}>\")"
        , .standard .I [8, 7] "\"For the purpose of type compatibility when determining a type from a signature\", items i-iv"
        , .augment "Function Pointer Type Identity" "I.8.7 Assignment compatibility" .I [8, 7]
        , .augment "Ref Fields" "I.8.7" .I [8, 7]
        , .standard .I [8, 7] "Informative text, the six type subsets, and \"Treatment of floating-point types\", paragraph 1"
        , .standard .I [8, 7] "Definitions, direct base class rule 3 and interfaces directly implemented rule 1 (\"with any occurrence of X1,...,Xn in S1,...,Sm replaced by the corresponding T1,...,Tn\")"
        , .standard .I [8, 2, 2] "Table I.1"
        , .standard .I [8, 2, 1, 1] "paragraph 1 (managed pointers)"
        , .augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1]
        , .standard .I [8, 9, 1] "the paragraph after CLS Rule 16 (vectors, general arrays, \"Zero-dimensional arrays are not supported\")"
        , .standard .I [8, 9, 2] "paragraph 1 (unmanaged pointers)"
        , .augment "Ref Fields" "I.8.9.2" .I [8, 9, 2]
        , .standard .II [14, 3] "paragraph 1 (the underlying integer types of an enum)"
        , .standard .II [9, 5] "paragraphs 1-2 (variance)"
        , .standard .I [8, 7, 1] "method-signature compatible-with, rules 1-2 and the note to rule 1"
        , .standard .III [1, 8, 1, 1] "the paragraphs on boxed types and boxed generic parameters"
        , .standard .III [1, 8, 1, 2, 1] "paragraph 3 (the null type)"
        , .standard .III [1, 8, 1, 2, 2] "paragraph 1 (controlled-mutability managed pointers)" ]
      findings := [ .callingConvention, .explicitReceiver, .voidResult, .builtinEnumeration ]
      leftOut := some "Custom modifiers (ignored by §I.8.7, item iii); array bounds; whether a type may occur where it is used; the instantiation of a generic declaration, which is taken as input, already applied, and is not checked." }
  , { declarations := [ "Codicil.Types.BoxableValue", "Codicil.Types.boxableValue", "Codicil.Types.boxableValue_iff", "Codicil.Types.BoxableValue.valueType" ]
      defines := "the value types that can be boxed: every value type but a typed reference"
      cites :=
        [ .standard .I [8, 2, 4] "the list of boxable types, item 1 (\"A value type (including instantiations of generic value types) excluding typed references\")"
        , .standard .I [8, 6, 1, 3] "paragraph 4 (\"It shall not be boxed\")"
        , .augment "Ref Fields" "I.8.6.1.3" .I [8, 6, 1, 3]
        , .standard .I [8, 6, 1, 1] "paragraph 1, to which the augments document adds the paragraphs on the typed reference"
        , .augment "Ref Fields" "I.8.6.1.1" .I [8, 6, 1, 1] ]
      findings := [ .boxedForm ]
      authorship := .afterDecision }
  , { declarations := [ "Codicil.Types.ValueType", "Codicil.Types.valueType", "Codicil.Types.valueType_iff", "Codicil.Types.HasBoxedForm", "Codicil.Types.hasBoxedForm", "Codicil.Types.hasBoxedForm_iff" ]
      defines := "the value types, and the types whose boxed form is defined"
      cites :=
        [ .standard .I [8, 2, 4] "paragraph 1, sentence 1 (\"For every value type, the CTS defines a corresponding reference type called the boxed type.\")"
        , .standard .I [8, 2, 4] "the list of boxable types, item 1 (\"A value type (including instantiations of generic value types) excluding typed references\")"
        , .standard .I [8, 6, 1, 3] "paragraph 4 (\"It shall not be boxed\")"
        , .augment "Ref Fields" "I.8.6.1.3" .I [8, 6, 1, 3]
        , .standard .I [8, 6, 1, 1] "paragraph 1, to which the augments document adds the paragraphs on the typed reference"
        , .augment "Ref Fields" "I.8.6.1.1" .I [8, 6, 1, 1]
        , .standard .III [1, 8, 1, 1] "the paragraph \"In the verification semantics\" (\"This notion of boxed type is extended to generic parameters\")"
        , .standard .III [4, 1] "Description and Verifiability (the result of box for a value type, a generic parameter and a reference type)"
        , .standard .I [8, 9] "the list of explicit type definers"
        , .standard .I [8, 2, 2] "Table I.1" ]
      findings := [ .boxedForm ] }
  , { declarations := [ "Codicil.Types.ArityOk", "Codicil.Types.arityOk", "Codicil.Types.arityOk_iff" ]
      defines := "whether a named type has as many arguments as its declaration has generic parameters"
      cites := [ .standard .I [8, 7] "Notation (\"N is declared with generic parameters X1,...,Xn\")" ] }
  , { declarations := [ "Codicil.Types.Reading", "Codicil.Types.UnmanagedReading", "Codicil.Types.Reading.working", "Codicil.Types.Reading.vectorsInRule6", "Codicil.Types.Reading.controlledAsOrdinary", "Codicil.Types.Reading.unmanagedNativeAtIntermediate", "Codicil.Types.Reading.unmanagedAsOwnType" ]
      defines := "the readings of the questions that change the relations, and the working choices"
      cites :=
        [ .standard .I [8, 7, 1] "rules 5 and 6"
        , .standard .I [8, 7] "Definitions, \"The verification type\", rule 2"
        , .standard .I [8, 7, 2] "rules 1 and 2"
        , .standard .III [1, 8, 1, 2, 2] "paragraph 1"
        , .standard .I [12, 1, 1, 1] "last paragraph" ]
      findings := [ .vectorsInRule6, .controlledPointers ]
      elsewhere := [11] } ]

end Codicil.Types
