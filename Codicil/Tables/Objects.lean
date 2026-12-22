import Codicil.Types.Types

/-!
# The tables of the instructions on objects and addresses

* **Table III.9, "Signature Matching"** (§III.1.6, printed pages 305-306). The section of
  `stfld` refers to §III.1.6 ("subject to implicit conversion as specified in §III.1.6",
  §III.4.28, Correctness), and this is the table of that section. It stands in the part of
  §III.1.6 that "contains only informative text". No rule reads it: the rules use the
  normative paragraph of §III.1.6 (finding F-160).
* **The instruction variant tables** of `ldind.<type>` (§III.3.42, printed page 367),
  `stind.<type>` (§III.3.62, printed page 388) and `stelem.<type>` (§III.4.27, printed page
  425), transcribed whole. The rules take the type that a form names from them. The library has
  rules for some of the forms of `stind` and `stelem` only.

The transcriptions are author 1's, compared with author 2's, which has the whole of Table III.9
and parts of the others: the two agree in every box and row that both have. Each was read from
the PDF, since the plain-text copy of the standard loses the marks and the shading.

**How the marks of Table III.9 are read.** "This implicit conversion occurs for boxes marked ✓.
Shaded boxes are not verifiable. Boxes marked ✗ indicate invalid CIL sequences." A box with ✓ is
`Mark.valid`, with the words printed after the mark. A box with ✗ is `Mark.invalid`. The boxes
of float32 and float64 under F hold only "Note4", with neither mark: they are `Mark.noteOnly`.
One box is shaded, that of a managed pointer in the signature and a native int on the stack. No
box of the variant tables has a mark or is shaded.

**What the augments document says of Table III.9.** Under "Implict argument coercion rules":
"Implicit argument coercion as defined in section III.1.6 does not match with existing practice
in CLR runtimes. Notably, implicit argument coercion of an `int32` on the IL evaluation stack to
a `native unsigned int` is a sign extending operation, not a zero-extending operation."
"Notably" introduces one example. The document does not say which other boxes differ, so the
table here stays as printed, and `notedCoercion` records the one example. It is about how the
value is converted, and the box is valid either way.
-/

namespace Codicil.Objects

open Codicil.Types

/-! ## Table III.9: Signature Matching -/

/-- The rows: "Type In Signature". -/
inductive SignatureRow where
  | int8 | uint8OrBool | int16 | uint16OrChar | int32 | uint32 | int64 | uint64
  | nativeInt | nativeUInt | float32 | float64 | classType | valueType | byref | typedRef
  deriving DecidableEq, Repr

/-- The columns: "Stack Parameter". -/
inductive StackColumn where
  | int32 | nativeInt | int64 | F | pointer | object | valueType
  deriving DecidableEq, Repr

/-- The mark of a box. -/
inductive Mark where
  /-- ✓, with the words printed after it. -/
  | valid (words : String)
  /-- ✗. -/
  | invalid
  /-- Neither mark; only a reference to a note. -/
  | noteOnly (note : String)
  deriving DecidableEq, Repr

/-- A box of Table III.9. -/
structure SignatureBox where
  mark : Mark
  shaded : Bool := false
  deriving DecidableEq, Repr

/-- `SignatureBoxes c x i32 ni i64 f m o v`: in a printed row whose seven boxes are `i32`, `ni`,
`i64`, `f`, `m`, `o` and `v`, in the printed order of the columns (int32, native int, int64, F,
&, O and a value type), the box in column `c` is `x`. -/
def SignatureBoxes (c : StackColumn) (x i32 ni i64 f m o v : SignatureBox) : Prop :=
  match c with
  | .int32 => x = i32
  | .nativeInt => x = ni
  | .int64 => x = i64
  | .F => x = f
  | .pointer => x = m
  | .object => x = o
  | .valueType => x = v

/-- A box with ✓ and the words given. -/
abbrev tick (words : String) : SignatureBox := { mark := .valid words }
/-- A box with ✗. -/
abbrev cross : SignatureBox := { mark := .invalid }

/-- Table III.9, row by row. -/
def SignatureTable (r : SignatureRow) (c : StackColumn) (x : SignatureBox) : Prop :=
  match r with
  | .int8 | .uint8OrBool | .int16 | .uint16OrChar =>
    SignatureBoxes c x (tick "Truncate") (tick "Truncate") cross cross cross cross cross
  | .int32 | .uint32 =>
    SignatureBoxes c x (tick "Nop") (tick "Truncate") cross cross cross cross cross
  | .int64 | .uint64 => SignatureBoxes c x cross cross (tick "Nop") cross cross cross cross
  | .nativeInt =>
    SignatureBoxes c x (tick "Sign extend") (tick "Nop") cross cross cross cross cross
  | .nativeUInt =>
    SignatureBoxes c x (tick "Zero extend") (tick "Nop") cross cross cross cross cross
  | .float32 | .float64 =>
    SignatureBoxes c x cross cross cross { mark := .noteOnly "Note4" } cross cross cross
  | .classType => SignatureBoxes c x cross cross cross cross cross (tick "") cross
  | .valueType => SignatureBoxes c x cross cross cross cross cross cross (tick "(Note2)")
  | .byref =>
    SignatureBoxes c x cross { mark := .valid "Start GC tracking", shaded := true } cross cross
      (tick "") cross cross
  | .typedRef => SignatureBoxes c x cross cross cross cross cross cross cross

/-- Table III.9 as a function, box by box. -/
def signatureTable : SignatureRow → StackColumn → SignatureBox
  | .int8, .int32 => tick "Truncate"
  | .int8, .nativeInt => tick "Truncate"
  | .uint8OrBool, .int32 => tick "Truncate"
  | .uint8OrBool, .nativeInt => tick "Truncate"
  | .int16, .int32 => tick "Truncate"
  | .int16, .nativeInt => tick "Truncate"
  | .uint16OrChar, .int32 => tick "Truncate"
  | .uint16OrChar, .nativeInt => tick "Truncate"
  | .int32, .int32 => tick "Nop"
  | .int32, .nativeInt => tick "Truncate"
  | .uint32, .int32 => tick "Nop"
  | .uint32, .nativeInt => tick "Truncate"
  | .int64, .int64 => tick "Nop"
  | .uint64, .int64 => tick "Nop"
  | .nativeInt, .int32 => tick "Sign extend"
  | .nativeInt, .nativeInt => tick "Nop"
  | .nativeUInt, .int32 => tick "Zero extend"
  | .nativeUInt, .nativeInt => tick "Nop"
  | .float32, .F => { mark := .noteOnly "Note4" }
  | .float64, .F => { mark := .noteOnly "Note4" }
  | .classType, .object => tick ""
  | .valueType, .valueType => tick "(Note2)"
  | .byref, .nativeInt => { mark := .valid "Start GC tracking", shaded := true }
  | .byref, .pointer => tick ""
  | _, _ => cross

theorem signatureTable_iff (r : SignatureRow) (c : StackColumn) (x : SignatureBox) :
    SignatureTable r c x ↔ x = signatureTable r c := by
  cases r <;> cases c <;> exact Iff.rfl

/-- One box is shaded: a managed pointer in the signature, and a native int on the stack. -/
theorem signatureTable_shaded (r : SignatureRow) (c : StackColumn) :
    (signatureTable r c).shaded = true ↔ r = .byref ∧ c = .nativeInt := by
  cases r <;> cases c <;> decide

/-- The four numbered notes of Table III.9, as printed under it. -/
def signatureNotes : List (String × String) :=
  [ ("1", "A value type in a signature cannot be the long form of a built-in type (§II.23.2.15).")
  , ("2", "The CLI’s stack can contain a value type. These can only be passed if the particular value type on the stack exactly matches the value type required by the corresponding parameter.")
  , ("3", "There are special instructions to construct and pass a RefAny.")
  , ("4", "The CLI is permitted to pass floating point arguments using its internal F type, see §III.1.1.1. CIL generators can, of course, include an explicit conv.r4, conv.r4.ovf, or similar instruction.") ]

/-- The two further notes, printed after the numbered ones under "Further notes concerning this
table:". "Table 8" is Table III.8. -/
def signatureFurtherNotes : List String :=
  [ "The meaning of Truncate is defined for Table 8 above; Nop means no conversion is performed."
  , "“Start GC Tracking” means that, following the implicit conversion, the item’s value will be reported to any subsequent garbage-collection operations, and perhaps changed as a result of the item pointed-to being relocated in the heap." ]

/-- The one example that the augments document gives of a coercion that "does not match with
existing practice": the row, the column, the words as printed and what the document says in
their place. It is an example, and not the only box that may differ. -/
def notedCoercion : SignatureRow × StackColumn × String × String :=
  (.nativeUInt, .int32, "Zero extend",
    "a sign extending operation, not a zero-extending operation")

/-- The words that the example replaces are those of the printed box. -/
theorem notedCoercion_printed :
    signatureTable notedCoercion.1 notedCoercion.2.1 = tick notedCoercion.2.2.1 := rfl

/-! ## Instruction variant tables -/

/-- A row of an instruction variant table (§III.1.2): the opcode, the assembly format, the
description as printed, and the type the form names. The type is `none` for the forms that name
an object reference. -/
structure Variant where
  opcode : Nat
  name : String
  description : String
  type : Option Ty

/-- §III.3.42, ldind.<type>, printed page 367, in the printed order. -/
def ldindVariants : List Variant :=
  [ ⟨0x46, "ldind.i1", "Indirect load value of type int8 as int32 on the stack.", some (.integer .w8 false)⟩
  , ⟨0x48, "ldind.i2", "Indirect load value of type int16 as int32 on the stack.", some (.integer .w16 false)⟩
  , ⟨0x4A, "ldind.i4", "Indirect load value of type int32 as int32 on the stack.", some (.integer .w32 false)⟩
  , ⟨0x4C, "ldind.i8", "Indirect load value of type int64 as int64 on the stack.", some (.integer .w64 false)⟩
  , ⟨0x47, "ldind.u1", "Indirect load value of type unsigned int8 as int32 on the stack.", some (.integer .w8 true)⟩
  , ⟨0x49, "ldind.u2", "Indirect load value of type unsigned int16 as int32 on the stack.", some (.integer .w16 true)⟩
  , ⟨0x4B, "ldind.u4", "Indirect load value of type unsigned int32 as int32 on the stack.", some (.integer .w32 true)⟩
  , ⟨0x4E, "ldind.r4", "Indirect load value of type float32 as F on the stack.", some .f32⟩
  , ⟨0x4C, "ldind.u8", "Indirect load value of type unsigned int64 as int64 on the stack (alias for ldind.i8).", some (.integer .w64 true)⟩
  , ⟨0x4F, "ldind.r8", "Indirect load value of type float64 as F on the stack.", some .f64⟩
  , ⟨0x4D, "ldind.i", "Indirect load value of type native int as native int on the stack", some (.integer .native false)⟩
  , ⟨0x50, "ldind.ref", "Indirect load value of type object ref as O on the stack.", none⟩ ]

/-- §III.3.62, stind.<type>, printed page 388, in the printed order. -/
def stindVariants : List Variant :=
  [ ⟨0x52, "stind.i1", "Store value of type int8 into memory at address", some (.integer .w8 false)⟩
  , ⟨0x53, "stind.i2", "Store value of type int16 into memory at address", some (.integer .w16 false)⟩
  , ⟨0x54, "stind.i4", "Store value of type int32 into memory at address", some (.integer .w32 false)⟩
  , ⟨0x55, "stind.i8", "Store value of type int64 into memory at address", some (.integer .w64 false)⟩
  , ⟨0x56, "stind.r4", "Store value of type float32 into memory at address", some .f32⟩
  , ⟨0x57, "stind.r8", "Store value of type float64 into memory at address", some .f64⟩
  , ⟨0xDF, "stind.i", "Store value of type native int into memory at address", some (.integer .native false)⟩
  , ⟨0x51, "stind.ref", "Store value of type object ref (type O) into memory at address", none⟩ ]

/-- §III.4.27, stelem.<type>, printed page 425, in the printed order. -/
def stelemVariants : List Variant :=
  [ ⟨0x9C, "stelem.i1", "Replace array element at index with the int8 value on the stack.", some (.integer .w8 false)⟩
  , ⟨0x9D, "stelem.i2", "Replace array element at index with the int16 value on the stack.", some (.integer .w16 false)⟩
  , ⟨0x9E, "stelem.i4", "Replace array element at index with the int32 value on the stack.", some (.integer .w32 false)⟩
  , ⟨0x9F, "stelem.i8", "Replace array element at index with the int64 value on the stack.", some (.integer .w64 false)⟩
  , ⟨0xA0, "stelem.r4", "Replace array element at index with the float32 value on the stack.", some .f32⟩
  , ⟨0xA1, "stelem.r8", "Replace array element at index with the float64 value on the stack.", some .f64⟩
  , ⟨0x9B, "stelem.i", "Replace array element at index with the native int value on the stack.", some (.integer .native false)⟩
  , ⟨0xA2, "stelem.ref", "Replace array element at index with the ref value on the stack.", none⟩ ]

/-- The type that a form names, read from its table by its assembly format: `none` if the table
has no such form, and `some none` for a form that names an object reference. -/
def typeOf (table : List Variant) (name : String) : Option (Option Ty) :=
  (table.find? fun v => v.name == name).map (·.type)

end Codicil.Objects
