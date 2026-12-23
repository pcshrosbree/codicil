/-!
# The operand type tables (§III.1.5)

The standard gives, for each instruction with numeric operands, a table of the operand
types it accepts. Five of the tables are transcribed here whole, for every instruction and
every pair of types they cover, although the library has rules for a few of those
instructions only:

* Table III.2, Binary Numeric Operations (printed page 302);
* Table III.4, Binary Comparison or Branch Operations (printed pages 302-303);
* Table III.5, Integer Operations (printed page 303), with the unary reading for `not`;
* Table III.6, Shift Operations (printed pages 303-304);
* Table III.8, Conversion Operations (printed pages 304-305).

Table III.3 (`neg`) and Table III.7 (the arithmetic with overflow checking) are not
transcribed: no instruction with a rule here refers to them. Nor is there an index of Table
III.8 by every conversion instruction. That is left for the rules of `conv.ovf.<to type>`,
`conv.ovf.<to type>.un` and the other forms of `conv`.

The transcriptions are reconciled from the drafts of two authors, neither of whom saw the
other's. The two agree with each other and with the printed tables in every box but one, that
of Table III.4 for two object references. Author 1 has the list as printed, with the mark of
footnote 2. Author 2 added `cgt.un` to the list, by that footnote. The table here keeps the
printed list and the footnote mark. Whether `cgt.un` is admitted is finding F-134, on which the
maintainer has ruled: it is (R-003, `CompareBox.Admits`).

**Two forms.** Each table is written as a relation, row by row as it is printed, and as a
function, box by box, with a proof that the two agree. So is each reading of a table for one
instruction.

**How the marks are read.** The plain-text copy of the standard loses the marks and the
shading, so every box is read from the PDF.

* The cross mark is `none`. "Boxes marked ✗ indicate an invalid CIL instruction" (Table
  III.2); "Boxes marked ✗ indicate invalid CIL sequences" (Tables III.4, III.5 and III.6);
  "boxes marked ✗ indicate invalid CIL sequences" (Table III.8).
* A shaded box has `shaded := true`. "Shaded boxes indicate a CIL instruction that is not
  verifiable" (Table III.2); "Shaded boxes boxes indicate a CIL instruction that is not
  verifiable" (Table III.4, printed so); "The shaded uses are not verifiable" (Table III.8).
  Tables III.5 and III.6 have no shaded box: "All other boxes denote verifiable combinations
  of operands" (Table III.5), "All other boxes denote verifiable combinations of operand"
  (Table III.6).
* A box that lists instructions has the list in `only`. "Boxes with a list of instructions
  are valid only for those instructions" (Tables III.2 and III.4).
* A raised number is kept in `footnote`.
-/

namespace Codicil.Numeric

/-- "The types tracked by the CLI are: int32, int64, native int, F, O, and &." (§III.1.5,
paragraph 1). They are the headings of the rows and columns of the tables. `float` is the
tables' F, `managed` their & and `object` their O. -/
inductive Kind where
  | int32 | int64 | nativeInt | float | managed | object
  deriving DecidableEq, Repr

/-- `Row b x i32 i64 ni f m o`: in a printed row whose six boxes are `i32`, `i64`, `ni`, `f`,
`m` and `o`, in the order of the columns int32, int64, native int, F, & and O, the box in
column `b` is `x`. -/
def Row {α : Type} (b : Kind) (x i32 i64 ni f m o : α) : Prop :=
  match b with
  | .int32 => x = i32
  | .int64 => x = i64
  | .nativeInt => x = ni
  | .float => x = f
  | .managed => x = m
  | .object => x = o

/-! ## Table III.2: Binary Numeric Operations -/

/-- The instructions Table III.2 is for: "Table III.2 shows the result type for A op B—where
op is add, div, mul, rem, or sub" (§III.1.5, paragraph 2). -/
inductive BinaryOp where
  | add | div | mul | rem | sub
  deriving DecidableEq, Repr

/-- A box of Table III.2 that is not marked ✗: the result type; the instructions the box is
restricted to, or `none` for a box "holding simply a result type", which applies "to all five
instructions"; and whether it is shaded. No box of the table has a footnote. -/
structure NumericBox where
  result : Kind
  only : Option (List BinaryOp) := none
  shaded : Bool := false
  deriving DecidableEq, Repr

/-- Table III.2, row by row. The row is A's type, that of value1; the column is B's type, that
of value2. -/
def BinaryTable (a b : Kind) (x : Option NumericBox) : Prop :=
  match a with
  | .int32 =>
    Row b x (some { result := .int32 }) none (some { result := .nativeInt }) none
      (some { result := .managed, only := some [.add], shaded := true }) none
  | .int64 =>
    Row b x none (some { result := .int64 }) none none none none
  | .nativeInt =>
    Row b x (some { result := .nativeInt }) none (some { result := .nativeInt }) none
      (some { result := .managed, only := some [.add], shaded := true }) none
  | .float =>
    Row b x none none none (some { result := .float }) none none
  | .managed =>
    Row b x (some { result := .managed, only := some [.add, .sub], shaded := true }) none
      (some { result := .managed, only := some [.add, .sub], shaded := true }) none
      (some { result := .nativeInt, only := some [.sub], shaded := true }) none
  | .object =>
    Row b x none none none none none none

/-- Table III.2 as a function, box by box. -/
def binaryTable : Kind → Kind → Option NumericBox
  | .int32, .int32 => some { result := .int32 }
  | .int32, .nativeInt => some { result := .nativeInt }
  | .int32, .managed => some { result := .managed, only := some [.add], shaded := true }
  | .int64, .int64 => some { result := .int64 }
  | .nativeInt, .int32 => some { result := .nativeInt }
  | .nativeInt, .nativeInt => some { result := .nativeInt }
  | .nativeInt, .managed => some { result := .managed, only := some [.add], shaded := true }
  | .float, .float => some { result := .float }
  | .managed, .int32 => some { result := .managed, only := some [.add, .sub], shaded := true }
  | .managed, .nativeInt => some { result := .managed, only := some [.add, .sub], shaded := true }
  | .managed, .managed => some { result := .nativeInt, only := some [.sub], shaded := true }
  | _, _ => none

theorem binaryTable_iff (a b : Kind) (x : Option NumericBox) :
    BinaryTable a b x ↔ x = binaryTable a b := by
  cases a <;> cases b <;> exact Iff.rfl

/-- The box applies to the instruction: it holds simply a result type, or it lists the
instruction. -/
def NumericBox.Admits (box : NumericBox) (op : BinaryOp) : Prop :=
  box.only = none ∨ ∃ ops, box.only = some ops ∧ op ∈ ops

/-- The executable form of `NumericBox.Admits`. -/
def NumericBox.admits (box : NumericBox) (op : BinaryOp) : Bool :=
  match box.only with
  | none => true
  | some ops => ops.contains op

theorem NumericBox.admits_iff (box : NumericBox) (op : BinaryOp) :
    box.Admits op ↔ box.admits op = true := by
  unfold NumericBox.Admits NumericBox.admits
  cases box.only <;> simp

/-- Table III.2 read for one instruction: the box for the two types is not marked ✗, applies
to the instruction, and is `box`. -/
def BinaryFor (op : BinaryOp) (a b : Kind) (box : NumericBox) : Prop :=
  BinaryTable a b (some box) ∧ box.Admits op

/-- The executable form of `BinaryFor`. -/
def binaryFor (op : BinaryOp) (a b : Kind) : Option NumericBox :=
  match binaryTable a b with
  | none => none
  | some box => if box.admits op then some box else none

theorem binaryFor_iff (op : BinaryOp) (a b : Kind) (box : NumericBox) :
    BinaryFor op a b box ↔ binaryFor op a b = some box := by
  unfold BinaryFor binaryFor
  rw [binaryTable_iff, NumericBox.admits_iff]
  cases binaryTable a b with
  | none => simp
  | some box' =>
    by_cases h : box'.admits op = true
    · simp only [h, ite_true, Option.some.injEq]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; exact ⟨rfl, h⟩
    · simp only [h, Option.some.injEq]
      constructor
      · rintro ⟨rfl, h'⟩; exact absurd h' h
      · intro h'; cases h'

/-- No box of Table III.2 that admits `mul` is shaded. -/
theorem mul_not_shaded (a b : Kind) (box : NumericBox) (h : binaryFor .mul a b = some box) :
    box.shaded = false := by
  cases a <;> cases b <;> simp [binaryFor, binaryTable, NumericBox.admits] at h <;> subst h <;> rfl

/-! ## Table III.4: Binary Comparison or Branch Operations -/

/-- The instructions Table III.4 is for: "Used for beq, beq.s, bge, bge.s, bge.un, bge.un.s,
bgt, bgt.s, bgt.un, bgt.un.s, ble, ble.s, ble.un, ble.un.s, blt, blt.s, blt.un, blt.un.s,
bne.un, bne.un.s, ceq, cgt, cgt.un, clt, clt.un." (§III.1.5) -/
inductive CompareOp where
  | beq | beq_s | bge | bge_s | bge_un | bge_un_s | bgt | bgt_s | bgt_un | bgt_un_s
  | ble | ble_s | ble_un | ble_un_s | blt | blt_s | blt_un | blt_un_s | bne_un | bne_un_s
  | ceq | cgt | cgt_un | clt | clt_un
  deriving DecidableEq, Repr

/-- A box of Table III.4 that is not marked ✗: the instructions it lists, or `none` for the
check mark ("Boxes marked ✓ indicate that all instructions are valid for that combination of
operand types"); its footnote mark; and whether it is shaded.

"beq[.s]" stands for `beq` and `beq.s`, and "bne.un[.s]" for `bne.un` and `bne.un.s`: "The
notation “[.s]” means both the long and short forms of these instructions." (§I.12.1.4) -/
structure CompareBox where
  only : Option (List CompareOp) := none
  footnote : Option Nat := none
  shaded : Bool := false
  deriving DecidableEq, Repr

/-- The instructions that every box of Table III.4 with a list lists: "beq[.s], bne.un[.s],
ceq". -/
def equalityOps : List CompareOp := [.beq, .beq_s, .bne_un, .bne_un_s, .ceq]

/-- Table III.4, row by row. The rows and columns are not labelled as first and second
operand; the table is symmetric (`comparisonTable_symmetric`), so nothing depends on it.

Footnote 1, on the box & by &: "Except for beq, bne.un, beq.s, bne.un.s, or ceq these
combinations make sense if both operands are known to be pointers to elements of the same
array. However, there is no security issue for a CLI that does not check this constraint",
with a note.

Footnote 2, on the box O by O: "cgt.un is allowed and verifiable on ObjectRefs (O). This is
commonly used when comparing an ObjectRef with null (there is no “compare-not-equal”
instruction, which would otherwise be a more obvious solution)". -/
def ComparisonTable (a b : Kind) (x : Option CompareBox) : Prop :=
  match a with
  | .int32 => Row b x (some {}) none (some {}) none none none
  | .int64 => Row b x none (some {}) none none none none
  | .nativeInt =>
    Row b x (some {}) none (some {}) none (some { only := some equalityOps, shaded := true }) none
  | .float => Row b x none none none (some {}) none none
  | .managed =>
    Row b x none none (some { only := some equalityOps, shaded := true }) none
      (some { footnote := some 1 }) none
  | .object =>
    Row b x none none none none none (some { only := some equalityOps, footnote := some 2 })

/-- Table III.4 as a function, box by box. -/
def comparisonTable : Kind → Kind → Option CompareBox
  | .int32, .int32 => some {}
  | .int32, .nativeInt => some {}
  | .int64, .int64 => some {}
  | .nativeInt, .int32 => some {}
  | .nativeInt, .nativeInt => some {}
  | .nativeInt, .managed => some { only := some equalityOps, shaded := true }
  | .float, .float => some {}
  | .managed, .nativeInt => some { only := some equalityOps, shaded := true }
  | .managed, .managed => some { footnote := some 1 }
  | .object, .object => some { only := some equalityOps, footnote := some 2 }
  | _, _ => none

theorem comparisonTable_iff (a b : Kind) (x : Option CompareBox) :
    ComparisonTable a b x ↔ x = comparisonTable a b := by
  cases a <;> cases b <;> exact Iff.rfl

/-- Table III.4 is symmetric. -/
theorem comparisonTable_symmetric (a b : Kind) : comparisonTable a b = comparisonTable b a := by
  cases a <;> cases b <;> rfl

/-- The box applies to the instruction: it is a check mark; or it lists the instruction; or
the instruction is `cgt.un` and the box has the mark of footnote 2, which says that `cgt.un`
"is allowed". The last case is the maintainer's ruling on finding F-134 (R-003): the printed list
of that box does not name `cgt.un`. -/
def CompareBox.Admits (box : CompareBox) (op : CompareOp) : Prop :=
  box.only = none ∨ (∃ ops, box.only = some ops ∧ op ∈ ops) ∨ (box.footnote = some 2 ∧ op = .cgt_un)

/-- The executable form of `CompareBox.Admits`. -/
def CompareBox.admits (box : CompareBox) (op : CompareOp) : Bool :=
  match box.only with
  | none => true
  | some ops => ops.contains op || (box.footnote == some 2 && op == .cgt_un)

theorem CompareBox.admits_iff (box : CompareBox) (op : CompareOp) :
    box.Admits op ↔ box.admits op = true := by
  unfold CompareBox.Admits CompareBox.admits
  cases box.only <;> simp

/-- Table III.4 read for one instruction: the box for the two types is not marked ✗, applies
to the instruction, and is `box`. By the ruling on finding F-134 (R-003), `cgt.un` is admitted
for two object references. -/
def CompareFor (op : CompareOp) (a b : Kind) (box : CompareBox) : Prop :=
  ComparisonTable a b (some box) ∧ box.Admits op

/-- The executable form of `CompareFor`. -/
def compareFor (op : CompareOp) (a b : Kind) : Option CompareBox :=
  match comparisonTable a b with
  | none => none
  | some box => if box.admits op then some box else none

theorem compareFor_iff (op : CompareOp) (a b : Kind) (box : CompareBox) :
    CompareFor op a b box ↔ compareFor op a b = some box := by
  unfold CompareFor compareFor
  rw [comparisonTable_iff, CompareBox.admits_iff]
  cases comparisonTable a b with
  | none => simp
  | some box' =>
    by_cases h : box'.admits op = true
    · simp only [h, ite_true, Option.some.injEq]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; exact ⟨rfl, h⟩
    · simp only [h, Option.some.injEq]
      constructor
      · rintro ⟨rfl, h'⟩; exact absurd h' h
      · intro h'; cases h'

/-! ## Table III.5: Integer Operations -/

/-- Table III.5, row by row: the result type, or `none` for ✗. "Used for and, div.un, not, or,
rem.un, xor." (§III.1.5) No box is shaded, lists instructions or has a footnote, so a box is its
result type, and the table reads alike for the five binary instructions. The rows and columns
are not labelled as first and second operand; the table is symmetric
(`integerTable_symmetric`). -/
def IntegerTable (a b : Kind) (x : Option Kind) : Prop :=
  match a with
  | .int32 => Row b x (some .int32) none (some .nativeInt) none none none
  | .int64 => Row b x none (some .int64) none none none none
  | .nativeInt => Row b x (some .nativeInt) none (some .nativeInt) none none none
  | .float => Row b x none none none none none none
  | .managed => Row b x none none none none none none
  | .object => Row b x none none none none none none

/-- Table III.5 as a function, box by box. -/
def integerTable : Kind → Kind → Option Kind
  | .int32, .int32 => some .int32
  | .int32, .nativeInt => some .nativeInt
  | .int64, .int64 => some .int64
  | .nativeInt, .int32 => some .nativeInt
  | .nativeInt, .nativeInt => some .nativeInt
  | _, _ => none

theorem integerTable_iff (a b : Kind) (x : Option Kind) :
    IntegerTable a b x ↔ x = integerTable a b := by
  cases a <;> cases b <;> exact Iff.rfl

/-- Table III.5 is symmetric. -/
theorem integerTable_symmetric (a b : Kind) : integerTable a b = integerTable b a := by
  cases a <;> cases b <;> rfl

/-- Table III.5 read for `not`: "The not instruction is unary and returns the same type as the
input." (§III.1.5, the paragraph before the table) -/
def Complement (a : Kind) (x : Option Kind) : Prop :=
  Row a x (some .int32) (some .int64) (some .nativeInt) none none none

/-- `Complement` as a function: the box of the table for the type taken twice. -/
def complement (a : Kind) : Option Kind := integerTable a a

theorem complement_iff (a : Kind) (x : Option Kind) : Complement a x ↔ x = complement a := by
  cases a <;> exact Iff.rfl

/-! ## Table III.6: Shift Operations -/

/-- Table III.6, row by row: the result type, or `none` for ✗. The row is the type of the
operand "To Be Shifted", and the column that of "Shift-By". It is for "the shift instructions:
shl, shr, shr.un" (§III.1.5), and reads alike for the three: no box is shaded, lists
instructions or has a footnote. -/
def ShiftTable (a b : Kind) (x : Option Kind) : Prop :=
  match a with
  | .int32 => Row b x (some .int32) none (some .int32) none none none
  | .int64 => Row b x (some .int64) none (some .int64) none none none
  | .nativeInt => Row b x (some .nativeInt) none (some .nativeInt) none none none
  | .float => Row b x none none none none none none
  | .managed => Row b x none none none none none none
  | .object => Row b x none none none none none none

/-- Table III.6 as a function, box by box. -/
def shiftTable : Kind → Kind → Option Kind
  | .int32, .int32 => some .int32
  | .int32, .nativeInt => some .int32
  | .int64, .int32 => some .int64
  | .int64, .nativeInt => some .int64
  | .nativeInt, .int32 => some .nativeInt
  | .nativeInt, .nativeInt => some .nativeInt
  | _, _ => none

theorem shiftTable_iff (a b : Kind) (x : Option Kind) :
    ShiftTable a b x ↔ x = shiftTable a b := by
  cases a <;> cases b <;> exact Iff.rfl

/-- Tables III.5 and III.6 disagree on exactly four pairs (finding F-127): int32 by native int,
where they give different result types; int64 by int32 and by native int, which only Table III.6
admits; and int64 by int64, which only Table III.5 admits. -/
theorem integerTable_shiftTable_differ (a b : Kind) :
    integerTable a b ≠ shiftTable a b ↔
      (a = .int32 ∧ b = .nativeInt) ∨ (a = .int64 ∧ (b = .int32 ∨ b = .nativeInt ∨ b = .int64)) := by
  cases a <;> cases b <;> decide

/-! ## Table III.8: Conversion Operations -/

/-- The rows of Table III.8, "Convert-To", as printed: `short` is "int8, unsigned int8, int16,
unsigned int16", `word` is "int32, unsigned int32", and `floats` is "All Float Types". -/
inductive ConvertRow where
  | short | word | int64 | unsignedInt64 | nativeInt | nativeUnsignedInt | floats
  deriving DecidableEq, Repr

/-- What the boxes of Table III.8 say: "Truncate", "Nop", "Sign extend", "Zero extend",
"Truncate to zero", "Stop GC tracking", "To Float" and "Change precision". -/
inductive ConvertAction where
  | truncate | nop | signExtend | zeroExtend | truncateToZero | stopGCTracking | toFloat
  | changePrecision
  deriving DecidableEq, Repr

/-- A box of Table III.8 that is not marked ✗: what it says, its footnote mark, and whether it
is shaded. -/
structure ConvertBox where
  action : ConvertAction
  footnote : Option Nat := none
  shaded : Bool := false
  deriving DecidableEq, Repr

/-- "Truncate", with the mark 1. -/
def truncateBox : Option ConvertBox := some { action := .truncate, footnote := some 1 }

/-- "Truncate to zero", with the mark 2. -/
def toZeroBox : Option ConvertBox := some { action := .truncateToZero, footnote := some 2 }

/-- "Stop GC tracking", shaded. -/
def stopGCBox : Option ConvertBox := some { action := .stopGCTracking, shaded := true }

/-- Table III.8, row by row. The columns are the "Input (from evaluation stack)".

Footnote 1, on every "Truncate": "“Truncate” means that the number is truncated to the desired
size (i.e., the most significant bytes of the input value are simply ignored). If the result is
narrower than the minimum stack width of 4 bytes, then this result is zero extended (if the
result type is unsigned) or sign-extended (if the result type is signed)", with an example.

Footnote 2, on every "Truncate to zero": "“Truncate to zero” means that the floating-point
number will be converted to an integer by truncation toward zero. Thus 1.1 is converted to 1,
and –1.1 is converted to –1."

Footnote 3, on "Change precision": "Converts from the current precision available on the
evaluation stack to the precision specified by the instruction. If the stack has more precision
than the output size the conversion is performed using the IEC 60559:1989 “round-to-nearest”
mode to compute the low order bit of the result."

Footnote 4: "“Stop GC Tracking” means that, following the conversion, the item’s value will not
be reported to subsequent garbage-collection operations (and therefore will not be updated by
such operations)." No box of the printed table has the mark 4, so none has it here. -/
def ConversionTable (row : ConvertRow) (b : Kind) (x : Option ConvertBox) : Prop :=
  match row with
  | .short => Row b x truncateBox truncateBox truncateBox toZeroBox none none
  | .word => Row b x (some { action := .nop }) truncateBox truncateBox toZeroBox none none
  | .int64 =>
    Row b x (some { action := .signExtend }) (some { action := .nop })
      (some { action := .signExtend }) toZeroBox stopGCBox stopGCBox
  | .unsignedInt64 =>
    Row b x (some { action := .zeroExtend }) (some { action := .nop })
      (some { action := .zeroExtend }) toZeroBox stopGCBox stopGCBox
  | .nativeInt =>
    Row b x (some { action := .signExtend }) truncateBox (some { action := .nop }) toZeroBox
      stopGCBox stopGCBox
  | .nativeUnsignedInt =>
    Row b x (some { action := .zeroExtend }) truncateBox (some { action := .nop }) toZeroBox
      stopGCBox stopGCBox
  | .floats =>
    Row b x (some { action := .toFloat }) (some { action := .toFloat })
      (some { action := .toFloat }) (some { action := .changePrecision, footnote := some 3 })
      none none

/-- Table III.8 as a function, box by box. -/
def conversionTable : ConvertRow → Kind → Option ConvertBox
  | .short, .int32 => truncateBox
  | .short, .int64 => truncateBox
  | .short, .nativeInt => truncateBox
  | .short, .float => toZeroBox
  | .word, .int32 => some { action := .nop }
  | .word, .int64 => truncateBox
  | .word, .nativeInt => truncateBox
  | .word, .float => toZeroBox
  | .int64, .int32 => some { action := .signExtend }
  | .int64, .int64 => some { action := .nop }
  | .int64, .nativeInt => some { action := .signExtend }
  | .int64, .float => toZeroBox
  | .int64, .managed => stopGCBox
  | .int64, .object => stopGCBox
  | .unsignedInt64, .int32 => some { action := .zeroExtend }
  | .unsignedInt64, .int64 => some { action := .nop }
  | .unsignedInt64, .nativeInt => some { action := .zeroExtend }
  | .unsignedInt64, .float => toZeroBox
  | .unsignedInt64, .managed => stopGCBox
  | .unsignedInt64, .object => stopGCBox
  | .nativeInt, .int32 => some { action := .signExtend }
  | .nativeInt, .int64 => truncateBox
  | .nativeInt, .nativeInt => some { action := .nop }
  | .nativeInt, .float => toZeroBox
  | .nativeInt, .managed => stopGCBox
  | .nativeInt, .object => stopGCBox
  | .nativeUnsignedInt, .int32 => some { action := .zeroExtend }
  | .nativeUnsignedInt, .int64 => truncateBox
  | .nativeUnsignedInt, .nativeInt => some { action := .nop }
  | .nativeUnsignedInt, .float => toZeroBox
  | .nativeUnsignedInt, .managed => stopGCBox
  | .nativeUnsignedInt, .object => stopGCBox
  | .floats, .int32 => some { action := .toFloat }
  | .floats, .int64 => some { action := .toFloat }
  | .floats, .nativeInt => some { action := .toFloat }
  | .floats, .float => some { action := .changePrecision, footnote := some 3 }
  | .short, .managed | .short, .object | .word, .managed | .word, .object => none
  | .floats, .managed | .floats, .object => none

theorem conversionTable_iff (row : ConvertRow) (b : Kind) (x : Option ConvertBox) :
    ConversionTable row b x ↔ x = conversionTable row b := by
  cases row <;> cases b <;> exact Iff.rfl

/-! ## Examples

Of readings that no rule of the library uses. The rules' own examples run through the boxes
that a rule reads. -/

-- Finding F-134: `cgt.un` on two object references, by footnote 2; not the other ordered
-- comparisons, and not `cgt.un` where the box is shaded.
example : compareFor .cgt_un .object .object
    = some { only := some equalityOps, footnote := some 2 } := by decide
example : compareFor .clt_un .object .object = none := by decide
example : compareFor .cgt_un .nativeInt .managed = none := by decide
example : compareFor .bne_un_s .managed .nativeInt
    = some { only := some equalityOps, shaded := true } := by decide
example : compareFor .clt .managed .managed = some { footnote := some 1 } := by decide

-- `div` and `rem` have the boxes of `mul`.
example : binaryFor .div .int32 .nativeInt = some { result := .nativeInt } := by decide
example : binaryFor .rem .managed .int32 = none := by decide

-- `not`.
example : complement .int64 = some .int64 := by decide
example : complement .float = none := by decide

end Codicil.Numeric
