# Definitions

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

## Shared definitions, with their sources

A shared definition is a table, predicate or function that rules use, or will use, and that is more than a lookup of what the instruction or the method supplies. Each records the places in the sources it is written from. These are checked, as a rule's are, so that no amendment made by the [augments document](augments.md), the .NET runtime's addendum to ECMA-335, is overlooked. A definition may also record the findings its statement depends on (the open questions listed in [the index by finding](by-finding.md)), what a failure of the condition makes the code, and what it leaves out. A theorem is printed without its proof. The definitions are grouped by the file they are written in.

### Shared definitions in `Codicil/Tables/Numeric.lean`

<a id="Codicil.Numeric.BinaryTable"></a>

#### `Numeric.BinaryTable`

**With.** `Numeric.binaryTable`, `Numeric.binaryTable_iff`, `Numeric.Row`, `Numeric.NumericBox`, `Numeric.BinaryOp`, `Numeric.NumericBox.Admits`, `Numeric.NumericBox.admits`, `Numeric.NumericBox.admits_iff`, `Numeric.BinaryFor`, `Numeric.binaryFor`, `Numeric.binaryFor_iff`, `Numeric.mul_not_shaded`.

**Defines.** Table III.2, Binary Numeric Operations, and the table read for one instruction.

**Written from.**

- §III.1.5, paragraph 2 and Table III.2, printed page 302 ([§III.1.5](by-section.md#III.1.5))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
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
    BinaryTable a b x ↔ x = binaryTable a b
  -- proved in the file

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

/-- A box of Table III.2 that is not marked ✗: the result type; the instructions the box is
restricted to, or `none` for a box "holding simply a result type", which applies "to all five
instructions"; and whether it is shaded. No box of the table has a footnote. -/
structure NumericBox where
  result : Kind
  only : Option (List BinaryOp) := none
  shaded : Bool := false
  deriving DecidableEq, Repr

/-- The instructions Table III.2 is for: "Table III.2 shows the result type for A op B—where
op is add, div, mul, rem, or sub" (§III.1.5, paragraph 2). -/
inductive BinaryOp where
  | add | div | mul | rem | sub
  deriving DecidableEq, Repr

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
    box.Admits op ↔ box.admits op = true
  -- proved in the file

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
    BinaryFor op a b box ↔ binaryFor op a b = some box
  -- proved in the file

/-- No box of Table III.2 that admits `mul` is shaded. -/
theorem mul_not_shaded (a b : Kind) (box : NumericBox) (h : binaryFor .mul a b = some box) :
    box.shaded = false
  -- proved in the file
```

<a id="Codicil.Numeric.ComparisonTable"></a>

#### `Numeric.ComparisonTable`

**With.** `Numeric.comparisonTable`, `Numeric.comparisonTable_iff`, `Numeric.comparisonTable_symmetric`, `Numeric.CompareBox`, `Numeric.CompareOp`, `Numeric.equalityOps`, `Numeric.CompareBox.Admits`, `Numeric.CompareBox.admits`, `Numeric.CompareBox.admits_iff`, `Numeric.CompareFor`, `Numeric.compareFor`, `Numeric.compareFor_iff`.

**Defines.** Table III.4, Binary Comparison or Branch Operations, with its footnotes, and the table read for one instruction.

**Written from.**

- §III.1.5, the paragraph before Table III.4, Table III.4 and footnotes 1-2, printed pages 302-303 ([§III.1.5](by-section.md#III.1.5))
- §I.12.1.4, the paragraph "Load constant", last sentence ("[.s]") ([§I.12.1.4](by-section.md#I.12.1.4))

**Depends on.** [F-224](by-finding.md#f-224), [F-134](by-finding.md#f-134).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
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
    ComparisonTable a b x ↔ x = comparisonTable a b
  -- proved in the file

/-- Table III.4 is symmetric. -/
theorem comparisonTable_symmetric (a b : Kind) : comparisonTable a b = comparisonTable b a
  -- proved in the file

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

/-- The instructions Table III.4 is for: "Used for beq, beq.s, bge, bge.s, bge.un, bge.un.s,
bgt, bgt.s, bgt.un, bgt.un.s, ble, ble.s, ble.un, ble.un.s, blt, blt.s, blt.un, blt.un.s,
bne.un, bne.un.s, ceq, cgt, cgt.un, clt, clt.un." (§III.1.5) -/
inductive CompareOp where
  | beq | beq_s | bge | bge_s | bge_un | bge_un_s | bgt | bgt_s | bgt_un | bgt_un_s
  | ble | ble_s | ble_un | ble_un_s | blt | blt_s | blt_un | blt_un_s | bne_un | bne_un_s
  | ceq | cgt | cgt_un | clt | clt_un
  deriving DecidableEq, Repr

/-- The instructions that every box of Table III.4 with a list lists: "beq[.s], bne.un[.s],
ceq". -/
def equalityOps : List CompareOp := [.beq, .beq_s, .bne_un, .bne_un_s, .ceq]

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
    box.Admits op ↔ box.admits op = true
  -- proved in the file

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
    CompareFor op a b box ↔ compareFor op a b = some box
  -- proved in the file
```

<a id="Codicil.Numeric.IntegerTable"></a>

#### `Numeric.IntegerTable`

**With.** `Numeric.integerTable`, `Numeric.integerTable_iff`, `Numeric.integerTable_symmetric`, `Numeric.Complement`, `Numeric.complement`, `Numeric.complement_iff`.

**Defines.** Table III.5, Integer Operations, and its unary reading for not.

**Written from.**

- §III.1.5, the paragraph before Table III.5 and Table III.5, printed page 303 ([§III.1.5](by-section.md#III.1.5))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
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
    IntegerTable a b x ↔ x = integerTable a b
  -- proved in the file

/-- Table III.5 is symmetric. -/
theorem integerTable_symmetric (a b : Kind) : integerTable a b = integerTable b a
  -- proved in the file

/-- Table III.5 read for `not`: "The not instruction is unary and returns the same type as the
input." (§III.1.5, the paragraph before the table) -/
def Complement (a : Kind) (x : Option Kind) : Prop :=
  Row a x (some .int32) (some .int64) (some .nativeInt) none none none

/-- `Complement` as a function: the box of the table for the type taken twice. -/
def complement (a : Kind) : Option Kind := integerTable a a

theorem complement_iff (a : Kind) (x : Option Kind) : Complement a x ↔ x = complement a
  -- proved in the file
```

<a id="Codicil.Numeric.ShiftTable"></a>

#### `Numeric.ShiftTable`

**With.** `Numeric.shiftTable`, `Numeric.shiftTable_iff`, `Numeric.integerTable_shiftTable_differ`.

**Defines.** Table III.6, Shift Operations, and where it and Table III.5 disagree.

**Written from.**

- §III.1.5, the paragraph before Table III.6 and Table III.6, printed pages 303-304 ([§III.1.5](by-section.md#III.1.5))

**Depends on.** [F-127](by-finding.md#f-127).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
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
    ShiftTable a b x ↔ x = shiftTable a b
  -- proved in the file

/-- Tables III.5 and III.6 disagree on exactly four pairs (finding F-127): int32 by native int,
where they give different result types; int64 by int32 and by native int, which only Table III.6
admits; and int64 by int64, which only Table III.5 admits. -/
theorem integerTable_shiftTable_differ (a b : Kind) :
    integerTable a b ≠ shiftTable a b ↔
      (a = .int32 ∧ b = .nativeInt) ∨ (a = .int64 ∧ (b = .int32 ∨ b = .nativeInt ∨ b = .int64))
  -- proved in the file
```

<a id="Codicil.Numeric.ConversionTable"></a>

#### `Numeric.ConversionTable`

**With.** `Numeric.conversionTable`, `Numeric.conversionTable_iff`, `Numeric.ConvertRow`, `Numeric.ConvertAction`, `Numeric.ConvertBox`, `Numeric.truncateBox`, `Numeric.toZeroBox`, `Numeric.stopGCBox`.

**Defines.** Table III.8, Conversion Operations, with its footnotes.

**Written from.**

- §III.1.5, the paragraph before Table III.8, Table III.8 and footnotes 1-4, printed pages 304-305 ([§III.1.5](by-section.md#III.1.5))

**Depends on.** [F-130](by-finding.md#f-130), [F-131](by-finding.md#f-131), [F-132](by-finding.md#f-132), [F-136](by-finding.md#f-136).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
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
    ConversionTable row b x ↔ x = conversionTable row b
  -- proved in the file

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
```

### Shared definitions in `Codicil/Families/Numeric.lean`

#### [`Numeric.KindOf`](definitions.md#Codicil.Numeric.KindOf)

**With.** `Numeric.kindOf`, `Numeric.kindOf_iff`, `Numeric.Kind`, `Numeric.KindsOf`, `Numeric.kindsOf`, `Numeric.kindsOf_iff`, `Numeric.kindOf_intermediate`.

**Defines.** which of the six types tracked by the CLI a type counts as.

**Written from.**

- §III.1.5, paragraph 1 ("The types tracked by the CLI are: int32, int64, native int, F, O, and &.") ([§III.1.5](by-section.md#III.1.5))
- §III.1.1, the list of basic CLI types ([§III.1.1](by-section.md#III.1.1))
- §III.1.1.1, the opening list, and the items "Short integers", "Unsigned integers" and "Floating-point numbers" ([§III.1.1.1](by-section.md#III.1.1.1))
- §III.1.5, the paragraph before Table III.5, sentence 4 ("the CLI makes no distinction between signed and unsigned integers on the stack") ([§III.1.5](by-section.md#III.1.5))
- §I.12.1, the paragraph after Table I.6 ([§I.12.1](by-section.md#I.12.1))
- §I.12.1.1.1, last paragraph ([§I.12.1.1.1](by-section.md#I.12.1.1.1))
- §I.12.1.1.2, paragraphs 1-2 (O and &) ([§I.12.1.1.2](by-section.md#I.12.1.1.2))
- §I.12.3.2.1, paragraph 3, the list of what the evaluation stack holds ([§I.12.3.2.1](by-section.md#I.12.3.2.1))
- Augments, Transient pointers, “Transient pointers”, amending §I.12.3.2.1 ([§I.12.3.2.1](by-section.md#I.12.3.2.1))
- §III.1.1.5.1, paragraphs 1-2 ([§III.1.1.5.1](by-section.md#III.1.1.5.1))
- §I.8.7, Definitions, "The underlying type of a type T", "The intermediate type of a type T", and "A type T is a reference type if and only if" ([§I.8.7](by-section.md#I.8.7))
- §I.8.9, the note after the list of explicit type definers ("Array types, explicitly defined object types, and boxed types are object types") ([§I.8.9](by-section.md#I.8.9))
- §I.8.2.4, the list of boxable types, item 1 ([§I.8.2.4](by-section.md#I.8.2.4))
- Augments, Ref Fields, “I.8.6.1.1”, amending §I.8.6.1.1 ([§I.8.6.1.1](by-section.md#I.8.6.1.1))
- §III.1.8.1.1, the paragraph "In the verification semantics" ([§III.1.8.1.1](by-section.md#III.1.8.1.1))
- §III.1.8.1.2.1, paragraphs 1-3, and the informative table ([§III.1.8.1.2.1](by-section.md#III.1.8.1.2.1))
- §III.1.8.1.2.2, paragraph 1 (controlled-mutability managed pointers) ([§III.1.8.1.2.2](by-section.md#III.1.8.1.2.2))
- §III.3.41, Verifiability, sentence 1 ([§III.3.41](by-section.md#III.3.41))
- §III.3.45, Description, sentence 1 ([§III.3.45](by-section.md#III.3.45))
- §III.4.1, Verifiability, sentences 2-3 ([§III.4.1](by-section.md#III.4.1))

**Depends on.** [F-007](by-finding.md#f-007), [F-121](by-finding.md#f-121), [F-122](by-finding.md#f-122), [F-129](by-finding.md#f-129).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Numeric.ExplicitAddress"></a>

#### `Numeric.ExplicitAddress`

**With.** `Numeric.explicitAddress`, `Numeric.explicitAddress_iff`.

**Defines.** whether a type on the stack is an unmanaged pointer type.

**Written from.**

- §III.1.1.5.1, paragraph 1 ([§III.1.1.5.1](by-section.md#III.1.1.5.1))

**Depends on.** [F-011](by-finding.md#f-011), [F-123](by-finding.md#f-123).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The type is an unmanaged pointer type. A value has such a type on the stack only under the
reading of the library's finding F-011 that keeps it apart (`Reading.unmanagedAsOwnType`). -/
def ExplicitAddress (t : Ty) : Prop := ∃ v, t = .unmanaged v

/-- The executable form of `ExplicitAddress`. -/
def explicitAddress : Ty → Bool
  | .unmanaged _ => true
  | _ => false

theorem explicitAddress_iff (t : Ty) : ExplicitAddress t ↔ explicitAddress t = true
  -- proved in the file
```

<a id="Codicil.Numeric.White"></a>

#### `Numeric.White`

**With.** `Numeric.white`, `Numeric.white_iff`, `Numeric.StackType`, `Numeric.stackType`, `Numeric.stackType_iff`, `Numeric.white_isSome`, `Numeric.mul_white`, `Numeric.integerTable_stackType`, `Numeric.shiftTable_stackType`.

**Defines.** the type on the stack that an unshaded box gives.

**Written from.**

- §III.1.5, paragraph 2 and Tables III.2, III.5 and III.6, the result types in the boxes ([§III.1.5](by-section.md#III.1.5))

**Depends on.** [F-139](by-finding.md#f-139).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The box of Table III.2 is not shaded, and its result has type `t` on the stack. -/
def White (box : NumericBox) (t : Ty) : Prop := box.shaded = false ∧ StackType box.result t

/-- The executable form of `White`. -/
def white (box : NumericBox) : Option Ty :=
  if box.shaded then none else stackType box.result

theorem white_iff (box : NumericBox) (t : Ty) : White box t ↔ white box = some t
  -- proved in the file

/-- The type on the stack of a result of kind `k`, for the kinds that an unshaded box gives. For
& and O there is none: no unshaded box gives either (finding F-139). -/
def StackType (k : Kind) (t : Ty) : Prop :=
  match k with
  | .int32 => t = int32
  | .int64 => t = int64
  | .nativeInt => t = nativeInt
  | .float => t = .floating
  | .managed | .object => False

/-- The executable form of `StackType`. -/
def stackType : Kind → Option Ty
  | .int32 => some int32
  | .int64 => some int64
  | .nativeInt => some nativeInt
  | .float => some .floating
  | .managed => none
  | .object => none

theorem stackType_iff (k : Kind) (t : Ty) : StackType k t ↔ stackType k = some t
  -- proved in the file

/-- For a box of Table III.2, `white` fails exactly when the box is shaded. -/
theorem white_isSome (a b : Kind) (box : NumericBox) (h : binaryTable a b = some box) :
    (white box).isSome = !box.shaded
  -- proved in the file

/-- Every box of Table III.2 that admits `mul` gives a type: for `mul`, `white` rejects nothing
that the table admits. -/
theorem mul_white (a b : Kind) (box : NumericBox) (h : binaryFor .mul a b = some box) :
    (white box).isSome = true
  -- proved in the file

/-- Every box of Table III.5 that is not marked ✗ gives a type. -/
theorem integerTable_stackType (a b k : Kind) (h : integerTable a b = some k) :
    (stackType k).isSome = true
  -- proved in the file

/-- Every box of Table III.6 that is not marked ✗ gives a type. -/
theorem shiftTable_stackType (a b k : Kind) (h : shiftTable a b = some k) :
    (stackType k).isSome = true
  -- proved in the file
```

### Shared definitions in `Codicil/Tables/Objects.lean`

<a id="Codicil.Objects.SignatureRow"></a>

#### `Objects.SignatureRow`

**With.** `Objects.StackColumn`, `Objects.Mark`, `Objects.SignatureBox`, `Objects.SignatureBoxes`, `Objects.SignatureTable`, `Objects.signatureTable`, `Objects.signatureTable_iff`, `Objects.signatureTable_shaded`, `Objects.signatureNotes`, `Objects.signatureFurtherNotes`, `Objects.notedCoercion`, `Objects.notedCoercion_printed`.

**Defines.** Table III.9, Signature Matching, with its notes, and the one example of a difference that the augments document gives.

**Written from.**

- §III.1.6, the paragraph before Table III.9, Table III.9 and its notes, printed pages 305-306 ([§III.1.6](by-section.md#III.1.6))
- Augments, Implict argument coercion rules, “Implict argument coercion rules”, amending §III.1.6 ([§III.1.6](by-section.md#III.1.6))

**Depends on.** [F-160](by-finding.md#f-160).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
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
    SignatureTable r c x ↔ x = signatureTable r c
  -- proved in the file

/-- One box is shaded: a managed pointer in the signature, and a native int on the stack. -/
theorem signatureTable_shaded (r : SignatureRow) (c : StackColumn) :
    (signatureTable r c).shaded = true ↔ r = .byref ∧ c = .nativeInt
  -- proved in the file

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
    signatureTable notedCoercion.1 notedCoercion.2.1 = tick notedCoercion.2.2.1
  -- proved in the file
```

<a id="Codicil.Objects.Variant"></a>

#### `Objects.Variant`

**With.** `Objects.ldindVariants`, `Objects.stindVariants`, `Objects.stelemVariants`, `Objects.typeOf`.

**Defines.** the instruction variant tables of ldind, stind and stelem.

**Written from.**

- §III.3.42, the instruction variant table, printed page 367 ([§III.3.42](by-section.md#III.3.42))
- §III.3.62, the instruction variant table, printed page 388 ([§III.3.62](by-section.md#III.3.62))
- §III.4.27, the instruction variant table, printed page 425 ([§III.4.27](by-section.md#III.4.27))

**Depends on.** [F-162](by-finding.md#f-162), [F-172](by-finding.md#f-172).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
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
```

### Shared definitions in `Codicil/Families/Objects.lean`

<a id="Codicil.Objects.Points"></a>

#### `Objects.Points`

**With.** `Objects.points`, `Objects.points_iff`, `Objects.kindOf_points`, `Objects.points_of_kindOf`, `Objects.Address`, `Objects.address`, `Objects.address_iff`, `Objects.Count`, `Objects.count`, `Objects.count_iff`.

**Defines.** what a managed pointer points to, and which values are an address, a count or an index.

**Written from.**

- §III.1.8.1.2.2, paragraph 2, items 1-2 ([§III.1.8.1.2.2](by-section.md#III.1.8.1.2.2))
- §III.3.42, Description, paragraph 1 ([§III.3.42](by-section.md#III.3.42))
- §III.4.20, Description, sentence 2 ([§III.4.20](by-section.md#III.4.20))
- §III.4.27, Description, sentence 1 ([§III.4.27](by-section.md#III.4.27))

**Depends on.** [F-149](by-finding.md#f-149).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `t` is a managed pointer to `v`, an ordinary or a controlled-mutability one
(§III.1.8.1.2.2, paragraph 2, items 1-2). -/
def Points (t v : Ty) : Prop := t = .byref v ∨ t = .controlled v

/-- The executable form of `Points`. -/
def points : Ty → Option Ty
  | .byref v | .controlled v => some v
  | _ => none

theorem points_iff (t v : Ty) : Points t v ↔ points t = some v
  -- proved in the file

/-- A value that is a managed pointer is of kind &. -/
theorem kindOf_points (t v : Ty) (h : Points t v) : Numeric.kindOf t = some .managed
  -- proved in the file

/-- And a value of kind & is a managed pointer to something. -/
theorem points_of_kindOf (t : Ty) (h : Numeric.kindOf t = some .managed) : ∃ v, Points t v
  -- proved in the file

/-- The value is an address: a native int, or a managed pointer of either sort. -/
def Address (t : Ty) : Prop := Numeric.KindOf t .nativeInt ∨ Numeric.KindOf t .managed

/-- The executable form of `Address`. -/
def address (t : Ty) : Bool :=
  match Numeric.kindOf t with
  | some .nativeInt | some .managed => true
  | _ => false

theorem address_iff (t : Ty) : Address t ↔ address t = true
  -- proved in the file

/-- The value is a count or an index: an int32 or a native int. -/
def Count (t : Ty) : Prop := Numeric.KindOf t .int32 ∨ Numeric.KindOf t .nativeInt

/-- The executable form of `Count`. -/
def count (t : Ty) : Bool :=
  match Numeric.kindOf t with
  | some .int32 | some .nativeInt => true
  | _ => false

theorem count_iff (t : Ty) : Count t ↔ count t = true
  -- proved in the file
```

<a id="Codicil.Objects.Holder"></a>

#### `Objects.Holder`

**With.** `Objects.holder`, `Objects.holder_iff`, `Objects.ObjectSuits`, `Objects.HasField`.

**Defines.** whether the obj of ldflda or stfld suits the class of the field, and has the field.

**Written from.**

- §III.4.11, Correctness, and Verifiability, sentence 2 ([§III.4.11](by-section.md#III.4.11))
- §III.4.28, Correctness, and Verifiability, sentence 2 ([§III.4.28](by-section.md#III.4.28))
- §III.1.8.1.2.1, paragraph 3 ([§III.1.8.1.2.1](by-section.md#III.1.8.1.2.1))
- §I.8.10.1, paragraph 1 ([§I.8.10.1](by-section.md#I.8.10.1))

**Depends on.** [F-152](by-finding.md#f-152), [F-153](by-finding.md#f-153), [F-150](by-finding.md#f-150).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The type whose field `obj` reaches: what a managed pointer points to, and otherwise the type
itself. -/
def Holder (obj v : Ty) : Prop := Points obj v ∨ ((∀ x, ¬ Points obj x) ∧ v = obj)

/-- The executable form of `Holder`. -/
def holder (obj : Ty) : Ty := (points obj).getD obj

theorem holder_iff (obj v : Ty) : Holder obj v ↔ v = holder obj
  -- proved in the file

/-- `obj` suits the class of the field (finding F-152): it is of the null type and the class is a
reference type; or it is a native int, of which nothing is tested; or the type it reaches is
compatible-with the class. -/
def ObjectSuits (p : Program) (rd : Reading) (obj owner : Ty) : Prop :=
  (obj = .null ∧ Reference owner) ∨ Numeric.KindOf obj .nativeInt ∨
    Holds p rd (.sig (holder obj) owner)

/-- `obj` has the field (finding F-153). For an instance field the type it reaches is
verifier-assignable-to the class that declares it, which the null type is where that is a
reference type. For a static field the two types are the same: they have one verification type,
since that is how a managed pointer names what it points to. -/
def HasField (p : Program) (rd : Reading) (obj : Ty) (f : Field) : Prop :=
  if f.isStatic then
    (obj = .null ∧ Reference f.owner) ∨ verificationIn rd (holder obj) = verificationIn rd f.owner
  else VerifierIn p rd (holder obj) f.owner
```

<a id="Codicil.Objects.Parameter"></a>

#### `Objects.Parameter`

**With.** `Objects.parameter`, `Objects.parameter_iff`, `Objects.BoxedForm`, `Objects.boxedForm`, `Objects.boxedForm_iff`, `Objects.Boxable`, `Objects.boxable`, `Objects.boxable_iff`.

**Defines.** the type that box and isinst track for a type operand, and which types are boxable.

**Written from.**

- §III.4.1, Verifiability, sentences 2-3 ([§III.4.1](by-section.md#III.4.1))
- §III.4.6, Description, paragraph 1 ([§III.4.6](by-section.md#III.4.6))
- §I.8.2.4, the paragraph that defines nullable types, the list of boxable types and the sentence after it ([§I.8.2.4](by-section.md#I.8.2.4))

**Depends on.** [F-033](by-finding.md#f-033), [F-147](by-finding.md#f-147), [F-148](by-finding.md#f-148).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The type is a generic parameter. -/
def Parameter (t : Ty) : Prop := ∃ n, t = .param n

/-- The executable form of `Parameter`. -/
def parameter : Ty → Bool
  | .param _ => true
  | _ => false

theorem parameter_iff (t : Ty) : Parameter t ↔ parameter t = true
  -- proved in the file

/-- `BoxedForm nullable t u`: for the type operand `t`, `box` and `isinst` track `u`. `nullable t`
is `some a` where `t` is `System.Nullable<a>` (§I.8.2.4), which the program gives. "When typeTok
represents a non-nullable value type or a generic parameter, the resulting type is “boxed”
typeTok; when typeTok is Nullable<T>, the resulting type is “boxed” T. When typeTok is a
reference type, the resulting type is typeTok." (§III.4.1, Verifiability) -/
inductive BoxedForm (nullable : Ty → Option Ty) : Ty → Ty → Prop where
  | ofNullable {t a : Ty} : nullable t = some a → BoxedForm nullable t (.boxed a)
  | ofValue {t : Ty} : nullable t = none → ValueType t → BoxedForm nullable t (.boxed t)
  | ofParameter {t : Ty} : nullable t = none → Parameter t → BoxedForm nullable t (.boxed t)
  | ofOther {t : Ty} : nullable t = none → ¬ ValueType t → ¬ Parameter t → BoxedForm nullable t t

/-- The executable form of `BoxedForm`. -/
def boxedForm (nullable : Ty → Option Ty) (t : Ty) : Ty :=
  match nullable t with
  | some a => .boxed a
  | none => if valueType t || parameter t then .boxed t else t

theorem boxedForm_iff (nullable : Ty → Option Ty) (t u : Ty) :
    BoxedForm nullable t u ↔ u = boxedForm nullable t
  -- proved in the file

/-- The type is boxable (§I.8.2.4): a value type other than a typed reference, a reference type
of §I.8.7, or a generic parameter. -/
def Boxable (t : Ty) : Prop := HasBoxedForm t ∨ Reference t

/-- The executable form of `Boxable`. -/
def boxable (t : Ty) : Bool := hasBoxedForm t || reference t

theorem boxable_iff (t : Ty) : Boxable t ↔ boxable t = true
  -- proved in the file
```

### Shared definitions in `Codicil/Families/Newobj.lean`

#### [`Newobj.Each`](definitions.md#Codicil.Newobj.Each)

**With.** `Newobj.each`, `Newobj.each_iff`, `Newobj.Signature`, `Newobj.DelegateAssignable`, `Newobj.delegateAssignable`, `Newobj.delegateAssignable_iff`.

**Defines.** delegate-assignable-to.

**Written from.**

- §II.14.6.1, paragraphs 3 and 5, and the definition of delegate-assignable-to, rules 1-4 ([§II.14.6.1](by-section.md#II.14.6.1))
- Augments, Function Pointer Type Identity, “I.8.7 Assignment compatibility”, amending §I.8.7 ([§I.8.7](by-section.md#I.8.7))

**Depends on.** [F-043](by-finding.md#f-043), [F-044](by-finding.md#f-044), [F-052](by-finding.md#f-052).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Newobj.DelegateType"></a>

#### `Newobj.DelegateType`

**With.** `Newobj.delegateType`, `Newobj.delegateType_iff`, `Newobj.delegateParams`, `Newobj.parameters`, `Newobj.ArgumentCorrect`, `Newobj.ArgumentsCorrect`, `Newobj.ArgumentsVerifiable`, `Newobj.TargetSuits`, `Newobj.methodPointer`, `Newobj.boxedValue`.

**Defines.** which arguments of a constructor are correct and which verifiable, and which target suits a method.

**Written from.**

- §III.4.21, Correctness and Verifiability ([§III.4.21](by-section.md#III.4.21))
- §III.1.6, paragraph 2 ([§III.1.6](by-section.md#III.1.6))
- §II.14.6, paragraph 1, and the list of the delegate methods, item 1 ([§II.14.6](by-section.md#II.14.6))
- §II.14.6.1, the list of conditions for a binding, item 2 ([§II.14.6.1](by-section.md#II.14.6.1))

**Depends on.** [F-164](by-finding.md#f-164), [F-168](by-finding.md#f-168), [F-166](by-finding.md#f-166), [F-176](by-finding.md#f-176).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The type is a delegate type. -/
def DelegateType (t : Ty) : Prop := ∃ n a, t = .named .delegate n a

/-- The executable form of `DelegateType`. -/
def delegateType : Ty → Bool
  | .named .delegate _ _ => true
  | _ => false

theorem delegateType_iff (t : Ty) : DelegateType t ↔ delegateType t = true
  -- proved in the file

/-- "The instance constructor … shall take exactly two parameters, the first having type
System.Object, and the second having type System.IntPtr." (§II.14.6) -/
def delegateParams (p : Program) : List Ty := [.named .classType p.objectName .nil, Numeric.nativeInt]

/-- The parameters of the constructor. For a delegate they are fixed. -/
def parameters (p : Program) (c : Ctor) : List Ty :=
  if delegateType c.owner then delegateParams p else c.params

/-- An argument is correct for a parameter (finding F-164). -/
def ArgumentCorrect (p : Program) (rd : Reading) (a t : Ty) : Prop :=
  VerifierIn p rd a t ∨ (Numeric.kindOf a = some .nativeInt ∧ managed rd t = true)

/-- The arguments are correct: for a delegate (`delegate`), the target for its parameter, and a
method pointer or a native int for the other (finding F-168); otherwise each for its parameter. -/
def ArgumentsCorrect (p : Program) (rd : Reading) (delegate : Bool) (args params : List Ty) :
    Prop :=
  match delegate, args with
  | true, [target, function] =>
    ArgumentCorrect p rd target (.named .classType p.objectName .nil) ∧
      (methodPointer function = true ∨ Numeric.kindOf function = some .nativeInt)
  | true, _ => False
  | false, _ => Each (ArgumentCorrect p rd) args params

/-- For an object that is not a delegate, each argument is verifier-assignable-to its parameter. -/
def ArgumentsVerifiable (p : Program) (rd : Reading) (delegate : Bool) (args params : List Ty) :
    Prop :=
  match delegate with
  | true => True
  | false => Each (VerifierIn p rd) args params

/-- The target suits the function: for an instance method it is verifier-assignable-to the this
signature, and for a static method it is of the null type. -/
def TargetSuits (p : Program) (rd : Reading) (this : Option Ty) (target : Ty) : Prop :=
  match this with
  | none => target = .null
  | some t => VerifierIn p rd target t

/-- `t` is a method pointer. -/
def methodPointer : Ty → Bool
  | .method _ _ _ _ => true
  | _ => false

/-- `t` is a boxed value type. -/
def boxedValue : Ty → Bool
  | .boxed v => boxableValue v
  | _ => false
```

### Shared definitions in `Codicil/Types/Types.lean`

#### [`Types.Ty`](definitions.md#Codicil.Types.Ty)

**With.** `Types.Args`, `Types.Width`, `Types.TypeKind`, `Types.ArrayShape`, `Types.ConventionKey`, `Types.Receiver`, `Types.Variance`, `Types.Program`, `Types.Args.length`.

**Defines.** the types, and what a program declares about them.

**Written from.**

- §I.8.7, Notation ("T is of the form N<{Xi ← Ti}>") ([§I.8.7](by-section.md#I.8.7))
- §I.8.7, "For the purpose of type compatibility when determining a type from a signature", items i-iv ([§I.8.7](by-section.md#I.8.7))
- Augments, Function Pointer Type Identity, “I.8.7 Assignment compatibility”, amending §I.8.7 ([§I.8.7](by-section.md#I.8.7))
- Augments, Ref Fields, “I.8.7”, amending §I.8.7 ([§I.8.7](by-section.md#I.8.7))
- §I.8.7, Informative text, the six type subsets, and "Treatment of floating-point types", paragraph 1 ([§I.8.7](by-section.md#I.8.7))
- §I.8.7, Definitions, direct base class rule 3 and interfaces directly implemented rule 1 ("with any occurrence of X1,...,Xn in S1,...,Sm replaced by the corresponding T1,...,Tn") ([§I.8.7](by-section.md#I.8.7))
- §I.8.2.2, Table I.1 ([§I.8.2.2](by-section.md#I.8.2.2))
- §I.8.2.1.1, paragraph 1 (managed pointers) ([§I.8.2.1.1](by-section.md#I.8.2.1.1))
- Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1 ([§I.8.2.1.1](by-section.md#I.8.2.1.1))
- §I.8.9.1, the paragraph after CLS Rule 16 (vectors, general arrays, "Zero-dimensional arrays are not supported") ([§I.8.9.1](by-section.md#I.8.9.1))
- §I.8.9.2, paragraph 1 (unmanaged pointers) ([§I.8.9.2](by-section.md#I.8.9.2))
- Augments, Ref Fields, “I.8.9.2”, amending §I.8.9.2 ([§I.8.9.2](by-section.md#I.8.9.2))
- §II.14.3, paragraph 1 (the underlying integer types of an enum) ([§II.14.3](by-section.md#II.14.3))
- §II.9.5, paragraphs 1-2 (variance) ([§II.9.5](by-section.md#II.9.5))
- §I.8.7.1, method-signature compatible-with, rules 1-2 and the note to rule 1 ([§I.8.7.1](by-section.md#I.8.7.1))
- §III.1.8.1.1, the paragraphs on boxed types and boxed generic parameters ([§III.1.8.1.1](by-section.md#III.1.8.1.1))
- §III.1.8.1.2.1, paragraph 3 (the null type) ([§III.1.8.1.2.1](by-section.md#III.1.8.1.2.1))
- §III.1.8.1.2.2, paragraph 1 (controlled-mutability managed pointers) ([§III.1.8.1.2.2](by-section.md#III.1.8.1.2.2))

**Depends on.** [F-044](by-finding.md#f-044), [F-046](by-finding.md#f-046), [F-047](by-finding.md#f-047), [F-050](by-finding.md#f-050).

**Left out.** Custom modifiers (ignored by §I.8.7, item iii); array bounds; whether a type may occur where it is used; the instantiation of a generic declaration, which is taken as input, already applied, and is not checked.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Types.BoxableValue`](definitions.md#Codicil.Types.BoxableValue)

**With.** `Types.boxableValue`, `Types.boxableValue_iff`, `Types.BoxableValue.valueType`.

**Defines.** the value types that can be boxed: every value type but a typed reference.

**Written from.**

- §I.8.2.4, the list of boxable types, item 1 ("A value type (including instantiations of generic value types) excluding typed references") ([§I.8.2.4](by-section.md#I.8.2.4))
- §I.8.6.1.3, paragraph 4 ("It shall not be boxed") ([§I.8.6.1.3](by-section.md#I.8.6.1.3))
- Augments, Ref Fields, “I.8.6.1.3”, amending §I.8.6.1.3 ([§I.8.6.1.3](by-section.md#I.8.6.1.3))
- §I.8.6.1.1, paragraph 1, to which the augments document adds the paragraphs on the typed reference ([§I.8.6.1.1](by-section.md#I.8.6.1.1))
- Augments, Ref Fields, “I.8.6.1.1”, amending §I.8.6.1.1 ([§I.8.6.1.1](by-section.md#I.8.6.1.1))

**Depends on.** [F-033](by-finding.md#f-033).

**Written by.** One author, after a decision of the maintainer. The reader who reconciled the two blind authors' drafts wrote this definition afterwards, to carry out the decision. It is not the product of two independent readings.

#### [`Types.ValueType`](definitions.md#Codicil.Types.ValueType)

**With.** `Types.valueType`, `Types.valueType_iff`, `Types.HasBoxedForm`, `Types.hasBoxedForm`, `Types.hasBoxedForm_iff`.

**Defines.** the value types, and the types whose boxed form is defined.

**Written from.**

- §I.8.2.4, paragraph 1, sentence 1 ("For every value type, the CTS defines a corresponding reference type called the boxed type.") ([§I.8.2.4](by-section.md#I.8.2.4))
- §I.8.2.4, the list of boxable types, item 1 ("A value type (including instantiations of generic value types) excluding typed references") ([§I.8.2.4](by-section.md#I.8.2.4))
- §I.8.6.1.3, paragraph 4 ("It shall not be boxed") ([§I.8.6.1.3](by-section.md#I.8.6.1.3))
- Augments, Ref Fields, “I.8.6.1.3”, amending §I.8.6.1.3 ([§I.8.6.1.3](by-section.md#I.8.6.1.3))
- §I.8.6.1.1, paragraph 1, to which the augments document adds the paragraphs on the typed reference ([§I.8.6.1.1](by-section.md#I.8.6.1.1))
- Augments, Ref Fields, “I.8.6.1.1”, amending §I.8.6.1.1 ([§I.8.6.1.1](by-section.md#I.8.6.1.1))
- §III.1.8.1.1, the paragraph "In the verification semantics" ("This notion of boxed type is extended to generic parameters") ([§III.1.8.1.1](by-section.md#III.1.8.1.1))
- §III.4.1, Description and Verifiability (the result of box for a value type, a generic parameter and a reference type) ([§III.4.1](by-section.md#III.4.1))
- §I.8.9, the list of explicit type definers ([§I.8.9](by-section.md#I.8.9))
- §I.8.2.2, Table I.1 ([§I.8.2.2](by-section.md#I.8.2.2))

**Depends on.** [F-033](by-finding.md#f-033).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Types.ArityOk"></a>

#### `Types.ArityOk`

**With.** `Types.arityOk`, `Types.arityOk_iff`.

**Defines.** whether a named type has as many arguments as its declaration has generic parameters.

**Written from.**

- §I.8.7, Notation ("N is declared with generic parameters X1,...,Xn") ([§I.8.7](by-section.md#I.8.7))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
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

theorem arityOk_iff (p : Program) (t : Ty) : ArityOk p t ↔ arityOk p t = true
  -- proved in the file
```

#### [`Types.Reading`](definitions.md#Codicil.Types.Reading)

**With.** `Types.UnmanagedReading`, `Types.Reading.working`, `Types.Reading.vectorsInRule6`, `Types.Reading.controlledAsOrdinary`, `Types.Reading.unmanagedNativeAtIntermediate`, `Types.Reading.unmanagedAsOwnType`.

**Defines.** the readings of the questions that change the relations, and the working choices.

**Written from.**

- §I.8.7.1, rules 5 and 6 ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7, Definitions, "The verification type", rule 2 ([§I.8.7](by-section.md#I.8.7))
- §I.8.7.2, rules 1 and 2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §III.1.8.1.2.2, paragraph 1 ([§III.1.8.1.2.2](by-section.md#III.1.8.1.2.2))
- §I.12.1.1.1, last paragraph ([§I.12.1.1.1](by-section.md#I.12.1.1.1))

**Depends on.** [F-011](by-finding.md#f-011), [F-030](by-finding.md#f-030), [F-032](by-finding.md#f-032).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

### Shared definitions in `Codicil/Types/Functions.lean`

#### [`Types.Underlying`](definitions.md#Codicil.Types.Underlying)

**With.** `Types.underlying`, `Types.underlying_iff`.

**Defines.** the underlying type of a type.

**Written from.**

- §I.8.7, Definitions, "The underlying type of a type T", rules 1-2 ([§I.8.7](by-section.md#I.8.7))
- §II.14.3, paragraph 1 (the underlying integer types, bool and char among them) ([§II.14.3](by-section.md#II.14.3))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Types.Reduced`](definitions.md#Codicil.Types.Reduced)

**With.** `Types.reduced`, `Types.reduced_iff`.

**Defines.** the reduced type of a type.

**Written from.**

- §I.8.7, Definitions, "The reduced type of a type T", rules 1a-1e and 2, and the note after them ([§I.8.7](by-section.md#I.8.7))
- §I.8.7, Informative text, "reduced types" ("The reduced types are a subset of the underlying types") ([§I.8.7](by-section.md#I.8.7))

**Depends on.** [F-037](by-finding.md#f-037).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Types.Pointee`](definitions.md#Codicil.Types.Pointee)

**With.** `Types.pointee`, `Types.pointee_iff`.

**Defines.** what a managed pointer points to in its verification type, under each reading; for an unmanaged pointer type it is native int under the working choice of finding F-011, by a decision of the maintainer of 2026-12-21.

**Written from.**

- §I.8.7, Definitions, "The verification type (§III.1.8.1.2.1) of a type T", rules 1a-1e, 2a-2e and 3 ([§I.8.7](by-section.md#I.8.7))
- §I.12.1.1.1, last paragraph ("these types are translated into type native unsigned int for use by the VES") ([§I.12.1.1.1](by-section.md#I.12.1.1.1))

**Depends on.** [F-011](by-finding.md#f-011), [F-037](by-finding.md#f-037).

**Written by.** One author, after a decision of the maintainer. The reader who reconciled the two blind authors' drafts wrote this definition afterwards, to carry out the decision. It is not the product of two independent readings.

#### [`Types.Verification`](definitions.md#Codicil.Types.Verification)

**With.** `Types.verificationIn`, `Types.verification_iff`, `Types.Scalar`, `Types.scalar`, `Types.scalar_iff`, `Types.verification`, `Types.verificationControlledReduced`, `Types.verificationUnmanagedOwn`, `Types.verification_fixed`.

**Defines.** the verification type of a type, under each reading.

**Written from.**

- §I.8.7, Definitions, "The verification type (§III.1.8.1.2.1) of a type T", rules 1a-1e, 2a-2e and 3, and the note after them ([§I.8.7](by-section.md#I.8.7))
- §III.1.8.1.2.1, the informative table, columns "Verification Type" and "Managed Pointer to Type" ([§III.1.8.1.2.1](by-section.md#III.1.8.1.2.1))
- §III.1.8.1.2.2, paragraph 1 ("Unlike ordinary managed pointer types") ([§III.1.8.1.2.2](by-section.md#III.1.8.1.2.2))
- §I.12.1.1.1, last paragraph ("these types are translated into type native unsigned int for use by the VES") ([§I.12.1.1.1](by-section.md#I.12.1.1.1))
- §III.1.1, paragraph 1, the list of basic CLI types ("Pointer types ( native unsigned int and &)") ([§III.1.1](by-section.md#III.1.1))
- §III.1.1.5.1, paragraphs 1-2 (unmanaged pointers "can be used in any way that an integer can be used") ([§III.1.1.5.1](by-section.md#III.1.1.5.1))
- §I.12.3.2.1, paragraph 3 (what the evaluation stack holds) ([§I.12.3.2.1](by-section.md#I.12.3.2.1))
- Augments, Transient pointers, “Transient pointers”, amending §I.12.3.2.1 ([§I.12.3.2.1](by-section.md#I.12.3.2.1))

**Depends on.** [F-011](by-finding.md#f-011), [F-037](by-finding.md#f-037), [F-032](by-finding.md#f-032).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Types.Intermediate`](definitions.md#Codicil.Types.Intermediate)

**With.** `Types.intermediateIn`, `Types.intermediate_iff`, `Types.intermediate`, `Types.intermediateUnmanagedAtIntermediate`, `Types.intermediateUnmanagedOwn`.

**Defines.** the intermediate type of a type, under each reading.

**Written from.**

- §I.8.7, Definitions, "The intermediate type of a type T", rules 1-3, and the note after them ([§I.8.7](by-section.md#I.8.7))
- §I.8.7, "Treatment of floating-point types", paragraph 1 ([§I.8.7](by-section.md#I.8.7))
- §III.1.8.1.2.1, the informative table, column "Verification Type (in stack state)" ([§III.1.8.1.2.1](by-section.md#III.1.8.1.2.1))
- §I.12.1.1.1, last paragraph ([§I.12.1.1.1](by-section.md#I.12.1.1.1))

**Depends on.** [F-011](by-finding.md#f-011), [F-042](by-finding.md#f-042).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Types.DirectBase`](definitions.md#Codicil.Types.DirectBase)

**With.** `Types.directBase`, `Types.directBase_iff`.

**Defines.** the direct base class of a type, and the base class of a boxed type.

**Written from.**

- §I.8.7, Definitions, "The direct base class of a type T", rules 1-4, and the note after them ([§I.8.7](by-section.md#I.8.7))
- §I.8.9.10, paragraph 1 ("Boxed value types shall inherit directly from System.ValueType unless they are enumerations") ([§I.8.9.10](by-section.md#I.8.9.10))
- §I.8.9.7, items 2 and 3 ([§I.8.9.7](by-section.md#I.8.9.7))
- §I.8.2.4, paragraph 1, sentence 1 ([§I.8.2.4](by-section.md#I.8.2.4))
- §III.1.8.1.2.3, rule 6 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-045](by-finding.md#f-045), [F-033](by-finding.md#f-033).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Types.Interfaces`](definitions.md#Codicil.Types.Interfaces)

**With.** `Types.interfaces`, `Types.interfaces_iff`.

**Defines.** the interfaces directly implemented by a type.

**Written from.**

- §I.8.7, Definitions, "The interfaces directly implemented by a type T", rules 1-2 ([§I.8.7](by-section.md#I.8.7))
- §II.14.3, the paragraph beginning "Enums obey additional restrictions" ("they shall not implement any interfaces") ([§II.14.3](by-section.md#II.14.3))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Types.Reference`](definitions.md#Codicil.Types.Reference)

**With.** `Types.reference`, `Types.reference_iff`.

**Defines.** whether a type is a reference type.

**Written from.**

- §I.8.7, Definitions, "A type T is a reference type if and only if", rules 1-2, and the note after them ([§I.8.7](by-section.md#I.8.7))

**Depends on.** [F-036](by-finding.md#f-036).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

### Shared definitions in `Codicil/Types/Relations.lean`

<a id="Codicil.Types.Compatible"></a>

#### `Types.Compatible`

**With.** `Types.Holds`, `Types.Fact`, `Types.rank`, `Types.Rule6Shapes`, `Types.rule6Shapes`, `Types.rule6Shapes_iff`.

**Defines.** compatible-with on signature types, array-element-compatible-with and method-signature compatible-with.

**Written from.**

- §I.8.7, paragraph 3, the list of relations ([§I.8.7](by-section.md#I.8.7))
- §I.8.7.1, paragraph 1 and rules 1-9 ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.1, "A signature type T is array-element-compatible-with", rules 1-2, and the notes after them ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.1, "A method signature type T is method-signature compatible-with", rules 1-4, and the note to rule 1 ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7, "For the purpose of type compatibility", item iv ([§I.8.7](by-section.md#I.8.7))
- Augments, Function Pointer Type Identity, “I.8.7 Assignment compatibility”, amending §I.8.7 ([§I.8.7](by-section.md#I.8.7))
- Augments, Covariant Return Types, “I.8.7.1 Assignment compatibility for signature types”, amending §I.8.7.1 ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.9.1, the paragraph after CLS Rule 16 (vectors) ([§I.8.9.1](by-section.md#I.8.9.1))
- §II.9.5, paragraphs 1-2 (variance) ([§II.9.5](by-section.md#II.9.5))

**Depends on.** [F-030](by-finding.md#f-030), [F-038](by-finding.md#f-038), [F-036](by-finding.md#f-036), [F-043](by-finding.md#f-043), [F-044](by-finding.md#f-044), [F-046](by-finding.md#f-046), [F-047](by-finding.md#f-047), [F-051](by-finding.md#f-051).

**Left out.** Covariant-return-compatible-with, which the augments document adds under §I.8.7.1, is not defined: it governs overriding, and none of the three relations uses it (finding F-053 is about its rule 3). Delegate-assignable-to (§II.14.6.1) is not defined among these relations (finding F-052).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Compatible-with on signature types (§I.8.7.1), under the working choices. -/
abbrev Compatible (p : Program) (t u : Ty) : Prop := Holds p Reading.working (.sig t u)

/-- The relations of §I.8.7 and §III.1.8.1.2.3, rule by rule. -/
inductive Holds (p : Program) (rd : Reading) : Fact → Prop where
  /- §I.8.7.1: "A signature type T is compatible-with a signature type U if and only
  if at least one of the following holds. [Formally, the compatible-with relation is
  the smallest relation that is closed under the following rules.]" -/
  /-- "1. T is identical to U." -/
  | same {t : Ty} : Holds p rd (.sig t t)
  /-- "2. There exists some V such that T is compatible-with V and V is
  compatible-with U." -/
  | through {t v u : Ty} : Holds p rd (.sig t v) → Holds p rd (.sig v u) → Holds p rd (.sig t u)
  /-- "3. T is a reference type, and U is the direct base class of T." -/
  | parent {t u : Ty} : reference t = true → directBase p t = some u → Holds p rd (.sig t u)
  /-- "4. T is a reference type, and U is an interface directly implemented by T." -/
  | implements {t u : Ty} : reference t = true → u ∈ interfaces p t → Holds p rd (.sig t u)
  /-- "5. T is a zero-based rank-1 array V[], and U is a zero-based rank-1 array W[],
  and V is array-element-compatible-with W." -/
  | vectors {v w : Ty} : Holds p rd (.elem v w) →
      Holds p rd (.sig (.array .vector v) (.array .vector w))
  /-- "6. T is an array with rank r and element type V, and U is an array with the
  same rank r and element type W, and V is array-element-compatible-with W."
  (finding F-030) -/
  | arrays {s z : ArrayShape} {v w : Ty} : Rule6Shapes rd s z → Holds p rd (.elem v w) →
      Holds p rd (.sig (.array s v) (.array z w))
  /-- "7. T is a zero-based rank-1 array V[], and U is IList<W>, and V is
  array-element-compatible-with W." -/
  | list {v w : Ty} : Holds p rd (.elem v w) →
      Holds p rd (.sig (.array .vector v) (.named .iface p.listName (.cons w .nil)))
  /-- "8. T is D<T1,…,Tn> and U is D<U1,…,Un> for some interface or delegate type D
  with variance declarations var_1 to var_n, and for each i from 1 to n, one of the
  following holds: …" -/
  | variant {k : TypeKind} {n : Nat} {a b : Args} : (k = .iface ∨ k = .delegate) →
      Holds p rd (.args (p.variance n) a b) → Holds p rd (.sig (.named k n a) (.named k n b))
  /-- Rule 8, when no parameter is left. -/
  | empty : Holds p rd (.args [] .nil .nil)
  /-- "a. var_i = none (no variance), and Ti is identical to Ui" -/
  | invariant {ds : List Variance} {t : Ty} {a b : Args} : Holds p rd (.args ds a b) →
      Holds p rd (.args (.invariant :: ds) (.cons t a) (.cons t b))
  /-- "b. var_i = + (covariance), and Ti is compatible-with Ui" -/
  | covariant {ds : List Variance} {t u : Ty} {a b : Args} : Holds p rd (.sig t u) →
      Holds p rd (.args ds a b) → Holds p rd (.args (.covariant :: ds) (.cons t a) (.cons u b))
  /-- "c. var_i = - (contravariance), and Ui is compatible-with Ti" -/
  | contravariant {ds : List Variance} {t u : Ty} {a b : Args} : Holds p rd (.sig u t) →
      Holds p rd (.args ds a b) → Holds p rd (.args (.contravariant :: ds) (.cons t a) (.cons u b))
  /-- "9. T and U are method signatures and T is method-signature compatible-with U." -/
  | methods {t u : Ty} : Holds p rd (.method t u) → Holds p rd (.sig t u)
  /- §I.8.7.1: "A signature type T is array-element-compatible-with a signature type U
  if and only if T has underlying type V and U has underlying type W and either:" -/
  /-- "1. V is compatible-with W; or" -/
  | elements {t u : Ty} : Holds p rd (.sig (underlying t) (underlying u)) → Holds p rd (.elem t u)
  /-- "2. V and W have the same reduced type." -/
  | bits {t u : Ty} : reduced (underlying t) = reduced (underlying u) → Holds p rd (.elem t u)
  /-- §I.8.7.1: "A method signature type T is method-signature compatible-with a method
  signature type U if and only if: 1. For each signature, independently, if the
  signature is for an instance method it carries the type of this. […] 2. The calling
  conventions of T and U shall match exactly, ignoring the distinction between static
  and instance methods … 3. For each parameter type of P of T, and corresponding type Q
  of U, P is assignable-to Q. 4. For the return type P of T, and return type Q of U, Q
  is assignable-to P."

  Rule 1: each receiver is static or carried as the first parameter (finding F-046).
  Rule 2: the two share one convention key (finding F-044). Rule 3: the parameter lists
  are paired off to the end of both, so they have the same length (finding F-043). The
  directions of rules 3 and 4 are the standard's, as printed. -/
  | signature {c : ConventionKey} {i j : Receiver} {a b : Args} {t u : Ty} :
      (i = .staticMethod ∨ i = .included) → (j = .staticMethod ∨ j = .included) →
      Holds p rd (.params a b) → Holds p rd (.assign u t) →
      Holds p rd (.method (.method c i a t) (.method c j b u))
  /-- Rule 3 of method-signature compatible-with, when no parameter is left. -/
  | noParams : Holds p rd (.params .nil .nil)
  /-- Rule 3, for one pair of corresponding parameters. -/
  | nextParam {t u : Ty} {a b : Args} : Holds p rd (.assign t u) → Holds p rd (.params a b) →
      Holds p rd (.params (.cons t a) (.cons u b))
  /- §I.8.7.2: "A location type T is compatible-with a location type U if and only if
  one of the following holds." -/
  /-- "1. T and U are not managed pointer types and T is compatible-with U according to
  the definition in §I.8.7.1." -/
  | ordinary {t u : Ty} : managed rd t = false → managed rd u = false → Holds p rd (.sig t u) →
      Holds p rd (.loc t u)
  /-- "2. T and U are both managed pointer types and T is pointer-element-compatible-with
  U." -/
  | pointers {v w : Ty} : Holds p rd (.pointer (.byref v) (.byref w)) →
      Holds p rd (.loc (.byref v) (.byref w))
  /-- "A managed pointer type T is pointer-element-compatible-with a managed pointer type
  U if and only if T has verification type V and U has verification type W and V is
  identical to W." (§I.8.7.2) -/
  | pointerEq {v w : Ty} : verificationIn rd (.byref v) = verificationIn rd (.byref w) →
      Holds p rd (.pointer (.byref v) (.byref w))
  /- §I.8.7.3: "A location type T is assignable-to a location type U if one of the
  following holds:" -/
  /-- "1. T is identical to U." -/
  | identity {t : Ty} : Holds p rd (.assign t t)
  /-- "2. There exists some V such that T is assignable-to V and V is assignable-to U." -/
  | chain {t v u : Ty} : Holds p rd (.assign t v) → Holds p rd (.assign v u) →
      Holds p rd (.assign t u)
  /-- "3. T has intermediate type V, U has intermediate type W, and V is identical to W." -/
  | representation {t u : Ty} : intermediateIn rd t = intermediateIn rd u → Holds p rd (.assign t u)
  /-- "4. T has intermediate type native int and U has intermediate type int32, or
  vice-versa." The first half. -/
  | native32 {t u : Ty} : intermediateIn rd t = .integer .native false →
      intermediateIn rd u = .integer .w32 false → Holds p rd (.assign t u)
  /-- Rule 4, "or vice-versa". -/
  | toNative {t u : Ty} : intermediateIn rd t = .integer .w32 false →
      intermediateIn rd u = .integer .native false → Holds p rd (.assign t u)
  /-- "5. T is compatible-with U." Compatible-with on location types (§I.8.7.2). -/
  | compatible {t u : Ty} : Holds p rd (.loc t u) → Holds p rd (.assign t u)
  /- §III.1.8.1.2.3: "A type Q is verifier-assignable-to R (sometimes written R := Q)
  if and only if T is the verification type of Q, and U is the verification type of R,
  and at least one of the following holds:" -/
  /-- "1. T is identical to U." -/
  | equal {t : Ty} : Holds p rd (.ver t t)
  /-- "2. There exists some V such that T is verifier-assignable-to V and V is
  verifier-assignable-to U." Verifier-assignable-to is the rules applied to
  verification types, so each of the three is taken to its verification type. -/
  | via {t v u : Ty} : Holds p rd (.ver (verificationIn rd t) (verificationIn rd v)) →
      Holds p rd (.ver (verificationIn rd v) (verificationIn rd u)) → Holds p rd (.ver t u)
  /-- "3. T is assignable-to U according to the rules in §I.8.7.3." -/
  | assignment {t u : Ty} : Holds p rd (.assign t u) → Holds p rd (.ver t u)
  /-- "4. T is a controlled-mutability managed pointer type to type V and U is a
  controlled-mutability managed pointer type to type W and V is
  pointer-element-assignable-to W." Pointer-element-assignable-to is read as
  pointer-element-compatible-with on V& and W& (finding F-039). -/
  | controlled {v w : Ty} : Holds p rd (.pointer (.byref v) (.byref w)) →
      Holds p rd (.ver (.controlled v) (.controlled w))
  /-- "5. T is a managed pointer type V& and U is a controlled-mutability managed
  pointer type to type W and V is pointer-element-assignable-to W." -/
  | restrict {v w : Ty} : Holds p rd (.pointer (.byref v) (.byref w)) →
      Holds p rd (.ver (.byref v) (.controlled w))
  /-- "6. T is boxed V and U is the immediate base class of V." The immediate base
  class of V is the base class of its boxed form (finding F-045), which exists only
  when V is a value type that can be boxed (finding F-033, ruled). -/
  | boxParent {v u : Ty} : directBase p (.boxed v) = some u → Holds p rd (.ver (.boxed v) u)
  /-- "7. T is boxed V and U is an interface directly implemented by V." Only when V is
  a value type that can be boxed (finding F-033, ruled). -/
  | boxInterface {v u : Ty} : boxableValue v = true → u ∈ interfaces p v →
      Holds p rd (.ver (.boxed v) u)
  /-- "8. T is boxed X for a generic parameter X and V is a generic constraint declared
  on parameter X." V is read as U (finding F-040). -/
  | constraintType {n : Nat} {u : Ty} : u ∈ p.constraints n → Holds p rd (.ver (.boxed (.param n)) u)
  /-- "9. T is the null type, and U is a reference type." -/
  | nullRef {u : Ty} : reference u = true → Holds p rd (.ver .null u)

/-- The judgments the relations are made of. `ver t u` is a rule of
verifier-assignable-to applied to `t` and `u`, which are already verification types. -/
inductive Fact where
  /-- compatible-with on signature types, §I.8.7.1 -/
  | sig (t u : Ty)
  /-- rule 8 of compatible-with: the arguments `a` and `b` agree under the variances `ds` -/
  | args (ds : List Variance) (a b : Args)
  /-- array-element-compatible-with, §I.8.7.1 -/
  | elem (t u : Ty)
  /-- method-signature compatible-with, §I.8.7.1 -/
  | method (t u : Ty)
  /-- rule 3 of method-signature compatible-with: each parameter is assignable-to its
  counterpart -/
  | params (a b : Args)
  /-- compatible-with on location types, §I.8.7.2 -/
  | loc (t u : Ty)
  /-- pointer-element-compatible-with, §I.8.7.2 -/
  | pointer (t u : Ty)
  /-- assignable-to, §I.8.7.3 -/
  | assign (t u : Ty)
  /-- the rules of verifier-assignable-to, §III.1.8.1.2.3, on verification types -/
  | ver (t u : Ty)
  deriving DecidableEq

/-- The rank of an array (§II.14.2): 1 for a vector. -/
def rank : ArrayShape → Nat
  | .vector => 1
  | .general n => n + 1

/-- The two array shapes that rule 6 of compatible-with relates: "T is an array with
rank r … and U is an array with the same rank r". Under the working choice of finding
F-030 rule 6 is about general arrays, and vectors are left to rules 5 and 7; under
`Reading.vectorsInRule6` it relates any two arrays of the same rank. -/
def Rule6Shapes (rd : Reading) (s z : ArrayShape) : Prop :=
  rank s = rank z ∧ (rd.rule6Vectors = true ∨ (s ≠ .vector ∧ z ≠ .vector))

/-- The executable form of `Rule6Shapes`. -/
def rule6Shapes (rd : Reading) (s z : ArrayShape) : Bool :=
  rank s == rank z && (rd.rule6Vectors || (s != .vector && z != .vector))

theorem rule6Shapes_iff (rd : Reading) (s z : ArrayShape) :
    Rule6Shapes rd s z ↔ rule6Shapes rd s z = true
  -- proved in the file
```

<a id="Codicil.Types.Location"></a>

#### `Types.Location`

**With.** `Types.Managed`, `Types.managed`, `Types.managed_iff`.

**Defines.** compatible-with on location types, and pointer-element-compatible-with.

**Written from.**

- §I.8.7.2, paragraphs 1-3, rules 1-2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §III.1.8.1.2.2, paragraph 1 ("Unlike ordinary managed pointer types") ([§III.1.8.1.2.2](by-section.md#III.1.8.1.2.2))

**Depends on.** [F-032](by-finding.md#f-032), [F-049](by-finding.md#f-049).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Compatible-with on location types (§I.8.7.2), under the working choices. -/
abbrev Location (p : Program) (t u : Ty) : Prop := Holds p Reading.working (.loc t u)

/-- Is the type a managed pointer type, for §I.8.7.2? An ordinary managed pointer is.
Under the working choice of finding F-032 a controlled-mutability pointer is not; under
`Reading.controlledAsOrdinary` it is. -/
def Managed (rd : Reading) (t : Ty) : Prop :=
  (∃ v, t = .byref v) ∨ (rd.controlledAsManaged = true ∧ ∃ v, t = .controlled v)

/-- The executable form of `Managed`. -/
def managed (rd : Reading) : Ty → Bool
  | .byref _ => true
  | .controlled _ => rd.controlledAsManaged
  | _ => false

theorem managed_iff (rd : Reading) (t : Ty) : Managed rd t ↔ managed rd t = true
  -- proved in the file
```

<a id="Codicil.Types.Assignable"></a>

#### `Types.Assignable`

**Defines.** assignable-to.

**Written from.**

- §I.8.7, paragraph 3, the list of relations ([§I.8.7](by-section.md#I.8.7))
- §I.8.7.3, paragraph 2 and rules 1-5 ([§I.8.7.3](by-section.md#I.8.7.3))

**Depends on.** [F-038](by-finding.md#f-038), [F-031](by-finding.md#f-031), [F-048](by-finding.md#f-048).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Assignable-to (§I.8.7.3), under the working choices. -/
abbrev Assignable (p : Program) (t u : Ty) : Prop := Holds p Reading.working (.assign t u)
```

<a id="Codicil.Types.BoxedConstraintRule"></a>

#### `Types.BoxedConstraintRule`

**Defines.** the rule of assignable-to that the other reading of finding F-031 adds.

**Written from.**

- §III.1.8.1.1, "To accommodate generics", the bullet on boxed generic parameters ([§III.1.8.1.1](by-section.md#III.1.8.1.1))

**Depends on.** [F-031](by-finding.md#f-031).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The rule that the bullet of §III.1.8.1.1 would add to assignable-to, under author
2's reading of finding F-031: "boxed generic parameters: a boxed generic parameter is
assignable-to (§I.8.7.3)the constraint types declared on the generic parameter". Under
the working choice it is not a rule of assignable-to: boxed X is related to its
constraints by rule 8 of verifier-assignable-to only. The rule is not wired into a
second copy of the relations. -/
def BoxedConstraintRule (p : Program) (t u : Ty) : Prop :=
  ∃ n, t = .boxed (.param n) ∧ u ∈ p.constraints n
```

#### [`Types.Verifier`](definitions.md#Codicil.Types.Verifier)

**With.** `Types.VerifierIn`.

**Defines.** verifier-assignable-to.

**Written from.**

- §I.8.7, paragraph 2 ("extended in Partition III, Verification type compatibility, with the verifier-assignable-to relation") ([§I.8.7](by-section.md#I.8.7))
- §III.1.8.1.2.3, paragraph 2, rules 1-9, the note after them and the last paragraph ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))
- §III.1.8.1.2.2, paragraph 1 ([§III.1.8.1.2.2](by-section.md#III.1.8.1.2.2))
- §I.8.2.4, paragraph 1, sentence 1 ([§I.8.2.4](by-section.md#I.8.2.4))
- §I.8.9.10, paragraph 1 ([§I.8.9.10](by-section.md#I.8.9.10))

**Depends on.** [F-038](by-finding.md#f-038), [F-039](by-finding.md#f-039), [F-045](by-finding.md#f-045), [F-040](by-finding.md#f-040), [F-041](by-finding.md#f-041), [F-036](by-finding.md#f-036), [F-033](by-finding.md#f-033).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Types.certificate_iff"></a>

#### `Types.certificate_iff`

**With.** `Types.Certificate`, `Types.Certificate.check`, `Types.Certificate.sound`.

**Defines.** the checker of derivations of the relations, and its agreement with them.

**Written from.**

- §I.8.7.1, rules 1-9 and the definitions after them ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.2, rules 1-2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §I.8.7.3, rules 1-5 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rules 1-9 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Left out.** No procedure that decides the relations: the rules of transitivity range over every type, and nothing here bounds the search for the intermediate type. Codicil/Types/Decide.lean has two procedures that search for it; they do not settle every judgment.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The two forms agree: a judgment holds exactly when some certificate checks to it. -/
theorem certificate_iff (p : Program) (rd : Reading) (f : Fact) :
    Holds p rd f ↔ ∃ d : Certificate, d.check p rd = some f
  -- proved in the file

/-- A derivation, written out: one constructor for each rule, with every type the rule
names. -/
inductive Certificate where
  | same (t : Ty)
  | through (t v u : Ty) (h0 h1 : Certificate)
  | parent (t u : Ty)
  | implements (t u : Ty)
  | vectors (v w : Ty) (h0 : Certificate)
  | arrays (s z : ArrayShape) (v w : Ty) (h0 : Certificate)
  | list (v w : Ty) (h0 : Certificate)
  | variant (k : TypeKind) (n : Nat) (a b : Args) (h0 : Certificate)
  | empty
  | invariant (ds : List Variance) (t : Ty) (a b : Args) (h0 : Certificate)
  | covariant (ds : List Variance) (t u : Ty) (a b : Args) (h0 h1 : Certificate)
  | contravariant (ds : List Variance) (t u : Ty) (a b : Args) (h0 h1 : Certificate)
  | methods (t u : Ty) (h0 : Certificate)
  | elements (t u : Ty) (h0 : Certificate)
  | bits (t u : Ty)
  | signature (c : ConventionKey) (i j : Receiver) (a b : Args) (t u : Ty) (h0 h1 : Certificate)
  | noParams
  | nextParam (t u : Ty) (a b : Args) (h0 h1 : Certificate)
  | ordinary (t u : Ty) (h0 : Certificate)
  | pointers (v w : Ty) (h0 : Certificate)
  | pointerEq (v w : Ty)
  | identity (t : Ty)
  | chain (t v u : Ty) (h0 h1 : Certificate)
  | representation (t u : Ty)
  | native32 (t u : Ty)
  | toNative (t u : Ty)
  | compatible (t u : Ty) (h0 : Certificate)
  | equal (t : Ty)
  | via (t v u : Ty) (h0 h1 : Certificate)
  | assignment (t u : Ty) (h0 : Certificate)
  | controlled (v w : Ty) (h0 : Certificate)
  | restrict (v w : Ty) (h0 : Certificate)
  | boxParent (v u : Ty)
  | boxInterface (v u : Ty)
  | constraintType (n : Nat) (u : Ty)
  | nullRef (u : Ty)

/-- The judgment a certificate proves, if it proves one: each case tests the
conditions of its rule, and the judgments of the certificates under it. -/
def Certificate.check (p : Program) (rd : Reading) : Certificate → Option Fact
  | .same t => some (.sig t t)
  | .through t v u h0 h1 =>
      if (check p rd h0 = some (.sig t v)) ∧ (check p rd h1 = some (.sig v u)) then some (.sig t u) else none
  | .parent t u =>
      if (reference t = true) ∧ (directBase p t = some u) then some (.sig t u) else none
  | .implements t u =>
      if (reference t = true) ∧ (u ∈ interfaces p t) then some (.sig t u) else none
  | .vectors v w h0 =>
      if (check p rd h0 = some (.elem v w)) then some (.sig (.array .vector v) (.array .vector w)) else none
  | .arrays s z v w h0 =>
      if (Rule6Shapes rd s z) ∧ (check p rd h0 = some (.elem v w)) then some (.sig (.array s v) (.array z w)) else none
  | .list v w h0 =>
      if (check p rd h0 = some (.elem v w)) then some (.sig (.array .vector v) (.named .iface p.listName (.cons w .nil))) else none
  | .variant k n a b h0 =>
      if (k = .iface ∨ k = .delegate) ∧ (check p rd h0 = some (.args (p.variance n) a b)) then some (.sig (.named k n a) (.named k n b)) else none
  | .empty => some (.args [] .nil .nil)
  | .invariant ds t a b h0 =>
      if (check p rd h0 = some (.args ds a b)) then some (.args (.invariant :: ds) (.cons t a) (.cons t b)) else none
  | .covariant ds t u a b h0 h1 =>
      if (check p rd h0 = some (.sig t u)) ∧ (check p rd h1 = some (.args ds a b)) then some (.args (.covariant :: ds) (.cons t a) (.cons u b)) else none
  | .contravariant ds t u a b h0 h1 =>
      if (check p rd h0 = some (.sig u t)) ∧ (check p rd h1 = some (.args ds a b)) then some (.args (.contravariant :: ds) (.cons t a) (.cons u b)) else none
  | .methods t u h0 =>
      if (check p rd h0 = some (.method t u)) then some (.sig t u) else none
  | .elements t u h0 =>
      if (check p rd h0 = some (.sig (underlying t) (underlying u))) then some (.elem t u) else none
  | .bits t u =>
      if (reduced (underlying t) = reduced (underlying u)) then some (.elem t u) else none
  | .signature c i j a b t u h0 h1 =>
      if (i = .staticMethod ∨ i = .included) ∧ (j = .staticMethod ∨ j = .included) ∧ (check p rd h0 = some (.params a b)) ∧ (check p rd h1 = some (.assign u t)) then some (.method (.method c i a t) (.method c j b u)) else none
  | .noParams => some (.params .nil .nil)
  | .nextParam t u a b h0 h1 =>
      if (check p rd h0 = some (.assign t u)) ∧ (check p rd h1 = some (.params a b)) then some (.params (.cons t a) (.cons u b)) else none
  | .ordinary t u h0 =>
      if (managed rd t = false) ∧ (managed rd u = false) ∧ (check p rd h0 = some (.sig t u)) then some (.loc t u) else none
  | .pointers v w h0 =>
      if (check p rd h0 = some (.pointer (.byref v) (.byref w))) then some (.loc (.byref v) (.byref w)) else none
  | .pointerEq v w =>
      if (verificationIn rd (.byref v) = verificationIn rd (.byref w)) then some (.pointer (.byref v) (.byref w)) else none
  | .identity t => some (.assign t t)
  | .chain t v u h0 h1 =>
      if (check p rd h0 = some (.assign t v)) ∧ (check p rd h1 = some (.assign v u)) then some (.assign t u) else none
  | .representation t u =>
      if (intermediateIn rd t = intermediateIn rd u) then some (.assign t u) else none
  | .native32 t u =>
      if (intermediateIn rd t = .integer .native false) ∧ (intermediateIn rd u = .integer .w32 false) then some (.assign t u) else none
  | .toNative t u =>
      if (intermediateIn rd t = .integer .w32 false) ∧ (intermediateIn rd u = .integer .native false) then some (.assign t u) else none
  | .compatible t u h0 =>
      if (check p rd h0 = some (.loc t u)) then some (.assign t u) else none
  | .equal t => some (.ver t t)
  | .via t v u h0 h1 =>
      if (check p rd h0 = some (.ver (verificationIn rd t) (verificationIn rd v))) ∧ (check p rd h1 = some (.ver (verificationIn rd v) (verificationIn rd u))) then some (.ver t u) else none
  | .assignment t u h0 =>
      if (check p rd h0 = some (.assign t u)) then some (.ver t u) else none
  | .controlled v w h0 =>
      if (check p rd h0 = some (.pointer (.byref v) (.byref w))) then some (.ver (.controlled v) (.controlled w)) else none
  | .restrict v w h0 =>
      if (check p rd h0 = some (.pointer (.byref v) (.byref w))) then some (.ver (.byref v) (.controlled w)) else none
  | .boxParent v u =>
      if (directBase p (.boxed v) = some u) then some (.ver (.boxed v) u) else none
  | .boxInterface v u =>
      if (boxableValue v = true) ∧ (u ∈ interfaces p v) then some (.ver (.boxed v) u) else none
  | .constraintType n u =>
      if (u ∈ p.constraints n) then some (.ver (.boxed (.param n)) u) else none
  | .nullRef u =>
      if (reference u = true) then some (.ver .null u) else none

/-- A certificate that checks proves its judgment. -/
theorem Certificate.sound {p : Program} {rd : Reading} {d : Certificate} {f : Fact}
    (h : d.check p rd = some f) : Holds p rd f
  -- proved in the file
```

### Shared definitions in `Codicil/Types/Merge.lean`

#### [`Types.ObjectType`](definitions.md#Codicil.Types.ObjectType)

**With.** `Types.objectType`, `Types.objectType_iff`, `Types.ObjectTypeWithBoxedParams`, `Types.objectTypeWithBoxedParams`, `Types.objectTypeWithBoxedParams_iff`.

**Defines.** whether a type is an object type, for rule 3 of the merge, under each reading.

**Written from.**

- §III.1.8.1.3, rule 3 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §I.8.2.3, paragraph 6 ("Exact types of objects are also called object types") ([§I.8.2.3](by-section.md#I.8.2.3))
- §I.8.2.4, paragraph 1, sentence 4 ("A boxed type is an object type and a boxed value is an object") ([§I.8.2.4](by-section.md#I.8.2.4))
- §I.8.9, the list of explicit type definers, and the note after it ([§I.8.9](by-section.md#I.8.9))
- §I.8.9.9, last paragraph ("Arrays are object types") ([§I.8.9.9](by-section.md#I.8.9.9))
- §III.1.8.1.1, the paragraph "In the verification semantics" (boxed generic parameters) ([§III.1.8.1.1](by-section.md#III.1.8.1.1))

**Depends on.** [F-029](by-finding.md#f-029), [F-033](by-finding.md#f-033).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Types.Closest`](definitions.md#Codicil.Types.Closest)

**With.** `Types.closest`, `Types.closest_iff`, `Types.Line`, `Types.FirstCommon`, `Types.firstCommon`, `Types.firstCommon_iff`, `Types.Height`, `Types.lineage`, `Types.lineage_ok`, `Types.lineage_iff`, `Types.LeastClosest`.

**Defines.** the closest common supertype of two types, under each reading.

**Written from.**

- §III.1.8.1.3, rule 3 ("the closest common supertype of S and T") ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §I.8.9.9, paragraph 1 ("The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base") ([§I.8.9.9](by-section.md#I.8.9.9))
- §I.8.9.11, paragraph 1 ("Object types form a single inheritance tree; interface types do not") ([§I.8.9.11](by-section.md#I.8.9.11))
- §I.8.7, Definitions, "The direct base class of a type T" ([§I.8.7](by-section.md#I.8.7))

**Depends on.** [F-028](by-finding.md#f-028).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Types.Merge`](definitions.md#Codicil.Types.Merge)

**With.** `Types.MergeBy`, `Types.MergeLeast`, `Types.merge`, `Types.merge_iff`.

**Defines.** the merge of two types, under each reading.

**Written from.**

- §III.1.8.1.3, paragraph 2, sentences 4-5 and rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §III.1.8.1.2.3, last paragraph ("U := T" is "sometimes used to mean T is verifier-assignable-to U") ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))
- §III.1.8.1.2, paragraph 1, sentence 2 ([§III.1.8.1.2](by-section.md#III.1.8.1.2))

**Depends on.** [F-008](by-finding.md#f-008), [F-028](by-finding.md#f-028), [F-029](by-finding.md#f-029).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Types.StackMerge`](definitions.md#Codicil.Types.StackMerge)

**With.** `Types.StackState`, `Types.StackMergeBy`, `Types.StackMergeLeast`, `Types.stackMerge`, `Types.stackMerge_iff`, `Types.Store`, `Types.store`, `Types.store_iff`, `Types.failure_iff`.

**Defines.** the merge of two stack states, and what is stored where paths meet.

**Written from.**

- §III.1.8.1.3, paragraphs 1-2 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §III.1.8.1.1, paragraph 1 (what a stack state specifies), and the paragraph beginning "Verification simulates" ([§III.1.8.1.1](by-section.md#III.1.8.1.1))

**Depends on.** [F-028](by-finding.md#f-028).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

### Shared definitions in `Codicil/Types/Laws.lean`

<a id="Codicil.Types.compatible_refl"></a>

#### `Types.compatible_refl`

**With.** `Types.compatible_trans`.

**Defines.** compatible-with on signature types is reflexive and transitive, by its rules 1 and 2.

**Written from.**

- §I.8.7.1, rules 1 and 2 ([§I.8.7.1](by-section.md#I.8.7.1))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
theorem compatible_refl (p : Program) (rd : Reading) (x : Ty) : Holds p rd (.sig x x)
  -- proved in the file

theorem compatible_trans {p : Program} {rd : Reading} {x y z : Ty}
    (a : Holds p rd (.sig x y)) (b : Holds p rd (.sig y z)) : Holds p rd (.sig x z)
  -- proved in the file
```

<a id="Codicil.Types.location_refl"></a>

#### `Types.location_refl`

**With.** `Types.location_trans`.

**Defines.** under the working choices, compatible-with on location types is reflexive on every type and transitive.

**Written from.**

- §I.8.7.2, rules 1 and 2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §III.1.8.1.2.2, paragraph 1 ([§III.1.8.1.2.2](by-section.md#III.1.8.1.2.2))

**Depends on.** [F-032](by-finding.md#f-032).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Under the working choice of finding F-032, compatible-with on location types is
reflexive on every type. -/
theorem location_refl (p : Program) (x : Ty) : Location p x x
  -- proved in the file

theorem location_trans {p : Program} {rd : Reading} {x y z : Ty}
    (a : Holds p rd (.loc x y)) (b : Holds p rd (.loc y z)) : Holds p rd (.loc x z)
  -- proved in the file
```

<a id="Codicil.Types.location_not_refl_controlledAsOrdinary"></a>

#### `Types.location_not_refl_controlledAsOrdinary`

**Defines.** under author 2's reading of finding F-032, no rule relates a controlled-mutability pointer to itself as a location type.

**Written from.**

- §I.8.7.2, rules 1 and 2 ([§I.8.7.2](by-section.md#I.8.7.2))

**Depends on.** [F-032](by-finding.md#f-032).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Under author 2's reading of finding F-032 no rule relates a controlled-mutability
pointer to itself as a location type. -/
theorem location_not_refl_controlledAsOrdinary (p : Program) (v : Ty) :
    ¬ Holds p Reading.controlledAsOrdinary (.loc (.controlled v) (.controlled v))
  -- proved in the file
```

<a id="Codicil.Types.assignable_refl"></a>

#### `Types.assignable_refl`

**With.** `Types.assignable_trans`.

**Defines.** assignable-to is reflexive and transitive, by its rules 1 and 2.

**Written from.**

- §I.8.7.3, rules 1 and 2 ([§I.8.7.3](by-section.md#I.8.7.3))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
theorem assignable_refl (p : Program) (rd : Reading) (x : Ty) : Holds p rd (.assign x x)
  -- proved in the file

theorem assignable_trans {p : Program} {rd : Reading} {x y z : Ty}
    (a : Holds p rd (.assign x y)) (b : Holds p rd (.assign y z)) : Holds p rd (.assign x z)
  -- proved in the file
```

<a id="Codicil.Types.verifier_refl"></a>

#### `Types.verifier_refl`

**With.** `Types.verifier_trans`.

**Defines.** verifier-assignable-to is reflexive and transitive, under every reading.

**Written from.**

- §III.1.8.1.2.3, paragraph 2, rules 1 and 2 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))
- §I.8.7, Definitions, "The verification type" ([§I.8.7](by-section.md#I.8.7))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
theorem verifier_refl (p : Program) (rd : Reading) (x : Ty) : VerifierIn p rd x x
  -- proved in the file

theorem verifier_trans {p : Program} {rd : Reading} {x y z : Ty}
    (a : VerifierIn p rd x y) (b : VerifierIn p rd y z) : VerifierIn p rd x z
  -- proved in the file
```

<a id="Codicil.Types.int32_native_both"></a>

#### `Types.int32_native_both`

**Defines.** verifier-assignable-to is not antisymmetric: int32 and native int are each verifier-assignable-to the other.

**Written from.**

- §I.8.7.3, rule 4 ([§I.8.7.3](by-section.md#I.8.7.3))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The order is not antisymmetric: int32 and native int are each
verifier-assignable-to the other (assignable-to rule 4). -/
theorem int32_native_both (p : Program) :
    Verifier p (.integer .w32 false) (.integer .native false) ∧
    Verifier p (.integer .native false) (.integer .w32 false)
  -- proved in the file
```

<a id="Codicil.Types.unmanaged_native_both"></a>

#### `Types.unmanaged_native_both`

**Defines.** an unmanaged pointer type and native int are each verifier-assignable-to the other, whether the pointer type becomes native int at the verification type or only at the intermediate type.

**Written from.**

- §I.8.7.3, rule 3 ([§I.8.7.3](by-section.md#I.8.7.3))
- §I.12.1.1.1, last paragraph ([§I.12.1.1.1](by-section.md#I.12.1.1.1))

**Depends on.** [F-011](by-finding.md#f-011).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The library's finding F-011 asks where an unmanaged pointer type becomes native
int. Whether that is at the verification type (the working choice) or only at the
intermediate type, an unmanaged pointer type and native int are each
verifier-assignable-to the other, and every unmanaged pointer type is
verifier-assignable-to every other. Under the second reading that is rule 3 of
assignable-to, since the intermediate types are the same. The two readings differ in
the verification type of an unmanaged pointer type, and not in these answers. Under
both, its intermediate type is native int, and that is the type a load from an
argument or a local puts on the stack (§III.3.38 and §III.3.43, Verifiability). -/
theorem unmanaged_native_both (p : Program) (s t : Ty) :
    (Verifier p (.unmanaged s) (.integer .native false) ∧
      Verifier p (.integer .native false) (.unmanaged s) ∧
      Verifier p (.unmanaged s) (.unmanaged t)) ∧
    (VerifierIn p Reading.unmanagedNativeAtIntermediate (.unmanaged s) (.integer .native false) ∧
      VerifierIn p Reading.unmanagedNativeAtIntermediate (.integer .native false) (.unmanaged s) ∧
      VerifierIn p Reading.unmanagedNativeAtIntermediate (.unmanaged s) (.unmanaged t))
  -- proved in the file
```

<a id="Codicil.Types.unmanaged_loaded_as"></a>

#### `Types.unmanaged_loaded_as`

**Defines.** what a load puts on the stack for an unmanaged pointer type: native int under the working choice of finding F-011 and under the reading that translates at the intermediate type, the pointer type itself under the reading that keeps it apart.

**Written from.**

- §I.8.7, Definitions, "The intermediate type of a type T" ([§I.8.7](by-section.md#I.8.7))
- §I.12.1.1.1, last paragraph ([§I.12.1.1.1](by-section.md#I.12.1.1.1))
- §III.1.1.5, the sentence after the list of operations ("None of these operations is allowed in verifiable code.") ([§III.1.1.5](by-section.md#III.1.1.5))

**Depends on.** [F-011](by-finding.md#f-011).

**Written by.** One author, after a decision of the maintainer. The reader who reconciled the two blind authors' drafts wrote this definition afterwards, to carry out the decision. It is not the product of two independent readings.

```lean
/-- The library's finding F-011 and arithmetic. A load from an argument or a local
puts the intermediate type of the declared type on the stack (§III.3.38 and §III.3.43,
Verifiability). For an unmanaged pointer type that is native int under the working
choice, and under the reading that translates at the intermediate type; it is the
pointer type itself under the reading that keeps an unmanaged pointer apart. So under
the working choice an `add` whose operand was loaded from such a location is judged as
an `add` on a native int, which Table III.2 admits as verifiable with an int32 or a
native int; under the reading that keeps the pointer apart, a rule can tell that it is
the arithmetic on a pointer of which §III.1.1.5 says "None of these operations is
allowed in verifiable code". -/
theorem unmanaged_loaded_as (s : Ty) :
    intermediateIn Reading.working (.unmanaged s) = .integer .native false ∧
    intermediateIn Reading.unmanagedNativeAtIntermediate (.unmanaged s) = .integer .native false ∧
    intermediateIn Reading.unmanagedAsOwnType (.unmanaged s) = .unmanaged s
  -- proved in the file
```

<a id="Codicil.Types.unmanaged_byref_verification"></a>

#### `Types.unmanaged_byref_verification`

**Defines.** the verification type of a managed pointer to an unmanaged pointer type: native int& under the working choice of finding F-011, by a decision of the maintainer of 2026-12-21, and the pointer type itself under each other reading of it.

**Written from.**

- §I.8.7, Definitions, "The verification type (§III.1.8.1.2.1) of a type T", rules 1-3 ([§I.8.7](by-section.md#I.8.7))
- §I.12.1.1.1, last paragraph ("these types are translated into type native unsigned int for use by the VES") ([§I.12.1.1.1](by-section.md#I.12.1.1.1))

**Depends on.** [F-011](by-finding.md#f-011).

**Written by.** One author, after a decision of the maintainer. The reader who reconciled the two blind authors' drafts wrote this definition afterwards, to carry out the decision. It is not the product of two independent readings.

```lean
/-- The library's finding F-011 and managed pointers. The verification type of a managed
pointer to an unmanaged pointer type, under the three readings: native int& under the
working choice, by the maintainer's decision of 2026-12-21, and the pointer type itself
under each of the two others. `Verification` gives the reason. -/
theorem unmanaged_byref_verification (s : Ty) :
    verificationIn Reading.working (.byref (.unmanaged s)) = .byref (.integer .native false) ∧
    verificationIn Reading.unmanagedNativeAtIntermediate (.byref (.unmanaged s))
      = .byref (.unmanaged s) ∧
    verificationIn Reading.unmanagedAsOwnType (.byref (.unmanaged s)) = .byref (.unmanaged s)
  -- proved in the file
```

<a id="Codicil.Types.unmanaged_byref_pointer"></a>

#### `Types.unmanaged_byref_pointer`

**Defines.** under the working choice of finding F-011 any two managed pointers to unmanaged pointer types are pointer-element-compatible-with each other; under each other reading only two that are the same type.

**Written from.**

- §I.8.7.2, paragraph 3 (pointer-element-compatible-with) ([§I.8.7.2](by-section.md#I.8.7.2))

**Depends on.** [F-011](by-finding.md#f-011).

**Written by.** One author, after a decision of the maintainer. The reader who reconciled the two blind authors' drafts wrote this definition afterwards, to carry out the decision. It is not the product of two independent readings.

```lean
/-- A consequence of the decision that `unmanaged_byref_verification` states. Under the
working choice every managed pointer to an unmanaged pointer type is
pointer-element-compatible-with every other, since they have the same verification type
(§I.8.7.2). Under each other reading of finding F-011 the two must be the same type. -/
theorem unmanaged_byref_pointer (p : Program) (s t : Ty) :
    Holds p Reading.working (.pointer (.byref (.unmanaged s)) (.byref (.unmanaged t))) ∧
    (Holds p Reading.unmanagedNativeAtIntermediate
      (.pointer (.byref (.unmanaged s)) (.byref (.unmanaged t))) ↔ s = t) ∧
    (Holds p Reading.unmanagedAsOwnType
      (.pointer (.byref (.unmanaged s)) (.byref (.unmanaged t))) ↔ s = t)
  -- proved in the file
```

<a id="Codicil.Types.verifier_working_of_other"></a>

#### `Types.verifier_working_of_other`

**With.** `Types.holds_working_of_other`, `Types.working_after_other`, `Types.intermediate_after_other`, `Types.pushed_alike`, `Types.UnmanagedOrByref`.

**Defines.** what is verifier-assignable-to a type under either other reading of finding F-011 is so under the working choice, in a program that constrains no generic parameter to an unmanaged pointer type, or to a managed pointer to one, and declares no such type as an interface.

**Written from.**

- §I.8.7, Definitions, "The verification type (§III.1.8.1.2.1) of a type T", rules 1-3 ([§I.8.7](by-section.md#I.8.7))
- §III.1.8.1.2.3, paragraph 2 and rules 1-9 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-011](by-finding.md#f-011).

**Written by.** One author, after a decision of the maintainer. The reader who reconciled the two blind authors' drafts wrote this definition afterwards, to carry out the decision. It is not the product of two independent readings.

```lean
/-- Whatever is verifier-assignable-to a type under another reading of finding F-011 is
verifier-assignable-to it under the working choice, in a program in which no generic
parameter is constrained to an unmanaged pointer type or to a managed pointer to one, and
no declared interface is such a type. `boxed_param_unmanaged_constraint` shows that the
condition on constraints is needed. -/
theorem verifier_working_of_other {p : Program} {rd : Reading}
    (hrd : rd = .unmanagedNativeAtIntermediate ∨ rd = .unmanagedAsOwnType)
    (hc : ∀ n u, u ∈ p.constraints n → ¬ UnmanagedOrByref u)
    (hi : ∀ t u, u ∈ p.implementsAt t → ¬ UnmanagedOrByref u)
    {q r : Ty} (h : VerifierIn p rd q r) : Verifier p q r
  -- proved in the file

/-- Verifier-assignable-to, on types that are their own verification types under another
reading of finding F-011, holds under the working choice where it holds under that
reading; and so do the other judgments, on every type. -/
theorem holds_working_of_other {p : Program} {rd : Reading}
    (hrd : rd = .unmanagedNativeAtIntermediate ∨ rd = .unmanagedAsOwnType)
    (hc : ∀ n u, u ∈ p.constraints n → ¬ UnmanagedOrByref u)
    (hi : ∀ t u, u ∈ p.implementsAt t → ¬ UnmanagedOrByref u)
    {f : Fact} (h : Holds p rd f) :
    match f with
    | .ver a b => verificationIn rd a = a → verificationIn rd b = b → Verifier p a b
    | g => Holds p Reading.working g
  -- proved in the file

/-- The working choice of finding F-011 identifies whatever the other readings identify:
the verification type may be taken first under the other reading. -/
theorem working_after_other {rd : Reading}
    (hrd : rd = .unmanagedNativeAtIntermediate ∨ rd = .unmanagedAsOwnType) (t : Ty) :
    verification (verificationIn rd t) = verification t
  -- proved in the file

/-- The same for the intermediate type. -/
theorem intermediate_after_other {rd : Reading}
    (hrd : rd = .unmanagedNativeAtIntermediate ∨ rd = .unmanagedAsOwnType) (t : Ty) :
    intermediate (intermediateIn rd t) = intermediate t
  -- proved in the file

/-- The type that a load puts on the stack, and the address of a slot whose type is not a
managed pointer type, have the same verification type under the working choice whichever of
the three readings of finding F-011 gives them. With `verifier_working_of_other` this says
that if such a value is verifier-assignable-to a type, with the value and the relation both
taken under another reading, then so it is with both taken under the working choice. -/
theorem pushed_alike {rd : Reading}
    (hrd : rd = .unmanagedNativeAtIntermediate ∨ rd = .unmanagedAsOwnType) (t : Ty) :
    verification (intermediateIn rd t) = verification (intermediate t) ∧
    (managed Reading.working t = false →
      verification (.byref (verificationIn rd t)) = verification (.byref (verification t)))
  -- proved in the file

/-- An unmanaged pointer type, or a managed pointer to one: the types whose verification
type depends on the reading of finding F-011. -/
def UnmanagedOrByref (t : Ty) : Prop := ∃ s, t = .unmanaged s ∨ t = .byref (.unmanaged s)
```

<a id="Codicil.Types.boxed_param_unmanaged_constraint"></a>

#### `Types.boxed_param_unmanaged_constraint`

**Defines.** a boxed generic parameter whose only constraint is an unmanaged pointer type is verifier-assignable-to it under each other reading of finding F-011, and not under the working choice.

**Written from.**

- §III.1.8.1.2.3, rule 8 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-011](by-finding.md#f-011), [F-031](by-finding.md#f-031).

**Written by.** One author, after a decision of the maintainer. The reader who reconciled the two blind authors' drafts wrote this definition afterwards, to carry out the decision. It is not the product of two independent readings.

```lean
/-- Findings F-011 and F-031. Take a generic parameter whose only constraint is an unmanaged
pointer type. Under each other reading of finding F-011 the constraint is its own
verification type, and the boxed parameter is verifier-assignable-to it, by rule 8. Under
the working choice the verification type of the constraint is native int, and the boxed
parameter is not verifier-assignable-to it. Whether a program may declare such a constraint
is not settled: finding F-031 gives the passages of §II.9.11. -/
theorem boxed_param_unmanaged_constraint (p : Program) (n : Nat) (s : Ty)
    (h : p.constraints n = [.unmanaged s]) :
    VerifierIn p Reading.unmanagedNativeAtIntermediate (.boxed (.param n)) (.unmanaged s) ∧
    VerifierIn p Reading.unmanagedAsOwnType (.boxed (.param n)) (.unmanaged s) ∧
    ¬ Verifier p (.boxed (.param n)) (.unmanaged s)
  -- proved in the file
```

<a id="Codicil.Types.typedref_no_boxed_form"></a>

#### `Types.typedref_no_boxed_form`

**Defines.** a typed reference has no boxed form: it is a value type that is not boxable, its `boxed` has no base class and is not an object type, and rule 7 of verifier-assignable-to does not apply to it.

**Written from.**

- §I.8.2.4, the list of boxable types, item 1 ("A value type (including instantiations of generic value types) excluding typed references") ([§I.8.2.4](by-section.md#I.8.2.4))
- §I.8.6.1.3, paragraph 4 ("It shall not be boxed") ([§I.8.6.1.3](by-section.md#I.8.6.1.3))
- Augments, Ref Fields, “I.8.6.1.3”, amending §I.8.6.1.3 ([§I.8.6.1.3](by-section.md#I.8.6.1.3))
- §I.8.6.1.1, paragraph 1, to which the augments document adds the paragraphs on the typed reference ([§I.8.6.1.1](by-section.md#I.8.6.1.1))
- Augments, Ref Fields, “I.8.6.1.1”, amending §I.8.6.1.1 ([§I.8.6.1.1](by-section.md#I.8.6.1.1))
- §III.1.8.1.2.3, rules 6 and 7 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-033](by-finding.md#f-033).

**Written by.** One author, after a decision of the maintainer. The reader who reconciled the two blind authors' drafts wrote this definition afterwards, to carry out the decision. It is not the product of two independent readings.

```lean
/-- The maintainer's ruling on finding F-033 (R-002): a typed reference has no boxed
form. It is a value type and not a boxable one (§I.8.2.4); `boxed` of it has no base
class and is not an object type; and rule 7 of verifier-assignable-to does not apply to
it, whatever interfaces the class library declares for it. -/
theorem typedref_no_boxed_form (p : Program) :
    ValueType .typedref ∧ ¬ HasBoxedForm .typedref ∧ directBase p (.boxed .typedref) = none ∧
    ¬ ObjectType (.boxed .typedref) ∧
    ∀ rd u, (Certificate.boxInterface .typedref u).check p rd = none
  -- proved in the file
```

<a id="Codicil.Types.vector_not_compatible_general"></a>

#### `Types.vector_not_compatible_general`

**With.** `Types.general_only_from_general`, `Types.vector_compatible_general_vectorsInRule6`.

**Defines.** under the working choice of finding F-030 a vector is not compatible-with a general array, in a program that declares no general array as a base type or an interface; under author 2's reading a vector is compatible-with the general array of rank 1 with the same element type.

**Written from.**

- §I.8.7.1, rules 5-7 ([§I.8.7.1](by-section.md#I.8.7.1))

**Depends on.** [F-030](by-finding.md#f-030).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Under the working choice of finding F-030, a vector is not compatible-with a
general array, in a program that declares no general array as a base type or an
interface. Under author 2's reading, `int32[]` is compatible-with a general array of
rank 1 of int32 by rule 6 (the example in `Relations.lean`). -/
theorem vector_not_compatible_general (p : Program)
    (hext : ∀ n a t, p.extendsAt n a = some t → ∀ m v, t ≠ .array (.general m) v)
    (himp : ∀ t u, u ∈ p.implementsAt t → ∀ m v, u ≠ .array (.general m) v)
    (v w : Ty) (n : Nat) : ¬ Compatible p (.array .vector v) (.array (.general n) w)
  -- proved in the file

/-- In a program that declares no general array as a base type or an interface, under
the working choice of finding F-030, nothing that is not a general array is
compatible-with a general array. -/
theorem general_only_from_general (p : Program)
    (hext : ∀ n a t, p.extendsAt n a = some t → ∀ m v, t ≠ .array (.general m) v)
    (himp : ∀ t u, u ∈ p.implementsAt t → ∀ m v, u ≠ .array (.general m) v)
    {f : Fact} (h : Holds p Reading.working f) :
    match f with
    | .sig a b | .method a b =>
      (∀ m v, a ≠ .array (.general m) v) → ∀ m v, b ≠ .array (.general m) v
    | _ => True
  -- proved in the file

theorem vector_compatible_general_vectorsInRule6 (p : Program) (v : Ty) :
    Holds p Reading.vectorsInRule6 (.sig (.array .vector v) (.array (.general 0) v))
  -- proved in the file
```

<a id="Codicil.Types.boxed_param_not_assignable"></a>

#### `Types.boxed_param_not_assignable`

**With.** `Types.stuck_only_itself`.

**Defines.** under the working choices a boxed generic parameter, and a controlled-mutability pointer, are assignable-to only themselves; a boxed generic parameter is verifier-assignable-to a constraint that is its own verification type.

**Written from.**

- §III.1.8.1.1, "To accommodate generics" ([§III.1.8.1.1](by-section.md#III.1.8.1.1))
- §III.1.8.1.2.3, rule 8 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-031](by-finding.md#f-031), [F-032](by-finding.md#f-032).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Finding F-031, working choice. Take a constraint of a generic parameter that is its own
verification type and is not the boxed parameter itself. The boxed parameter is not
assignable-to it; it is verifier-assignable-to it, by rule 8; and the rule of author 2's
reading relates the two. -/
theorem boxed_param_not_assignable (p : Program) (n : Nat) (u : Ty) (hu : u ∈ p.constraints n)
    (hv : verification u = u) (hne : u ≠ .boxed (.param n)) :
    ¬ Assignable p (.boxed (.param n)) u ∧ Verifier p (.boxed (.param n)) u ∧
      BoxedConstraintRule p (.boxed (.param n)) u
  -- proved in the file

/-- Under the working choices, a controlled-mutability pointer and a boxed generic
parameter are compatible-with, compatible-with as location types, and assignable-to
only themselves. -/
theorem stuck_only_itself {p : Program} {f : Fact} (h : Holds p Reading.working f) :
    match f with
    | .sig a b | .method a b | .loc a b | .assign a b => Stuck a → b = a
    | _ => True
  -- proved in the file
```

<a id="Codicil.Types.controlled_assignable_differs"></a>

#### `Types.controlled_assignable_differs`

**Defines.** a controlled-mutability pointer to unsigned int32 is assignable-to one to int32 under author 2's reading of finding F-032 and not under the working choice.

**Written from.**

- §I.8.7.3, rule 3 ([§I.8.7.3](by-section.md#I.8.7.3))
- §I.8.7, Definitions, "The verification type", rule 2 ([§I.8.7](by-section.md#I.8.7))

**Depends on.** [F-032](by-finding.md#f-032).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Finding F-032: under the working choice a controlled-mutability pointer to unsigned
int32 is not assignable-to one to int32; under author 2's reading it is, by rule 3. -/
theorem controlled_assignable_differs (p : Program) :
    ¬ Assignable p (.controlled (.integer .w32 true)) (.controlled (.integer .w32 false)) ∧
    Holds p Reading.controlledAsOrdinary
      (.assign (.controlled (.integer .w32 true)) (.controlled (.integer .w32 false)))
  -- proved in the file
```

<a id="Codicil.Types.controlled_not_verifier_byref"></a>

#### `Types.controlled_not_verifier_byref`

**Defines.** a controlled-mutability pointer is not verifier-assignable-to an ordinary managed pointer, as §III.1.8.1.2.2 says.

**Written from.**

- §III.1.8.1.2.2, paragraph 1, sentence 2 ([§III.1.8.1.2.2](by-section.md#III.1.8.1.2.2))

**Depends on.** [F-032](by-finding.md#f-032).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- §III.1.8.1.2.2: "a controlled-mutability managed pointer is not
verifier-assignable-to (§III.1.8.1.2.3) ordinary managed pointers". -/
theorem controlled_not_verifier_byref (p : Program) (v w : Ty) :
    ¬ Verifier p (.controlled v) (.byref w)
  -- proved in the file
```

<a id="Codicil.Types.controlled_merge"></a>

#### `Types.controlled_merge`

**With.** `Types.byref_verifier_controlled`.

**Defines.** the last paragraph of §III.1.8.1.3 follows from merge rules 1 and 2, whichever pointer is stored.

**Written from.**

- §III.1.8.1.3, last paragraph ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §III.1.8.1.2.3, rule 5 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- §III.1.8.1.3, last paragraph: "Merging a controlled-mutability managed pointer with
an ordinary (that is, non-controlled-mutability) managed pointer to the same type
results in a controlled-mutability managed pointer to that type." It follows from rules
1 and 2 of the merge, whichever of the two is stored, under either reading of rule 3. -/
theorem controlled_merge (p : Program) (obj : Ty → Prop) (c : Ty → Ty → Ty → Prop) (v : Ty) :
    MergeBy p obj c (.controlled v) (.byref v) (.controlled v) ∧
    MergeBy p obj c (.byref v) (.controlled v) (.controlled v)
  -- proved in the file

/-- An ordinary managed pointer is verifier-assignable-to a controlled-mutability
pointer to the same type, by rule 5. -/
theorem byref_verifier_controlled (p : Program) (v : Ty) :
    Verifier p (.byref v) (.controlled v)
  -- proved in the file
```

<a id="Codicil.Types.comparable_least"></a>

#### `Types.comparable_least`

**With.** `Types.LeastUpper`.

**Defines.** where merge rule 1 or 2 applies, the result is a least upper bound under verifier-assignable-to, under every reading of rule 3.

**Written from.**

- §III.1.8.1.3, paragraph 2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- When merge rule 1 or rule 2 applies, the result is a least upper bound, under
every reading of rule 3. -/
theorem comparable_least {p : Program} {obj : Ty → Prop} {c : Ty → Ty → Ty → Prop} {x y z : Ty}
    (m : MergeBy p obj c x y z) (h : Verifier p y x ∨ Verifier p x y) :
    LeastUpper (Verifier p) x y z
  -- proved in the file

/-- `u` is a least upper bound of `s` and `t` in the order `le`. -/
def LeastUpper {α : Type} (le : α → α → Prop) (s t u : α) : Prop :=
  le s u ∧ le t u ∧ ∀ v, le s v → le t v → le u v
```

<a id="Codicil.Types.mergeLeast_isLUB"></a>

#### `Types.mergeLeast_isLUB`

**With.** `Types.stackMergeLeast_isLUB`, `Types.StackLE`, `Types.stackLE`, `Types.stackLE_iff`.

**Defines.** under author 1's reading of finding F-028 a successful merge gives a least upper bound, for types and for stack states.

**Written from.**

- §III.1.8.1.3, paragraph 2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))

**Depends on.** [F-028](by-finding.md#f-028).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Under author 1's reading of finding F-028, a successful merge of two types gives a
least upper bound. -/
theorem mergeLeast_isLUB {p : Program} {obj : Ty → Prop} {s t u : Ty}
    (m : MergeBy p obj (LeastClosest p) s t u) : LeastUpper (Verifier p) s t u
  -- proved in the file

/-- Under author 1's reading of finding F-028, a successful merge of two stack states
gives a least upper bound. -/
theorem stackMergeLeast_isLUB {p : Program} {obj : Ty → Prop} {ss ts us : StackState}
    (m : StackMergeBy (MergeBy p obj (LeastClosest p)) ss ts us) :
    LeastUpper (StackLE p) ss ts us
  -- proved in the file

/-- The order on stack states: the same number of slots, and each slot's type
verifier-assignable-to the type of the corresponding slot. -/
inductive StackLE (p : Program) : StackState → StackState → Prop
  | nil : StackLE p [] []
  | cons {x y xs ys} : Verifier p x y → StackLE p xs ys → StackLE p (x :: xs) (y :: ys)

def stackLE (test : Ty → Ty → Bool) : StackState → StackState → Bool
  | [], [] => true
  | x :: xs, y :: ys => test x y && stackLE test xs ys
  | _, _ => false

theorem stackLE_iff {p : Program} (test : Ty → Ty → Bool)
    (ok : ∀ a b, Verifier p a b ↔ test a b = true) (xs ys : StackState) :
    StackLE p xs ys ↔ stackLE test xs ys = true
  -- proved in the file
```

<a id="Codicil.Types.Siblings.typeCounterexample"></a>

#### `Types.Siblings.typeCounterexample`

**With.** `Types.Siblings.stackCounterexample`, `Types.Siblings.merged`, `Types.Siblings.incomparable`, `Types.Siblings.program`.

**Defines.** refuted under the working choice of finding F-028: a successful merge need not give a least upper bound, for types or for stack states (finding F-034).

**Written from.**

- §III.1.8.1.3, paragraph 2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §I.8.9.11, paragraph 1 ([§I.8.9.11](by-section.md#I.8.9.11))

**Depends on.** [F-028](by-finding.md#f-028), [F-034](by-finding.md#f-034).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Finding F-034, for types: under the working choice of finding F-028 a successful
merge need not give a least upper bound. `Shared` is an upper bound of `Left` and
`Right` that `System.Object` is not verifier-assignable-to. -/
theorem typeCounterexample : Merge program left right root ∧
    ¬ LeastUpper (Verifier program) left right root
  -- proved in the file

/-- Finding F-034, for stack states: the same, with stacks of one slot. -/
theorem stackCounterexample : StackMerge program [left] [right] [root] ∧
    ¬ LeastUpper (StackLE program) [left] [right] [root]
  -- proved in the file

/-- Under the working choice of finding F-028, `Left` and `Right` merge to
`System.Object`. -/
theorem merged : Merge program left right root
  -- proved in the file

theorem incomparable : ¬ Verifier program left right ∧ ¬ Verifier program right left ∧
    ¬ Verifier program root shared
  -- proved in the file

def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 0 => none
    | 3 => some (.named .classType 2 .nil)
    | _ => some root
  implementsAt
    | .named .classType 5 _ | .named .classType 6 _ => [shared]
    | _ => []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []
```

<a id="Codicil.Types.Siblings.mergedLeast"></a>

#### `Types.Siblings.mergedLeast`

**With.** `Types.Siblings.leastClosest`.

**Defines.** under author 1's reading of finding F-028 the siblings of the counterexample merge to their shared interface.

**Written from.**

- §III.1.8.1.3, paragraph 2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))

**Depends on.** [F-028](by-finding.md#f-028).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
theorem mergedLeast : MergeLeast program left right shared
  -- proved in the file

/-- Under author 1's reading of finding F-028, `Shared` is the closest common supertype
of `Left` and `Right`, and they merge to it. -/
theorem leastClosest : LeastClosest program left right shared
  -- proved in the file
```

<a id="Codicil.Types.merge_not_complete"></a>

#### `Types.merge_not_complete`

**With.** `Types.Interfaces.not_complete`, `Types.MergeIsComplete`, `Types.Interfaces.i0_least`, `Types.Interfaces.program`.

**Defines.** refuted under both readings of finding F-028: two types can have a least upper bound and not merge (finding F-035).

**Written from.**

- §III.1.8.1.3, paragraph 2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))

**Depends on.** [F-035](by-finding.md#f-035).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
theorem merge_not_complete : ¬ MergeIsComplete Closest ∧ ¬ MergeIsComplete LeastClosest
  -- proved in the file

/-- Finding F-035: `I0` is a least upper bound of `I1` and `I2`, and they do not merge,
under either reading of finding F-028: neither is verifier-assignable-to the other,
and interfaces are not object types, so rule 4 makes the merge fail. -/
theorem not_complete (c : Ty → Ty → Ty → Prop) :
    LeastUpper (Verifier program) i1 i2 i0 ∧ ∀ u, ¬ MergeBy program ObjectType c i1 i2 u
  -- proved in the file

/-- The law that every two types that have a least upper bound merge, for a reading of the
closest common supertype. It fails under both (`Interfaces.not_complete`). -/
def MergeIsComplete (c : Program → Ty → Ty → Ty → Prop) : Prop :=
  ∀ (p : Program) (s t u : Ty), LeastUpper (Verifier p) s t u → ∃ v, MergeBy p ObjectType (c p) s t v

theorem i0_least : LeastUpper (Verifier program) i1 i2 i0
  -- proved in the file

def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 0 => none
    | 3 => some (.named .classType 2 .nil)
    | _ => some root
  implementsAt
    | .named .iface 11 _ | .named .iface 12 _ => [i0]
    | _ => []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []
```

<a id="Codicil.Types.Vectors.array_not_least"></a>

#### `Types.Vectors.array_not_least`

**With.** `Types.Vectors.closest_is_array`, `Types.Vectors.bUpper`, `Types.Vectors.arr_not_below_b`.

**Defines.** under the working choice of finding F-028 the chains of two vectors of sibling classes meet at System.Array, which is not a least upper bound of them.

**Written from.**

- §III.1.8.1.3, paragraph 2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §I.8.7, Definitions, "The direct base class of a type T", rule 1 ([§I.8.7](by-section.md#I.8.7))

**Depends on.** [F-028](by-finding.md#f-028).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- So `System.Array` is not a least upper bound of `C1[]` and `C2[]`. -/
theorem array_not_least :
    ¬ LeastUpper (Verifier program) (.array .vector c1) (.array .vector c2) arr
  -- proved in the file

/-- The working choice's closest common supertype of `C1[]` and `C2[]` is
`System.Array`. -/
theorem closest_is_array : Closest program (.array .vector c1) (.array .vector c2) arr
  -- proved in the file

theorem bUpper : Verifier program (.array .vector c1) (.array .vector b) ∧
    Verifier program (.array .vector c2) (.array .vector b)
  -- proved in the file

theorem arr_not_below_b : ¬ Verifier program arr (.array .vector b)
  -- proved in the file
```

<a id="Codicil.Types.region_list"></a>

#### `Types.region_list`

**With.** `Types.region_closed`.

**Defines.** a set of named types closed under rules 3, 4 and 8 of compatible-with is closed under every rule: the tool for the negative results.

**Written from.**

- §I.8.7.1, rules 1 and 2 ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.3, rules 1 and 2 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, paragraph 2, rules 1 and 2 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `region_closed` for a finite set of types, with its conditions checked by
evaluation. -/
theorem region_list (p : Program) (L : List Ty)
    (h1 : L.all isNamed = true)
    (h2 : L.all (fun t => (directBase p t).all (fun u => decide (u ∈ L))) = true)
    (h3 : L.all (fun t => (interfaces p t).all (fun u => decide (u ∈ L))) = true)
    (h4 : L.all (variantClosed p) = true)
    {q r : Ty} (h : Verifier p q r) : q ∈ L → r ∈ L
  -- proved in the file

/-- If `reg` holds only of named types and is closed under rules 3, 4 and 8 of
compatible-with, every type a member of `reg` is related to is a member too. -/
theorem region_closed (p : Program) (reg : Ty → Prop)
    (hnamed : ∀ t, reg t → ∃ k n a, t = .named k n a)
    (hparent : ∀ t u, reference t = true → directBase p t = some u → reg t → reg u)
    (himpl : ∀ t u, reference t = true → u ∈ interfaces p t → reg t → reg u)
    (hvar : ∀ k n a b, (k = .iface ∨ k = .delegate) → reg (.named k n a) →
      Holds p Reading.working (.args (p.variance n) a b) → reg (.named k n b))
    {f : Fact} (h : Holds p Reading.working f) :
    match f with
    | .sig a b | .method a b | .loc a b | .assign a b | .ver a b => reg a → reg b
    | _ => True
  -- proved in the file
```

### Shared definitions in `Codicil/Types/Decide.lean`

<a id="Codicil.Types.Decide.decide"></a>

#### `Types.Decide.decide`

**With.** `Types.Decide.Outcome`, `Types.Decide.decide_holds`, `Types.Decide.decide_doesNotHold`, `Types.Decide.decide_of_answer`, `Types.Decide.decide_of_judge`, `Types.Decide.decide_of_answer_false`, `Types.Decide.decide_complete_of_adequate`, `Types.Decide.decide_complete_of_universe`, `Types.Decide.decide_other`, `Types.Decide.decide_or`, `Types.Decide.decideWithout`, `Types.Decide.compatible`, `Types.Decide.location`, `Types.Decide.assignable`, `Types.Decide.verifierIn`, `Types.Decide.verifier`, `Types.Decide.flatChecked`, `Types.Decide.not_holds_of_flatChecked`.

**Defines.** the combined answer to whether a judgment of the relations holds: holds, does not hold, or undecided. It asks the two procedures below. For verifier-assignable-to it also asks, between the two, three tests that were added after the two drafts were joined and that show that a judgment does not hold; they have a record of their own. Its answers are proved from the theorems of the procedures and of the tests.

**Written from.**

- §I.8.7.1, rules 1-9 and the definitions after them ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.2, rules 1-2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §I.8.7.3, rules 1-5 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rules 1-9 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-038](by-finding.md#f-038).

**Left out.** It does not decide every judgment. The answer undecided says nothing about the judgment, which may hold.

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- Does the judgment hold? The search from the goal is asked first. Where it does not know,
the tests of `Apart.refutesIn` are asked: they are for verifier-assignable-to, and say
`doesNotHold` or nothing. Where none refutes, the search of a universe is asked. Its answer
`holds` is used, and its answer `noDerivation` where the universe is checked to suffice. The
fuel is for the search of a universe and for the list that one of the tests computes.

The two searches are the two authors' drafts. The tests were added later, and are not their
work. They come before the search of a universe because they cost much less. -/
def decide (p : Program) (rd : Reading) (fuel : Nat) (f : Fact) : Outcome :=
  match Local.answer p rd f with
  | some true => .holds
  | some false => .doesNotHold
  | none =>
    if Apart.refutesIn p rd fuel f = true then .doesNotHold else
    match Universe.judge p rd fuel f with
    | .holds => .holds
    | .noDerivation => if flatChecked p rd fuel f = true then .doesNotHold else .undecided
    | .outOfFuel | .noUniverse => .undecided

/-- The combined answer. -/
inductive Outcome where
  /-- The judgment holds. -/
  | holds
  /-- The judgment does not hold. -/
  | doesNotHold
  /-- Neither procedure settled the judgment, and nor did a test. It may hold and it may not. -/
  | undecided
  deriving DecidableEq, Repr

/-- **Soundness of `holds`**, for every program, reading, fuel and judgment. -/
theorem decide_holds (h : decide p rd fuel f = .holds) : Holds p rd f
  -- proved in the file

/-- **Soundness of `doesNotHold`**, for every program, reading, fuel and judgment. -/
theorem decide_doesNotHold (h : decide p rd fuel f = .doesNotHold) : ¬ Holds p rd f
  -- proved in the file

/-- Where the search from the goal answers `some true`, `decide` answers `holds`. -/
theorem decide_of_answer (h : Local.answer p rd f = some true) :
    decide p rd fuel f = .holds
  -- proved in the file

/-- Where the search of a universe answers `holds`, `decide` does too. -/
theorem decide_of_judge (h : Universe.judge p rd fuel f = .holds) :
    decide p rd fuel f = .holds
  -- proved in the file

/-- Where the search from the goal answers `some false`, `decide` answers `doesNotHold`. -/
theorem decide_of_answer_false (h : Local.answer p rd f = some false) :
    decide p rd fuel f = .doesNotHold
  -- proved in the file

/-- Completeness where the search from the goal is complete: at any fuel. -/
theorem decide_complete_of_adequate (ok : Local.Adequate p rd) (h : Holds p rd f) :
    decide p rd fuel f = .holds
  -- proved in the file

/-- Completeness where the search of a universe is complete: with enough fuel, and with any
more. -/
theorem decide_complete_of_universe (closes : Universe.UniverseCloses p rd f)
    (suff : Universe.Suffices p rd f) (h : Holds p rd f) :
    ∃ n, ∀ m, n ≤ m → decide p rd m f = .holds
  -- proved in the file

/-- **For every judgment that is not one of verifier-assignable-to, `decide` is what it was
without the tests**, for every program, reading and fuel. -/
theorem decide_other (h : ∀ t u, f ≠ .ver t u) :
    decide p rd fuel f = decideWithout p rd fuel f
  -- proved in the file

/-- **All that the tests change is `undecided`, and they change it to `doesNotHold` only**, for
every program, reading, fuel and judgment. -/
theorem decide_or : decide p rd fuel f = decideWithout p rd fuel f ∨
    decideWithout p rd fuel f = .undecided ∧ decide p rd fuel f = .doesNotHold
  -- proved in the file

/-- `decide` without the tests: the combined answer as it was when the two drafts were joined.
It is kept so that what the tests add can be stated (`decide_or`, `decide_other`), and nothing
is decided with it. -/
def decideWithout (p : Program) (rd : Reading) (fuel : Nat) (f : Fact) : Outcome :=
  match Local.answer p rd f with
  | some true => .holds
  | some false => .doesNotHold
  | none =>
    match Universe.judge p rd fuel f with
    | .holds => .holds
    | .noDerivation => if flatChecked p rd fuel f = true then .doesNotHold else .undecided
    | .outOfFuel | .noUniverse => .undecided

/-- Compatible-with on signature types (§I.8.7.1), under the working choices. -/
def compatible (p : Program) (fuel : Nat) (t u : Ty) : Outcome :=
  decide p Reading.working fuel (.sig t u)

/-- Compatible-with on location types (§I.8.7.2), under the working choices. -/
def location (p : Program) (fuel : Nat) (t u : Ty) : Outcome :=
  decide p Reading.working fuel (.loc t u)

/-- Assignable-to (§I.8.7.3), under the working choices. -/
def assignable (p : Program) (fuel : Nat) (t u : Ty) : Outcome :=
  decide p Reading.working fuel (.assign t u)

/-- Verifier-assignable-to (§III.1.8.1.2.3) under a reading: the rules applied to the
verification types of the two types. -/
def verifierIn (p : Program) (rd : Reading) (fuel : Nat) (q r : Ty) : Outcome :=
  decide p rd fuel (.ver (verificationIn rd q) (verificationIn rd r))

/-- Verifier-assignable-to under the working choices. -/
def verifier (p : Program) (fuel : Nat) (q r : Ty) : Outcome :=
  verifierIn p Reading.working fuel q r

/-- A check, by evaluation, that the universe of a judgment suffices: the universe closes
within the fuel, the first type of the judgment is flat, and the base classes and
interfaces of the flat types of the universe are named reference types without generic
arguments (`Codicil/Types/Decide/Universe/Fragment.lean`).
It covers compatible-with on signature types and on location types, and assignable-to; for
every other kind of judgment it is `false`. -/
def flatChecked (p : Program) (rd : Reading) (fuel : Nat) (f : Fact) : Bool :=
  match f with
  | .sig t _ | .loc t _ | .assign t _ =>
    Universe.flat t && (Universe.universeOf p rd fuel f).any (Universe.upsFlat p)
  | _ => false

/-- Where the check succeeds, the answer `noDerivation` of the search of a universe means
that the judgment does not hold. That the goals of the search are finitely many is not
needed: that bears on whether the search ends with an answer, not on the answer. -/
theorem not_holds_of_flatChecked (c : flatChecked p rd fuel f = true)
    (h : Universe.judge p rd fuel f = .noDerivation) : ¬ Holds p rd f
  -- proved in the file
```

### Shared definitions in `Codicil/Types/Decide/Universe/Decide.lean`

<a id="Codicil.Types.Decide.Universe.judge"></a>

#### `Types.Decide.Universe.judge`

**With.** `Types.Decide.Universe.Answer`, `Types.Decide.Universe.judgeIn`, `Types.Decide.Universe.universeOf`, `Types.Decide.Universe.stepInst`, `Types.Decide.Universe.chainInst`, `Types.Decide.Universe.HoldsIn`, `Types.Decide.Universe.judge_sound`, `Types.Decide.Universe.judge_noDerivation`, `Types.Decide.Universe.judge_complete`, `Types.Decide.Universe.judge_noDerivation_iff`, `Types.Decide.Universe.judge_not_complete`.

**Defines.** the procedure that searches for a derivation whose intermediate types lie in a finite list of types computed from the judgment. It is one author's draft; the other author drafted the search from the goal.

**Written from.**

- §I.8.7.1, rules 1-9 and the definitions after them ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.2, rules 1-2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §I.8.7.3, rules 1-5 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rules 1-9 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-038](by-finding.md#f-038).

**Left out.** It is not complete for every program. Its answer noDerivation says that no derivation has its intermediate types in the computed list, not that the judgment does not hold.

**Written by.** One of the two blind authors. Each drafted from the sources without seeing the other's draft. For this purpose the two drafted different things, and both are kept: this definition is one author's. It is not the product of two independent readings.

```lean
/-- The procedure: compute the universe of the judgment, and search. -/
def judge (p : Program) (rd : Reading) (fuel : Nat) (f : Fact) : Answer :=
  match universeOf p rd fuel f with
  | none => .noUniverse
  | some U => judgeIn p rd U fuel f

/-- What the procedure answers. -/
inductive Answer where
  /-- A derivation was found: the judgment holds. -/
  | holds
  /-- No derivation exists whose intermediate types lie in the universe. -/
  | noDerivation
  /-- The search ran out of fuel. -/
  | outOfFuel
  /-- The universe did not close within the fuel. -/
  | noUniverse
  deriving DecidableEq, Repr

/-- The search with a universe given. -/
def judgeIn (p : Program) (rd : Reading) (U : List Ty) (fuel : Nat) (f : Fact) : Answer :=
  .ofTri (search (instances p rd U) fuel [] (.fact f))

/-- The universe for a judgment: the closure of its types; then, if a vector was found,
the closure again with `IList<W>` for every type W found. -/
def universeOf (p : Program) (rd : Reading) (fuel : Nat) (f : Fact) : Option (List Ty) :=
  match closure p rd fuel (addNew [] (factTypes f)) with
  | none => none
  | some B =>
    if B.any isVector then
      closure p rd fuel (addNew B (B.map fun w => .named .iface p.listName (.cons w .nil)))
    else some B

/-- The ways to conclude a judgment by one rule that is not a rule of transitivity,
each with the goals it needs. The rules are those of `Holds`, in its order. -/
def stepInst (p : Program) (rd : Reading) : Fact → List (List Goal)
  | .sig t u =>
    (if t = u then [[]] else [])
    ++ (if reference t = true ∧ directBase p t = some u then [[]] else [])
    ++ (if reference t = true ∧ u ∈ interfaces p t then [[]] else [])
    ++ vectorsInst t u ++ arraysInst rd t u ++ listInst p t u ++ variantInst p t u
    ++ [[.fact (.method t u)]]
  | .args ds a b => argsInst ds a b
  | .elem t u =>
    [[.fact (.sig (underlying t) (underlying u))]]
    ++ (if reduced (underlying t) = reduced (underlying u) then [[]] else [])
  | .method t u => methodInst t u
  | .params a b => paramsInst a b
  | .loc t u =>
    (if managed rd t = false ∧ managed rd u = false then [[.fact (.sig t u)]] else [])
    ++ pointersInst t u
  | .pointer t u => pointerInst rd t u
  | .assign t u =>
    (if t = u then [[]] else [])
    ++ (if intermediateIn rd t = intermediateIn rd u then [[]] else [])
    ++ (if intermediateIn rd t = .integer .native false ∧ intermediateIn rd u = .integer .w32 false
        then [[]] else [])
    ++ (if intermediateIn rd t = .integer .w32 false ∧ intermediateIn rd u = .integer .native false
        then [[]] else [])
    ++ [[.fact (.loc t u)]]
  | .ver t u =>
    (if t = u then [[]] else [])
    ++ [[.fact (.assign t u)]]
    ++ mutabilityInst t u ++ boxInst p t u ++ nullInst t u

/-- The rules of transitivity, with the intermediate type taken from the universe `U`.
The first premise is a single step; the chain goes on from the intermediate type. -/
def chainInst (rd : Reading) (U : List Ty) : Fact → List (List Goal)
  | .sig t u => U.map fun v => [.step (.sig t v), .fact (.sig v u)]
  | .assign t u => U.map fun v => [.step (.assign t v), .fact (.assign v u)]
  | .ver t u => U.map fun v =>
      [.step (.ver (verificationIn rd t) (verificationIn rd v)),
       .fact (.ver (verificationIn rd v) (verificationIn rd u))]
  | _ => []

/-- The judgments that have a derivation whose intermediate types lie in `U`. -/
def HoldsIn (p : Program) (rd : Reading) (U : List Ty) (f : Fact) : Prop :=
  Derives (instances p rd U) (.fact f)

/-- **Soundness.** Whenever the procedure answers that a judgment holds,
it holds: for every program, every reading and every fuel. -/
theorem judge_sound {n : Nat} {f : Fact} (h : judge p rd n f = .holds) : Holds p rd f
  -- proved in the file

/-- What `noDerivation` means, for every program and reading: no derivation has its
intermediate types in the universe the procedure computed. -/
theorem judge_noDerivation {n : Nat} {f : Fact} (h : judge p rd n f = .noDerivation) :
    ∃ U, universeOf p rd n f = some U ∧ ¬ HoldsIn p rd U f
  -- proved in the file

/-- **Completeness, under conditions.** If the universe
of the judgment closes and suffices, a judgment that holds is answered `holds`, with
enough fuel and with any more. -/
theorem judge_complete {f : Fact} (closes : UniverseCloses p rd f) (suff : Suffices p rd f)
    (h : Holds p rd f) : ∃ n, ∀ m, n ≤ m → judge p rd m f = .holds
  -- proved in the file

/-- Under the three conditions the procedure decides the judgment: with enough
fuel it answers `holds` or `noDerivation`, and `holds` exactly when the judgment
holds. -/
theorem judge_noDerivation_iff {f : Fact} (closes : UniverseCloses p rd f)
    (suff : Suffices p rd f) (goals : GoalsClose p rd f) :
    ∃ n, (judge p rd n f = .holds ∨ judge p rd n f = .noDerivation) ∧
      (judge p rd n f = .holds ↔ Holds p rd f)
  -- proved in the file

/-- **Completeness fails**: there are a program, a reading and a
judgment that holds for which the procedure never answers `holds`. -/
theorem judge_not_complete :
    ¬ ∀ (p : Program) (rd : Reading) (f : Fact), Holds p rd f → ∃ n, judge p rd n f = .holds
  -- proved in the file
```

### Shared definitions in `Codicil/Types/Decide/Local/Agreement.lean`

<a id="Codicil.Types.Decide.Local.answer"></a>

#### `Types.Decide.Local.answer`

**With.** `Types.Decide.Local.answer_sound`, `Types.Decide.Local.answer_false`, `Types.Decide.Local.answer_complete`.

**Defines.** the search from the goal with three answers: yes and no, each right for every program, and none, which leaves the judgment open. It is one author's draft; the other author drafted the search of a computed list.

**Written from.**

- §I.8.7.1, rules 1-9 and the definitions after them ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.2, rules 1-2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §I.8.7.3, rules 1-5 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rules 1-9 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-038](by-finding.md#f-038).

**Left out.** It does not decide every judgment: it answers none where the search fails and its finite negative check does not apply.

**Written by.** One of the two blind authors. Each drafted from the sources without seeing the other's draft. For this purpose the two drafted different things, and both are kept: this definition is one author's. It is not the product of two independent readings.

```lean
/-- Both Boolean answers here are unconditional. -/
def answer (p : Program) (r : Reading) (f : Fact) : Option Bool :=
  if conclusive p r f then some (test p r f) else none

theorem answer_sound (h : answer p r f = some true) : Holds p r f
  -- proved in the file

theorem answer_false (h : answer p r f = some false) : ¬ Holds p r f
  -- proved in the file

theorem answer_complete (ok : Adequate p r) (h : Holds p r f) :
    answer p r f = some true
  -- proved in the file
```

### Shared definitions in `Codicil/Types/Decide/Local/Decide.lean`

<a id="Codicil.Types.Decide.Local.test"></a>

#### `Types.Decide.Local.test`

**With.** `Types.Decide.Local.run`, `Types.Decide.Local.plans`, `Types.Decide.Local.bridges`, `Types.Decide.Local.budget`, `Types.Decide.Local.run_sound`, `Types.Decide.Local.sound`, `Types.Decide.Local.eventual`, `Types.Decide.Local.complete`, `Types.Decide.Local.adequate_iff`, `Types.Decide.Local.Miss.incomplete_each`, `Types.Decide.Local.Chain.depthMiss`.

**Defines.** the search from the goal, to a depth computed from the judgment, that answers true or false.

**Written from.**

- §I.8.7.1, rules 1-9 and the definitions after them ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.2, rules 1-2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §I.8.7.3, rules 1-5 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rules 1-9 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-038](by-finding.md#f-038).

**Left out.** It is not complete for every program. A bare false reports an exhausted search and can miss a true judgment.

**Written by.** One of the two blind authors. Each drafted from the sources without seeing the other's draft. For this purpose the two drafted different things, and both are kept: this definition is one author's. It is not the product of two independent readings.

```lean
def test (p : Program) (r : Reading) (f : Fact) : Bool :=
  run p r [] (budget f) f

/-- A positive answer witnesses a proof of height at most the fuel.
A negative answer reports exhaustion of these alternatives at this height. -/
def run (p : Program) (r : Reading) (extra : List Ty) : Nat → Fact → Bool
  | 0, _ => false
  | n+1, f => (plans p r f ++ bridges p r extra f).any fun gs =>
      gs.all (run p r extra n)

/-- All last rules except the three that introduce an arbitrary middle type. -/
def plans (p : Program) (r : Reading) : Fact → Plans
  | .sig t u =>
    whenTrue (t == u || (reference t &&
      (directBase p t == some u || decide (u ∈ interfaces p t)))) ++
    arrayPlan r t u ++ listPlan p t u ++ variancePlan p t u ++ [[.method t u]]
  | .args ds a b => argPlan ds a b
  | .elem t u => whenTrue (reduced (underlying t) == reduced (underlying u)) ++
    [[.sig (underlying t) (underlying u)]]
  | .method t u => methodPlan t u
  | .params a b => paramPlan a b
  | .loc t u => whenTrue (!managed r t && !managed r u) [.sig t u] ++ locPlan t u
  | .pointer t u => pointerPlan r t u
  | .assign t u =>
    let a := intermediateIn r t
    let b := intermediateIn r u
    whenTrue (t == u || a == b ||
      (a == .integer .native false && b == .integer .w32 false) ||
      (a == .integer .w32 false && b == .integer .native false)) ++ [[.loc t u]]
  | .ver t u => whenTrue (t == u || (t == .null && reference u)) ++
    controlPlan t u ++ boxPlan p t u ++ constraintPlan p t u ++ [[.assign t u]]

/-- Extra pivots are tried at every node, after likely local witnesses. -/
def bridges (p : Program) (r : Reading) (extra : List Ty) : Fact → Plans
  | .sig t u => (nextTypes p t ++ extra).map fun v => [.sig t v, .sig v u]
  | .assign t u => extra.map fun v => [.assign t v, .assign v u]
  | .ver t u => (boxedTargets p t ++ extra).map fun v =>
    [.ver (verificationIn r t) (verificationIn r v),
     .ver (verificationIn r v) (verificationIn r u)]
  | _ => []

/-- Reserve a round per structural step, with slack for intervening bridges. -/
def budget : Fact → Nat
  | .sig t u => weight t + weight u + 6
  | .args _ a b => argsWeight a + argsWeight b + 8
  | .elem t u => weight t + weight u + 7
  | .method t u => weight t + weight u + 5
  | .params a b => argsWeight a + argsWeight b + 9
  | .loc t u => weight t + weight u + 7
  | .pointer .. => 1
  | .assign t u => weight t + weight u + 8
  | .ver t u => weight t + weight u + 9

theorem run_sound (h : run p r xs n f = true) : Holds p r f
  -- proved in the file

theorem sound (h : test p r f = true) : Holds p r f
  -- proved in the file

theorem eventual : Holds p r f ↔ Found p r f
  -- proved in the file

theorem complete (ok : Adequate p r) (h : Holds p r f) : test p r f = true
  -- proved in the file

theorem adequate_iff :
    Adequate p r ↔ ∀ f, Holds p r f ↔ test p r f = true
  -- proved in the file

theorem incomplete_each (r : Reading) :
    Holds prog r (.sig (inst 1) target) ∧
    test prog r (.sig (inst 1) target) = false
  -- proved in the file

theorem depthMiss :
    let b
  -- proved in the file
```

### Shared definitions in `Codicil/Types/Decide/Universe/Conditions.lean`

<a id="Codicil.Types.Decide.Universe.UniverseCloses"></a>

#### `Types.Decide.Universe.UniverseCloses`

**With.** `Types.Decide.Universe.universeCloses`, `Types.Decide.Universe.universeCloses_sound`.

**Defines.** a condition on a judgment, for the search of a universe: the computation of the list of types from it reaches a fixed point at some fuel. The standard does not ask it; the passages that come nearest are quoted in Universe.conditionSources.

**Written from.**

- §I.8.7.1, rule 2 ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.3, rule 2 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rule 2 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-038](by-finding.md#f-038).

**Written by.** One of the two blind authors. Each drafted from the sources without seeing the other's draft. For this purpose the two drafted different things, and both are kept: this definition is one author's. It is not the product of two independent readings.

```lean
/-- The universe of the judgment closes, for some fuel. -/
def UniverseCloses (p : Program) (rd : Reading) (f : Fact) : Prop :=
  ∃ n U, universeOf p rd n f = some U

/-- The executable form, at a given fuel. -/
def universeCloses (p : Program) (rd : Reading) (n : Nat) (f : Fact) : Bool :=
  (universeOf p rd n f).isSome

theorem universeCloses_sound {n : Nat} {f : Fact} (h : universeCloses p rd n f = true) :
    UniverseCloses p rd f
  -- proved in the file
```

<a id="Codicil.Types.Decide.Universe.Suffices"></a>

#### `Types.Decide.Universe.Suffices`

**Defines.** a condition on a judgment, for the search of a universe: if it holds, some derivation of it has its intermediate types in the computed list. The standard does not ask it.

**Written from.**

- §I.8.7.1, rule 2 ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.3, rule 2 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rule 2 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-038](by-finding.md#f-038).

**Written by.** One of the two blind authors. Each drafted from the sources without seeing the other's draft. For this purpose the two drafted different things, and both are kept: this definition is one author's. It is not the product of two independent readings.

```lean
/-- The universe of the judgment suffices: if the judgment holds, it has a derivation
whose intermediate types are in the universe. -/
def Suffices (p : Program) (rd : Reading) (f : Fact) : Prop :=
  ∀ n U, universeOf p rd n f = some U → Holds p rd f → HoldsIn p rd U f
```

<a id="Codicil.Types.Decide.Universe.GoalsClose"></a>

#### `Types.Decide.Universe.GoalsClose`

**With.** `Types.Decide.Universe.goalsOf`.

**Defines.** a condition on a judgment, for the search of a universe: the goals the search can reach are finitely many. The standard does not ask it.

**Written from.**

- §I.8.7.1, rule 2 ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.3, rule 2 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rule 2 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-038](by-finding.md#f-038).

**Written by.** One of the two blind authors. Each drafted from the sources without seeing the other's draft. For this purpose the two drafted different things, and both are kept: this definition is one author's. It is not the product of two independent readings.

```lean
/-- For the universe of the judgment, the goals the search can reach form a finite
list. -/
def GoalsClose (p : Program) (rd : Reading) (f : Fact) : Prop :=
  ∀ n U, universeOf p rd n f = some U → ∃ k G, goalsOf p rd U k f = some G

/-- The goals the search can reach from a judgment, with a universe: the closure of the
judgment's goal under the instances, with at most `fuel` rounds. -/
def goalsOf (p : Program) (rd : Reading) (U : List Ty) (fuel : Nat) (f : Fact) :
    Option (List Goal) :=
  closeBy (premises (instances p rd U)) fuel [.fact f]
```

### Shared definitions in `Codicil/Types/Decide/Universe/Fragment.lean`

<a id="Codicil.Types.Decide.Universe.UpsFlat"></a>

#### `Types.Decide.Universe.UpsFlat`

**With.** `Types.Decide.Universe.upsFlat`, `Types.Decide.Universe.upsFlat_sound`, `Types.Decide.Universe.Flat`, `Types.Decide.Universe.flat`, `Types.Decide.Universe.flat_iff`, `Types.Decide.Universe.flat_sig_suffices`, `Types.Decide.Universe.flat_loc_suffices`, `Types.Decide.Universe.flat_assign_suffices`.

**Defines.** a condition that can be checked by evaluation and that implies Suffices, for compatible-with, compatible-with on location types and assignable-to: the first type is flat (not an array or a method signature type, and without generic arguments), and the base classes and interfaces of the flat types of the computed list are non-generic. The standard does not ask it.

**Written from.**

- §I.8.7.1, rules 1-9 and the definitions after them ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.2, rules 1-2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §I.8.7.3, rules 1-5 ([§I.8.7.3](by-section.md#I.8.7.3))

**Depends on.** [F-038](by-finding.md#f-038).

**Written by.** One of the two blind authors. Each drafted from the sources without seeing the other's draft. For this purpose the two drafted different things, and both are kept: this definition is one author's. It is not the product of two independent readings.

```lean
/-- The direct base classes and interfaces of the flat types of the universe are
non-generic classes and interfaces. -/
def UpsFlat (p : Program) (U : List Ty) : Prop :=
  ∀ x ∈ U, Flat x → ∀ y ∈ ups p x, FlatRef y

/-- The executable form of `UpsFlat`. -/
def upsFlat (p : Program) (U : List Ty) : Bool :=
  U.all fun x => !flat x || (ups p x).all flatRef

theorem upsFlat_sound {p : Program} {U : List Ty} (h : upsFlat p U = true) : UpsFlat p U
  -- proved in the file

/-- Not an array, not a method signature type, and without generic arguments if named. -/
def Flat : Ty → Prop
  | .named _ _ a => a = .nil
  | .array .. | .method .. => False
  | _ => True

/-- The executable form of `Flat`. -/
def flat : Ty → Bool
  | .named _ _ .nil => true
  | .named _ _ (.cons ..) | .array .. | .method .. => false
  | _ => true

theorem flat_iff (t : Ty) : Flat t ↔ flat t = true
  -- proved in the file

/-- Compatible-with from a flat type: the universe suffices. -/
theorem flat_sig_suffices {t u : Ty} (ft : Flat t) :
    ∀ n U, universeOf p rd n (.sig t u) = some U → UpsFlat p U →
      Holds p rd (.sig t u) → HoldsIn p rd U (.sig t u)
  -- proved in the file

/-- Compatible-with on location types from a flat type: the universe suffices. -/
theorem flat_loc_suffices {t u : Ty} (ft : Flat t) :
    ∀ n U, universeOf p rd n (.loc t u) = some U → UpsFlat p U →
      Holds p rd (.loc t u) → HoldsIn p rd U (.loc t u)
  -- proved in the file

/-- Assignable-to from a flat type: the universe suffices. -/
theorem flat_assign_suffices {t u : Ty} (ft : Flat t) :
    ∀ n U, universeOf p rd n (.assign t u) = some U → UpsFlat p U →
      Holds p rd (.assign t u) → HoldsIn p rd U (.assign t u)
  -- proved in the file
```

### Shared definitions in `Codicil/Types/Decide/Local/Conditions.lean`

<a id="Codicil.Types.Decide.Local.Adequate"></a>

#### `Types.Decide.Local.Adequate`

**With.** `Types.Decide.Local.ComposesAt`, `Types.Decide.Local.composes`, `Types.Decide.Local.composes_iff`.

**Defines.** a condition on a program and a reading, for the search from the goal: its answers compose as the three rules of transitivity ask. It can be checked at one triple of types, not at all of them. The standard does not ask it.

**Written from.**

- §I.8.7.1, rule 2 ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.3, rule 2 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rule 2 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-038](by-finding.md#f-038).

**Written by.** One of the two blind authors. Each drafted from the sources without seeing the other's draft. For this purpose the two drafted different things, and both are kept: this definition is one author's. It is not the product of two independent readings.

```lean
def Adequate (p : Program) (r : Reading) : Prop := ∀ t v u, ComposesAt p r t v u

/-- A property of the program at a reading, expressed entirely in terms of
finite computations. Quantification over arbitrary types remains external. -/
structure ComposesAt (p : Program) (r : Reading) (t v u : Ty) : Prop where
  sig : test p r (.sig t v) = true → test p r (.sig v u) = true → test p r (.sig t u) = true
  assign : test p r (.assign t v) = true → test p r (.assign v u) = true →
    test p r (.assign t u) = true
  ver : test p r (.ver (verificationIn r t) (verificationIn r v)) = true →
    test p r (.ver (verificationIn r v) (verificationIn r u)) = true →
    test p r (.ver t u) = true

/-- A finite check of the three composition obligations at one triple.
The verifier obligation uses normalized premises and a raw conclusion. -/
def composes (p : Program) (r : Reading) (t v u : Ty) : Bool :=
  let yes := test p r
  let norm := verificationIn r
  (!(yes (.sig t v) && yes (.sig v u)) || yes (.sig t u)) &&
  (!(yes (.assign t v) && yes (.assign v u)) || yes (.assign t u)) &&
  (!(yes (.ver (norm t) (norm v)) && yes (.ver (norm v) (norm u))) || yes (.ver t u))

theorem composes_iff (p : Program) (r : Reading) (t v u : Ty) :
    ComposesAt p r t v u ↔ composes p r t v u = true
  -- proved in the file
```

<a id="Codicil.Types.Decide.Local.conclusive"></a>

#### `Types.Decide.Local.conclusive`

**With.** `Types.Decide.Local.ruledOut`, `Types.Decide.Local.covered`, `Types.Decide.Local.Separates`, `Types.Decide.Local.separates`, `Types.Decide.Local.separates_iff`, `Types.Decide.Local.separated`, `Types.Decide.Local.local_iff`.

**Defines.** a condition on one judgment that can be checked by evaluation, under which the search from the goal is right both ways. The standard does not ask it.

**Written from.**

- §I.8.7.1, rules 1-9 and the definitions after them ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.2, rules 1-2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §I.8.7.3, rules 1-5 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rules 1-9 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-038](by-finding.md#f-038).

**Written by.** One of the two blind authors. Each drafted from the sources without seeing the other's draft. For this purpose the two drafted different things, and both are kept: this definition is one author's. It is not the product of two independent readings.

```lean
/-- A finite sufficient check for a conclusive answer on a single query. -/
def conclusive (p : Program) (r : Reading) (f : Fact) : Bool :=
  test p r f || ruledOut p r f || match f with
  | .pointer .. => true
  | _ => false

def ruledOut (p : Program) (r : Reading) (f : Fact) : Bool :=
  r == Reading.working && match f with
  | .sig t u | .loc t u | .assign t u | .ver t u => covered p t u
  | _ => false

def covered (p : Program) (t u : Ty) : Bool :=
  separates p (t :: nextTypes p t) t u

def Separates (p : Program) (l : List Ty) (t u : Ty) : Prop :=
  t ∈ l ∧ u ∉ l ∧ isNamed u = true ∧
  ∀ x ∈ l, isNamed x = true ∧
    (∀ y, directBase p x = some y → y ∈ l) ∧
    (∀ y ∈ interfaces p x, y ∈ l) ∧ variantClosed p x = true

def separates (p : Program) (l : List Ty) (t u : Ty) : Bool :=
  decide (t ∈ l) && decide (u ∉ l) && isNamed u && l.all isNamed &&
  l.all (fun x => (directBase p x).all (fun y => decide (y ∈ l))) &&
  l.all (fun x => (interfaces p x).all (fun y => decide (y ∈ l))) &&
  l.all (variantClosed p)

theorem separates_iff (p : Program) (l : List Ty) (t u : Ty) :
    Separates p l t u ↔ separates p l t u = true
  -- proved in the file

theorem separated {t u : Ty} {l : List Ty} (sep : separates p l t u = true) :
    ¬ Compatible p t u ∧ ¬ Location p t u ∧ ¬ Assignable p t u ∧
    ¬ Holds p .working (.ver t u)
  -- proved in the file

theorem local_iff (h : conclusive p r f = true) :
    Holds p r f ↔ test p r f = true
  -- proved in the file
```

### Shared definitions in `Codicil/Types/Decide/Apart.lean`

<a id="Codicil.Types.Decide.verifierApart"></a>

#### `Types.Decide.verifierApart`

**With.** `Types.Decide.verifierApart_holds`, `Types.Decide.verifierApart_doesNotHold`, `Types.Decide.verifierApart_or`, `Types.Decide.verifierApart_eq`, `Types.Decide.verifierMore`, `Types.Decide.verifierMore_holds`, `Types.Decide.verifierMore_doesNotHold`, `Types.Decide.verifierMore_or`, `Types.Decide.Apart.verifierWith`, `Types.Decide.Apart.refutesIn`, `Types.Decide.Apart.refutesIn_sound`, `Types.Decide.Apart.refutes`, `Types.Decide.Apart.refutesMore`.

**Defines.** two procedures for verifier-assignable-to under the working choices, which take the steps of the combined answer with tests that say no, and the tests as functions. The first asks the three tests that the combined answer asks, and is equal to it; its no is right for every program. The second asks three more, and its no is right for a program that meets Apart.Rows. Neither reads a new passage of the sources.

**Written from.**

- §I.8.7.1, rules 1-9 and the definitions after them ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.2, rules 1-2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §I.8.7.3, rules 1-5 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rules 1-9 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-011](by-finding.md#f-011), [F-038](by-finding.md#f-038), [F-030](by-finding.md#f-030), [F-032](by-finding.md#f-032).

**Left out.** Neither decides every judgment. The answer undecided says nothing about the judgment, which may hold.

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- Is the first type verifier-assignable-to the second, under the working choices? It asks the three tests
that need nothing of the program. **It is `verifier`** (`verifierApart_eq`), which did not ask them when this was
written. -/
def verifierApart (p : Program) (fuel : Nat) (q r : Ty) : Outcome :=
  Apart.verifierWith (Apart.refutes p fuel) p fuel q r

/-- **Soundness of `holds`**, for every program and fuel. -/
theorem verifierApart_holds (h : verifierApart p fuel q r = .holds) : Verifier p q r
  -- proved in the file

/-- **Soundness of `doesNotHold`**, for every program and fuel. -/
theorem verifierApart_doesNotHold (h : verifierApart p fuel q r = .doesNotHold) : ¬ Verifier p q r
  -- proved in the file

/-- It answers what `verifier` answers, or `doesNotHold`. The first always holds (`verifierApart_eq`). -/
theorem verifierApart_or :
    verifierApart p fuel q r = verifier p fuel q r ∨ verifierApart p fuel q r = .doesNotHold
  -- proved in the file

/-- It is `verifier`, for every program, fuel and pair of types. -/
theorem verifierApart_eq : verifierApart p fuel q r = verifier p fuel q r
  -- proved in the file

/-- The same steps with all six tests. **Its answer `doesNotHold` is proved right for a program that meets `Apart.Rows`**
(`verifierMore_doesNotHold`), and can be wrong for another: the function cannot see whether the program
does. -/
def verifierMore (p : Program) (fuel : Nat) (q r : Ty) : Outcome :=
  Apart.verifierWith (Apart.refutesMore p fuel) p fuel q r

/-- **Soundness of `holds`**, for every program and fuel. The conditions of `Apart.Rows` are not needed. -/
theorem verifierMore_holds (h : verifierMore p fuel q r = .holds) : Verifier p q r
  -- proved in the file

/-- **Soundness of `doesNotHold`**, for every fuel and every program that meets `Apart.Rows`. -/
theorem verifierMore_doesNotHold (hr : Apart.Rows p) (h : verifierMore p fuel q r = .doesNotHold) :
    ¬ Verifier p q r
  -- proved in the file

/-- It answers what `verifier` answers, or `doesNotHold`. -/
theorem verifierMore_or :
    verifierMore p fuel q r = verifier p fuel q r ∨ verifierMore p fuel q r = .doesNotHold
  -- proved in the file

/-- The steps that `decide` takes for the judgment that `verifier` asks, with `test` in the place of its own
tests. -/
def verifierWith (test : Ty → Ty → Bool) (p : Program) (fuel : Nat) (q r : Ty) : Outcome :=
  let t := verificationIn .working q
  let u := verificationIn .working r
  match Local.answer p .working (.ver t u) with
  | some true => .holds
  | some false => .doesNotHold
  | none =>
    if test t u = true then .doesNotHold else
      match Universe.judge p .working fuel (.ver t u) with
      | .holds => .holds
      | .noDerivation =>
        if flatChecked p .working fuel (.ver t u) = true then .doesNotHold else .undecided
      | .outOfFuel | .noUniverse => .undecided

/-- Does one of the tests that need nothing of the program show that the judgment does not hold? The list
for `list_not` is found by adding what is `above` its types until nothing new comes, in as many rounds as
the fuel allows. -/
def refutesIn (p : Program) (rd : Reading) (fuel : Nat) : Fact → Bool
  | .ver t u =>
    (inert t && key rd t != key rd u) ||
    (rd == .working && isPointer t && !pointerRelated t u) ||
    (closeBy (above p) fuel [t]).any fun L =>
      Decidable.decide (t ∈ L) && Decidable.decide (u ∉ L) && closedList p L
  | _ => false

/-- **Where a test refutes, the judgment does not hold**, for every program, reading, fuel and judgment. -/
theorem refutesIn_sound {f : Fact} (h : refutesIn p rd fuel f = true) : ¬ Holds p rd f
  -- proved in the file

/-- The same for the relation of the working choices. Both types are verification types. -/
def refutes (p : Program) (fuel : Nat) (t u : Ty) : Bool := refutesIn p .working fuel (.ver t u)

/-- Does any of the six tests show it? -/
def refutesMore (p : Program) (fuel : Nat) (t u : Ty) : Bool :=
  refutes p fuel t u || chainRefutes p fuel t u || nullRefutes t u || arrayRefutes p fuel t u
```

### Shared definitions in `Codicil/Types/Decide/Apart/Closure.lean`

<a id="Codicil.Types.Decide.Apart.region_all"></a>

#### `Types.Decide.Apart.region_all`

**With.** `Types.Decide.Apart.inert_not`, `Types.Decide.Apart.inert`, `Types.Decide.Apart.list_not`, `Types.Decide.Apart.closedList`, `Types.Decide.Apart.fixed`, `Types.Decide.Apart.above`, `Types.Decide.Apart.pointer_not`, `Types.Decide.Apart.isPointer`, `Types.Decide.Apart.pointerRelated`.

**Defines.** a set of types that no rule leaves has everything that its members are related to, for every program and reading; and three tests that rest on it and show, for every program, that a type is not verifier-assignable-to another: from a type that only its representation relates to another, and from a type of a finite list that is closed under what its types extend, implement and are constrained to, under every reading; and from a managed pointer, under the working choices.

**Written from.**

- §I.8.7.1, rules 1-9 and the definitions after them ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.2, rules 1-2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §I.8.7.3, rules 1-5 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rules 1-9 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-011](by-finding.md#f-011), [F-038](by-finding.md#f-038), [F-032](by-finding.md#f-032).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- **A set of types that no rule leaves has everything that its members are related to**, for every
program and reading, and for compatible-with on signature types and on location types, method-signature
compatible-with, assignable-to and verifier-assignable-to alike.

The set is `reg`. Each hypothesis says that the set is not left in one way:

* `hkey`: by the representation of a type. `Universe.key` gives two types the same class exactly when
  rule 1, 3 or 4 of assignable-to relates them, and a type the class of its verification type;
* `hup`: from a reference type to its direct base class or to an interface that it implements;
* `hvar`: between two instances of an interface or delegate type whose arguments agree under the
  declared variances;
* `harr` and `hlist`: from an array to an array, and from a vector to the interface `IList`;
* `hmeth`: between method signature types with one calling convention;
* `hctl`: from a managed pointer of either kind to a controlled-mutability one;
* `hbox`: from a boxed type to the types that rules 6 to 8 of verifier-assignable-to give for it;
* `hnull`: from the null type to a reference type.

`region_closed` (`Codicil/Types/Laws.lean`) is the case of a set of named types under the working
reading. Such a set meets all of these but `hup` and `hvar` without more; the example below derives it.
It keeps the proof that it has. -/
theorem region_all (p : Program) (rd : Reading) (reg : Ty → Prop)
    (hkey : ∀ t u, key rd t = key rd u → reg t → reg u)
    (hup : ∀ t u, reference t = true → (directBase p t = some u ∨ u ∈ interfaces p t) → reg t → reg u)
    (hvar : ∀ k n a b, (k = .iface ∨ k = .delegate) → Holds p rd (.args (p.variance n) a b) →
      reg (.named k n a) → reg (.named k n b))
    (harr : ∀ s z v w, (s = .vector ∧ z = .vector ∨ Rule6Shapes rd s z) → Holds p rd (.elem v w) →
      reg (.array s v) → reg (.array z w))
    (hlist : ∀ v w, Holds p rd (.elem v w) → reg (.array .vector v) →
      reg (.named .iface p.listName (.cons w .nil)))
    (hmeth : ∀ c i j a b t u, reg (.method c i a t) → reg (.method c j b u))
    (hctl : ∀ v w, verificationIn rd (.byref v) = verificationIn rd (.byref w) →
      (reg (.byref v) ∨ reg (.controlled v)) → reg (.controlled w))
    (hbox : ∀ v u, u ∈ boxedTargets p (.boxed v) → reg (.boxed v) → reg u)
    (hnull : ∀ u, reference u = true → reg .null → reg u)
    {f : Fact} (h : Holds p rd f) :
    match f with
    | .sig a b | .method a b | .loc a b | .assign a b | .ver a b => reg a → reg b
    | _ => True
  -- proved in the file

/-- **An inert type is related only to the types of its own class.** So an int32 is not
verifier-assignable-to an int64, nor to any reference type. It needs nothing of the program, and holds
under every reading. -/
theorem inert_not {t u : Ty} (ht : inert t = true) (hk : key rd t ≠ key rd u) :
    ¬ Holds p rd (.ver t u)
  -- proved in the file

/-- Is the type one that no rule leads from, but for its representation? So are the numeric types, the
value types, the unmanaged pointer types and the generic parameters, among others. The reference types,
the method signature types, the boxed types, the null type and the managed pointers are not. -/
def inert : Ty → Bool
  | .named k _ _ => k == .value
  | .array .. | .method .. | .boxed _ | .null | .byref _ | .controlled _ => false
  | _ => true

/-- **A type of a closed list is related only to types of the list.** The list has, for each of its
types, everything that the tables of the program give `above` it, and each of its types is `fixed`. So a
class in such a list is not verifier-assignable-to the null type, which no such list has, or to a class
that the list lacks. That a class is not among the base classes of another does not suffice: the tables
may lead to it in another way, and then the list has it. It needs nothing of the program, and holds under
every reading: the condition is on the list, which is finite, and can be computed. -/
theorem list_not {L : List Ty} (hc : closedList p L = true) {t u : Ty} (ht : t ∈ L) (hu : u ∉ L) :
    ¬ Holds p rd (.ver t u)
  -- proved in the file

/-- Has the list, for each of its types, all the types `above` it, and are all of its types `fixed`? -/
def closedList (p : Program) (L : List Ty) : Bool :=
  L.all (fixed p) && L.all fun t => (above p t).all fun u => decide (u ∈ L)

/-- May the type stand in a list of `list_not`? A boxed type may, and a named type, but for an interface
or delegate type with a parameter that is declared covariant or contravariant: rule 8 of compatible-with
can lead from such a type to other instances of it, which are not declared anywhere. -/
def fixed (p : Program) : Ty → Bool
  | .named k n _ => !(k == .iface || k == .delegate) || (p.variance n).all (· == .invariant)
  | .boxed _ => true
  | _ => false

/-- The types that one rule gives for a type from the tables of the program: its direct base class and
its interfaces, and for a boxed type also what rules 6 to 8 of verifier-assignable-to give. -/
def above (p : Program) (t : Ty) : List Ty := nextTypes p t ++ boxedTargets p t

/-- **A managed pointer is related only to managed pointers, as `pointerRelated` says.** So int32& is not
verifier-assignable-to int64&, nor to a class. It needs nothing of the program. It is proved under the
working reading only. -/
theorem pointer_not {t u : Ty} (ht : isPointer t = true) (hu : pointerRelated t u = false) :
    ¬ Holds p .working (.ver t u)
  -- proved in the file

/-- Is the type a managed pointer, ordinary or controlled-mutability? -/
def isPointer : Ty → Bool
  | .byref _ | .controlled _ => true
  | _ => false

/-- Is a managed pointer related to the other type? It is where the two point to types with the same
verification type, and the first is not a controlled-mutability pointer with the second an ordinary
one. -/
def pointerRelated : Ty → Ty → Bool
  | .byref v, .byref w | .byref v, .controlled w | .controlled v, .controlled w =>
    verification (.byref v) == verification (.byref w)
  | _, _ => false
```

### Shared definitions in `Codicil/Types/Decide/Apart/Rows.lean`

<a id="Codicil.Types.Decide.Apart.Rows"></a>

#### `Types.Decide.Apart.Rows`

**With.** `Types.Decide.Apart.NamedUps`, `Types.Decide.Apart.InterfacesOnly`, `Types.Decide.Apart.refNamed`, `Types.Decide.Apart.isIface`, `Types.Decide.Apart.isArray`, `Types.Decide.Apart.chain_not`, `Types.Decide.Apart.closedChain`, `Types.Decide.Apart.null_not`, `Types.Decide.Apart.array_iff`, `Types.Decide.Apart.elem_trans`, `Types.Decide.Apart.Needed.null_not_needs_base`, `Types.Decide.Apart.Needed.null_not_needs_iface`, `Types.Decide.Apart.Needed.array_iff_needs_base`, `Types.Decide.Apart.Needed.array_iff_needs_iface`, `Types.Decide.Apart.Needed.array_iff_needs_constr`, `Types.Decide.Apart.Needed.array_iff_needs_constr_null`, `Types.Decide.Apart.Needed.chain_not_needs_ifaces`.

**Defines.** conditions on what kind of type the tables of a program give for a base class, an interface and a constraint, and three tests that use them: from a class or an array to a type that is neither an interface nor an array, and from the null type, under every reading; and, under the working choices, what is verifier-assignable-to an array. For each condition a program that breaks it has a relation that a test would refute. Whether the standard asks the conditions is not said.

**Written from.**

- §I.8.7.1, rules 1-9 and the definitions after them ([§I.8.7.1](by-section.md#I.8.7.1))
- §I.8.7.2, rules 1-2 ([§I.8.7.2](by-section.md#I.8.7.2))
- §I.8.7.3, rules 1-5 ([§I.8.7.3](by-section.md#I.8.7.3))
- §III.1.8.1.2.3, rules 1-9 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-038](by-finding.md#f-038), [F-030](by-finding.md#f-030).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- The conditions on the tables of a program that `chain_not`, `null_not` and `array_iff` use. Only one
who knows the tables can show them of a program. -/
structure Rows (p : Program) : Prop where
  /-- For `null_not` and `array_iff`. -/
  named : NamedUps p
  /-- For `chain_not`. -/
  ifaces : InterfacesOnly p

/-- What the tables of the program give is named: every type in the table of base classes, and every one
in the table of interfaces, is a class, delegate or interface type, and no constraint of a generic
parameter is an array or the null type. It is a condition on the program that is given, as
`InterfacesOnly` is: `Program` holds functions and not checked declarations, so it does not say this. -/
structure NamedUps (p : Program) : Prop where
  /-- What a class or delegate extends is a class, delegate or interface type. -/
  base : ∀ n a u, p.extendsAt n a = some u → refNamed u = true
  /-- What a type implements is a class, delegate or interface type. -/
  iface : ∀ t u, u ∈ p.implementsAt t → refNamed u = true
  /-- What constrains a generic parameter is neither an array nor the null type. -/
  constr : ∀ n u, u ∈ p.constraints n → isArray u = false ∧ u ≠ .null

/-- Every type in the table of interfaces is an interface type. It is a condition on the program that is
given: `Program` holds functions and not checked declarations, so it does not say this. -/
def InterfacesOnly (p : Program) : Prop := ∀ t u, u ∈ p.implementsAt t → isIface u = true

/-- Is the type a class, delegate or interface type? -/
def refNamed : Ty → Bool
  | .named k _ _ => k != .value
  | _ => false

/-- Is the type an interface type? -/
def isIface : Ty → Bool
  | .named .iface .. => true
  | _ => false

/-- Is the type an array? -/
def isArray : Ty → Bool
  | .array .. => true
  | _ => false

/-- **A type is related to no type outside its chain of base classes but interfaces and arrays.** So a
class that implements an interface with variance, which `list_not` does not cover, is not
verifier-assignable-to an unrelated class, and an array is not either. It needs `InterfacesOnly`, and
holds under every reading. -/
theorem chain_not (hi : InterfacesOnly p) {arr : Bool} {L : List Ty} (hc : closedChain p arr L = true)
    {t u : Ty} (ht : t ∈ L ∨ arr = true ∧ isArray t = true)
    (hu : u ∉ L) (hu1 : isIface u = false) (hu2 : isArray u = false) : ¬ Holds p rd (.ver t u)
  -- proved in the file

/-- As `closedList`, but that only base classes, and what is given for a boxed type, have to stay in the
list, and interfaces may be anything. The list has System.Object, which every interface leads to, and, if
the first type is an array (`arr`), System.Array. -/
def closedChain (p : Program) (arr : Bool) (L : List Ty) : Bool :=
  L.all (fun t => fixed p t || isIface t) && Decidable.decide (.named .classType p.objectName .nil ∈ L) &&
  (!arr || Decidable.decide (.named .classType p.arrayName .nil ∈ L)) &&
  L.all fun t => ((directBase p t).toList ++ boxedTargets p t).all fun u => isIface u || Decidable.decide (u ∈ L)

/-- **The null type is related only to itself and to reference types.** So it is not
verifier-assignable-to an int32, to a managed pointer or to a boxed type. It needs `NamedUps`, and holds
under every reading. -/
theorem null_not (hp : NamedUps p) {u : Ty} (h1 : u ≠ .null) (h2 : reference u = false) :
    ¬ Holds p rd (.ver .null u)
  -- proved in the file

/-- **What is related to an array**: the null type, and an array of the same shape whose element type is
array-element-compatible-with that of the first. So a class is not verifier-assignable-to an array, and
of two arrays the question goes down to their element types. It needs `NamedUps`, and is proved under the
working reading only. -/
theorem array_iff (hp : NamedUps p) {t w : Ty} {z : ArrayShape} :
    Holds p .working (.ver t (.array z w)) ↔
      t = .null ∨ ∃ v, t = .array z v ∧ Holds p .working (.elem v w)
  -- proved in the file

/-- Array-element-compatible-with is transitive, where the tables give no other than named types. No rule
of the relation says so. -/
theorem elem_trans (hp : NamedUps p) {t v u : Ty} (h1 : Holds p rd (.elem t v))
    (h2 : Holds p rd (.elem v u)) : Holds p rd (.elem t u)
  -- proved in the file

/-- `null_not` needs the first part of `NamedUps`: where a class extends an int32, the null type is
verifier-assignable-to an int32, through the class. -/
theorem null_not_needs_base : ¬ NamedUps (extending i32) ∧ Verifier (extending i32) .null i32
  -- proved in the file

/-- `null_not` needs the second part: the same, where the class implements an int32. -/
theorem null_not_needs_iface : ¬ NamedUps (implementing i32) ∧ Verifier (implementing i32) .null i32
  -- proved in the file

/-- `array_iff` needs the first part of `NamedUps`: where a class extends an array, the class is
verifier-assignable-to the array, and is neither the null type nor an array. -/
theorem array_iff_needs_base : ¬ NamedUps (extending i32s) ∧ Verifier (extending i32s) five i32s
  -- proved in the file

/-- `array_iff` needs the second part: the same, where the class implements an array. -/
theorem array_iff_needs_iface :
    ¬ NamedUps (implementing i32s) ∧ Verifier (implementing i32s) five i32s
  -- proved in the file

/-- `array_iff` needs the third part, for an array: where an array constrains a generic parameter, the
boxed parameter is verifier-assignable-to the array. -/
theorem array_iff_needs_constr :
    ¬ NamedUps (constraining i32s) ∧ Verifier (constraining i32s) (.boxed (.param 0)) i32s
  -- proved in the file

/-- And for the null type: where it constrains a generic parameter, the boxed parameter is
verifier-assignable-to it, and through it to every array. -/
theorem array_iff_needs_constr_null :
    ¬ NamedUps (constraining .null) ∧ Verifier (constraining .null) (.boxed (.param 0)) i32s
  -- proved in the file

/-- `chain_not` needs `InterfacesOnly`: where class 5 implements class 6, it is verifier-assignable-to
class 6, which is not among its base classes. -/
theorem chain_not_needs_ifaces :
    ¬ InterfacesOnly (implementing six) ∧ Verifier (implementing six) five six
  -- proved in the file
```

### Shared definitions in `Codicil/Exceptions/Table.lean`

#### [`Exceptions.HandlerKind`](definitions.md#Codicil.Exceptions.HandlerKind)

**With.** `Exceptions.Handler`.

**Defines.** the four kinds of handler region, and the datum each carries.

**Written from.**

- §I.12.4.2, paragraph 2 (the four kinds of handlers) ([§I.12.4.2](by-section.md#I.12.4.2))
- §I.12.4.2.7, paragraph 2, bullets 1 and 3 ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.7, paragraph 7 (only a filtered handler can have a filter) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.5, paragraph 2, sentence 2 (“which shall be a catch handler, a filter handler, a finally handler, or a fault handler”) ([§I.12.4.2.5](by-section.md#I.12.4.2.5))
- §II.19.3, the production for catch ([§II.19.3](by-section.md#II.19.3))
- §II.19.4, the productions for filter ([§II.19.4](by-section.md#II.19.4))

**Depends on.** [F-063](by-finding.md#f-063).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Exceptions.Entry`](definitions.md#Codicil.Exceptions.Entry)

**Defines.** an exception entry: protected block, handler region, handler.

**Written from.**

- §I.12.4.2.7, paragraph 1 (regions described by an address and a length) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.7, paragraph 2 (what an exception entry consists of) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.7, paragraph 3, sentence 2 (the filter runs from filterstart up to handlerstart) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))

**Depends on.** [F-062](by-finding.md#f-062).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Exceptions.Table`](definitions.md#Codicil.Exceptions.Table)

**Defines.** a method's exception table, as an ordered list of entries.

**Written from.**

- §I.12.4.2, paragraph 3, sentence 1 (“an Exception Handler Table associated with each method”) ([§I.12.4.2](by-section.md#I.12.4.2))
- §I.12.4.2.5, paragraph 2, sentences 1 and 2 (“a (possibly empty) array of exception handling information”) ([§I.12.4.2.5](by-section.md#I.12.4.2.5))
- §I.12.4.2.7, paragraph 2, sentence 1 (“a set of exception entries, called the exception set”) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.5, “Some things to notice”, bullet 1 (the ordering is important) ([§I.12.4.2.5](by-section.md#I.12.4.2.5))
- §II.19, paragraph 1, sentence 3, and the production for SEHBlock ([§II.19](by-section.md#II.19))

**Depends on.** [F-062](by-finding.md#f-062).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Exceptions.Code`](definitions.md#Codicil.Exceptions.Code)

**Defines.** the instruction starts and the length of the instruction block, given.

**Written from.**

- §III.1.7.1, paragraphs 1 to 3 ([§III.1.7.1](by-section.md#III.1.7.1))
- §III.1.7.2, paragraph 1, sentence 1 ([§III.1.7.2](by-section.md#III.1.7.2))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

### Shared definitions in `Codicil/Exceptions/Regions.lean`

#### [`Exceptions.Region`](definitions.md#Codicil.Exceptions.Region)

**With.** `Exceptions.Region.stop`.

**Defines.** a region given by an address and a length, and its end.

**Written from.**

- §I.12.4.2.7, paragraph 1 ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §II.19.1, the paragraph after the TryBlock table (“the second label is the instruction just beyond the last one to be protected”) ([§II.19.1](by-section.md#II.19.1))
- §II.19.2, the paragraph after the HandlerBlock table (“the second is the instruction immediately after the handler”) ([§II.19.2](by-section.md#II.19.2))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Exceptions.Within`](definitions.md#Codicil.Exceptions.Within)

**With.** `Exceptions.RegionWithin`.

**Defines.** an address within a region; a region within a region.

**Written from.**

- §I.12.4.2.7, paragraph 1 (tryend and handlerend follow the last instruction) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.7, paragraph 6, bullet 1 (“within a single region of the other entry”) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.8.2, paragraph 2, sentence 3 (“An instruction is considered to be within a block even if the source of the instruction is at the very start of that block.”) ([§I.12.4.2.8.2](by-section.md#I.12.4.2.8.2))
- §I.12.4.2.8.2.9, Example 1 ([§I.12.4.2.8.2.9](by-section.md#I.12.4.2.8.2.9))

**Depends on.** [F-066](by-finding.md#f-066).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Exceptions.Overlap`](definitions.md#Codicil.Exceptions.Overlap)

**With.** `Exceptions.Disjoint`.

**Defines.** two regions overlap: some address is within both; disjoint otherwise.

**Written from.**

- §I.12.4.2.7, paragraph 4 (“No two regions … may overlap”) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.7, paragraph 6, bullet 2 (“pairwise-disjoint (no addresses overlap)”) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Exceptions.Entry.tryRegion`](definitions.md#Codicil.Exceptions.Entry.tryRegion)

**With.** `Exceptions.Entry.handlerRegion`, `Exceptions.Entry.filterRegion`, `Exceptions.Entry.regions`.

**Defines.** the protected block, filter and handler region of an entry.

**Written from.**

- §I.12.4.2.7, paragraph 1 ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.7, paragraph 3, sentences 2 and 4 ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §II.19.4, the paragraph after the grammar (“The filter code begins at the specified label and ends at the first instruction of the handler block.”) ([§II.19.4](by-section.md#II.19.4))

**Depends on.** [F-067](by-finding.md#f-067).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Exceptions.BlockKind`](definitions.md#Codicil.Exceptions.BlockKind)

**With.** `Exceptions.Block`, `Exceptions.Table.blocks`, `Exceptions.Block.region`, `Exceptions.blocksFrom`, `Exceptions.Block.IsProtected`, `Exceptions.Block.IsFilter`, `Exceptions.Block.IsHandler`, `Exceptions.Block.IsHandlerOf`, `Exceptions.Block.IsFilterOrHandler`, `Exceptions.Block.IsCatchOrFiltered`.

**Defines.** the exception-handling blocks of a table, and their kinds.

**Written from.**

- §I.12.4.2.7, paragraph 8 (the definition of exception-handling block) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.7, paragraph 2, bullet 3 (the four kinds of handler regions) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Exceptions.Encloses`](definitions.md#Codicil.Exceptions.Encloses)

**With.** `Exceptions.WithinAnyBlock`, `Exceptions.WithinAnyProtected`.

**Defines.** a block encloses an address; an address is within some block.

**Written from.**

- §I.12.4.2.8.2, paragraph 2, sentences 1 and 3 ([§I.12.4.2.8.2](by-section.md#I.12.4.2.8.2))
- §I.12.4.2.8.2.3, source, rule 1 (“enclosed in any protected block, filter, or handler”) ([§I.12.4.2.8.2.3](by-section.md#I.12.4.2.8.2.3))
- §I.12.4.2.8.2.8, source, rules 2 and 3 (“not within any protected block”) ([§I.12.4.2.8.2.8](by-section.md#I.12.4.2.8.2.8))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Exceptions.InnermostEnclosing"></a>

#### `Exceptions.InnermostEnclosing`

**Defines.** an innermost block enclosing an address.

**Written from.**

- §I.12.4.2.8.2.6, source, rule 1 ([§I.12.4.2.8.2.6](by-section.md#I.12.4.2.8.2.6))
- §I.12.4.2.8.2.5, the second note ([§I.12.4.2.8.2.5](by-section.md#I.12.4.2.8.2.5))
- §II.19, paragraph 2, sentence 2 (“the correct most lexically nested try block”) ([§II.19](by-section.md#II.19))

**Depends on.** [F-075](by-finding.md#f-075).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Block `b` (of table `t`) is an innermost block enclosing `a` (F-075): it
encloses `a`, and its region is within the region of every block of the table
that encloses `a`. That `b` is a block of `t` is stated where the word is used. -/
def InnermostEnclosing (t : Table Tok) (a : Nat) (b : Block Tok) : Prop :=
  Encloses b a ∧ ∀ b' ∈ t.blocks, Encloses b' a → RegionWithin b.region b'.region
```

#### [`Exceptions.Block.associatedProtected`](definitions.md#Codicil.Exceptions.Block.associatedProtected)

**With.** `Exceptions.AssociatedCatchOrFiltered`.

**Defines.** the protected block associated with a handler, and the handlers associated with a protected block.

**Written from.**

- §I.12.4.2.8.2.8, source, rule 3; target, rule 2; the second note after the target rules ([§I.12.4.2.8.2.8](by-section.md#I.12.4.2.8.2.8))
- §I.12.4.2.7, paragraph 6, bullet 3 (mutual protection) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §II.19, paragraph 1, sentence 3 (“It can then associate one or more handlers with that try block.”) ([§II.19](by-section.md#II.19))
- §III.3.46, Description, the sentence beginning “To ease code generation” ([§III.3.46](by-section.md#III.3.46))

**Depends on.** [F-077](by-finding.md#f-077).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Exceptions.EnclosingProtected"></a>

#### `Exceptions.EnclosingProtected`

**Defines.** a protected block that encloses a block.

**Written from.**

- §I.12.4.2.8.2.8, source, rule 2 (“within an enclosing protected block”) ([§I.12.4.2.8.2.8](by-section.md#I.12.4.2.8.2.8))
- §I.12.4.2.8.2.8, source, rule 3 (“within a protected block that encloses the catch handler or filtered handler”) ([§I.12.4.2.8.2.8](by-section.md#I.12.4.2.8.2.8))

**Depends on.** [F-076](by-finding.md#f-076).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `q` is a protected block enclosing block `b` (F-076): its region contains
`b`'s. -/
def EnclosingProtected (b q : Block Tok) : Prop := q.IsProtected ∧ RegionWithin b.region q.region
```

<a id="Codicil.Exceptions.DisjointProtected"></a>

#### `Exceptions.DisjointProtected`

**Defines.** a protected block disjoint from a block (the library's F-005).

**Written from.**

- §I.12.4.2.8.2.8, source, rules 2 and 3 (“the first instruction of a disjoint protected block”) ([§I.12.4.2.8.2.8](by-section.md#I.12.4.2.8.2.8))
- §I.12.4.2.8.2.9, Example 3, the paragraph on the inner catch handler ([§I.12.4.2.8.2.9](by-section.md#I.12.4.2.8.2.9))

**Depends on.** [F-005](by-finding.md#f-005).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `q` is a protected block disjoint from block `b`: their regions do not overlap.
This is the working choice of the library's finding F-005 (disjoint from the block
that encloses the source), which both authors took as well. -/
def DisjointProtected (b q : Block Tok) : Prop := q.IsProtected ∧ Disjoint b.region q.region
```

#### [`Exceptions.IsFirstInstruction`](definitions.md#Codicil.Exceptions.IsFirstInstruction)

**Defines.** an address is the first instruction of a block.

**Written from.**

- §I.12.4.2.7, paragraph 1, sentence 1 ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.8.2.7, target, rule 1 (“except the first instruction of that protected block”) ([§I.12.4.2.8.2.7](by-section.md#I.12.4.2.8.2.7))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

### Shared definitions in `Codicil/Exceptions/WellFormed.lean`

<a id="Codicil.Exceptions.BeginsOnInstruction"></a>

#### `Exceptions.BeginsOnInstruction`

**With.** `Exceptions.Entry.regionsPresent`.

**Defines.** each region begins at the address of an instruction.

**Written from.**

- §I.12.4.2.7, paragraph 5 (“Each region must begin and end on an instruction boundary.”) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §III.1.7.3, sentence 2 (“The starting address of a protected block, filter clause, or handler shall be a valid branch target as specified in §III.1.7.2.”) ([§III.1.7.3](by-section.md#III.1.7.3))
- §III.1.7.2, paragraph 1, sentences 1 and 2 ([§III.1.7.2](by-section.md#III.1.7.2))

**Depends on.** [F-068](by-finding.md#f-068).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Each region begins at the address of an instruction (§I.12.4.2.7, paragraph 5;
§III.1.7.3, sentence 2: "The starting address of a protected block, filter clause,
or handler shall be a valid branch target as specified in §III.1.7.2."). -/
def BeginsOnInstruction (c : Code) (e : Entry Tok) : Prop :=
  ∀ r ∈ e.regionsPresent, r.start ∈ c.starts

/-- The regions an entry has: its protected block, its filter if it has a
filterstart, and its handler region. -/
def Entry.regionsPresent (e : Entry Tok) : List Region :=
  e.tryRegion :: ((if e.hasFilter then [e.filterRegion] else []) ++ [e.handlerRegion])
```

<a id="Codicil.Exceptions.EndsOnBoundary"></a>

#### `Exceptions.EndsOnBoundary`

**Defines.** each region ends at the address of an instruction or at the end of the code.

**Written from.**

- §I.12.4.2.7, paragraph 5 ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §III.1.7.3, sentence 3 (“It is invalid for a protected block, filter clause, or handler to end without forming a complete last instruction.”) ([§III.1.7.3](by-section.md#III.1.7.3))

**Depends on.** [F-064](by-finding.md#f-064).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Each region ends on an instruction boundary: its end is the address of an
instruction, or the end of the instruction block (§I.12.4.2.7, paragraph 5;
§III.1.7.3, sentence 3; F-064). -/
def EndsOnBoundary (c : Code) (e : Entry Tok) : Prop :=
  ∀ r ∈ e.regionsPresent, r.stop ∈ c.starts ∨ r.stop = c.size
```

#### [`Exceptions.NonEmpty`](definitions.md#Codicil.Exceptions.NonEmpty)

**Defines.** the protected block and the handler region are not empty.

**Written from.**

- §I.12.4.2.7, paragraph 1, sentences 1 and 3 ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §III.1.7.3, sentence 3 ([§III.1.7.3](by-section.md#III.1.7.3))

**Depends on.** [F-065](by-finding.md#f-065), [F-068](by-finding.md#f-068).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Exceptions.FilterPrecedesHandler"></a>

#### `Exceptions.FilterPrecedesHandler`

**Defines.** filterstart strictly precedes handlerstart.

**Written from.**

- §I.12.4.2.7, paragraph 3, sentence 1 ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §II.19.4, the paragraph after the grammar (“the filter block shall immediately precede, within the CIL stream, its corresponding handler block”) ([§II.19.4](by-section.md#II.19.4))

**Depends on.** [F-068](by-finding.md#f-068).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "If an exception entry contains a filterstart, then filterstart strictly
precedes handlerstart." (§I.12.4.2.7, paragraph 3, sentence 1; also §II.19.4.) -/
def FilterPrecedesHandler (e : Entry Tok) : Prop :=
  ∀ fs, e.handler.filterStart? = some fs → fs < e.handlerStart
```

<a id="Codicil.Exceptions.FilterEndsWithEndfilter"></a>

#### `Exceptions.FilterEndsWithEndfilter`

**Defines.** the lexically last instruction of a filter is endfilter.

**Written from.**

- §I.12.4.2.7, paragraph 3, sentence 3 (“The lexically last instruction in the filter must be endfilter.”) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §III.3.34, Description (“The endfilter shall be the (lexically) last instruction in the filter's code block”); Correctness ([§III.3.34](by-section.md#III.3.34))

**Depends on.** [F-068](by-finding.md#f-068).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "The lexically last instruction in the filter must be endfilter."
(§I.12.4.2.7, paragraph 3, sentence 3; §III.3.34, Description.) `isEndfilter a`
says whether the instruction at `a` is endfilter; it is given. The last
instruction of the filter is the instruction start, within the filter, that no
other instruction start within the filter follows. -/
def FilterEndsWithEndfilter (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) : Prop :=
  ∀ fs, e.handler.filterStart? = some fs →
    ∃ s ∈ c.starts, fs ≤ s ∧ s < e.handlerStart ∧ isEndfilter s = true ∧
      ∀ s' ∈ c.starts, fs ≤ s' → s' < e.handlerStart → s' ≤ s
```

<a id="Codicil.Exceptions.SingleEndfilter"></a>

#### `Exceptions.SingleEndfilter`

**Defines.** a filter has only one endfilter.

**Written from.**

- §III.3.34, Description (“hence there can only be one endfilter for any single filter block”); Correctness ([§III.3.34](by-section.md#III.3.34))

**Depends on.** [F-068](by-finding.md#f-068).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- A filter has only one endfilter: "The endfilter shall be the (lexically) last
instruction in the filter's code block (hence there can only be one endfilter for
any single filter block)." (§III.3.34, Description.) Every instruction start within
the filter that is an endfilter is one that no other instruction start within the
filter follows. From author 2's draft. -/
def SingleEndfilter (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) : Prop :=
  ∀ fs, e.handler.filterStart? = some fs →
    ∀ s ∈ c.starts, fs ≤ s → s < e.handlerStart → isEndfilter s = true →
      ∀ s' ∈ c.starts, fs ≤ s' → s' < e.handlerStart → s' ≤ s
```

<a id="Codicil.Exceptions.RegionsOfEntryDisjoint"></a>

#### `Exceptions.RegionsOfEntryDisjoint`

**With.** `Exceptions.PairwiseDisjoint`.

**Defines.** no two regions of one entry overlap.

**Written from.**

- §I.12.4.2.7, paragraph 4 ([§I.12.4.2.7](by-section.md#I.12.4.2.7))

**Depends on.** [F-068](by-finding.md#f-068).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "No two regions (protected block, filter, handler region) of a single exception
entry may overlap with one another." (§I.12.4.2.7, paragraph 4.) -/
def RegionsOfEntryDisjoint (e : Entry Tok) : Prop := PairwiseDisjoint e.regions

/-- The regions of the list are pairwise disjoint. -/
def PairwiseDisjoint : List Region → Prop
  | [] => True
  | r :: rs => (∀ s ∈ rs, Disjoint r s) ∧ PairwiseDisjoint rs
```

<a id="Codicil.Exceptions.NestsWithin"></a>

#### `Exceptions.NestsWithin`

**With.** `Exceptions.EntriesDisjoint`, `Exceptions.MutuallyProtect`, `Exceptions.PairAllowed`.

**Defines.** every pair of entries nests, is disjoint, or mutually protects.

**Written from.**

- §I.12.4.2.7, paragraph 6 and its three bullets ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §III.3.34, Description (“It is not valid to embed a try block within a filter block.”) ([§III.3.34](by-section.md#III.3.34))

**Depends on.** [F-062](by-finding.md#f-062), [F-067](by-finding.md#f-067), [F-066](by-finding.md#f-066), [F-068](by-finding.md#f-068).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- They nest, `e1` inside `e2`: "all three regions of one entry shall be within a
single region of the other entry, with the further restriction that the enclosing
region shall not be a filter." (§I.12.4.2.7, paragraph 6, bullet 1.) The enclosing
region is therefore the protected block or the handler region of `e2`. An absent
filter is the empty region, which is within every region (F-067). §III.3.34 says the
same of a filter: "It is not valid to embed a try block within a filter block." -/
def NestsWithin (e1 e2 : Entry Tok) : Prop :=
  ∃ r ∈ [e2.tryRegion, e2.handlerRegion], ∀ x ∈ e1.regions, RegionWithin x r

/-- They are disjoint: "all six regions of the two entries are pairwise-disjoint (no
addresses overlap)." (§I.12.4.2.7, paragraph 6, bullet 2.) -/
def EntriesDisjoint (e1 e2 : Entry Tok) : Prop := PairwiseDisjoint (e1.regions ++ e2.regions)

/-- They mutually protect: "the protected blocks are the same and the other regions
are pairwise-disjoint. In this case, all handlers shall be either catch handlers or
filtered handlers." (§I.12.4.2.7, paragraph 6, bullet 3; F-062.) "The same" is read
as the same region: the same trystart and trylength. -/
def MutuallyProtect (e1 e2 : Entry Tok) : Prop :=
  e1.tryRegion = e2.tryRegion ∧
    PairwiseDisjoint [e1.filterRegion, e1.handlerRegion, e2.filterRegion, e2.handlerRegion] ∧
    e1.IsCatchOrFiltered ∧ e2.IsCatchOrFiltered

/-- The pair nests (one way or the other), is disjoint, or mutually protects. -/
def PairAllowed (e1 e2 : Entry Tok) : Prop :=
  NestsWithin e1 e2 ∨ NestsWithin e2 e1 ∨ EntriesDisjoint e1 e2 ∨ MutuallyProtect e1 e2
```

<a id="Codicil.Exceptions.InnerTryBlocksFirst"></a>

#### `Exceptions.InnerTryBlocksFirst`

**Defines.** a protected block nested in another comes before it in the table.

**Written from.**

- §I.12.4.2.5, “Some things to notice”, bullet 1 ([§I.12.4.2.5](by-section.md#I.12.4.2.5))
- §I.12.4.2.7, paragraph 6, bullet 3, the last sentence (“The precedence of the handler regions is determined by their ordering in the Exception Handler Table”) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))

**Depends on.** [F-069](by-finding.md#f-069), [F-068](by-finding.md#f-068).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "If handlers are nested, the most deeply nested try blocks shall come before the
try blocks that enclose them." (§I.12.4.2.5, "Some things to notice", bullet 1;
F-069.) No entry's protected block lies within, and differs from, the protected
block of an entry that comes before it. -/
def InnerTryBlocksFirst (t : Table Tok) : Prop :=
  ∀ p ∈ pairs t, ¬ (RegionWithin p.2.tryRegion p.1.tryRegion ∧ p.2.tryRegion ≠ p.1.tryRegion)
```

<a id="Codicil.Exceptions.HandlerStartsDistinct"></a>

#### `Exceptions.HandlerStartsDistinct`

**Defines.** no two handlers have the same starting address.

**Written from.**

- §II.19, paragraph 2, sentence 1 ([§II.19](by-section.md#II.19))

**Depends on.** [F-070](by-finding.md#f-070), [F-068](by-finding.md#f-068).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "No two handlers (fault, filter, catch, or finally) can have the same starting
address." (§II.19, paragraph 2, sentence 1; F-070.) -/
def HandlerStartsDistinct (t : Table Tok) : Prop :=
  ∀ p ∈ pairs t, p.1.handlerStart ≠ p.2.handlerStart
```

<a id="Codicil.Exceptions.WellFormed"></a>

#### `Exceptions.WellFormed`

**With.** `Exceptions.EntryWellFormed`, `Exceptions.EveryPairAllowed`, `Exceptions.pairs`.

**Defines.** all the conditions on the exception table.

**Written from.**

- §I.12.4.2.7, paragraphs 3 to 6 ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.5, “Some things to notice”, bullet 1 ([§I.12.4.2.5](by-section.md#I.12.4.2.5))
- §II.19, paragraph 2, sentence 1 ([§II.19](by-section.md#II.19))
- §III.1.7.3, sentences 2 and 3 ([§III.1.7.3](by-section.md#III.1.7.3))
- §III.3.34, Description, the paragraph on the endfilter ([§III.3.34](by-section.md#III.3.34))

**Depends on.** [F-068](by-finding.md#f-068).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- A method's exception table is well formed: every entry satisfies the
conditions on an entry, every pair the condition on a pair, and the table the
conditions on order and on handler starts. -/
def WellFormed (c : Code) (isEndfilter : Nat → Bool) (t : Table Tok) : Prop :=
  (∀ e ∈ t, EntryWellFormed c isEndfilter e) ∧ EveryPairAllowed t ∧ InnerTryBlocksFirst t ∧
    HandlerStartsDistinct t

/-- The conditions on one entry. -/
def EntryWellFormed (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) : Prop :=
  BeginsOnInstruction c e ∧ EndsOnBoundary c e ∧ NonEmpty e ∧ FilterPrecedesHandler e ∧
    FilterEndsWithEndfilter c isEndfilter e ∧ SingleEndfilter c isEndfilter e ∧
    RegionsOfEntryDisjoint e

/-- Every pair of entries nests, is disjoint, or mutually protects. -/
def EveryPairAllowed (t : Table Tok) : Prop := ∀ p ∈ pairs t, PairAllowed p.1 p.2

/-- The pairs of a list, each pair once, the earlier element first. "Every pair of
exception entries" is read over pairs of distinct positions in the table. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs
```

### Shared definitions in `Codicil/Exceptions/Flow.lean`

#### [`Exceptions.FallThroughClass`](definitions.md#Codicil.Exceptions.FallThroughClass)

**With.** `Exceptions.CapableOfFallThrough`.

**Defines.** the instructions capable of fall through.

**Written from.**

- §I.12.4.2.8.1, paragraph 1 and its three bullets ([§I.12.4.2.8.1](by-section.md#I.12.4.2.8.1))
- §I.12.4.2.8.1, notes 1 and 2 ([§I.12.4.2.8.1](by-section.md#I.12.4.2.8.1))
- §III.1.8.1.1, the paragraph beginning “With the exception of the unconditional branch instructions, throw, rethrow, and ret” ([§III.1.8.1.1](by-section.md#III.1.8.1.1))

**Left out.** Which class an instruction belongs to is given, not defined here.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Exceptions.NoFilterOrHandlerAtMethodStart"></a>

#### `Exceptions.NoFilterOrHandlerAtMethodStart`

**Defines.** no filter or handler encloses the first instruction of the method.

**Written from.**

- §I.12.4.2.8.1, the paragraph “Entry to filters or handlers can only be accomplished through the CLI exception system”, sentences 1 and 2 ([§I.12.4.2.8.1](by-section.md#I.12.4.2.8.1))
- §III.1.7.1, paragraph 1 (“The first instruction is at the first byte (lowest address) of the instruction block.”) ([§III.1.7.1](by-section.md#III.1.7.1))

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "Entry to filters or handlers can only be accomplished through the CLI exception
system; that is, it is not valid for control to fall through into such blocks. This
means filters and handlers cannot appear at the beginning of a method, …": no filter
or handler encloses the first instruction of the method, at address 0. -/
def NoFilterOrHandlerAtMethodStart (t : Table Tok) : Prop :=
  ∀ b ∈ t.blocks, b.IsFilterOrHandler → ¬ Encloses b 0
```

<a id="Codicil.Exceptions.NoFallThroughIntoFilterOrHandler"></a>

#### `Exceptions.NoFallThroughIntoFilterOrHandler`

**Defines.** control does not fall through into a filter or handler.

**Written from.**

- §I.12.4.2.8.1, the paragraph “Entry to filters or handlers can only be accomplished through the CLI exception system”, sentences 1 and 2 ([§I.12.4.2.8.1](by-section.md#I.12.4.2.8.1))
- §I.12.4.2.8.1, the note after it (“a filter or handler cannot appear immediately following a conditional branch”) ([§I.12.4.2.8.1](by-section.md#I.12.4.2.8.1))
- §I.12.4, restriction 1 (“Control transfer is never permitted to enter a catch handler or finally clause (see §I.12.4.2) except through the exception handling mechanism.”) ([§I.12.4](by-section.md#I.12.4))
- §III.3.34, Description (“Control cannot be transferred into a filter block except through the exception mechanism.”) ([§III.3.34](by-section.md#III.3.34))
- §III.3.35, Description (“Control cannot be transferred into a finally (or fault block) except through the exception mechanism.”) ([§III.3.35](by-section.md#III.3.35))

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "… it is not valid for control to fall through into such blocks. This means
filters and handlers cannot appear … immediately following any instruction that can
cause control flow to fall through." For an instruction at `src` capable of fall
through, whose next instruction is at `next`: every filter or handler that encloses
`next` encloses `src`. -/
def NoFallThroughIntoFilterOrHandler (t : Table Tok) (src next : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsFilterOrHandler → Encloses b next → Encloses b src
```

<a id="Codicil.Exceptions.FallThroughEntryStackEmpty"></a>

#### `Exceptions.FallThroughEntryStackEmpty`

**Defines.** entry to a protected block by fall through is with an empty stack.

**Written from.**

- §I.12.4.2.8.1, the paragraph “Entry to protected blocks can be accomplished by fall-through, at which time the evaluation stack shall be empty.” ([§I.12.4.2.8.1](by-section.md#I.12.4.2.8.1))

**Depends on.** [F-071](by-finding.md#f-071), [F-072](by-finding.md#f-072).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "Entry to protected blocks can be accomplished by fall-through, at which time the
evaluation stack shall be empty." For an instruction at `src` capable of fall
through: if some protected block encloses `next` and not `src`, the evaluation
stack after the instruction is empty. Whether it is empty is given (`stackEmpty`).
No such condition is put on a branch (F-072). -/
def FallThroughEntryStackEmpty (t : Table Tok) (src next : Nat) (stackEmpty : Bool) : Prop :=
  ∀ b ∈ t.blocks, b.IsProtected → Encloses b next → ¬ Encloses b src → stackEmpty = true
```

<a id="Codicil.Exceptions.NoFallThroughExit"></a>

#### `Exceptions.NoFallThroughExit`

**Defines.** control does not leave a block by fall through.

**Written from.**

- §I.12.4.2.8.1, the paragraph “Exit from protected blocks, filters, or handlers cannot be accomplished via fall through.” ([§I.12.4.2.8.1](by-section.md#I.12.4.2.8.1))
- §III.3.35, Description (“it is not valid to “fall out” of a finally (or fault) block”) ([§III.3.35](by-section.md#III.3.35))

**Depends on.** [F-071](by-finding.md#f-071).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "Exit from protected blocks, filters, or handlers cannot be accomplished via fall
through." For an instruction at `src` capable of fall through: every block that
encloses `src` encloses `next`. -/
def NoFallThroughExit (t : Table Tok) (src next : Nat) : Prop :=
  ∀ b ∈ t.blocks, Encloses b src → Encloses b next
```

<a id="Codicil.Exceptions.FallThroughAllowed"></a>

#### `Exceptions.FallThroughAllowed`

**Defines.** the rules on fall through for one instruction.

**Written from.**

- §I.12.4.2.8.1, paragraph 1, and the paragraphs on entry and exit ([§I.12.4.2.8.1](by-section.md#I.12.4.2.8.1))
- §I.12.4.2.8.2.7, the second note (“they shall also obey the rules for fall through”) ([§I.12.4.2.8.2.7](by-section.md#I.12.4.2.8.2.7))

**Depends on.** [F-071](by-finding.md#f-071).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The rules on fall through for one instruction: they bind an instruction capable
of fall through. (`NoFilterOrHandlerAtMethodStart` binds the method.) -/
def FallThroughAllowed (t : Table Tok) (cls : FallThroughClass) (src next : Nat)
    (stackEmpty : Bool) : Prop :=
  CapableOfFallThrough cls →
    NoFallThroughIntoFilterOrHandler t src next ∧ FallThroughEntryStackEmpty t src next stackEmpty ∧
      NoFallThroughExit t src next
```

<a id="Codicil.Exceptions.ThrowSource"></a>

#### `Exceptions.ThrowSource`

**With.** `Exceptions.ThrowTarget`.

**Defines.** throw and every instruction not listed: no restriction.

**Written from.**

- §I.12.4.2.8.2.1, source, rule 1; target, rule 1 ([§I.12.4.2.8.2.1](by-section.md#I.12.4.2.8.2.1))
- §III.3.34, Description (out of a filter “through the use of a throw instruction”) ([§III.3.34](by-section.md#III.3.34))
- §III.3.35, Description (out of a finally or fault block “through the use of a throw instruction”) ([§III.3.35](by-section.md#III.3.35))

**Depends on.** [F-079](by-finding.md#f-079).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The source rule of throw and of every instruction not listed below: none. -/
def ThrowSource (_t : Table Tok) (_src : Nat) : Prop := True

/-- The target rule of throw and of every instruction not listed below: none. -/
def ThrowTarget (_t : Table Tok) (_src _tgt : Nat) : Prop := True
```

<a id="Codicil.Exceptions.RethrowSource"></a>

#### `Exceptions.RethrowSource`

**Defines.** rethrow is enclosed in a catch handler.

**Written from.**

- §I.12.4.2.8.2.2, source, rule 1, and the note after it ([§I.12.4.2.8.2.2](by-section.md#I.12.4.2.8.2.2))
- §III.4.24, Description, sentence 1; Correctness ([§III.4.24](by-section.md#III.4.24))

**Depends on.** [F-060](by-finding.md#f-060), [F-061](by-finding.md#f-061), [F-074](by-finding.md#f-074), [F-080](by-finding.md#f-080).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- rethrow, source rule 1: "Shall be enclosed in a catch handler". Some catch
handler encloses the source. The note after the rule says "The catch handler need
not be the innermost enclosing exception-handling block"; whether a rethrow may
stand in a handler or a filter between them is F-060 and F-061, and the working
choice (`RethrowAllowed`) adds the sentences of Partition III to this rule. A
filtered handler is not a catch handler here (F-074). Target: no restriction. -/
def RethrowSource (t : Table Tok) (src : Nat) : Prop :=
  ∃ b ∈ t.blocks, b.IsHandlerOf .catch ∧ Encloses b src
```

<a id="Codicil.Exceptions.RetSource"></a>

#### `Exceptions.RetSource`

**Defines.** ret is enclosed in no protected block, filter or handler.

**Written from.**

- §I.12.4.2.8.2.3, source, rule 1, and the first note ([§I.12.4.2.8.2.3](by-section.md#I.12.4.2.8.2.3))
- §III.3.57, Description, the paragraph beginning “The ret instruction cannot be used to transfer control out of a try, filter, catch, or finally block”; Correctness (“Correct CIL obeys the control constraints describe above.”) ([§III.3.57](by-section.md#III.3.57))
- §III.3.34, Description (“it is not valid to execute a ret or leave instruction within a filter block”) ([§III.3.34](by-section.md#III.3.34))
- §III.3.35, Description (“or to execute a ret or leave instruction within a finally (or fault) block”) ([§III.3.35](by-section.md#III.3.35))

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- ret, source rule 1: "Shall not be enclosed in any protected block, filter, or
handler." Target: no restriction. -/
def RetSource (t : Table Tok) (src : Nat) : Prop := ¬ WithinAnyBlock t src
```

<a id="Codicil.Exceptions.JmpSource"></a>

#### `Exceptions.JmpSource`

**Defines.** jmp is enclosed in no protected block, filter or handler.

**Written from.**

- §I.12.4.2.8.2.4, source, rule 1 ([§I.12.4.2.8.2.4](by-section.md#I.12.4.2.8.2.4))
- §III.3.37, Description (“If this is done, results are undefined.”); Correctness ([§III.3.37](by-section.md#III.3.37))

**Depends on.** [F-080](by-finding.md#f-080).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- jmp, source rule 1: "Shall not be enclosed in any protected block, filter, or
handler". Target: no restriction. §III.3.37 says that if it is, "results are
undefined" (F-080). -/
def JmpSource (t : Table Tok) (src : Nat) : Prop := ¬ WithinAnyBlock t src
```

<a id="Codicil.Exceptions.EndfilterSource"></a>

#### `Exceptions.EndfilterSource`

**Defines.** endfilter is the lexically last instruction of the filter enclosing it.

**Written from.**

- §I.12.4.2.8.2.5, source, rule 1, and the notes after it ([§I.12.4.2.8.2.5](by-section.md#I.12.4.2.8.2.5))
- §III.3.34, Description, the paragraph beginning “The entry point of a filter”; Correctness ([§III.3.34](by-section.md#III.3.34))

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- endfilter, source rule 1: "Shall appear as the lexically last instruction in the
filter." Some filter encloses the source, and the instruction that follows the
endfilter (at `next`, given) is the end of that filter. Target: no restriction. -/
def EndfilterSource (t : Table Tok) (src next : Nat) : Prop :=
  ∃ b ∈ t.blocks, b.IsFilter ∧ Encloses b src ∧ next = b.region.stop
```

<a id="Codicil.Exceptions.EndfinallySource"></a>

#### `Exceptions.EndfinallySource`

**Defines.** the innermost block enclosing endfinally/endfault is a finally or fault handler.

**Written from.**

- §I.12.4.2.8.2.6, source, rule 1 ([§I.12.4.2.8.2.6](by-section.md#I.12.4.2.8.2.6))
- §III.3.35, Description (“An endfinally instruction can only appear lexically within a finally block. … These same restrictions apply to the endfault instruction and the fault block, mutatis mutandis.”); Correctness ([§III.3.35](by-section.md#III.3.35))

**Depends on.** [F-075](by-finding.md#f-075).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- endfinally/endfault, source rule 1: "The innermost enclosing protected block,
filter, or handler shall be a finally or fault handler" (F-075). Target: no
restriction. -/
def EndfinallySource (t : Table Tok) (src : Nat) : Prop :=
  ∃ b ∈ t.blocks, InnermostEnclosing t src b ∧ (b.IsHandlerOf .finally ∨ b.IsHandlerOf .fault)
```

<a id="Codicil.Exceptions.BranchSource"></a>

#### `Exceptions.BranchSource`

**Defines.** a branch from within a block targets the same block.

**Written from.**

- §I.12.4.2.8.2.7, source, rule 1 ([§I.12.4.2.8.2.7](by-section.md#I.12.4.2.8.2.7))
- §I.12.4.2.8.2, paragraph 2 (“For the source and each target of an instruction, consider each protected block, filter, or handler that encloses that address.”) ([§I.12.4.2.8.2](by-section.md#I.12.4.2.8.2))
- §III.3.15, Description (“out of”); Correctness ([§III.3.15](by-section.md#III.3.15))

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Branch source rule 1: "If the source of the branch is within a protected block,
filter, or handler, the target(s) shall be within the same protected block, filter,
or handler". -/
def BranchSource (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, Encloses b src → Encloses b tgt
```

<a id="Codicil.Exceptions.BranchTarget1"></a>

#### `Exceptions.BranchTarget1`

**Defines.** a branch into the middle of a protected block comes from within it.

**Written from.**

- §I.12.4.2.8.2.7, target, the definition of the target, and rule 1 ([§I.12.4.2.8.2.7](by-section.md#I.12.4.2.8.2.7))
- §I.12.4.2.8.2.7, the first note (“Code can branch to the first instruction of a protected block, but not into the middle of one.”) ([§I.12.4.2.8.2.7](by-section.md#I.12.4.2.8.2.7))
- §I.12.4.2.8.2.9, Examples 1 and 2 ([§I.12.4.2.8.2.9](by-section.md#I.12.4.2.8.2.9))
- §I.12.4.2.8.2, paragraph 2 (“For the source and each target of an instruction, consider each protected block, filter, or handler that encloses that address.”) ([§I.12.4.2.8.2](by-section.md#I.12.4.2.8.2))

**Depends on.** [F-073](by-finding.md#f-073), [F-072](by-finding.md#f-072).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Branch target rule 1: "If any target of the branch is within a protected block,
except the first instruction of that protected block, the source shall be within the
same protected block." (F-073, F-072.) -/
def BranchTarget1 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsProtected → Encloses b tgt → ¬ IsFirstInstruction tgt b → Encloses b src
```

<a id="Codicil.Exceptions.BranchTarget2"></a>

#### `Exceptions.BranchTarget2`

**Defines.** a branch into a filter or handler comes from within it.

**Written from.**

- §I.12.4.2.8.2.7, target, rule 2 ([§I.12.4.2.8.2.7](by-section.md#I.12.4.2.8.2.7))
- §I.12.4, restriction 1 ([§I.12.4](by-section.md#I.12.4))
- §III.3.15, Description (“into”); Correctness ([§III.3.15](by-section.md#III.3.15))
- §I.12.4.2.8.2, paragraph 2 (“For the source and each target of an instruction, consider each protected block, filter, or handler that encloses that address.”) ([§I.12.4.2.8.2](by-section.md#I.12.4.2.8.2))

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Branch target rule 2: "If any target of the branch is within a filter or handler,
the source shall be within the same filter or handler." -/
def BranchTarget2 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsFilterOrHandler → Encloses b tgt → Encloses b src
```

<a id="Codicil.Exceptions.BranchAllowed"></a>

#### `Exceptions.BranchAllowed`

**Defines.** the rules for a branch and all its targets.

**Written from.**

- §I.12.4.2.8.2.7, source, rule 1; target, the definition of the targets, and rules 1 and 2 ([§I.12.4.2.8.2.7](by-section.md#I.12.4.2.8.2.7))
- §I.12.4.2.8.2, paragraph 2 (“For the source and each target of an instruction, consider each protected block, filter, or handler that encloses that address.”) ([§I.12.4.2.8.2](by-section.md#I.12.4.2.8.2))

**Depends on.** [F-073](by-finding.md#f-073).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The rules for a branch at `src` with targets `tgts`. -/
def BranchAllowed (t : Table Tok) (src : Nat) (tgts : List Nat) : Prop :=
  ∀ tgt ∈ tgts, BranchSource t src tgt ∧ BranchTarget1 t src tgt ∧ BranchTarget2 t src tgt
```

<a id="Codicil.Exceptions.LeaveSource1"></a>

#### `Exceptions.LeaveSource1`

**Defines.** a leave from within a filter, fault or finally handler stays within it (the library's F-010 and F-020).

**Written from.**

- §I.12.4.2.8.2.8, source, rule 1, and its note ([§I.12.4.2.8.2.8](by-section.md#I.12.4.2.8.2.8))
- §III.3.46, Description (“It is not valid to use a leave instruction to exit a finally block.”) ([§III.3.46](by-section.md#III.3.46))

**Depends on.** [F-010](by-finding.md#f-010), [F-020](by-finding.md#f-020).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Leave source rule 1: "If the source is within a filter, fault handler, or finally
handler, the target shall be within the same filter, fault handler, or finally
handler." So a leave cannot exit a filter, although §III.3.46 says leave "can be used
to exit a try, filter, or catch block" (the library's F-010, whose working choice
this follows). Whether a leave may stay within such a block is the library's F-020;
this rule follows its working choice, and `LeaveNotInFilterFinallyOrFault` states
the other reading. -/
def LeaveSource1 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, (b.IsFilter ∨ b.IsHandlerOf .fault ∨ b.IsHandlerOf .finally) →
    Encloses b src → Encloses b tgt
```

<a id="Codicil.Exceptions.LeaveOutward"></a>

#### `Exceptions.LeaveOutward`

**With.** `Exceptions.LeaveSource2`.

**Defines.** where a leave from within a protected block may go (the library's F-005).

**Written from.**

- §I.12.4.2.8.2.8, source, rule 2 ([§I.12.4.2.8.2.8](by-section.md#I.12.4.2.8.2.8))
- §I.12.4.2.8.2.9, Example 4 (the protected region) ([§I.12.4.2.8.2.9](by-section.md#I.12.4.2.8.2.9))
- §III.3.46, Description (“The leave instruction can be used to exit multiple nested blocks”) ([§III.3.46](by-section.md#III.3.46))

**Depends on.** [F-005](by-finding.md#f-005), [F-076](by-finding.md#f-076).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- What leave source rules 2 and 3 have in common: the target is within an
enclosing protected block of `b` (F-076), is the first instruction of a protected
block disjoint from `b` (the library's F-005), or is not within any protected
block. -/
def LeaveOutward (t : Table Tok) (b : Block Tok) (tgt : Nat) : Prop :=
  (∃ q ∈ t.blocks, EnclosingProtected b q ∧ Encloses q tgt) ∨
    (∃ q ∈ t.blocks, DisjointProtected b q ∧ IsFirstInstruction tgt q) ∨
    ¬ WithinAnyProtected t tgt

/-- Leave source rule 2: "If the source is within a protected block, the target shall
be within the same protected block, within an enclosing protected block, the first
instruction of a disjoint protected block, or not within any protected block." -/
def LeaveSource2 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsProtected → Encloses b src → Encloses b tgt ∨ LeaveOutward t b tgt
```

<a id="Codicil.Exceptions.LeaveSource3"></a>

#### `Exceptions.LeaveSource3`

**Defines.** where a leave from within a catch or filtered handler may go (the library's F-005).

**Written from.**

- §I.12.4.2.8.2.8, source, rule 3 ([§I.12.4.2.8.2.8](by-section.md#I.12.4.2.8.2.8))
- §I.12.4.2.8.2.9, Examples 3 and 4 (the catch handlers) ([§I.12.4.2.8.2.9](by-section.md#I.12.4.2.8.2.9))
- §III.3.46, Description, the sentence beginning “To ease code generation” ([§III.3.46](by-section.md#III.3.46))

**Depends on.** [F-005](by-finding.md#f-005), [F-078](by-finding.md#f-078).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Leave source rule 3: "If the source is within a catch handler or filtered
handler, the target shall be within the same catch handler or filtered handler,
within the associated protected block, within a protected block that encloses the
catch handler or filtered handler, the first instruction of a disjoint protected
block, or not within any protected block." (The library's F-005.) The
permission of §III.3.46 to reach any instruction of the associated try block does
not override the rules for the other enclosing blocks (F-078). -/
def LeaveSource3 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsCatchOrFiltered → Encloses b src →
    Encloses b tgt ∨ Within tgt b.associatedProtected ∨ LeaveOutward t b tgt
```

<a id="Codicil.Exceptions.LeaveTarget1"></a>

#### `Exceptions.LeaveTarget1`

**Defines.** a leave into a filter or handler comes from within it.

**Written from.**

- §I.12.4.2.8.2.8, target, the definition of the target, and rule 1 ([§I.12.4.2.8.2.8](by-section.md#I.12.4.2.8.2.8))
- §I.12.4, restriction 1 ([§I.12.4](by-section.md#I.12.4))
- §I.12.4.2.8.2, paragraph 2 (“For the source and each target of an instruction, consider each protected block, filter, or handler that encloses that address.”) ([§I.12.4.2.8.2](by-section.md#I.12.4.2.8.2))

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Leave target rule 1: "If the target is within a filter or handler, the source
shall be within the same filter or handler." -/
def LeaveTarget1 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsFilterOrHandler → Encloses b tgt → Encloses b src
```

<a id="Codicil.Exceptions.LeaveTarget2"></a>

#### `Exceptions.LeaveTarget2`

**Defines.** a leave into the middle of a protected block comes from within it or its associated catch or filtered handler.

**Written from.**

- §I.12.4.2.8.2.8, target, rule 2, and the two notes after it ([§I.12.4.2.8.2.8](by-section.md#I.12.4.2.8.2.8))
- §I.12.4.2.8.2.9, Examples 3 and 4 (the target rules) ([§I.12.4.2.8.2.9](by-section.md#I.12.4.2.8.2.9))
- §III.3.46, Description, the sentence beginning “To ease code generation” ([§III.3.46](by-section.md#III.3.46))
- §I.12.4.2.8.2, paragraph 2 (“For the source and each target of an instruction, consider each protected block, filter, or handler that encloses that address.”) ([§I.12.4.2.8.2](by-section.md#I.12.4.2.8.2))

**Depends on.** [F-077](by-finding.md#f-077).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Leave target rule 2: "If the target is within a protected block, except the first
instruction of that protected block, the source shall be within the same protected
block, or within the associated catch handler or filtered handler." (F-077.) -/
def LeaveTarget2 (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, b.IsProtected → Encloses b tgt → ¬ IsFirstInstruction tgt b →
    Encloses b src ∨ ∃ h ∈ t.blocks, AssociatedCatchOrFiltered b h ∧ Encloses h src
```

<a id="Codicil.Exceptions.LeaveAllowed"></a>

#### `Exceptions.LeaveAllowed`

**Defines.** the rules of Partition I for a leave: the working choice of the library's F-020.

**Written from.**

- §I.12.4.2.8.2.8, source, rules 1 to 3; target, rules 1 and 2 ([§I.12.4.2.8.2.8](by-section.md#I.12.4.2.8.2.8))
- §I.12.4.2.8.2, paragraph 2 (“For the source and each target of an instruction, consider each protected block, filter, or handler that encloses that address.”) ([§I.12.4.2.8.2](by-section.md#I.12.4.2.8.2))

**Depends on.** [F-004](by-finding.md#f-004), [F-020](by-finding.md#f-020), [F-078](by-finding.md#f-078).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The rules of Partition I for a leave at `src` with target `tgt`: the working
choice (the library's F-020; F-078). -/
def LeaveAllowed (t : Table Tok) (src tgt : Nat) : Prop :=
  LeaveSource1 t src tgt ∧ LeaveSource2 t src tgt ∧ LeaveSource3 t src tgt ∧
    LeaveTarget1 t src tgt ∧ LeaveTarget2 t src tgt
```

<a id="Codicil.Exceptions.TailCallSource"></a>

#### `Exceptions.TailCallSource`

**Defines.** a tail. call is enclosed in no protected block, filter or handler.

**Written from.**

- §III.2.4, Description (“The tail. call (or calli or callvirt) instruction cannot be used to transfer control out of a try, filter, catch, or finally block.”); Correctness (“Correct CIL obeys the control transfer constraints listed above.”) ([§III.2.4](by-section.md#III.2.4))
- §I.12.4.2.8.2.3, the second note ([§I.12.4.2.8.2.3](by-section.md#I.12.4.2.8.2.3))

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- tail. call, calli or callvirt: "The tail. call (or calli or callvirt) instruction
cannot be used to transfer control out of a try, filter, catch, or finally block.
See Partition I." (§III.2.4, Description.) Partition I reaches the same end through
the rule for ret: "Since the tail. prefix on an instruction requires that that
instruction be followed by ret, tail calls are not allowed from within protected
blocks, filters, or handlers." (§I.12.4.2.8.2.3, second note.) The source of a tail.
call is within no protected block, filter or handler. -/
def TailCallSource (t : Table Tok) (src : Nat) : Prop := ¬ WithinAnyBlock t src
```

<a id="Codicil.Exceptions.HandlerEndsNormally"></a>

#### `Exceptions.HandlerEndsNormally`

**Defines.** a finally or fault handler completes normally only by endfinally/endfault.

**Written from.**

- §II.19.5, the sentence after the grammar ([§II.19.5](by-section.md#II.19.5))
- §II.19.6, the sentence after the grammar ([§II.19.6](by-section.md#II.19.6))
- §I.12.4.2.8.2.6, the second note ([§I.12.4.2.8.2.6](by-section.md#I.12.4.2.8.2.6))
- §III.3.35, Description (“Control cannot be transferred out of a finally (or fault) block except through the use of a throw instruction or executing the endfinally (or endfault) instruction.”; “Note that the endfault and endfinally instructions are aliases”) ([§III.3.35](by-section.md#III.3.35))

**Depends on.** [F-079](by-finding.md#f-079), [F-075](by-finding.md#f-075).

**If it fails.** The code is invalid.

**Left out.** Where a handler completes normally, and which opcode is there, are given, not computed: no analysis of paths is made here.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- How a finally or fault handler ends: "The last possible CIL instruction that can be
executed in a finally handler shall be endfinally." (§II.19.5; §II.19.6 says the
same of a fault handler and endfault.) Read as binding each normal completion
(F-079): where execution of a finally or fault handler returns control to the
exception mechanism at the instruction at `src` (`completes`, given), that
instruction is endfinally or endfault (`isEndfinally`, given; the two are one
opcode, §III.3.35), and it obeys the rule for endfinally. A path that ends by throw
is not a completion, and needs no endfinally. From author 2's draft. -/
def HandlerEndsNormally (t : Table Tok) (src : Nat) (completes isEndfinally : Bool) : Prop :=
  completes = true → isEndfinally = true ∧ EndfinallySource t src
```

<a id="Codicil.Exceptions.LeaveNotInFilterFinallyOrFault"></a>

#### `Exceptions.LeaveNotInFilterFinallyOrFault`

**With.** `Exceptions.LeaveAllowedWithIII`.

**Defines.** no leave within a filter, finally or fault handler: the other reading of the library's F-020.

**Written from.**

- §III.3.34, Description (“In particular, it is not valid to execute a ret or leave instruction within a filter block.”); Correctness ([§III.3.34](by-section.md#III.3.34))
- §III.3.35, Description (“or to execute a ret or leave instruction within a finally (or fault) block”); Correctness ([§III.3.35](by-section.md#III.3.35))
- §I.12.4.2.8.2, paragraph 2, the sentence in parentheses (“Obviously, the instruction shall still follow all other validity rules.”) ([§I.12.4.2.8.2](by-section.md#I.12.4.2.8.2))

**Depends on.** [F-020](by-finding.md#f-020).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "In particular, it is not valid to execute a ret or leave instruction within a
filter block." (§III.3.34.) "In particular, it is not valid to “fall out” of a
finally (or fault) block or to execute a ret or leave instruction within a finally
(or fault) block." (§III.3.35.) No filter, finally handler or fault handler encloses
the source of a leave. The other reading of the library's F-020; not part of the
working choice.

Two things bear on F-020. First, each of the two sentences begins "In particular,"
and follows a sentence about control being transferred *out of* the block: "Control
cannot be transferred out of a filter block except through the use of a throw
instruction or executing the final endfilter instruction." (§III.3.34), and the same
of a finally or fault block (§III.3.35). Second, §I.12.4.2.7 allows an exception
entry to be nested within a finally or fault handler: only a filter may not enclose
one. A protected block cannot be exited by fall through (§I.12.4.2.8.1), by a branch
(branch source rule 1) or by ret (ret source rule 1). So the only instruction that
can exit, without throwing, a protected block nested within a finally handler is a
leave whose source is also within that finally handler and, by leave source rule 1,
whose target is within it too. Under this reading no such leave is valid
(`Examples.q8_nested_withIII`). -/
def LeaveNotInFilterFinallyOrFault (t : Table Tok) (src : Nat) : Prop :=
  ∀ b ∈ t.blocks, (b.IsFilter ∨ b.IsHandlerOf .finally ∨ b.IsHandlerOf .fault) → ¬ Encloses b src

/-- The rules of Partition I for a leave, with the sentences of §III.3.34 and §III.3.35
added: the other reading of the library's F-020. -/
def LeaveAllowedWithIII (t : Table Tok) (src tgt : Nat) : Prop :=
  LeaveAllowed t src tgt ∧ LeaveNotInFilterFinallyOrFault t src
```

<a id="Codicil.Exceptions.RethrowNotInEmbeddedHandler"></a>

#### `Exceptions.RethrowNotInEmbeddedHandler`

**Defines.** rethrow not within a handler embedded in the catch handler: part of the working choice of F-060.

**Written from.**

- §III.4.24, Correctness, sentence 1 ([§III.4.24](by-section.md#III.4.24))
- §I.4.2, the list of markers of informative text, and the last sentence ([§I.4.2](by-section.md#I.4.2))

**Depends on.** [F-060](by-finding.md#f-060).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "Correct CIL uses this instruction only within the body of a catch handler (not of
any exception handlers embedded within that catch handler)." (§III.4.24,
Correctness.) Some catch handler encloses the source, and no other handler whose
region lies within that catch handler's region encloses the source. A protected
block is not a handler, so a rethrow within a protected block nested in the catch
handler satisfies it. Part of the working choice of F-060: the rule of Partition I
says only "Shall be enclosed in a catch handler", what allows the embedded case is a
note, and notes are informative (§I.4.2). -/
def RethrowNotInEmbeddedHandler (t : Table Tok) (src : Nat) : Prop :=
  ∃ c ∈ t.blocks, c.IsHandlerOf .catch ∧ Encloses c src ∧
    ∀ h ∈ t.blocks, h.IsHandler → h.index ≠ c.index → RegionWithin h.region c.region →
      ¬ Encloses h src
```

<a id="Codicil.Exceptions.RethrowNotInFilterWithinCatch"></a>

#### `Exceptions.RethrowNotInFilterWithinCatch`

**Defines.** rethrow not within a filter that lies within the catch handler: part of the working choice of F-061.

**Written from.**

- §III.4.24, Description, sentence 1 (“only permitted within the body of a catch handler”); Correctness ([§III.4.24](by-section.md#III.4.24))
- §III.3.34, Description (“Control cannot be transferred out of a filter block except through the use of a throw instruction or executing the final endfilter instruction.”) ([§III.3.34](by-section.md#III.3.34))

**Depends on.** [F-061](by-finding.md#f-061).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- A rethrow is not within a filter that lies within the catch handler: for every
catch handler that encloses the source, no filter whose region lies within that
catch handler's region encloses the source. A filter is not the body of the catch
handler, and §III.3.34 names only throw and endfilter as the ways out of a filter.
Part of the working choice of F-061, which rests on no decisive text and is taken
under convention C-3 (the reading that accepts less). From author 2's draft, where it was part of a combined predicate. -/
def RethrowNotInFilterWithinCatch (t : Table Tok) (src : Nat) : Prop :=
  ∀ c ∈ t.blocks, c.IsHandlerOf .catch → Encloses c src →
    ∀ f ∈ t.blocks, f.IsFilter → RegionWithin f.region c.region → ¬ Encloses f src
```

<a id="Codicil.Exceptions.RethrowAllowed"></a>

#### `Exceptions.RethrowAllowed`

**With.** `Exceptions.RethrowAllowedPartitionI`, `Exceptions.RethrowAllowedNoEmbedded`.

**Defines.** the rules for a rethrow: with both sentences of Partition III (the working choice), with the rule of Partition I alone, and with only the sentence on embedded handlers.

**Written from.**

- §I.12.4.2.8.2.2, source, rule 1, and the note after it ([§I.12.4.2.8.2.2](by-section.md#I.12.4.2.8.2.2))
- §III.4.24, Correctness ([§III.4.24](by-section.md#III.4.24))

**Depends on.** [F-060](by-finding.md#f-060), [F-061](by-finding.md#f-061).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The rules for a rethrow at `src`: the rule of Partition I with both sentences of
Partition III added. The working choice (F-060, F-061). -/
def RethrowAllowed (t : Table Tok) (src : Nat) : Prop :=
  RethrowSource t src ∧ RethrowNotInEmbeddedHandler t src ∧ RethrowNotInFilterWithinCatch t src

/-- The rule of Partition I alone for a rethrow at `src`: the other reading of F-060,
and with it of F-061. -/
def RethrowAllowedPartitionI (t : Table Tok) (src : Nat) : Prop := RethrowSource t src

/-- The rule of Partition I for a rethrow with the sentence of §III.4.24 on embedded
handlers added, and not the one on filters: the working choice of F-060 with the
other reading of F-061. -/
def RethrowAllowedNoEmbedded (t : Table Tok) (src : Nat) : Prop :=
  RethrowSource t src ∧ RethrowNotInEmbeddedHandler t src
```

<a id="Codicil.Exceptions.BranchNoEntryIII"></a>

#### `Exceptions.BranchNoEntryIII`

**Defines.** no branch enters a block, even at its first instruction: the other reading of F-073.

**Written from.**

- §III.3.15, Description; Correctness ([§III.3.15](by-section.md#III.3.15))
- §III.3.66, Description; Correctness ([§III.3.66](by-section.md#III.3.66))

**Depends on.** [F-073](by-finding.md#f-073).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "Control transfers into and out of try, catch, filter, and finally blocks cannot be
performed by this instruction." (§III.3.15, Description, and the same sentence for
the conditional branches and switch.) Read literally, with no exception for the
first instruction of a protected block: every block that encloses the target
encloses the source. (The transfers "out of" are `BranchSource`.) The other reading
of F-073; not part of the working choice. -/
def BranchNoEntryIII (t : Table Tok) (src tgt : Nat) : Prop :=
  ∀ b ∈ t.blocks, Encloses b tgt → Encloses b src
```

### Shared definitions in `Codicil/Families/LoadsStores.lean`

<a id="Codicil.LoadsStores.Controlled"></a>

#### `LoadsStores.Controlled`

**With.** `LoadsStores.controlled`, `LoadsStores.controlled_iff`.

**Defines.** whether a type on the stack is a controlled-mutability managed pointer.

**Written from.**

- §III.1.8.1.2.2, paragraph 1, sentence 1 ([§III.1.8.1.2.2](by-section.md#III.1.8.1.2.2))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "The readonly. prefix and unbox instructions can produce what is called a
controlled-mutability managed pointer." (§III.1.8.1.2.2, paragraph 1) -/
def Controlled (t : Ty) : Prop := ∃ v, t = .controlled v

/-- The executable form of `Controlled`. -/
def controlled : Ty → Bool
  | .controlled _ => true
  | _ => false

theorem controlled_iff (t : Ty) : Controlled t ↔ controlled t = true
  -- proved in the file
```

### Shared definitions in `Codicil/Families/Conv.lean`

<a id="Codicil.Conv.Destination"></a>

#### `Conv.Destination`

**With.** `Conv.destination`, `Conv.destination_iff`, `Conv.Form`, `Conv.pushes`.

**Defines.** the target type of each form of conv, and its row of Table III.8.

**Written from.**

- §III.3.27, the table of formats ([§III.3.27](by-section.md#III.3.27))
- §III.1.5, Table III.8, column "Convert-To" ([§III.1.5](by-section.md#III.1.5))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `Destination form row target`: the form converts to `target`, and `row` is the row of Table
III.8 for it. From the table of formats of §III.3.27: "Convert to native int", "Convert to
int64", "Convert to native unsigned int", "Convert to unsigned int16" and "Convert to unsigned
int64". -/
def Destination (form : Form) (row : ConvertRow) (target : Ty) : Prop :=
  match form with
  | .i => row = .nativeInt ∧ target = .integer .native false
  | .i8 => row = .int64 ∧ target = .integer .w64 false
  | .u => row = .nativeUnsignedInt ∧ target = .integer .native true
  | .u2 => row = .short ∧ target = .integer .w16 true
  | .u8 => row = .unsignedInt64 ∧ target = .integer .w64 true

/-- The executable form of `Destination`. -/
def destination : Form → ConvertRow × Ty
  | .i => (.nativeInt, .integer .native false)
  | .i8 => (.int64, .integer .w64 false)
  | .u => (.nativeUnsignedInt, .integer .native true)
  | .u2 => (.short, .integer .w16 true)
  | .u8 => (.unsignedInt64, .integer .w64 true)

theorem destination_iff (form : Form) (row : ConvertRow) (target : Ty) :
    Destination form row target ↔ destination form = (row, target)
  -- proved in the file

/-- The forms the rule covers: conv.i, conv.i8, conv.u, conv.u2 and conv.u8. -/
inductive Form where
  | i | i8 | u | u2 | u8
  deriving DecidableEq, Repr

/-- Under every reading of the shared definitions, each form pushes what the table of formats of
§III.3.27 says: "pushing native int", "pushing int64", "pushing native int", "pushing int32" and
"pushing int64". So the result rests on no finding of those definitions. -/
theorem pushes (rd : Reading) :
    intermediateIn rd (destination .i).2 = nativeInt ∧
    intermediateIn rd (destination .i8).2 = int64 ∧
    intermediateIn rd (destination .u).2 = nativeInt ∧
    intermediateIn rd (destination .u2).2 = int32 ∧
    intermediateIn rd (destination .u8).2 = int64
  -- proved in the file
```

### Shared definitions in `Codicil/Families/Branches.lean`

<a id="Codicil.Branches.ValidTarget"></a>

#### `Branches.ValidTarget`

**With.** `Branches.validTarget`, `Branches.validTarget_iff`, `Branches.ValidTargets`, `Branches.validTargets`, `Branches.validTargets_iff`.

**Defines.** the address that an offset names, if an instruction of the method begins there.

**Written from.**

- §III.1.7.1, the paragraph beginning "Instruction prefixes extend" ([§III.1.7.1](by-section.md#III.1.7.1))
- §III.1.7.2, paragraphs 1-2 ([§III.1.7.2](by-section.md#III.1.7.2))

**Depends on.** [F-200](by-finding.md#f-200).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `ValidTarget code next offset target`: an offset counted from the address `next`, "the byte
following the branch instruction" (§III.1.7.2, paragraph 2), names the address `target`, and an
instruction of the method begins there. An instruction with prefixes begins at the first of them
(§III.1.7.1), so an address past a prefix is not a target. -/
def ValidTarget (code : Code) (next : Nat) (offset : Int) (target : Nat) : Prop :=
  (next : Int) + offset = (target : Int) ∧ target ∈ code.starts

/-- The executable form of `ValidTarget`: the target, if it is valid. -/
def validTarget (code : Code) (next : Nat) (offset : Int) : Option Nat :=
  if 0 ≤ (next : Int) + offset ∧ ((next : Int) + offset).toNat ∈ code.starts then
    some ((next : Int) + offset).toNat
  else none

theorem validTarget_iff (code : Code) (next : Nat) (offset : Int) (target : Nat) :
    ValidTarget code next offset target ↔ validTarget code next offset = some target
  -- proved in the file

/-- The targets of a `switch`: one valid target for each offset, in order. -/
def ValidTargets (code : Code) (next : Nat) : List Int → List Nat → Prop
  | [], [] => True
  | offset :: offsets, target :: targets =>
    ValidTarget code next offset target ∧ ValidTargets code next offsets targets
  | _, _ => False

/-- The executable form of `ValidTargets`: the targets, if every one is valid. -/
def validTargets (code : Code) (next : Nat) : List Int → Option (List Nat)
  | [] => some []
  | offset :: offsets =>
    match validTarget code next offset, validTargets code next offsets with
    | some target, some targets => some (target :: targets)
    | _, _ => none

theorem validTargets_iff (code : Code) (next : Nat) (offsets : List Int) (targets : List Nat) :
    ValidTargets code next offsets targets ↔ validTargets code next offsets = some targets
  -- proved in the file
```

#### [`Branches.Fits`](definitions.md#Codicil.Branches.Fits)

**With.** `Branches.OffsetForm`.

**Defines.** whether an offset is one that the long or the short form can hold.

**Written from.**

- §III.1.7.2, paragraphs 2-3 ([§III.1.7.2](by-section.md#III.1.7.2))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Branches.KindIn"></a>

#### `Branches.KindIn`

**With.** `Branches.kindIn`, `Branches.kindIn_iff`, `Branches.brfalseKinds`, `Branches.brtrueKinds`, `Branches.switchKinds`.

**Defines.** whether the type of an operand has one of a list of kinds, and the lists for brfalse, brtrue and switch.

**Written from.**

- §III.3.17, Description, sentence 1 ([§III.3.17](by-section.md#III.3.17))
- §III.3.18, Description, paragraphs 1 and 2 ([§III.3.18](by-section.md#III.3.18))
- §III.3.66, Description, paragraph 2 ([§III.3.66](by-section.md#III.3.66))

**Depends on.** [F-121](by-finding.md#f-121), [F-122](by-finding.md#f-122), [F-129](by-finding.md#f-129), [F-201](by-finding.md#f-201), [F-204](by-finding.md#f-204), [F-207](by-finding.md#f-207).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The type has one of the kinds `ks` (`Numeric.KindOf`). -/
def KindIn (ks : List Kind) (t : Ty) : Prop := ∃ k, KindOf t k ∧ k ∈ ks

/-- The executable form of `KindIn`. -/
def kindIn (ks : List Kind) (t : Ty) : Bool :=
  match kindOf t with
  | some k => ks.contains k
  | none => false

theorem kindIn_iff (ks : List Kind) (t : Ty) : KindIn ks t ↔ kindIn ks t = true
  -- proved in the file

/-- The kinds that brfalse takes: "int32, int64, object reference, managed pointer, unmanaged
pointer or native int" (§III.3.17). An unmanaged pointer has the kind native int. -/
def brfalseKinds : List Kind := [.int32, .int64, .nativeInt, .object, .managed]

/-- The kinds that brtrue takes, by the working choice of finding F-204. -/
def brtrueKinds : List Kind := [.int32, .nativeInt, .object]

/-- The kinds that switch takes, by the working choice of finding F-207. -/
def switchKinds : List Kind := [.int32, .int64, .nativeInt]
```

#### [`Branches.exits`](definitions.md#Codicil.Branches.exits)

**With.** `Branches.fallThroughOrEach`.

**Defines.** the successors of an instruction that leaves the method or goes to the exception mechanism, and of switch.

**Written from.**

- §III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions" ([§III.1.8.1.1](by-section.md#III.1.8.1.1))
- §I.12.4.2.8.1, the note beginning "Most instructions can allow control to fall through" ([§I.12.4.2.8.1](by-section.md#I.12.4.2.8.1))

**Depends on.** [F-217](by-finding.md#f-217).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

### Shared definitions in `Codicil/Families/Ret.lean`

<a id="Codicil.Ret.Returned"></a>

#### `Ret.Returned`

**With.** `Ret.valueReturned`, `Ret.returned`, `Ret.returned_iff`, `Ret.returned_value`.

**Defines.** the value that ret takes from the stack, and what it leaves.

**Written from.**

- §III.3.57, Stack Transition, and Description, paragraph 1, sentence 2 ([§III.3.57](by-section.md#III.3.57))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `Returned retType stack v rest`: a method that returns `retType` returns the value `v` from a
stack, and leaves `rest`. A method that returns void returns no value, and leaves the whole
stack. -/
def Returned (retType : Ty) (stack : List Ty) (v : Option Ty) (rest : List Ty) : Prop :=
  (retType = .void ∧ v = none ∧ rest = stack) ∨
    (retType ≠ .void ∧ ∃ x, v = some x ∧ stack = x :: rest)

/-- The value that a method with the return type returns from the stack, if there is one. -/
def valueReturned (retType : Ty) (stack : List Ty) : Option Ty :=
  match retType with
  | .void => none
  | _ => stack.head?

/-- The executable form of `Returned`: `none` if there has to be a value and the stack is empty. -/
def returned (retType : Ty) (stack : List Ty) : Option (Option Ty × List Ty) :=
  match retType, stack with
  | .void, stack => some (none, stack)
  | _, x :: rest => some (some x, rest)
  | _, [] => none

theorem returned_iff (retType : Ty) (stack : List Ty) (v : Option Ty) (rest : List Ty) :
    Returned retType stack v rest ↔ returned retType stack = some (v, rest)
  -- proved in the file

theorem returned_value {retType : Ty} {stack : List Ty} {x : Option Ty × List Ty}
    (h : x ∈ returned retType stack) : x.1 = valueReturned retType stack
  -- proved in the file
```

<a id="Codicil.Ret.HoldsAddress"></a>

#### `Ret.HoldsAddress`

**With.** `Ret.holdsAddress`, `Ret.holdsAddress_iff`.

**Defines.** whether a return type is a managed pointer or a byref-like type.

**Written from.**

- §I.8.2.1.1, paragraph 1, last sentence ([§I.8.2.1.1](by-section.md#I.8.2.1.1))
- Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1 ([§I.8.2.1.1](by-section.md#I.8.2.1.1))
- Augments, ByRefLike types in generics, “II.10.1.7”, amending §II.10.1.7 ([§II.10.1.7](by-section.md#II.10.1.7))

**Depends on.** [F-210](by-finding.md#f-210).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The return type is a managed pointer, a typed reference or, as the input says, another byref-like
type. -/
def HoldsAddress (retType : Ty) (otherByrefLike : Bool) : Prop :=
  (∃ v, retType = .byref v) ∨ retType = .typedref ∨ otherByrefLike = true

/-- The executable form of `HoldsAddress`. -/
def holdsAddress (retType : Ty) (otherByrefLike : Bool) : Bool :=
  match retType with
  | .byref _ | .typedref => true
  | _ => otherByrefLike

theorem holdsAddress_iff (retType : Ty) (otherByrefLike : Bool) :
    HoldsAddress retType otherByrefLike ↔ holdsAddress retType otherByrefLike = true
  -- proved in the file
```

### Shared definitions in `Codicil/Groups/Prefixes.lean`

#### [`Prefixes.MayPrecede`](definitions.md#Codicil.Prefixes.MayPrecede)

**With.** `Prefixes.mayPrecede`, `Prefixes.mayPrecede_iff`, `Prefixes.Check`, `Prefixes.names`, `Prefixes.CheckOn`, `Prefixes.checkOn`, `Prefixes.checkOn_iff`.

**Defines.** which instruction of the slice each prefix may precede.

**Written from.**

- §III.2.1, Correctness, sentence 1, and Description, sentence 1 ([§III.2.1](by-section.md#III.2.1))
- Augments, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)”, amending §III.2.1 ([§III.2.1](by-section.md#III.2.1))
- §III.2.2, Description, the three checks and their lists; Correctness ([§III.2.2](by-section.md#III.2.2))
- §III.2.3, Description, sentence 1 ([§III.2.3](by-section.md#III.2.3))
- §III.2.4, Description, sentence 1 ([§III.2.4](by-section.md#III.2.4))
- §III.2.5, Description, last paragraph before the note ([§III.2.5](by-section.md#III.2.5))
- §III.2.6, Description, paragraph 2 ([§III.2.6](by-section.md#III.2.6))

**Depends on.** [F-002](by-finding.md#f-002), [F-262](by-finding.md#f-262), [F-263](by-finding.md#f-263), [F-264](by-finding.md#f-264).

**Left out.** The instructions that a list names and the slice does not have.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Prefixes.Together`](definitions.md#Codicil.Prefixes.Together)

**With.** `Prefixes.combined`, `Prefixes.count`, `Prefixes.arranged_iff`.

**Defines.** which prefixes may stand together on one instruction.

**Written from.**

- §III.2.5, Description, last paragraph before the note, sentence 1 ([§III.2.5](by-section.md#III.2.5))
- §III.2.6, Description, paragraph 2, sentence 1 ([§III.2.6](by-section.md#III.2.6))
- §III.2, paragraph 1 ([§III.2](by-section.md#III.2))

**Depends on.** [F-003](by-finding.md#f-003), [F-026](by-finding.md#f-026).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

#### [`Prefixes.record`](definitions.md#Codicil.Prefixes.record)

**With.** `Prefixes.Prefixed`, `Prefixes.Prefixed.thisType`, `Prefixes.resolves`, `Prefixes.flagsDefined`, `Prefixes.aligned`.

**Defines.** what a list of prefixes tells the rule for the instruction, and which operands of a prefix are defined.

**Written from.**

- §III.2.1, Correctness, sentence 2 ([§III.2.1](by-section.md#III.2.1))
- §III.2.2, Description ([§III.2.2](by-section.md#III.2.2))
- §III.2.3, Description, item 2 ([§III.2.3](by-section.md#III.2.3))
- §III.2.4, Correctness and Verifiability ([§III.2.4](by-section.md#III.2.4))
- §III.2.5, Description, paragraph 2 ([§III.2.5](by-section.md#III.2.5))

**Depends on.** [F-260](by-finding.md#f-260), [F-261](by-finding.md#f-261), [F-267](by-finding.md#f-267).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

### Shared definitions in `Codicil/Groups/Calls.lean`

<a id="Codicil.Calls.ThisSig"></a>

#### `Calls.ThisSig`

**With.** `Calls.thisSig`, `Calls.thisSig_iff`.

**Defines.** the type of this in the signature of the method that a call names.

**Written from.**

- §I.8.6.1.5, the item on the type of the this pointer, and the first note after the list of the uses of a signature ([§I.8.6.1.5](by-section.md#I.8.6.1.5))
- §I.8.9.7, item 1 ([§I.8.9.7](by-section.md#I.8.9.7))
- §I.12.1.6.2.4, paragraph 1, and the two items after it, informative ([§I.12.1.6.2.4](by-section.md#I.12.1.6.2.4))
- §I.12.4.1.4, item 1 ([§I.12.4.1.4](by-section.md#I.12.4.1.4))
- §II.13.3, paragraphs 1 and 2, Table II.2 and the example ([§II.13.3](by-section.md#II.13.3))
- §II.15.2, the paragraph beginning "Instance methods are associated", items 1 to 3 ([§II.15.2](by-section.md#II.15.2))
- §III.3.19, Description, special case 1, and Verifiability, item (b) ([§III.3.19](by-section.md#III.3.19))

**Depends on.** [F-268](by-finding.md#f-268), [F-288](by-finding.md#f-288).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `ThisSig m t`: `t` is the type of `this` in the signature of the method named (finding F-268). It is
the type that an explicit signature gives; for a method reference that names a value type as its class,
a managed pointer to that; and otherwise the class. -/
inductive ThisSig (m : Callee) : Ty → Prop where
  | explicit {t : Ty} : m.takesThis = true → m.explicitThis = some t → ThisSig m t
  | value {t : Ty} : m.takesThis = true → m.explicitThis = none → m.owner = some t → ValueType t →
      ThisSig m (.byref t)
  | other {t : Ty} : m.takesThis = true → m.explicitThis = none → m.owner = some t → ¬ ValueType t →
      ThisSig m t

/-- The executable form of `ThisSig`. -/
def thisSig (m : Callee) : Option Ty :=
  if m.takesThis then
    match m.explicitThis with
    | some t => some t
    | none => m.owner.map fun t => if valueType t then .byref t else t
  else none

theorem thisSig_iff (m : Callee) (t : Ty) : ThisSig m t ↔ thisSig m = some t
  -- proved in the file
```

<a id="Codicil.Calls.Pops"></a>

#### `Calls.Pops`

**With.** `Calls.pop`, `Calls.pop_iff`, `Calls.Popped`, `Calls.Popped.taken`, `Calls.taken`, `Calls.receiver`, `Calls.popped_split`, `Calls.pop_args`, `Calls.pop_this`.

**Defines.** the values that a call takes from the stack.

**Written from.**

- §III.3.19, Stack Transition, and Description, the paragraph beginning "The arguments are placed on the stack in left-to-right order." ([§III.3.19](by-section.md#III.3.19))
- §III.4.2, Stack Transition, and Description, the paragraph beginning "The arguments are placed on the stack in left-to-right order." ([§III.4.2](by-section.md#III.4.2))
- §I.12.4.1.4, items 1 and 2 ([§I.12.4.1.4](by-section.md#I.12.4.1.4))

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `Pops m stack q`: a call of `m` takes `q` from the stack: "The this pointer (always required for
callvirt) shall be pushed first" (§III.4.2), and the arguments after it "in left-to-right order". -/
def Pops (m : Callee) (stack : List Ty) (q : Popped) : Prop :=
  stack = q.taken.reverse ++ q.rest ∧ q.this.isSome = m.takesThis ∧ q.args.length = m.params.length

/-- The executable form of `Pops`. -/
def pop (m : Callee) (stack : List Ty) : Option Popped :=
  if m.takesThis then
    (popCall m.params.length stack).map fun (this, args, rest) => ⟨some this, args, rest⟩
  else (popN m.params.length stack).map fun (args, rest) => ⟨none, args, rest⟩

theorem pop_iff (m : Callee) (stack : List Ty) (q : Popped) :
    Pops m stack q ↔ pop m stack = some q
  -- proved in the file

/-- What a call takes from the stack: `this`, if the method takes one, and the arguments in the order
they were pushed; and what it leaves beneath them. -/
structure Popped where
  this : Option Ty
  args : List Ty
  rest : List Ty
  deriving DecidableEq

/-- The values taken, in the order they were pushed. -/
def Popped.taken (q : Popped) : List Ty := q.this.toList ++ q.args

/-- The arguments that a call of `m` takes from a stack, if it holds enough. -/
def taken (m : Callee) (stack : List Ty) : List Ty := (stack.take m.params.length).reverse

/-- The `this` that a call of `m` takes from a stack, if it holds enough. -/
def receiver (m : Callee) (stack : List Ty) : Option Ty :=
  if m.takesThis then stack[m.params.length]? else none

theorem popped_split (q : Popped) :
    q.taken.reverse ++ q.rest = q.args.reverse ++ (q.this.toList.reverse ++ q.rest)
  -- proved in the file

theorem pop_args {m : Callee} {stack : List Ty} {q : Popped} (h : q ∈ pop m stack) :
    taken m stack = q.args
  -- proved in the file

theorem pop_this {m : Callee} {stack : List Ty} {q : Popped} (h : q ∈ pop m stack) :
    receiver m stack = q.this
  -- proved in the file
```

#### [`Calls.ThisCorrect`](definitions.md#Codicil.Calls.ThisCorrect)

**With.** `Calls.seen`, `Calls.Pointer`, `Calls.pointer`, `Calls.pointer_iff`.

**Defines.** which this pointer is correct for a signature, and which value holds a managed pointer.

**Written from.**

- §III.3.19, Correctness ([§III.3.19](by-section.md#III.3.19))
- §III.4.2, Correctness ([§III.4.2](by-section.md#III.4.2))
- §III.1.8.1.2.2, paragraph 2, item 1 ([§III.1.8.1.2.2](by-section.md#III.1.8.1.2.2))
- §I.8.2.1.1, the paragraph on the typed reference ([§I.8.2.1.1](by-section.md#I.8.2.1.1))
- Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1 ([§I.8.2.1.1](by-section.md#I.8.2.1.1))

**Depends on.** [F-001](by-finding.md#f-001), [F-270](by-finding.md#f-270), [F-272](by-finding.md#f-272).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Calls.Pushed"></a>

#### `Calls.Pushed`

**With.** `Calls.pushed`, `Calls.pushed_iff`, `Calls.after`.

**Defines.** what a call leaves on the stack.

**Written from.**

- §III.3.19, Stack Transition, and Verifiability, the sentence after the list ([§III.3.19](by-section.md#III.3.19))
- §III.4.2, Stack Transition, and Verifiability, the sentence after the list ([§III.4.2](by-section.md#III.4.2))
- §III.2.3, Description, item 2 ([§III.2.3](by-section.md#III.2.3))

**Depends on.** [F-011](by-finding.md#f-011), [F-032](by-finding.md#f-032), [F-037](by-finding.md#f-037), [F-277](by-finding.md#f-277).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `Pushed rd readonly r u`: a call of a method that returns `r` pushes `u`, or nothing. "If the call
returns a value then verification also tracks that the type of the value returned as the intermediate
type of the called method’s return type" (§III.3.19). After `readonly.`, "The verifier treats the result
of the address-of operation as a controlled-mutability managed pointer" (§III.2.3). -/
inductive Pushed (rd : Reading) : Bool → Ty → Option Ty → Prop where
  | nothing {b : Bool} : Pushed rd b .void none
  | controlled {v : Ty} : Pushed rd true (.byref v) (some (intermediateIn rd (.controlled v)))
  | value {b : Bool} {r : Ty} : r ≠ .void → (b = true → ∀ v, r ≠ .byref v) →
      Pushed rd b r (some (intermediateIn rd r))

/-- The executable form of `Pushed`. -/
def pushed (rd : Reading) (readonly : Bool) (r : Ty) : Option Ty :=
  match r, readonly with
  | .void, _ => none
  | .byref v, true => some (intermediateIn rd (.controlled v))
  | r, _ => some (intermediateIn rd r)

theorem pushed_iff (rd : Reading) (readonly : Bool) (r : Ty) (u : Option Ty) :
    Pushed rd readonly r u ↔ u = pushed rd readonly r
  -- proved in the file

/-- The successor of a call that takes `q` from the stack and pushes `u`. -/
def after (s : State Ty) (q : Popped) (u : Option Ty) : Succ Ty :=
  .fallThrough (s.withStack (u.toList ++ q.rest))
```

### Shared definitions in `Codicil/Families/Call.lean`

<a id="Codicil.Call.Bound"></a>

#### `Call.Bound`

**With.** `Call.bound`, `Call.bound_iff`, `Call.ofInterface`.

**Defines.** which calls of a virtual method shall be on argument 0 of the calling method, and which methods belong to an interface.

**Written from.**

- §III.3.19, Verifiability, the paragraph beginning "When using the call opcode to call a non-final virtual method" ([§III.3.19](by-section.md#III.3.19))
- §III.3.19, Description, special case 1, the note ([§III.3.19](by-section.md#III.3.19))
- §II.13.3, Table II.2, the row for call ([§II.13.3](by-section.md#II.13.3))

**Depends on.** [F-129](by-finding.md#f-129), [F-269](by-finding.md#f-269), [F-271](by-finding.md#f-271).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The condition on argument 0 binds a call of `m` on `a`: the method is virtual and not final, and `a`
is an object reference other than a boxed value type (finding F-269). -/
def Bound (m : Callee) (a : Ty) : Prop :=
  m.isVirtual = true ∧ m.isFinal = false ∧ Numeric.KindOf a .object ∧
    ¬ ∃ v, a = .boxed v ∧ BoxableValue v

/-- The executable form of `Bound`. -/
def bound (m : Callee) (a : Ty) : Bool :=
  m.isVirtual && !m.isFinal && decide (Numeric.kindOf a = some .object) && !Newobj.boxedValue a

theorem bound_iff (m : Callee) (a : Ty) : Bound m a ↔ bound m a = true
  -- proved in the file

/-- The method belongs to an interface. -/
def ofInterface (m : Callee) : Bool :=
  match m.owner with
  | some (.named .iface _ _) => true
  | _ => false
```

### Shared definitions in `Codicil/Families/Callvirt.lean`

<a id="Codicil.Callvirt.Compared"></a>

#### `Callvirt.Compared`

**With.** `Callvirt.compared`, `Callvirt.compared_iff`, `Callvirt.comparedWith`.

**Defines.** what is compared after constrained., and with what.

**Written from.**

- §III.2.1, Description, the three cases of thisType, and Verifiability, sentences 2-3 ([§III.2.1](by-section.md#III.2.1))
- Augments, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)”, amending §III.2.1 ([§III.2.1](by-section.md#III.2.1))
- §III.1.8.1.1, the paragraph "In the verification semantics" ([§III.1.8.1.1](by-section.md#III.1.8.1.1))
- §III.4.1, Verifiability, sentences 2-3 ([§III.4.1](by-section.md#III.4.1))

**Depends on.** [F-033](by-finding.md#f-033), [F-013](by-finding.md#f-013), [F-283](by-finding.md#f-283), [F-288](by-finding.md#f-288).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `Compared nullable owner t u`: after `constrained.` with the type `t`, for a method that belongs to
`owner`, `u` stands in the place of the type of ptr (finding F-013). For a value type to which the method
itself belongs it is the boxed form of that type. Otherwise it is what `box` gives for `t`: the boxed form
of a value type or a generic parameter, boxed `T` for `Nullable<T>`, and a reference type itself. A type
that cannot be boxed stands as it is here, and the rule does not compare it. -/
inductive Compared (nullable : Ty → Option Ty) (owner : Option Ty) : Ty → Ty → Prop where
  | itself {t : Ty} : some t = owner → HasBoxedForm t → Compared nullable owner t (.boxed t)
  | boxes {t u : Ty} : (some t = owner → ¬ HasBoxedForm t) → Boxable t → BoxedForm nullable t u →
      Compared nullable owner t u
  | none {t : Ty} : ¬ Boxable t → Compared nullable owner t t

/-- The executable form of `Compared`. -/
def compared (nullable : Ty → Option Ty) (owner : Option Ty) (t : Ty) : Ty :=
  if decide (some t = owner) && hasBoxedForm t then .boxed t
  else if boxable t then boxedForm nullable t else t

theorem compared_iff (nullable : Ty → Option Ty) (owner : Option Ty) (t u : Ty) :
    Compared nullable owner t u ↔ u = compared nullable owner t
  -- proved in the file

/-- What it is compared with: the class that the method belongs to, a value type that can be boxed in its
boxed form; or the type of `this` that the signature gives, where that is explicit. -/
def comparedWith (m : Callee) : Option Ty :=
  match m.explicitThis with
  | some t => some t
  | none => m.owner.map fun o => if boxableValue o then .boxed o else o
```

### Shared definitions in `Codicil/Method/Stored.lean`

<a id="Codicil.Method.merge_keeps_iff"></a>

#### `Method.merge_keeps_iff`

**With.** `Method.stackMerge_keeps_iff`, `Method.store_keeps_iff`.

**Defines.** the merge gives back the stored type, or the stored stack state, exactly when the arriving one is verifier-assignable-to it, slot by slot for stack states, in every program.

**Written from.**

- §III.1.8.1.3, paragraph 2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))

**Depends on.** [F-028](by-finding.md#f-028).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- The merge gives back the stored type exactly when the arriving type is
verifier-assignable-to it. "1. if S := T then U=S" (§III.1.8.1.3, paragraph 2) is one
direction; the other says that rules 2 and 3 never give the stored type back where rule 1
does not apply. It holds in every program. -/
theorem merge_keeps_iff (p : Program) (s t : Ty) : Merge p s t s ↔ Verifier p t s
  -- proved in the file

/-- The merge of two stack states gives back the stored one exactly when the arriving one
is below it, slot by slot. "If they match, then the overall merge shall be computed by
merging the states slot-by-slot" (§III.1.8.1.3, paragraph 2). -/
theorem stackMerge_keeps_iff (p : Program) (ss ts : StackState) :
    StackMerge p ss ts ss ↔ StackLE p ts ss
  -- proved in the file

/-- An arrival leaves the stored state unchanged exactly when the arriving state is below
it, slot by slot. -/
theorem store_keeps_iff (p : Program) (ss ts : StackState) :
    Store p (some ss) ts ss ↔ StackLE p ts ss
  -- proved in the file
```

<a id="Codicil.Method.merge_upper"></a>

#### `Method.merge_upper`

**With.** `Method.stackMerge_upper`, `Method.store_upper`, `Method.merge_upper_of_result`, `Method.NoManagedBase`, `Method.directBase_not_managed`, `Method.closest_not_managed`.

**Defines.** what was stored and what arrives are each verifier-assignable-to the merge of the two, for types, for stack states and for what is stored, in a program in which no class or delegate is declared to extend a managed pointer; for one merge, in any program, it is enough that the result is one of the two types or is not a managed pointer.

**Written from.**

- §III.1.8.1.3, paragraphs 1-2 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §I.8.9.9, paragraph 1 ("The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base") ([§I.8.9.9](by-section.md#I.8.9.9))

**Depends on.** [F-028](by-finding.md#f-028), [F-032](by-finding.md#f-032).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- The stored type and the arriving one are each verifier-assignable-to the merged type, in
a program in which no class or delegate is declared to extend a managed pointer. For rule 3
("let V be the closest common supertype of S and T then U=V", §III.1.8.1.3, paragraph 2)
this says that the closest common supertype is above both. -/
theorem merge_upper (hp : NoManagedBase p) {s t u : Ty} (m : Merge p s t u) :
    Verifier p s u ∧ Verifier p t u
  -- proved in the file

/-- The stored stack state and the arriving one are each below the merged one, slot by slot,
in a program in which no class or delegate is declared to extend a managed pointer. -/
theorem stackMerge_upper (hp : NoManagedBase p) {ss ts us : StackState}
    (m : StackMerge p ss ts us) : StackLE p ss us ∧ StackLE p ts us
  -- proved in the file

/-- An arrival keeps the stored state or widens it: the state stored before and the arriving
one are each below the state "stored to replace the existing stack state for the CIL
instruction" (§III.1.8.1.3), in a program in which no class or delegate is declared to
extend a managed pointer. -/
theorem store_upper (hp : NoManagedBase p) {ss ts us : StackState}
    (m : Store p (some ss) ts us) : StackLE p ss us ∧ StackLE p ts us
  -- proved in the file

/-- A merge whose result is one of the two types, or is not a managed pointer, is an upper
bound of the two, in every program. -/
theorem merge_upper_of_result {s t u : Ty} (m : Merge p s t u)
    (h : u = s ∨ u = t ∨ managed Reading.working u = false) : Verifier p s u ∧ Verifier p t u
  -- proved in the file

/-- No class or delegate is declared to extend a managed pointer. `Program` holds functions
and not checked declarations, so it does not say this. In a valid program "The graph of the
inherits-relation shall form a singly rooted tree with System.Object at the base"
(§I.8.9.9), and a managed pointer has no base class. What counts as a managed pointer is
what `managed` says under the working choices: under that of finding F-032, a
controlled-mutability managed pointer does not. -/
def NoManagedBase (p : Program) : Prop :=
  ∀ n a u, p.extendsAt n a = some u → managed Reading.working u = false

/-- No direct base class is a managed pointer, in a program that declares none. -/
theorem directBase_not_managed (hp : NoManagedBase p) {t u : Ty} (e : directBase p t = some u) :
    managed Reading.working u = false
  -- proved in the file

/-- In a program in which no class or delegate is declared to extend a managed pointer, the
closest common supertype of two object types is not a managed pointer. -/
theorem closest_not_managed (hp : NoManagedBase p) {s t u : Ty} (o : ObjectType s)
    (c : Closest p s t u) : managed Reading.working u = false
  -- proved in the file
```

<a id="Codicil.Method.managed_base_breaks_upper"></a>

#### `Method.managed_base_breaks_upper`

**With.** `Method.managed_base_only_itself`, `Method.ManagedBase.counterexample`, `Method.ManagedBase.program`.

**Defines.** refuted without the condition on the program: two different classes that are declared to extend one managed pointer and to implement no interface merge to it, and neither is verifier-assignable-to it; no valid program declares them.

**Written from.**

- §III.1.8.1.3, paragraph 2, rule 3 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §I.8.9.9, paragraph 1 ("The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base") ([§I.8.9.9](by-section.md#I.8.9.9))

**Depends on.** [F-028](by-finding.md#f-028), [F-032](by-finding.md#f-032).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- In any program, two different classes that are declared to extend one managed pointer
and to implement no interface merge to it by rule 3, and neither is verifier-assignable-to
it: the merge is not an upper bound of either. No valid program declares such classes. -/
theorem managed_base_breaks_upper {m n : Nat} {a b : Args} {z : Ty}
    (hne : Ty.named .classType m a ≠ .named .classType n b)
    (hs : p.extendsAt m a = some (.byref z)) (ht : p.extendsAt n b = some (.byref z))
    (is : p.implementsAt (.named .classType m a) = [])
    (it : p.implementsAt (.named .classType n b) = []) :
    Merge p (.named .classType m a) (.named .classType n b) (.byref z) ∧
    ¬ Verifier p (.named .classType m a) (.byref z) ∧
    ¬ Verifier p (.named .classType n b) (.byref z)
  -- proved in the file

/-- A class that is declared to extend a managed pointer and to implement no interface is
verifier-assignable-to itself only. Compatible-with on signature types relates it to the
managed pointer, by rule 3; compatible-with on location types does not (§I.8.7.2, rule 1). -/
theorem managed_base_only_itself {n : Nat} {a : Args} {z q : Ty}
    (he : p.extendsAt n a = some (.byref z)) (hi : p.implementsAt (.named .classType n a) = [])
    (h : Verifier p (.named .classType n a) q) : q = .named .classType n a
  -- proved in the file

/-- The merge need not be an upper bound in a `Program` that no declarations give: `Left`
and `Right` merge to int32&, and neither is verifier-assignable-to it. It fails for types,
for what is stored, and for a list of arrivals. -/
theorem counterexample :
    (Merge program left right pointer ∧
      ¬ Verifier program left pointer ∧ ¬ Verifier program right pointer) ∧
    (Store program (some [left]) [right] [pointer] ∧
      ¬ StackLE program [left] [pointer] ∧ ¬ StackLE program [right] [pointer]) ∧
    StoreAll program none [[left], [right]] (some [pointer])
  -- proved in the file

def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 0 => none
    | 3 => some (.named .classType 2 .nil)
    | 5 | 6 => some pointer
    | _ => some (.named .classType 0 .nil)
  implementsAt _ := []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []
```

<a id="Codicil.Method.verifier_line"></a>

#### `Method.verifier_line`

**With.** `Method.verifier_directBase`, `Method.closest_upper`, `Method.firstCommon_mem`, `Method.objectType_not_managed`.

**Defines.** a type is verifier-assignable-to every type on its chain of base classes, and so to the closest common supertype of itself and another, unless that is a managed pointer.

**Written from.**

- §III.1.8.1.3, paragraph 2, rule 3 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §III.1.8.1.2.3, rules 2, 3 and 6 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Depends on.** [F-028](by-finding.md#f-028), [F-032](by-finding.md#f-032).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- A type is verifier-assignable-to every type on its chain of base classes that is not a
managed pointer. -/
theorem verifier_line {t u : Ty} {ts : List Ty} (l : Line p t ts) (hu : u ∈ ts)
    (hm : managed Reading.working u = false) : Verifier p t u
  -- proved in the file

/-- A type is verifier-assignable-to its direct base class, unless that is a managed
pointer. -/
theorem verifier_directBase {t b : Ty} (e : directBase p t = some b)
    (hb : managed Reading.working b = false) : Verifier p t b
  -- proved in the file

/-- Both types are verifier-assignable-to their closest common supertype, unless that is a
managed pointer. -/
theorem closest_upper {s t u : Ty} (c : Closest p s t u) (hm : managed Reading.working u = false) :
    Verifier p s u ∧ Verifier p t u
  -- proved in the file

theorem firstCommon_mem {xs ys : List Ty} {u : Ty} (f : FirstCommon ys xs u) :
    u ∈ xs ∧ u ∈ ys
  -- proved in the file

/-- An object type is not a managed pointer. -/
theorem objectType_not_managed {t : Ty} (h : ObjectType t) : managed Reading.working t = false
  -- proved in the file
```

<a id="Codicil.Method.merge_self"></a>

#### `Method.merge_self`

**With.** `Method.stackMerge_self`, `Method.stackLE_refl`, `Method.stackLE_trans`.

**Defines.** the merge of a type, or of a stack state, with itself changes nothing; the order on stack states is reflexive and transitive.

**Written from.**

- §III.1.8.1.3, paragraph 2, rule 1 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §III.1.8.1.2.3, rules 1 and 2 ([§III.1.8.1.2.3](by-section.md#III.1.8.1.2.3))

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- The merge of a type with itself is that type, by rule 1. -/
theorem merge_self (p : Program) (s : Ty) : Merge p s s s
  -- proved in the file

/-- The merge of a stack state with itself is that state. -/
theorem stackMerge_self (p : Program) (ss : StackState) : StackMerge p ss ss ss
  -- proved in the file

theorem stackLE_refl (p : Program) (ss : StackState) : StackLE p ss ss
  -- proved in the file

theorem stackLE_trans {xs ys zs : StackState} (a : StackLE p xs ys) (b : StackLE p ys zs) :
    StackLE p xs zs
  -- proved in the file
```

<a id="Codicil.Method.merge_int32_native"></a>

#### `Method.merge_int32_native`

**With.** `Method.store_int32_native`.

**Defines.** the merge depends on which of two states is stored: int32 and native int merge to whichever was stored first.

**Written from.**

- §III.1.8.1.3, paragraph 2, rule 1 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §I.8.7.3, rule 4 ([§I.8.7.3](by-section.md#I.8.7.3))

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- The merge depends on which of two types is stored. int32 and native int are each
verifier-assignable-to the other, so rule 1 ("if S := T then U=S") keeps whichever was
stored, in every program. -/
theorem merge_int32_native (p : Program) :
    Merge p (.integer .w32 false) (.integer .native false) (.integer .w32 false) ∧
    Merge p (.integer .native false) (.integer .w32 false) (.integer .native false) ∧
    Ty.integer .w32 false ≠ .integer .native false
  -- proved in the file

/-- So two paths that arrive at one instruction, one with an int32 on the stack and the
other with a native int, leave different stored states in the two orders. -/
theorem store_int32_native (p : Program) :
    Store p (some [.integer .w32 false]) [.integer .native false] [.integer .w32 false] ∧
    Store p (some [.integer .native false]) [.integer .w32 false] [.integer .native false] ∧
    [Ty.integer .w32 false] ≠ [.integer .native false]
  -- proved in the file
```

<a id="Codicil.Method.StoreAll"></a>

#### `Method.StoreAll`

**With.** `Method.storeAll`, `Method.storeAll_iff`.

**Defines.** what is stored at an instruction after a list of stack states has arrived there, one after another.

**Written from.**

- §III.1.8.1.3, paragraph 1 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))

**Depends on.** [F-028](by-finding.md#f-028).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- `StoreAll p old arrivals result`: with `old` stored at an instruction (or nothing), the
stack states `arrivals` arrive one after another, each is stored or merged, and `result` is
what is stored at the end. "As the verification algorithm simulates all control flow paths
it shall merge the simulated stack state with any existing stack state at the next CIL
instruction in the flow" (§III.1.8.1.3). Where one of the merges fails there is no
result. -/
inductive StoreAll (p : Program) : Option StackState → List StackState → Option StackState → Prop
  | done {old} : StoreAll p old [] old
  | arrive {old new stored rest result} : Store p old new stored →
      StoreAll p (some stored) rest result → StoreAll p old (new :: rest) result

/-- The executable form of `StoreAll`: `none` where a merge fails. -/
def storeAll : Option StackState → List StackState → Option (Option StackState)
  | old, [] => some old
  | old, new :: rest =>
    match store h test old new with
    | some stored => storeAll (some stored) rest
    | none => none

theorem storeAll_iff (old : Option StackState) (arrivals : List StackState)
    (result : Option StackState) :
    StoreAll p old arrivals result ↔ storeAll h test old arrivals = some result
  -- proved in the file
```

<a id="Codicil.Method.storeAll_upper"></a>

#### `Method.storeAll_upper`

**With.** `Method.storeAll_keeps`, `Method.storeAll_keeps_iff`.

**Defines.** in a program in which no class or delegate is declared to extend a managed pointer, every arrival is below the state stored at the end, slot by slot, and a list of arrivals ends with the state stored before it exactly when each arrival is below that state; that arrivals each below the stored state leave it as it is holds in every program.

**Written from.**

- §III.1.8.1.3, paragraphs 1-2 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))

**Depends on.** [F-028](by-finding.md#f-028), [F-032](by-finding.md#f-032).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- After a list of arrivals, what was stored before and each arriving state is below the
stored state, slot by slot, in a program in which no class or delegate is declared to
extend a managed pointer. -/
theorem storeAll_upper (hp : NoManagedBase p) {old : Option StackState}
    {arrivals : List StackState} {us : StackState} (s : StoreAll p old arrivals (some us)) :
    (∀ ss, old = some ss → StackLE p ss us) ∧ ∀ ts, ts ∈ arrivals → StackLE p ts us
  -- proved in the file

/-- Arrivals that are each below the stored state leave it unchanged, in every program. -/
theorem storeAll_keeps {arrivals : List StackState} {us : StackState}
    (h : ∀ ts, ts ∈ arrivals → StackLE p ts us) : StoreAll p (some us) arrivals (some us)
  -- proved in the file

/-- A list of arrivals ends with the state that was stored before it exactly when each
arriving state is below that state, in a program in which no class or delegate is declared
to extend a managed pointer. The condition is used from left to right only. -/
theorem storeAll_keeps_iff (hp : NoManagedBase p) (arrivals : List StackState) (us : StackState) :
    StoreAll p (some us) arrivals (some us) ↔ ∀ ts, ts ∈ arrivals → StackLE p ts us
  -- proved in the file
```

### Shared definitions in `Codicil/Method/Orders.lean`

<a id="Codicil.Method.Orders.order_decides_success"></a>

#### `Method.Orders.order_decides_success`

**With.** `Method.Orders.order_decides_success_types`, `Method.Orders.other`, `Method.Orders.apart`, `Method.Orders.below_root`, `Method.Orders.closest_other`, `Method.Orders.leastClosest_other`.

**Defines.** the order of three arrivals can decide whether the merge succeeds, under either reading of finding F-028: a class that implements an interface, a class that does not, and the interface merge to System.Object in that order, and do not merge when the interface arrives second.

**Written from.**

- §III.1.8.1.3, paragraphs 1-2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))

**Depends on.** [F-028](by-finding.md#f-028), [F-035](by-finding.md#f-035).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- The order of three arrivals can decide whether the merge succeeds. `Left`, `Other` and
`Shared` arrive in that order and `System.Object` is stored; they arrive in the order
`Left`, `Shared`, `Other` and the last merge has no result: "If the merge fails, the
verification algorithm shall fail" (§III.1.8.1.3). The program is an ordinary one: classes
that extend `System.Object`, and an interface that one of the three types implements. -/
theorem order_decides_success :
    StoreAll program none [[left], [other], [shared]] (some [root]) ∧
    ¬ ∃ result, StoreAll program none [[left], [shared], [other]] result
  -- proved in the file

/-- For types: with `Left` stored, `Other` and then `Shared` merge to `System.Object`, under
either reading of finding F-028; `Shared` and then `Other` do not merge, whatever the
closest common supertype is taken to be. The merge of `Left` with `Shared` is `Shared`, by
rule 2, and an interface is not an object type, so rule 4 applies: "Otherwise, the merge
shall fail" (§III.1.8.1.3, paragraph 2). -/
theorem order_decides_success_types :
    (Merge program left other root ∧ Merge program root shared root) ∧
    (MergeLeast program left other root ∧ MergeLeast program root shared root) ∧
    ∀ c x y, MergeBy program ObjectType c left shared x →
      ¬ MergeBy program ObjectType c x other y
  -- proved in the file

/-- A class (8) of the program of `Siblings` that extends `System.Object` and implements no
interface. `Left` (5) and `Right` (6) implement the interface `Shared` (7). -/
def other : Ty := .named .classType 8 .nil

theorem apart : ¬ Verifier program left other ∧ ¬ Verifier program other left ∧
    ¬ Verifier program shared left ∧ ¬ Verifier program shared other ∧
    ¬ Verifier program other shared
  -- proved in the file

theorem below_root : Verifier program left root ∧ Verifier program other root ∧
    Verifier program shared root
  -- proved in the file

theorem closest_other : Closest program left other root
  -- proved in the file

theorem leastClosest_other : LeastClosest program left other root
  -- proved in the file
```

<a id="Codicil.Method.Orders.order_decides_result"></a>

#### `Method.Orders.order_decides_result`

**Defines.** where both orders of three arrivals succeed, the order can decide which state is stored, and the two need not each be below the other.

**Written from.**

- §III.1.8.1.3, paragraphs 1-2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))

**Depends on.** [F-028](by-finding.md#f-028), [F-034](by-finding.md#f-034).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- Where both orders succeed, the order can decide which state is stored, and the two
stored states need not each be below the other. `Left`, `Right`, `Shared` leave
`System.Object`; `Left`, `Shared`, `Right` leave `Shared`; and `System.Object` is not
verifier-assignable-to `Shared`. These are the types of finding F-034. -/
theorem order_decides_result :
    StoreAll program none [[left], [right], [shared]] (some [root]) ∧
    StoreAll program none [[left], [shared], [right]] (some [shared]) ∧
    ¬ StackLE program [root] [shared]
  -- proved in the file
```

<a id="Codicil.Method.mergeLeast_orders_agree"></a>

#### `Method.mergeLeast_orders_agree`

**With.** `Method.least_orders_agree`.

**Defines.** under author 1's reading of finding F-028, where both orders of three arrivals succeed the two stored states are each below the other, in every program.

**Written from.**

- §III.1.8.1.3, paragraphs 1-2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))

**Depends on.** [F-028](by-finding.md#f-028).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- Under author 1's reading of finding F-028, if the two orders of three arrivals both
succeed, the two stored states are each below the other, in every program. Whether both
succeed can still depend on the order (`Orders.order_decides_success_types`). -/
theorem mergeLeast_orders_agree {as bs cs xs ys xs' ys' : StackState}
    (h1 : StackMergeLeast p as bs xs) (h2 : StackMergeLeast p xs cs ys)
    (k1 : StackMergeLeast p as cs xs') (k2 : StackMergeLeast p xs' bs ys') :
    StackLE p ys ys' ∧ StackLE p ys' ys
  -- proved in the file

/-- Take any preorder. If each of the four merges gives a least upper bound, the two orders
of three arrivals give results each below the other. -/
theorem least_orders_agree {α : Type} {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) {a b c x y x' y' : α}
    (h1 : LeastUpper le a b x) (h2 : LeastUpper le x c y)
    (k1 : LeastUpper le a c x') (k2 : LeastUpper le x' b y') : le y y' ∧ le y' y
  -- proved in the file
```

<a id="Codicil.Method.classes_orders_agree"></a>

#### `Method.classes_orders_agree`

**With.** `Method.onTree_merge`, `Method.onTree_above`, `Method.OnTree`, `Method.OnTree.isClass`, `Method.OnTree.line`, `Method.line_unique`, `Method.line_head`, `Method.line_directBase`, `Method.firstCommon_exists`, `Method.firstCommon_least`, `Method.Orders.classes_onTree`.

**Defines.** for class types whose chains of base classes end at System.Object, in a program whose declared interfaces are interface types: two always merge, and if three arrivals merge in one order they merge with the last two exchanged, to states that are each below the other; one lemma speaks of a type that is not a managed pointer (finding F-032).

**Written from.**

- §III.1.8.1.3, paragraphs 1-2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §I.8.9.9, paragraph 1 ("The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base") ([§I.8.9.9](by-section.md#I.8.9.9))
- §I.8.9.11, paragraph 1 ("Object types form a single inheritance tree; interface types do not") ([§I.8.9.11](by-section.md#I.8.9.11))

**Depends on.** [F-028](by-finding.md#f-028), [F-032](by-finding.md#f-032).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- Three arrivals whose slots hold class types on the tree, in a program whose declared
interfaces are interface types: if they merge in one order they merge with the last two
exchanged, and the two stored states are each below the other. `Orders.order_decides_success` and
`Orders.order_decides_result` show that this fails when one of the types is an interface. -/
theorem classes_orders_agree (hi : ∀ t u, u ∈ p.implementsAt t → ∃ n a, u = .named .iface n a)
    {as bs cs ys : StackState} (ha : ∀ t, t ∈ as → OnTree p t) (hb : ∀ t, t ∈ bs → OnTree p t)
    (hc : ∀ t, t ∈ cs → OnTree p t) (s : StoreAll p none [as, bs, cs] (some ys)) :
    ∃ ys', StoreAll p none [as, cs, bs] (some ys') ∧ StackLE p ys ys' ∧ StackLE p ys' ys
  -- proved in the file

/-- In a program whose declared interfaces are interface types, two class types on the tree
merge. The merged type is on the tree, both are
verifier-assignable-to it, and it is verifier-assignable-to every type on the tree that both
are verifier-assignable-to. It need not be a least upper bound among all types: finding
F-034. -/
theorem onTree_merge (hi : ∀ t u, u ∈ p.implementsAt t → ∃ n a, u = .named .iface n a)
    {s t : Ty} (hs : OnTree p s) (ht : OnTree p t) :
    (∃ u, Merge p s t u) ∧
    ∀ u, Merge p s t u → OnTree p u ∧ Verifier p s u ∧ Verifier p t u ∧
      ∀ v, OnTree p v → Verifier p s v → Verifier p t v → Verifier p u v
  -- proved in the file

/-- What a class type is verifier-assignable-to, in a program whose declared interfaces are
interface types: an interface type, or a type on its chain of base classes. -/
theorem onTree_above (hi : ∀ t u, u ∈ p.implementsAt t → ∃ n a, u = .named .iface n a)
    {t w : Ty} {ts : List Ty} (ht : OnTree p t) (l : Line p t ts) (h : Verifier p t w) :
    (∃ n a, w = .named .iface n a) ∨ w ∈ ts
  -- proved in the file

/-- `OnTree p t`: `t` is a class type whose chain of base classes consists of class types
and ends at `System.Object`. "The graph of the inherits-relation shall form a singly rooted
tree with System.Object at the base" (§I.8.9.9). -/
inductive OnTree (p : Program) : Ty → Prop
  | root : directBase p (.named .classType p.objectName .nil) = none →
      OnTree p (.named .classType p.objectName .nil)
  | step {n a b} : directBase p (.named .classType n a) = some b → OnTree p b →
      OnTree p (.named .classType n a)

theorem OnTree.isClass {t : Ty} (h : OnTree p t) : ∃ n a, t = .named .classType n a
  -- proved in the file

/-- Such a type has a chain of base classes, every type on it is such a type, and
`System.Object` is on it. -/
theorem OnTree.line {t : Ty} (h : OnTree p t) :
    ∃ ts, Line p t ts ∧ (∀ x, x ∈ ts → OnTree p x) ∧ .named .classType p.objectName .nil ∈ ts
  -- proved in the file

/-- A type has one chain of base classes at most. -/
theorem line_unique {t : Ty} {xs ys : List Ty} (a : Line p t xs) (b : Line p t ys) : xs = ys
  -- proved in the file

theorem line_head {t : Ty} {ts : List Ty} (l : Line p t ts) : t ∈ ts
  -- proved in the file

/-- The direct base class of a type on a chain is on the chain. -/
theorem line_directBase {t x u : Ty} {ts : List Ty} (l : Line p t ts) (hx : x ∈ ts)
    (e : directBase p x = some u) : u ∈ ts
  -- proved in the file

theorem firstCommon_exists {xs ys : List Ty} {x : Ty} (hx : x ∈ xs) (hy : x ∈ ys) :
    ∃ u, FirstCommon ys xs u
  -- proved in the file

/-- The first common type of two chains is verifier-assignable-to every later one that is
not a managed pointer. -/
theorem firstCommon_least {s u v : Ty} {xs ys : List Ty} (l : Line p s xs)
    (f : FirstCommon ys xs u) (hx : v ∈ xs) (hy : v ∈ ys)
    (hm : managed Reading.working v = false) : Verifier p u v
  -- proved in the file

/-- The conditions of `classes_orders_agree` hold of the classes of the program in which the
order decides, so it is the interface, and not the program, that makes the difference. -/
theorem Orders.classes_onTree :
    (∀ t u, u ∈ Siblings.program.implementsAt t → ∃ n a, u = .named .iface n a) ∧
    OnTree Siblings.program Siblings.left ∧ OnTree Siblings.program Siblings.right ∧
    OnTree Siblings.program Orders.other
  -- proved in the file
```

<a id="Codicil.Method.DeclaredClass.needed"></a>

#### `Method.DeclaredClass.needed`

**With.** `Method.DeclaredClass.program`, `Method.DeclaredClass.third`.

**Defines.** the condition on what is declared to be implemented is needed: where two classes are declared to implement a third class, the three are on the tree of classes, and the order of the last two arrivals decides which state is stored; no valid file declares that.

**Written from.**

- §III.1.8.1.3, paragraphs 1-2, rules 1-4 ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §II.22.23, paragraph 2 ("The InterfaceImpl table records the interfaces a type implements explicitly") and rule 3c, which is informative ([§II.22.23](by-section.md#II.22.23))

**Depends on.** [F-028](by-finding.md#f-028).

**Written by.** One author, joining the two drafts. The reader who reconciled the two blind authors' drafts wrote this definition to put together what the drafts state. It adds no reading of the sources: what it states is proved from the drafts. It is not the product of two independent readings.

```lean
/-- The three classes are on the tree, so `classes_orders_agree` fails here only for its
condition on what is declared to be implemented. `Left`, `Right`, `Third` leave
`System.Object`; `Left`, `Third`, `Right` leave `Third`; and `System.Object` is not
verifier-assignable-to `Third`. -/
theorem needed :
    (OnTree program left ∧ OnTree program right ∧ OnTree program third) ∧
    StoreAll program none [[left], [right], [third]] (some [root]) ∧
    StoreAll program none [[left], [third], [right]] (some [third]) ∧
    ¬ StackLE program [root] [third]
  -- proved in the file

/-- The program of `Siblings`, except that what `Left` (5) and `Right` (6) are declared to
implement is the class `Third` (7), and not an interface. No valid file declares that: "The
InterfaceImpl table records the interfaces a type implements explicitly" (§II.22.23), and
rule 3c of that table, which is informative text, says that what a row names "shall be an
interface (Flags.Interface = 1), not a Class or ValueType". -/
def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 0 => none
    | 3 => some (.named .classType 2 .nil)
    | _ => some root
  implementsAt
    | .named .classType 5 _ | .named .classType 6 _ => [third]
    | _ => []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []

/-- A class (7) that extends `System.Object`. -/
def third : Ty := .named .classType 7 .nil
```

### Shared definitions in `Codicil/Method/Flow/Definitions.lean`

<a id="Codicil.Method.Flow.CodeComplete"></a>

#### `Method.Flow.CodeComplete`

**With.** `Method.Flow.codeComplete`, `Method.Flow.codeComplete_iff`, `Method.Flow.Follows`, `Method.Flow.follows`, `Method.Flow.follows_iff`.

**Defines.** whether the instructions given fill the instruction block, one after another.

**Written from.**

- §III.1.7.1, paragraph 3, and the paragraph beginning “Instruction prefixes extend the length” ([§III.1.7.1](by-section.md#III.1.7.1))

**If it fails.** The code is invalid.

**Left out.** That no address is listed twice is a condition on the input.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- "Each instruction occupies an exact number of bytes, and until the end of the instruction
block, the next instruction begins immediately at the next byte. It is invalid for the instruction
block (as specified by the block’s length) to end without forming a complete last instruction."
(§III.1.7.1, paragraph 3.) Every address at which an instruction begins is within the block; it is
the first address or the address after another instruction; an instruction is decoded there; and it
ends further on, where another instruction begins or at the end of the block. -/
def CodeComplete (g : Given Ty) : Prop :=
  ∀ s ∈ g.code.starts, s < g.code.size ∧ (s = 0 ∨ Follows g s) ∧
    ∃ d, g.decoded s = some d ∧ s < d.next ∧ (d.next ∈ g.code.starts ∨ d.next = g.code.size)

/-- `CodeComplete`, computed. -/
def codeComplete (g : Given Ty) : Bool :=
  g.code.starts.all fun s =>
    decide (s < g.code.size) && (s == 0 || follows g s) &&
      (g.decoded s).any fun d =>
        decide (s < d.next) && (g.code.starts.contains d.next || d.next == g.code.size)

theorem codeComplete_iff (g : Given Ty) : codeComplete g = true ↔ CodeComplete g
  -- proved in the file

/-- Some instruction of the method ends where `s` begins. -/
def Follows (g : Given Ty) (s : Nat) : Prop :=
  ∃ s' ∈ g.code.starts, ∃ d, g.decoded s' = some d ∧ d.next = s

/-- `Follows`, computed. -/
def follows (g : Given Ty) (s : Nat) : Bool :=
  g.code.starts.any fun s' => (g.decoded s').any fun d => d.next == s

theorem follows_iff (g : Given Ty) (s : Nat) : follows g s = true ↔ Follows g s
  -- proved in the file
```

<a id="Codicil.Method.Flow.CatchTokensNamed"></a>

#### `Method.Flow.CatchTokensNamed`

**With.** `Method.Flow.catchTokensNamed`, `Method.Flow.catchTokensNamed_iff`.

**Defines.** whether the class token of every catch handler names a type.

**Written from.**

- §II.19.3, paragraph 1 ([§II.19.3](by-section.md#II.19.3))
- §II.25.4.6, the tables of clauses, row ClassToken ([§II.25.4.6](by-section.md#II.25.4.6))

**Depends on.** [F-307](by-finding.md#f-307).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The class token of every catch handler names a type. -/
def CatchTokensNamed (g : Given Ty) : Prop :=
  ∀ e ∈ g.table, ∀ tok, e.handler = .catch tok → ∃ t, g.typeOf tok = some t

/-- `CatchTokensNamed`, computed. -/
def catchTokensNamed (g : Given Ty) : Bool :=
  g.table.all fun e =>
    match e.handler with
    | .catch tok => (g.typeOf tok).isSome
    | _ => true

theorem catchTokensNamed_iff (g : Given Ty) :
    catchTokensNamed g = true ↔ CatchTokensNamed g
  -- proved in the file
```

<a id="Codicil.Method.Flow.CatchTypesSuit"></a>

#### `Method.Flow.CatchTypesSuit`

**With.** `Method.Flow.catchTypesSuit`, `Method.Flow.catchTypesSuit_iff`, `Method.Flow.Catchable`, `Method.Flow.catchable`, `Method.Flow.catchable_iff`.

**Defines.** whether the types that catch handlers name are object types or value types that can be boxed.

**Written from.**

- §I.12.4.2, paragraph 1 (“All exception objects are instances of some class (i.e., they can be boxed value types, but not pointers, unboxed value types, etc.).”) ([§I.12.4.2](by-section.md#I.12.4.2))
- §I.12.4.2, paragraph 2, bullet 3 ([§I.12.4.2](by-section.md#I.12.4.2))
- §I.8.9, the note after the list of explicit type definers, informative ([§I.8.9](by-section.md#I.8.9))

**Depends on.** [F-033](by-finding.md#f-033), [F-308](by-finding.md#f-308).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Every type that the class token of a catch handler names is one that it may name. A token that
names no type is another condition's. -/
def CatchTypesSuit (g : Given Ty) : Prop :=
  ∀ e ∈ g.table, ∀ tok t, e.handler = .catch tok → g.typeOf tok = some t → Catchable t

/-- `CatchTypesSuit`, computed. -/
def catchTypesSuit (g : Given Ty) : Bool :=
  g.table.all fun e =>
    match e.handler with
    | .catch tok => (g.typeOf tok).all catchable
    | _ => true

theorem catchTypesSuit_iff (g : Given Ty) : catchTypesSuit g = true ↔ CatchTypesSuit g
  -- proved in the file

/-- What the class token of a catch handler may name (F-308): an object type, or a value type that
can be boxed. -/
def Catchable (t : Ty) : Prop := ObjectType t ∨ BoxableValue t

/-- `Catchable`, computed. -/
def catchable (t : Ty) : Bool := objectType t || boxableValue t

theorem catchable_iff (t : Ty) : catchable t = true ↔ Catchable t
  -- proved in the file
```

#### [`Method.Flow.CaughtAs`](definitions.md#Codicil.Method.Flow.CaughtAs)

**With.** `Method.Flow.caughtAs`, `Method.Flow.caughtAs_iff`, `Method.Flow.EntryStack`, `Method.Flow.entryStack`, `Method.Flow.entryStack_iff`, `Method.Flow.exceptionObject`, `Method.Flow.entryTarget`, `Method.Flow.entryEntered`, `Method.Flow.enter`.

**Defines.** where the exception mechanism enters an entry, and with what stack.

**Written from.**

- §I.12.4.2, paragraph 1 (“All exception objects are instances of some class (i.e., they can be boxed value types, but not pointers, unboxed value types, etc.).”) ([§I.12.4.2](by-section.md#I.12.4.2))
- §I.12.4.2.5, “Some things to notice”, bullets 2 and 3 (“any intermediate results on the evaluation stack at the time the exception was thrown are lost”; “An exception object describing the exception is automatically created by the CLI and pushed onto the evaluation stack as the first item upon entry of a filter or catch clause.”) ([§I.12.4.2.5](by-section.md#I.12.4.2.5))
- §II.19.3, paragraph 1 ([§II.19.3](by-section.md#II.19.3))

**Depends on.** [F-033](by-finding.md#f-033), [F-314](by-finding.md#f-314), [F-315](by-finding.md#f-315), [F-316](by-finding.md#f-316).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Method.Flow.FallClassOf"></a>

#### `Method.Flow.FallClassOf`

**With.** `Method.Flow.fallClass`, `Method.Flow.fallClass_iff`, `Method.Flow.conditionalFamilies`, `Method.Flow.callFamilies`, `Method.Flow.otherTransferFamilies`.

**Defines.** the class of fall through of each family of instructions.

**Written from.**

- §I.12.4.2.8.1, paragraph 1, its three bullets, and the first two notes, informative ([§I.12.4.2.8.1](by-section.md#I.12.4.2.8.1))
- §I.12.4.1.2, paragraph 1, sentence 1 (“The CIL has three call instructions”) ([§I.12.4.1.2](by-section.md#I.12.4.1.2))

**Depends on.** [F-217](by-finding.md#f-217).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The class of fall through of a family (§I.12.4.2.8.1, paragraph 1, and its notes). A family that
is on none of the three lists is not a control-flow instruction. -/
def FallClassOf (f : Slice.Follower) : FallThroughClass → Prop
  | .switchOrConditional => f ∈ conditionalFamilies
  | .methodCall => f ∈ callFamilies
  | .otherControlFlow => f ∈ otherTransferFamilies
  | .notControlFlow =>
    f ∉ conditionalFamilies ∧ f ∉ callFamilies ∧ f ∉ otherTransferFamilies

/-- `FallClassOf`, computed. -/
def fallClass (f : Slice.Follower) : FallThroughClass :=
  if f ∈ conditionalFamilies then .switchOrConditional
  else if f ∈ callFamilies then .methodCall
  else if f ∈ otherTransferFamilies then .otherControlFlow
  else .notControlFlow

theorem fallClass_iff (f : Slice.Follower) (c : FallThroughClass) :
    fallClass f = c ↔ FallClassOf f c
  -- proved in the file

/-- "I1 is a switch or conditional branch." The families of the slice that are. -/
def conditionalFamilies : List Slice.Follower :=
  [ .brfalse, .brtrue, .beq, .bge, .bgeUn, .bgt, .bgtUn, .ble, .bleUn, .blt, .bltUn, .bneUn
  , .switch ]

/-- "I1 is a method call instruction." The families of the slice that are: call and callvirt
(§I.12.4.1.2, "The CIL has three call instructions"; the third, calli, is not in the slice). -/
def callFamilies : List Slice.Follower := [.call, .callvirt]

/-- The other control-flow instructions of the slice, which do not fall through: "only
unconditional branches, ret, jmp, leave(.s), endfinally, endfault, endfilter, throw, and rethrow do
not" (§I.12.4.2.8.1, the second note; F-217). -/
def otherTransferFamilies : List Slice.Follower :=
  [.br, .ret, .leave, .throw, .rethrow, .endfilter, .endfinally]
```

<a id="Codicil.Method.Flow.FallsIntoTryEmpty"></a>

#### `Method.Flow.FallsIntoTryEmpty`

**With.** `Method.Flow.fallsIntoTryEmpty`, `Method.Flow.fallsIntoTryEmpty_iff`.

**Defines.** where control falls through into a protected block, the stack is empty.

**Written from.**

- §I.12.4.2.8.1, the paragraph “Entry to protected blocks can be accomplished by fall-through, at which time the evaluation stack shall be empty.” ([§I.12.4.2.8.1](by-section.md#I.12.4.2.8.1))

**Depends on.** [F-071](by-finding.md#f-071).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Where control falls through from `pc` to `next` into a protected block, the stack that it takes
there is empty (§I.12.4.2.8.1). Whether control falls through is read from the flow. -/
def FallsIntoTryEmpty (t : Table Nat) (pc next : Nat) (after : Flow Ty X) : Prop :=
  ∀ f, after.next = some f → FallThroughEntryStackEmpty t pc next f.state.stack.isEmpty

/-- `FallsIntoTryEmpty`, computed. -/
def fallsIntoTryEmpty (t : Table Nat) (pc next : Nat) (after : Flow Ty X) : Bool :=
  after.next.all fun f => fallThroughEntryStackEmpty t pc next f.state.stack.isEmpty

theorem fallsIntoTryEmpty_iff (t : Table Nat) (pc next : Nat) (after : Flow Ty X) :
    fallsIntoTryEmpty t pc next after = true ↔ FallsIntoTryEmpty t pc next after
  -- proved in the file
```

<a id="Codicil.Method.Flow.Completes"></a>

#### `Method.Flow.Completes`

**With.** `Method.Flow.completes`, `Method.Flow.completes_iff`.

**Defines.** whether an instruction is where a finally or fault handler returns control to the exception mechanism.

**Written from.**

- §II.19.5, the sentence after the grammar ([§II.19.5](by-section.md#II.19.5))
- §II.19.6, the sentence after the grammar ([§II.19.6](by-section.md#II.19.6))
- §I.12.4.2.7, paragraph 6, bullet 1 (an entry with a filter may lie within a finally handler) ([§I.12.4.2.7](by-section.md#I.12.4.2.7))
- §I.12.4.2.8.2.6, source, rule 1, and the second note, informative ([§I.12.4.2.8.2.6](by-section.md#I.12.4.2.8.2.6))

**Depends on.** [F-066](by-finding.md#f-066), [F-075](by-finding.md#f-075), [F-079](by-finding.md#f-079).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The instruction at `pc` is where a finally or fault handler returns control to the exception
mechanism, the input `completes` of `HandlerEndsNormally` (F-079). Three things hold of it:

* the innermost block of the table that encloses it is the handler of a finally or fault entry.
  That is `EndfinallySource`, the rule for the place of an endfinally. A block is innermost if it
  encloses the address and lies within every block that does (`InnermostEnclosing`, F-075), so an
  instruction in a filter, a protected block or another handler nested in the handler does not end
  it;
* it has no successor in the flow that its rule gives;
* it is not throw or rethrow, which leave the handler by an exception. -/
def Completes (t : Table Nat) (pc : Nat) (i : Decoded) (after : Flow Ty X) : Prop :=
  EndfinallySource t pc ∧ after.next = none ∧ after.jumps = [] ∧
    i.name ≠ .throw ∧ i.name ≠ .rethrow

/-- `Completes`, computed. -/
def completes (t : Table Nat) (pc : Nat) (i : Decoded) (after : Flow Ty X) : Bool :=
  endfinallySource t pc && after.next.isNone && after.jumps.isEmpty && i.name != .throw
    && i.name != .rethrow

theorem completes_iff (t : Table Nat) (pc : Nat) (i : Decoded) (after : Flow Ty X) :
    completes t pc i after = true ↔ Completes t pc i after
  -- proved in the file
```

<a id="Codicil.Method.Flow.EndsPath"></a>

#### `Method.Flow.EndsPath`

**With.** `Method.Flow.endsPath`, `Method.Flow.endsPath_iff`, `Method.Flow.endFamilies`.

**Defines.** whether an instruction without a successor is one at which a path may end.

**Written from.**

- §I.12.4, restriction 6 (“Control is not permitted to simply “fall through” the end of a method. All paths shall terminate with one of these instructions: ret, throw, jmp, or (tail. followed by call, calli, or callvirt).”) ([§I.12.4](by-section.md#I.12.4))
- §III.3.34, Description, paragraph 2, last sentence ([§III.3.34](by-section.md#III.3.34))
- §III.3.35, Description, paragraph 2, sentence 2 ([§III.3.35](by-section.md#III.3.35))

**Depends on.** [F-222](by-finding.md#f-222), [F-312](by-finding.md#f-312), [F-306](by-finding.md#f-306).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- An instruction from which control goes to no instruction of the method is one at which a path
may end. -/
def EndsPath (i : Decoded) (after : Flow Ty X) : Prop :=
  after.next = none → after.jumps = [] → i.name ∈ endFamilies ∨ Slice.Prefix.tail ∈ i.prefixes

/-- `EndsPath`, computed. -/
def endsPath (i : Decoded) (after : Flow Ty X) : Bool :=
  after.next.isSome || !after.jumps.isEmpty || endFamilies.contains i.name
    || i.prefixes.contains .tail

theorem endsPath_iff (i : Decoded) (after : Flow Ty X) :
    endsPath i after = true ↔ EndsPath i after
  -- proved in the file

/-- The families at which a path may end: ret and throw, by restriction 6 of §I.12.4; rethrow
(F-222); endfilter and endfinally (F-312). The restriction also names jmp, which is not in the
slice, and a call after tail., which `EndsPath` has. -/
def endFamilies : List Slice.Follower := [.ret, .throw, .rethrow, .endfilter, .endfinally]
```

<a id="Codicil.Method.Flow.ExceptionArrival"></a>

#### `Method.Flow.ExceptionArrival`

**With.** `Method.Flow.exceptionArrivals`, `Method.Flow.mem_exceptionArrivals`, `Method.Flow.WithinFilter`, `Method.Flow.withinFilter`, `Method.Flow.withinFilter_iff`.

**Defines.** the arrivals that the exception mechanism makes from an instruction of a protected block.

**Written from.**

- §III.1.8.1.1, the paragraph beginning “Verification simulates” ([§III.1.8.1.1](by-section.md#III.1.8.1.1))
- §II.19, paragraph 1, sentences 3 and 4 ([§II.19](by-section.md#II.19))
- §I.12.4.2.5, paragraph 2 (“the CLI searches the array for the first protected block”) and its three bullets ([§I.12.4.2.5](by-section.md#I.12.4.2.5))
- §III.3.34, Description, the last sentence ([§III.3.34](by-section.md#III.3.34))

**Depends on.** [F-313](by-finding.md#f-313), [F-320](by-finding.md#f-320), [F-317](by-finding.md#f-317).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- An arrival that the exception mechanism makes from the instruction at `pc` (F-313): the
instruction is not within a filter, and the arrival is at the filter or handler of an entry whose
protected block encloses `pc`, with the frame before the instruction entered with the stack of that
entry. -/
def ExceptionArrival (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (before : Frame Ty X)
    (a : Arrival Ty X) : Prop :=
  ¬ WithinFilter g.table pc ∧
    ∃ e ∈ g.table, Within pc e.tryRegion ∧
      ∃ s, EntryStack g p e s ∧ a = (entryTarget e, enter k (entryEntered e) before s)

/-- The arrivals of `ExceptionArrival`, one for each entry, in the order of the table. -/
def exceptionArrivals (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (before : Frame Ty X) :
    List (Arrival Ty X) :=
  if withinFilter g.table pc then []
  else
    g.table.filterMap fun e =>
      if Within pc e.tryRegion then
        (entryStack g p e).map fun s => (entryTarget e, enter k (entryEntered e) before s)
      else none

theorem mem_exceptionArrivals (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat)
    (before : Frame Ty X) (a : Arrival Ty X) :
    a ∈ exceptionArrivals g k p pc before ↔ ExceptionArrival g k p pc before a
  -- proved in the file

/-- Address `a` is within a filter of the table. -/
def WithinFilter (t : Table Nat) (a : Nat) : Prop :=
  ∃ b ∈ t.blocks, b.IsFilter ∧ Encloses b a

/-- `WithinFilter`, computed. -/
def withinFilter (t : Table Nat) (a : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsFilter ∧ Encloses b a)

theorem withinFilter_iff (t : Table Nat) (a : Nat) :
    withinFilter t a = true ↔ WithinFilter t a
  -- proved in the file
```

<a id="Codicil.Method.Flow.FilteredArrival"></a>

#### `Method.Flow.FilteredArrival`

**With.** `Method.Flow.filteredArrivals`, `Method.Flow.mem_filteredArrivals`.

**Defines.** the arrival at a filtered handler from the endfilter of its filter.

**Written from.**

- §III.3.34, Description, the list of the two values ([§III.3.34](by-section.md#III.3.34))
- §I.12.4.2.7, paragraph 2, bullet 3 ([§I.12.4.2.7](by-section.md#I.12.4.2.7))

**Depends on.** [F-317](by-finding.md#f-317), [F-315](by-finding.md#f-315), [F-319](by-finding.md#f-319).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- An arrival at a filtered handler from the endfilter at `pc` (F-317): the instruction is
endfilter, and the arrival is at the handler of a filtered entry whose filter encloses `pc`, with the
frame before the endfilter entered with the exception object. -/
def FilteredArrival (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (a : Arrival Ty X) : Prop :=
  i.name = .endfilter ∧
    ∃ e ∈ g.table, e.hasFilter = true ∧ Within pc e.filterRegion ∧
      a = (e.handlerStart, enter k .filteredHandler before [exceptionObject p])

/-- The arrivals of `FilteredArrival`, in the order of the table. -/
def filteredArrivals (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) : List (Arrival Ty X) :=
  if i.name = .endfilter then
    g.table.filterMap fun e =>
      if e.hasFilter = true ∧ Within pc e.filterRegion then
        some (e.handlerStart, enter k .filteredHandler before [exceptionObject p])
      else none
  else []

theorem mem_filteredArrivals (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (a : Arrival Ty X) :
    a ∈ filteredArrivals g k p pc i before ↔ FilteredArrival g k p pc i before a
  -- proved in the file
```

<a id="Codicil.Method.Flow.FinallyArrival"></a>

#### `Method.Flow.FinallyArrival`

**With.** `Method.Flow.finallyArrivals`, `Method.Flow.mem_finallyArrivals`.

**Defines.** the arrivals at the finally handlers whose protected blocks a leave exits.

**Written from.**

- §I.12.4.2.6, bullet 2 ([§I.12.4.2.6](by-section.md#I.12.4.2.6))
- §III.3.46, Description, paragraph 2, last sentence ([§III.3.46](by-section.md#III.3.46))
- §III.3.35, Description, paragraph 2, sentence 3 ([§III.3.35](by-section.md#III.3.35))

**Depends on.** [F-318](by-finding.md#f-318), [F-316](by-finding.md#f-316).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- An arrival at a finally handler from the leave at `pc` (F-318): the instruction is leave, and the
arrival is at the handler of a finally entry whose protected block encloses `pc` and not the target,
with the frame that the leave gives that target, entered with an empty stack. -/
def FinallyArrival (g : Given Ty) (k : Carry X) (pc : Nat) (i : Decoded) (after : Flow Ty X)
    (a : Arrival Ty X) : Prop :=
  i.name = .leave ∧
    ∃ j ∈ after.jumps, ∃ e ∈ g.table, e.handler = .finally ∧ Within pc e.tryRegion ∧
      ¬ Within j.1 e.tryRegion ∧ a = (e.handlerStart, enter k .finallyHandler j.2 [])

/-- The arrivals of `FinallyArrival`, in the order of the table. -/
def finallyArrivals (g : Given Ty) (k : Carry X) (pc : Nat) (i : Decoded) (after : Flow Ty X) :
    List (Arrival Ty X) :=
  if i.name = .leave then
    after.jumps.flatMap fun j =>
      g.table.filterMap fun e =>
        if e.handler = .finally ∧ Within pc e.tryRegion ∧ ¬ Within j.1 e.tryRegion then
          some (e.handlerStart, enter k .finallyHandler j.2 [])
        else none
  else []

theorem mem_finallyArrivals (g : Given Ty) (k : Carry X) (pc : Nat) (i : Decoded)
    (after : Flow Ty X) (a : Arrival Ty X) :
    a ∈ finallyArrivals g k pc i after ↔ FinallyArrival g k pc i after a
  -- proved in the file
```

<a id="Codicil.Method.Flow.ArrivesFrom"></a>

#### `Method.Flow.ArrivesFrom`

**With.** `Method.Flow.arrivalsFrom`, `Method.Flow.mem_arrivalsFrom`.

**Defines.** all the arrivals that an instruction causes.

**Written from.**

- §III.1.8.1.1, the paragraph beginning “With the exception of the unconditional branch instructions” ([§III.1.8.1.1](by-section.md#III.1.8.1.1))
- §III.1.8.1.1, the paragraph beginning “The verification algorithm shall simulate all possible control flow paths” (“ensure that a valid stack state exists for every reachable CIL instruction”) ([§III.1.8.1.1](by-section.md#III.1.8.1.1))

**Depends on.** [F-217](by-finding.md#f-217), [F-277](by-finding.md#f-277), [F-318](by-finding.md#f-318).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- An arrival that the instruction at `pc` causes: on falling through, at the address after it; at a
target of its flow; or through the exception mechanism, in one of the three ways above. -/
def ArrivesFrom (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (after : Flow Ty X) (a : Arrival Ty X) : Prop :=
  (∃ f, after.next = some f ∧ a = (i.next, f)) ∨ a ∈ after.jumps ∨
    ExceptionArrival g k p pc before a ∨ FilteredArrival g k p pc i before a ∨
    FinallyArrival g k pc i after a

/-- The arrivals of `ArrivesFrom`: the fall through first, then the targets, then those through the
exception mechanism. -/
def arrivalsFrom (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (after : Flow Ty X) : List (Arrival Ty X) :=
  (match after.next with
    | some f => [(i.next, f)]
    | none => []) ++
  after.jumps ++ exceptionArrivals g k p pc before ++ filteredArrivals g k p pc i before ++
    finallyArrivals g k pc i after

theorem mem_arrivalsFrom (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (after : Flow Ty X) (a : Arrival Ty X) :
    a ∈ arrivalsFrom g k p pc i before after ↔ ArrivesFrom g k p pc i before after a
  -- proved in the file
```

<a id="Codicil.Method.Flow.EmptyAfterTransfer"></a>

#### `Method.Flow.EmptyAfterTransfer`

**With.** `Method.Flow.emptyAfterTransfer`, `Method.Flow.emptyAfterTransfer_iff`, `Method.Flow.AfterTransfer`, `Method.Flow.afterTransfer`, `Method.Flow.afterTransfer_iff`, `Method.Flow.restrictedFamilies`, `Method.Flow.BeginsHandler`, `Method.Flow.beginsHandler`, `Method.Flow.beginsHandler_iff`, `Method.Flow.EarlierBranch`, `Method.Flow.earlierBranch`, `Method.Flow.earlierBranch_iff`.

**Defines.** whether a stack may arrive at an instruction that follows an unconditional control transfer instruction.

**Written from.**

- §I.12.4, restriction 5 (“the stack shall normally be empty at the instruction following an unconditional control transfer instruction (br, br.s, ret, jmp, throw, endfilter, endfault, or endfinally). The stack shall be non-empty at such an instruction only if at some earlier location within the method there has been a forward branch to that instruction.”) ([§I.12.4](by-section.md#I.12.4))
- §III.1.7.5, the note, informative ([§III.1.7.5](by-section.md#III.1.7.5))
- Augments, Backward branch constraints, “Backward branch constraints”, amending §III.1.7.5 ([§III.1.7.5](by-section.md#III.1.7.5))

**Depends on.** [F-014](by-finding.md#f-014), [F-219](by-finding.md#f-219), [F-322](by-finding.md#f-322), [F-323](by-finding.md#f-323), [F-306](by-finding.md#f-306).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Restriction 5 of §I.12.4 (F-219), for control that arrives at `a` with `stack`: the stack is
empty where the instruction follows an unconditional control transfer instruction, unless an earlier
instruction names it as a target, or it is the first of a filter or a handler. -/
def EmptyAfterTransfer (g : Given Ty) (a : Nat) (stack : List Ty) : Prop :=
  AfterTransfer g a → stack = [] ∨ BeginsHandler g.table a ∨ EarlierBranch g a

/-- `EmptyAfterTransfer`, computed. -/
def emptyAfterTransfer (g : Given Ty) (a : Nat) (stack : List Ty) : Bool :=
  !afterTransfer g a || stack.isEmpty || beginsHandler g.table a || earlierBranch g a

theorem emptyAfterTransfer_iff (g : Given Ty) (a : Nat) (stack : List Ty) :
    emptyAfterTransfer g a stack = true ↔ EmptyAfterTransfer g a stack
  -- proved in the file

/-- The instruction at `a` follows one of those: some instruction of the method that is one of them
ends where `a` begins. -/
def AfterTransfer (g : Given Ty) (a : Nat) : Prop :=
  ∃ s ∈ g.code.starts, ∃ d, g.decoded s = some d ∧ d.next = a ∧ d.name ∈ restrictedFamilies

/-- `AfterTransfer`, computed. -/
def afterTransfer (g : Given Ty) (a : Nat) : Bool :=
  g.code.starts.any fun s =>
    (g.decoded s).any fun d => d.next == a && restrictedFamilies.contains d.name

theorem afterTransfer_iff (g : Given Ty) (a : Nat) : afterTransfer g a = true ↔ AfterTransfer g a
  -- proved in the file

/-- The unconditional control transfer instructions of the restriction that are in the slice: "br,
br.s, ret, jmp, throw, endfilter, endfault, or endfinally" (§I.12.4, restriction 5; F-323). br.s is
a form of br, endfault is a further name of endfinally, and jmp is not in the slice. -/
def restrictedFamilies : List Slice.Follower := [.br, .ret, .throw, .endfilter, .endfinally]

/-- The instruction at `a` is the first of a filter or a handler (F-322). -/
def BeginsHandler (t : Table Nat) (a : Nat) : Prop :=
  ∃ b ∈ t.blocks, b.IsFilterOrHandler ∧ IsFirstInstruction a b

/-- `BeginsHandler`, computed. -/
def beginsHandler (t : Table Nat) (a : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsFilterOrHandler ∧ IsFirstInstruction a b)

theorem beginsHandler_iff (t : Table Nat) (a : Nat) :
    beginsHandler t a = true ↔ BeginsHandler t a
  -- proved in the file

/-- "at some earlier location within the method there has been a forward branch to that instruction"
(§I.12.4, restriction 5; F-323): an instruction at a lower address names `a` as a target. -/
def EarlierBranch (g : Given Ty) (a : Nat) : Prop :=
  ∃ s ∈ g.code.starts, s < a ∧ ∃ d, g.decoded s = some d ∧ a ∈ d.targets

/-- `EarlierBranch`, computed. -/
def earlierBranch (g : Given Ty) (a : Nat) : Bool :=
  g.code.starts.any fun s => decide (s < a) && (g.decoded s).any fun d => d.targets.contains a

theorem earlierBranch_iff (g : Given Ty) (a : Nat) : earlierBranch g a = true ↔ EarlierBranch g a
  -- proved in the file
```

<a id="Codicil.Method.Flow.SlotKindOf"></a>

#### `Method.Flow.SlotKindOf`

**With.** `Method.Flow.slotKind`, `Method.Flow.slotKind_iff`, `Method.Flow.SlotKind`, `Method.Flow.kindOnStack`, `Method.Flow.slotKind_intermediate`, `Method.Flow.SameKinds`, `Method.Flow.sameKinds`, `Method.Flow.sameKinds_iff`.

**Defines.** the kind of the value in a slot, and whether two stacks have the same kinds.

**Written from.**

- §I.12.3.2.1, paragraph 2, sentence 2 (“The type state of the stack (the stack depth and types of each element on the stack) at any given point in a program shall be identical for all possible control flow paths.”) ([§I.12.3.2.1](by-section.md#I.12.3.2.1))
- §I.12.3.2.1, paragraph 3 and its list ([§I.12.3.2.1](by-section.md#I.12.3.2.1))
- Augments, Transient pointers, “Transient pointers”, amending §I.12.3.2.1 ([§I.12.3.2.1](by-section.md#I.12.3.2.1))
- §I.12.4, restriction 4 (“Regardless of the control flow that allows execution to arrive there, each slot on the stack shall have the same data type at any given point within the method body.”) ([§I.12.4](by-section.md#I.12.4))
- §I.8.7, Definitions, “The intermediate type of a type T”, rules 1-3 ([§I.8.7](by-section.md#I.8.7))
- Augments, Function Pointer Type Identity, “I.8.7 Assignment compatibility”, amending §I.8.7 ([§I.8.7](by-section.md#I.8.7))
- Augments, Ref Fields, “I.8.7”, amending §I.8.7 ([§I.8.7](by-section.md#I.8.7))
- §III.1.5, paragraph 1 ([§III.1.5](by-section.md#III.1.5))
- §III.1.1, the list of basic CLI types ([§III.1.1](by-section.md#III.1.1))

**Depends on.** [F-011](by-finding.md#f-011), [F-037](by-finding.md#f-037), [F-129](by-finding.md#f-129), [F-324](by-finding.md#f-324), [F-325](by-finding.md#f-325), [F-306](by-finding.md#f-306).

**If it fails.** The code is invalid.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `SlotKindOf t k`: a value of type `t` has the kind `k` where two paths meet. It is the kind of
the intermediate type of `t`, the type that a value has on the stack (§I.8.7), as `KindOf` gives it
for the operand tables; so a `bool`, a `char` and a short integer have the kind of an int32, and
`float32` that of F. A method pointer, which has none of those six kinds as an operand (F-121), has
that of a native int here (F-325). Any other type that has none of the six is a kind of its own. -/
def SlotKindOf (t : Ty) (k : SlotKind) : Prop :=
  ∃ u, Intermediate Reading.working t u ∧
    match k with
    | .tracked k => KindOf u k ∨ (k = .nativeInt ∧ ∃ c r ps v, u = .method c r ps v)
    | .itself v => v = u ∧ (∀ k, ¬ KindOf u k) ∧ ¬ ∃ c r ps v, u = .method c r ps v

/-- `SlotKindOf`, computed. -/
def slotKind (t : Ty) : SlotKind := kindOnStack (intermediate t)

theorem slotKind_iff (t : Ty) (k : SlotKind) : SlotKindOf t k ↔ k = slotKind t
  -- proved in the file

/-- The kind of the value in a slot, for §I.12.3.2.1 and restriction 4 of §I.12.4. -/
inductive SlotKind where
  /-- One of the six types that the CLI tracks: int32, int64, native int, F, & and O. -/
  | tracked (k : Kind)
  /-- A kind of its own: that of a value of one value type, of a typed reference, or of one generic
  parameter (F-129). -/
  | itself (t : Ty)
  deriving DecidableEq

/-- The kind of a type that is its own intermediate type. -/
def kindOnStack (u : Ty) : SlotKind :=
  match kindOf u with
  | some k => .tracked k
  | none =>
    match u with
    | .method .. => .tracked .nativeInt
    | _ => .itself u

/-- The kind of a type is that of its intermediate type: two slots never differ in kind only because
one of them is written in the form of a location. -/
theorem slotKind_intermediate (t : Ty) : slotKind (intermediate t) = slotKind t
  -- proved in the file

/-- Two stacks of one depth have the same kinds, slot by slot. Of stacks of two depths it says
nothing: that is another condition. -/
def SameKinds (kept arriving : StackState) : Prop :=
  kept.length = arriving.length →
    ∀ q ∈ kept.zip arriving, ∃ k, SlotKindOf q.1 k ∧ SlotKindOf q.2 k

/-- `SameKinds`, computed. -/
def sameKinds (kept arriving : StackState) : Bool :=
  kept.length != arriving.length ||
    (kept.zip arriving).all fun q => slotKind q.1 == slotKind q.2

theorem sameKinds_iff (kept arriving : StackState) :
    sameKinds kept arriving = true ↔ SameKinds kept arriving
  -- proved in the file
```

### Shared definitions in `Codicil/Method/Marks.lean`

#### [`Method.Marks.Tracked`](definitions.md#Codicil.Method.Marks.Tracked)

**With.** `Method.Marks.Mark`, `Method.Marks.Mark.neutral`, `Method.Marks.markAt`.

**Defines.** what is kept along the paths of a method: whether a constructor is owed, and of each item of the stack whether it is the result of ldarg 0 and whether it is an uninitialized this.

**Written from.**

- §III.1.8.1.4, paragraph 2, sentence 1 (“An object constructor shall not return unless a constructor for the base class or a different construct for the object’s class has been called on the newly constructed object.”; “construct” is so printed) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.1.8.1.4, paragraph 2, sentence 3 (“No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.”) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.3.19, Verifiability, the paragraph beginning “When using the call opcode to call a non-final virtual method” (“verification checks that the instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0.”) ([§III.3.19](by-section.md#III.3.19))

**Depends on.** [F-104](by-finding.md#f-104), [F-108](by-finding.md#f-108), [F-110](by-finding.md#f-110), [F-210](by-finding.md#f-210), [F-309](by-finding.md#f-309), [F-340](by-finding.md#f-340), [F-336](by-finding.md#f-336).

**Left out.** Where a managed pointer came from is not kept (F-340), and so nothing is kept of where a pointer that is returned points (F-210).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

<a id="Codicil.Method.Marks.AtEntry"></a>

#### `Method.Marks.AtEntry`

**With.** `Method.Marks.atEntry`, `Method.Marks.atEntry_iff`, `Method.Marks.OwesAtStart`, `Method.Marks.owesAtStart`, `Method.Marks.owesAtStart_iff`.

**Defines.** the component at the first instruction of a method.

**Written from.**

- §III.1.8.1.4, paragraph 2, sentence 1 (“An object constructor shall not return unless a constructor for the base class or a different construct for the object’s class has been called on the newly constructed object.”; “construct” is so printed) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.1.8.1.1, paragraph 1, sentence 3 ([§III.1.8.1.1](by-section.md#III.1.8.1.1))

**Depends on.** [F-212](by-finding.md#f-212), [F-329](by-finding.md#f-329).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `AtEntry d r`: `r` is the component at the first instruction. It has no marks: "The initial stack
state is empty" (§III.1.8.1.1). -/
def AtEntry (d : Declared) (r : Tracked) : Prop :=
  (r.owed = true ↔ OwesAtStart d) ∧ r.stack = []

/-- `AtEntry`, computed. -/
def atEntry (d : Declared) : Tracked := { owed := owesAtStart d, stack := [] }

theorem atEntry_iff (d : Declared) (r : Tracked) : AtEntry d r ↔ r = atEntry d
  -- proved in the file

/-- A constructor is owed at the start: the method is "an object constructor" (§III.1.8.1.4), an
instance constructor of a type that is not a value type (F-329). System.Object is not told apart
(F-212). -/
def OwesAtStart (d : Declared) : Prop :=
  d.instanceConstructor = true ∧ d.declaredByValueType = false

/-- `OwesAtStart`, computed. -/
def owesAtStart (d : Declared) : Bool := d.instanceConstructor && !d.declaredByValueType

theorem owesAtStart_iff (d : Declared) : owesAtStart d = true ↔ OwesAtStart d
  -- proved in the file
```

<a id="Codicil.Method.Marks.Constructs"></a>

#### `Method.Marks.Constructs`

**With.** `Method.Marks.constructs`, `Method.Marks.constructs_iff`, `Method.Marks.CallsConstructor`, `Method.Marks.callsConstructor`, `Method.Marks.callsConstructor_iff`.

**Defines.** whether an instruction is a call of a constructor on this that counts.

**Written from.**

- §III.1.8.1.4, paragraph 2, sentence 1 (“An object constructor shall not return unless a constructor for the base class or a different construct for the object’s class has been called on the newly constructed object.”; “construct” is so printed) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.3.19, Verifiability, the paragraph beginning “The call instruction can also be used” (“to call an object’s base class constructor, or to initialize a value type location by calling an appropriate constructor, both of which are treated as special cases by verification”) ([§III.3.19](by-section.md#III.3.19))
- §III.3.19, Description, special case 1 ([§III.3.19](by-section.md#III.3.19))

**Depends on.** [F-279](by-finding.md#f-279), [F-290](by-finding.md#f-290), [F-332](by-finding.md#f-332), [F-333](by-finding.md#f-333), [F-334](by-finding.md#f-334).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The instruction constructs `this`: it calls a constructor whose call can count "on the newly
constructed object" (§III.1.8.1.4). The `this` pointer of the call, the lowest of the items that it
takes, is the result of `ldarg 0` on every path (F-333). That a constructor is owed is not asked:
where none is, no mark is `raw`, so that there is nothing to end (`afterInstruction_guard` in
`Codicil/Method/Marks/Laws.lean`). -/
def Constructs (i : Seen) (t : Tracked) : Prop :=
  CallsConstructor i ∧ 1 ≤ i.taken ∧ (markAt t (i.taken - 1)).direct = true

/-- `Constructs`, computed. -/
def constructs (i : Seen) (t : Tracked) : Bool :=
  callsConstructor i && decide (1 ≤ i.taken) && (markAt t (i.taken - 1)).direct

theorem constructs_iff (i : Seen) (t : Tracked) : constructs i t = true ↔ Constructs i t
  -- proved in the file

/-- The instruction calls a constructor whose call can count: it is `call`, and the method that it
names is a constructor of the base class, or a constructor of the own class other than the method
itself (F-332, F-279). -/
def CallsConstructor (i : Seen) : Prop :=
  i.decoded.name = .call ∧ ∃ m, i.operand = .method m ∧
    (m.standing = .constructorOfBase ∨ m.standing = .constructorOfOwn false)

/-- `CallsConstructor`, computed. -/
def callsConstructor (i : Seen) : Bool :=
  i.decoded.name == .call &&
    match i.operand with
    | .method m =>
      match m.standing with
      | .constructorOfBase => true
      | .constructorOfOwn itself => !itself
      | .other => false
    | _ => false

theorem callsConstructor_iff (i : Seen) : callsConstructor i = true ↔ CallsConstructor i
  -- proved in the file
```

<a id="Codicil.Method.Marks.AfterInstruction"></a>

#### `Method.Marks.AfterInstruction`

**With.** `Method.Marks.afterInstruction`, `Method.Marks.afterInstruction_iff`, `Method.Marks.LoadsArgument0`, `Method.Marks.loadsArgument0`, `Method.Marks.loadsArgument0_iff`, `Method.Marks.PutMark`, `Method.Marks.putMark`, `Method.Marks.putMark_iff`, `Method.Marks.LeftMarks`, `Method.Marks.leftMarks`, `Method.Marks.leftMarks_iff`, `Method.Marks.map_cleared_iff`, `Method.Marks.Mark.cleared`.

**Defines.** the component after an instruction.

**Written from.**

- §III.3.19, Verifiability, the paragraph beginning “When using the call opcode to call a non-final virtual method” (“verification checks that the instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0.”) ([§III.3.19](by-section.md#III.3.19))
- §III.3.33, Description (“The dup instruction duplicates the top element of the stack.”) ([§III.3.33](by-section.md#III.3.33))
- §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.3.38, Description, sentence 1 ([§III.3.38](by-section.md#III.3.38))
- §III.1.8.1.1, the paragraph beginning “Verification simulates” ([§III.1.8.1.1](by-section.md#III.1.8.1.1))

**Depends on.** [F-104](by-finding.md#f-104), [F-108](by-finding.md#f-108), [F-110](by-finding.md#f-110), [F-117](by-finding.md#f-117), [F-140](by-finding.md#f-140), [F-269](by-finding.md#f-269), [F-330](by-finding.md#f-330), [F-331](by-finding.md#f-331).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `AfterInstruction i t r`: `r` is the component after the instruction, where `t` is the one before
it. A constructor is owed after it if one was before and the instruction does not construct `this`.
The marks of the items that it takes are gone, those of the items that it puts are on top, and
beneath them are those of the items that it leaves. -/
def AfterInstruction (i : Seen) (t r : Tracked) : Prop :=
  (r.owed = true ↔ t.owed = true ∧ ¬ Constructs i t) ∧
  ∃ pushed left, r.stack = pushed ++ left ∧ pushed.length = i.put ∧
    (∀ m ∈ pushed, PutMark i t m) ∧ LeftMarks i t left

/-- `AfterInstruction`, computed. -/
def afterInstruction (i : Seen) (t : Tracked) : Tracked :=
  { owed := t.owed && !constructs i t
    stack := List.replicate i.put (putMark i t) ++ leftMarks i t }

theorem afterInstruction_iff (i : Seen) (t r : Tracked) :
    AfterInstruction i t r ↔ r = afterInstruction i t
  -- proved in the file

/-- The instruction is `ldarg 0`, in any of its forms and in any method (F-330). -/
def LoadsArgument0 (i : Seen) : Prop := i.decoded.name = .ldarg ∧ i.operand = .argument 0

/-- `LoadsArgument0`, computed. -/
def loadsArgument0 (i : Seen) : Bool := i.decoded.name == .ldarg && i.operand == .argument 0

theorem loadsArgument0_iff (i : Seen) : loadsArgument0 i = true ↔ LoadsArgument0 i
  -- proved in the file

/-- `PutMark i t m`: `m` is the mark of each item that the instruction puts. What `ldarg 0` pushes is
its result, and is an uninitialized `this` if a constructor is owed. What `dup` leaves has the marks of
the item that was on top (F-331). Any other result is neither. -/
def PutMark (i : Seen) (t : Tracked) (m : Mark) : Prop :=
  (LoadsArgument0 i → m.direct = true ∧ (m.raw = true ↔ t.owed = true)) ∧
  (i.decoded.name = .dup → m = markAt t 0) ∧
  (¬ LoadsArgument0 i → i.decoded.name ≠ .dup → m.direct = false ∧ m.raw = false)

/-- `PutMark`, computed. -/
def putMark (i : Seen) (t : Tracked) : Mark :=
  if loadsArgument0 i then { direct := true, raw := t.owed }
  else if i.decoded.name = .dup then markAt t 0
  else .neutral

theorem putMark_iff (i : Seen) (t : Tracked) (m : Mark) : PutMark i t m ↔ m = putMark i t
  -- proved in the file

/-- `LeftMarks i t l`: `l` are the marks of the items that the instruction leaves where they were.
They stay as they are; where the instruction constructs `this`, none of the items is an uninitialized
`this` after it. -/
def LeftMarks (i : Seen) (t : Tracked) (l : List Mark) : Prop :=
  (¬ Constructs i t → l = t.stack.drop i.taken) ∧
  (Constructs i t →
    l.map (·.direct) = (t.stack.drop i.taken).map (·.direct) ∧ ∀ m ∈ l, m.raw = false)

/-- `LeftMarks`, computed. -/
def leftMarks (i : Seen) (t : Tracked) : List Mark :=
  if constructs i t then (t.stack.drop i.taken).map Mark.cleared else t.stack.drop i.taken

theorem leftMarks_iff (i : Seen) (t : Tracked) (l : List Mark) :
    LeftMarks i t l ↔ l = leftMarks i t
  -- proved in the file

theorem map_cleared_iff (xs l : List Mark) :
    (l.map (·.direct) = xs.map (·.direct) ∧ ∀ m ∈ l, m.raw = false) ↔ l = xs.map Mark.cleared
  -- proved in the file

/-- The mark once `this` is constructed: the item is no uninitialized `this` any more, and is the
result of `ldarg 0` if it was. -/
def Mark.cleared (m : Mark) : Mark := { m with raw := false }
```

<a id="Codicil.Method.Marks.Combined"></a>

#### `Method.Marks.Combined`

**With.** `Method.Marks.combine`, `Method.Marks.combine_iff`, `Method.Marks.StacksMeet`, `Method.Marks.meetStacks`, `Method.Marks.meetStacks_iff`, `Method.Marks.Mark.Meets`, `Method.Marks.Mark.meet`, `Method.Marks.Mark.meet_iff`.

**Defines.** the component to keep where two paths meet.

**Written from.**

- §III.1.8.1.3, paragraph 1 (“it shall merge the simulated stack state with any existing stack state at the next CIL instruction in the flow”) ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §III.1.8.1.3, paragraph 2 (“If they match, then the overall merge shall be computed by merging the states slot-by-slot as follows.”) and rules 1 to 4, which are about types ([§III.1.8.1.3](by-section.md#III.1.8.1.3))
- §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.1.8.1.4, paragraph 2, sentence 3 (“No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.”) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.3.19, Verifiability, the paragraph beginning “When using the call opcode to call a non-final virtual method” (“verification checks that the instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0.”) ([§III.3.19](by-section.md#III.3.19))

**Depends on.** [F-335](by-finding.md#f-335), [F-336](by-finding.md#f-336).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `Combined kept arriving r`: `r` is the component to keep. A constructor is owed if it is owed on
either path. -/
def Combined (kept arriving r : Tracked) : Prop :=
  (r.owed = true ↔ kept.owed = true ∨ arriving.owed = true) ∧
  StacksMeet kept.stack arriving.stack r.stack

/-- `Combined`, computed. It never fails. -/
def combine (kept arriving : Tracked) : Tracked :=
  { owed := kept.owed || arriving.owed, stack := meetStacks kept.stack arriving.stack }

theorem combine_iff (kept arriving r : Tracked) :
    Combined kept arriving r ↔ r = combine kept arriving
  -- proved in the file

/-- `StacksMeet xs ys zs`: `zs` are the marks of two stacks that meet, slot by slot from the top. Two
stacks that meet have the same depth, by the clause `sameDepth` of `Codicil/Method/Flow.lean`, which
stands above the combination of the components. So that the longer list is cut to the shorter decides
nothing. -/
inductive StacksMeet : List Mark → List Mark → List Mark → Prop where
  | slot {a b m : Mark} {xs ys zs : List Mark} :
      Mark.Meets a b m → StacksMeet xs ys zs → StacksMeet (a :: xs) (b :: ys) (m :: zs)
  | keptEnds {ys : List Mark} : StacksMeet [] ys []
  | arrivingEnds {xs : List Mark} : StacksMeet xs [] []

/-- `StacksMeet`, computed. -/
def meetStacks (xs ys : List Mark) : List Mark := List.zipWith Mark.meet xs ys

theorem meetStacks_iff (xs ys zs : List Mark) : StacksMeet xs ys zs ↔ zs = meetStacks xs ys
  -- proved in the file

/-- `Mark.Meets a b m`: `m` is the mark of a slot that has the mark `a` on one path and `b` on the
other. What is guaranteed is kept if it holds on both, and what can go wrong if it holds on either
(F-335), each for the slot itself (F-336). -/
def Mark.Meets (a b m : Mark) : Prop :=
  (m.direct = true ↔ a.direct = true ∧ b.direct = true) ∧
  (m.raw = true ↔ a.raw = true ∨ b.raw = true)

/-- `Mark.Meets`, computed. -/
def Mark.meet (a b : Mark) : Mark := { direct := a.direct && b.direct, raw := a.raw || b.raw }

theorem Mark.meet_iff (a b m : Mark) : Mark.Meets a b m ↔ m = Mark.meet a b
  -- proved in the file
```

<a id="Codicil.Method.Marks.IntoHandler"></a>

#### `Method.Marks.IntoHandler`

**With.** `Method.Marks.intoHandler`, `Method.Marks.intoHandler_iff`, `Method.Marks.EntryMarks`, `Method.Marks.entryMarks`, `Method.Marks.entryMarks_iff`.

**Defines.** the component with which a filter or a handler is entered.

**Written from.**

- §III.1.8.1.4, the note, informative (“If the constructor generates an exception the this pointer in the corresponding catch block is still uninitialized.”) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §I.12.4.2.5, “Some things to notice”, bullets 2 and 3 (“any intermediate results on the evaluation stack at the time the exception was thrown are lost”; “An exception object describing the exception is automatically created by the CLI and pushed onto the evaluation stack as the first item upon entry of a filter or catch clause.”) ([§I.12.4.2.5](by-section.md#I.12.4.2.5))

**Depends on.** [F-313](by-finding.md#f-313), [F-315](by-finding.md#f-315), [F-316](by-finding.md#f-316), [F-317](by-finding.md#f-317), [F-318](by-finding.md#f-318), [F-337](by-finding.md#f-337), [F-338](by-finding.md#f-338).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- `IntoHandler what t r`: `r` is the component with which `what` is entered from a frame whose
component is `t`. A constructor is owed exactly if it is owed there (F-337, F-338). -/
def IntoHandler (what : Entered) (t r : Tracked) : Prop :=
  (r.owed = true ↔ t.owed = true) ∧ EntryMarks what r.stack

/-- `IntoHandler`, computed. -/
def intoHandler (what : Entered) (entering : Tracked) : Tracked :=
  { owed := entering.owed, stack := entryMarks what }

theorem intoHandler_iff (what : Entered) (t r : Tracked) :
    IntoHandler what t r ↔ r = intoHandler what t
  -- proved in the file

/-- `EntryMarks what l`: `l` are the marks of the stack with which `what` is entered. The stack is that
of the judgment on control flow: one item, the exception object, for a catch handler, a filter and a
filtered handler (F-315), and none for a finally and a fault handler (F-316). The exception object is
neither the result of `ldarg 0` nor an uninitialized `this`. -/
def EntryMarks (what : Entered) (l : List Mark) : Prop :=
  (what = .catchHandler ∨ what = .filter ∨ what = .filteredHandler → l = [.neutral]) ∧
  (what = .finallyHandler ∨ what = .faultHandler → l = [])

/-- `EntryMarks`, computed. -/
def entryMarks : Entered → List Mark
  | .catchHandler | .filter | .filteredHandler => [.neutral]
  | .finallyHandler | .faultHandler => []

theorem entryMarks_iff (what : Entered) (l : List Mark) :
    EntryMarks what l ↔ l = entryMarks what
  -- proved in the file
```

<a id="Codicil.Method.Marks.ReceiverIsArgument0"></a>

#### `Method.Marks.ReceiverIsArgument0`

**With.** `Method.Marks.receiverIsArgument0`, `Method.Marks.receiverIsArgument0_iff`, `Method.Marks.CallsOnInstance`, `Method.Marks.callsOnInstance`, `Method.Marks.callsOnInstance_iff`.

**Defines.** whether the this pointer of a call is the result of ldarg 0.

**Written from.**

- §III.3.19, Verifiability, the paragraph beginning “When using the call opcode to call a non-final virtual method” (“verification checks that the instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0.”) ([§III.3.19](by-section.md#III.3.19))
- §III.3.19, Description, special case 1 ([§III.3.19](by-section.md#III.3.19))

**Depends on.** [F-269](by-finding.md#f-269), [F-330](by-finding.md#f-330), [F-331](by-finding.md#f-331), [F-335](by-finding.md#f-335).

**Left out.** Which calls need it is a condition of the rule of call (F-269).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The `this` pointer of the call "is the result of ldarg.s 0, ldarg 0 or ldarg.0" (§III.3.19), on every
path. -/
def ReceiverIsArgument0 (i : Seen) (t : Tracked) : Prop :=
  CallsOnInstance i ∧ (markAt t (i.taken - 1)).direct = true

/-- `ReceiverIsArgument0`, computed: for the field `receiverIsArgument0`. -/
def receiverIsArgument0 (i : Seen) (t : Tracked) : Bool :=
  callsOnInstance i && (markAt t (i.taken - 1)).direct

theorem receiverIsArgument0_iff (i : Seen) (t : Tracked) :
    receiverIsArgument0 i t = true ↔ ReceiverIsArgument0 i t
  -- proved in the file

/-- The instruction is `call` or `callvirt`, the method that it names is called on an instance, and it
takes at least one item. The `this` pointer is then the lowest of the items that it takes: it is pushed
first (§III.3.19, Description, special case 1). -/
def CallsOnInstance (i : Seen) : Prop :=
  (i.decoded.name = .call ∨ i.decoded.name = .callvirt) ∧
    (∃ m, i.operand = .method m ∧ m.hasThis = true) ∧ 1 ≤ i.taken

/-- `CallsOnInstance`, computed. -/
def callsOnInstance (i : Seen) : Bool :=
  (i.decoded.name == .call || i.decoded.name == .callvirt) &&
    (match i.operand with
      | .method m => m.hasThis
      | _ => false) &&
    decide (1 ≤ i.taken)

theorem callsOnInstance_iff (i : Seen) : callsOnInstance i = true ↔ CallsOnInstance i
  -- proved in the file
```

<a id="Codicil.Method.Marks.ArgumentIsUninitThis"></a>

#### `Method.Marks.ArgumentIsUninitThis`

**With.** `Method.Marks.argumentIsUninitThis`, `Method.Marks.argumentIsUninitThis_iff`, `Method.Marks.IsArgument`, `Method.Marks.argumentCount`, `Method.Marks.argumentCount_iff`, `Method.Marks.ReceiverIsUninitThis`, `Method.Marks.receiverIsUninitThis`, `Method.Marks.receiverIsUninitThis_iff`, `Method.Marks.itemIsUninitThis`, `Method.Marks.argument0IsUninitThis`, `Method.Marks.constructorPending`.

**Defines.** which operands of an instruction are an uninitialized this, whether argument 0 is one, and whether a constructor is owed.

**Written from.**

- §III.1.8.1.4, paragraph 2, sentence 1 (“An object constructor shall not return unless a constructor for the base class or a different construct for the object’s class has been called on the newly constructed object.”; “construct” is so printed) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.1.8.1.4, paragraph 2, sentence 2 (“The verification algorithm shall treat the this pointer as uninitialized unless the base class constructor has been called.”) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.1.8.1.4, paragraph 2, sentence 3 (“No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.”) ([§III.1.8.1.4](by-section.md#III.1.8.1.4))
- §III.3.19, Description, special case 1, and the paragraph beginning “call pops the this pointer, if any” ([§III.3.19](by-section.md#III.3.19))
- §III.4.21, Description (“It then calls the constructor with the given arguments along with the newly created instance.”) ([§III.4.21](by-section.md#III.4.21))

**Depends on.** [F-104](by-finding.md#f-104), [F-108](by-finding.md#f-108), [F-332](by-finding.md#f-332), [F-336](by-finding.md#f-336).

**Left out.** What may be done with an uninitialized this is a condition of the rule of each instruction.

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- Some explicit argument of the call or the `newobj` is an uninitialized `this` on some path. -/
def ArgumentIsUninitThis (i : Seen) (t : Tracked) : Prop :=
  ∃ n, IsArgument i n ∧ (markAt t n).raw = true

/-- `ArgumentIsUninitThis`, computed: for the field `argumentIsUninitThis`. -/
def argumentIsUninitThis (i : Seen) (t : Tracked) : Bool :=
  (List.range (argumentCount i)).any fun n => (markAt t n).raw

theorem argumentIsUninitThis_iff (i : Seen) (t : Tracked) :
    argumentIsUninitThis i t = true ↔ ArgumentIsUninitThis i t
  -- proved in the file

/-- The item `n` places below the top is an explicit argument of the call or the `newobj`. For a call on
an instance these are the items above the `this` pointer; for a call of another method, and for
`newobj`, which makes its own `this`, they are all the items that it takes. -/
def IsArgument (i : Seen) (n : Nat) : Prop :=
  (i.decoded.name = .newobj ∧ n < i.taken) ∨
    ((i.decoded.name = .call ∨ i.decoded.name = .callvirt) ∧ ∃ m, i.operand = .method m ∧
      ((m.hasThis = true ∧ n + 1 < i.taken) ∨ (m.hasThis = false ∧ n < i.taken)))

/-- How many explicit arguments there are: `IsArgument`, computed. -/
def argumentCount (i : Seen) : Nat :=
  if i.decoded.name = .newobj then i.taken
  else if i.decoded.name = .call ∨ i.decoded.name = .callvirt then
    match i.operand with
    | .method m => if m.hasThis then i.taken - 1 else i.taken
    | _ => 0
  else 0

theorem argumentCount_iff (i : Seen) (n : Nat) : n < argumentCount i ↔ IsArgument i n
  -- proved in the file

/-- The `this` pointer of the call is an uninitialized `this` on some path. -/
def ReceiverIsUninitThis (i : Seen) (t : Tracked) : Prop :=
  CallsOnInstance i ∧ (markAt t (i.taken - 1)).raw = true

/-- `ReceiverIsUninitThis`, computed: for the field `receiverIsUninitThis`. -/
def receiverIsUninitThis (i : Seen) (t : Tracked) : Bool :=
  callsOnInstance i && (markAt t (i.taken - 1)).raw

theorem receiverIsUninitThis_iff (i : Seen) (t : Tracked) :
    receiverIsUninitThis i t = true ↔ ReceiverIsUninitThis i t
  -- proved in the file

/-- For the fields `topIsUninitThis`, `belowIsUninitThis` and `thirdIsUninitThis`, with `n` 0, 1 and 2:
the item `n` places below the top is an uninitialized `this` on some path. A lookup. -/
def itemIsUninitThis (t : Tracked) (n : Nat) : Bool := (markAt t n).raw

/-- For the field `argument0IsUninitThis`: argument 0 is an uninitialized `this`. While a constructor is
owed on a path, argument 0 holds `this` there (F-108, F-104). A lookup. -/
def argument0IsUninitThis (t : Tracked) : Bool := t.owed

/-- For the field `constructorPending`: the method is an object constructor, and a constructor is owed
(`Tracked.owed`). The field is worded of the paths one by one. This is true wherever that is, and also
where each path alone has called a constructor and the call counts on none of them once they have met
(F-333, F-335). A lookup. -/
def constructorPending (t : Tracked) : Bool := t.owed
```

<a id="Codicil.Method.Marks.WritesArgument0"></a>

#### `Method.Marks.WritesArgument0`

**With.** `Method.Marks.writesArgument0`, `Method.Marks.writesArgument0_iff`, `Method.Marks.ChangesArgument0`, `Method.Marks.changesArgument0`, `Method.Marks.changesArgument0_iff`.

**Defines.** whether the body of a method contains a store to argument 0 or takes its address.

**Written from.**

- §III.3.19, Verifiability, the paragraph beginning “When using the call opcode to call a non-final virtual method” (“verification checks that the instance reference to the method being called is the result of ldarg.s 0, ldarg 0 or ldarg.0 and the caller’s body does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0.”) ([§III.3.19](by-section.md#III.3.19))

**Depends on.** [F-269](by-finding.md#f-269), [F-339](by-finding.md#f-339).

**Written by.** Two blind authors: each drafted the definition from the sources without seeing the other's draft, and the two drafts were reconciled.

```lean
/-- The body contains "starg.s 0, starg 0 or ldarga.s 0, ldarga 0" (§III.3.19): some instruction of the
method is one of them, whether or not a path reaches it (F-339). -/
def WritesArgument0 {Ty : Type} (b : Body Ty) : Prop :=
  ∃ pc ∈ b.given.code.starts, ∃ i, b.seen pc = some i ∧ ChangesArgument0 i

/-- `WritesArgument0`, computed: for the field `writesArgument0` of `Method`. -/
def writesArgument0 {Ty : Type} (b : Body Ty) : Bool :=
  b.given.code.starts.any fun pc => (b.seen pc).any changesArgument0

theorem writesArgument0_iff {Ty : Type} (b : Body Ty) :
    writesArgument0 b = true ↔ WritesArgument0 b
  -- proved in the file

/-- The instruction is `starg 0` or `ldarga 0`, in any of their forms. -/
def ChangesArgument0 (i : Seen) : Prop :=
  (i.decoded.name = .starg ∨ i.decoded.name = .ldarga) ∧ i.operand = .argument 0

/-- `ChangesArgument0`, computed. -/
def changesArgument0 (i : Seen) : Bool :=
  (i.decoded.name == .starg || i.decoded.name == .ldarga) && i.operand == .argument 0

theorem changesArgument0_iff (i : Seen) : changesArgument0 i = true ↔ ChangesArgument0 i
  -- proved in the file
```

## Every definition the rules use

A clause is one named condition or step of a rule, and a rule's shape gives the clauses it uses, in order, and the kind of line each stands on (`bind`, `test`, `note` or `done`). Below is every predicate, function, table and structure that a rule, a group of shared clauses or a judgment on a whole method mentions, as it is written in the library, found by following their own references. How a rule is read (when it accepts, which clauses fail, the verdict) is defined once, for every rule, in `Codicil/Tree.lean`.

### `Codicil/Exceptions/Flow.lean`

<a id="Codicil.Exceptions.FallThroughClass"></a>

```lean
/-- The classes of instruction that §I.12.4.2.8.1, paragraph 1 distinguishes. Which
class an instruction belongs to is given: "the ability of an instruction to fall
through can be determined purely by the type of the instruction" (note 1). -/
inductive FallThroughClass where
  /-- "I1 is not a control-flow instruction (i.e., the only way control flow could be
  altered by I1 would be if it threw an exception)." -/
  | notControlFlow
  /-- "I1 is a switch or conditional branch." -/
  | switchOrConditional
  /-- "I1 is a method call instruction." -/
  | methodCall
  /-- Every other control-flow instruction. Note 2 lists them: "unconditional
  branches, ret, jmp, leave(.s), endfinally, endfault, endfilter, throw, and
  rethrow". -/
  | otherControlFlow
  deriving DecidableEq, Repr
```

<a id="Codicil.Exceptions.CapableOfFallThrough"></a>

```lean
/-- "An instruction I1 is capable of fall through if one of the following is true":
it is not a control-flow instruction, a switch or conditional branch, or a method
call. A lookup; it is decidable. -/
def CapableOfFallThrough (c : FallThroughClass) : Prop := c ≠ .otherControlFlow
```

<a id="Codicil.Exceptions.noFilterOrHandlerAtMethodStart"></a>

```lean
/-- `NoFilterOrHandlerAtMethodStart`, computed. -/
def noFilterOrHandlerAtMethodStart (t : Table Tok) : Bool :=
  t.blocks.all fun b => decide (b.IsFilterOrHandler → ¬ Encloses b 0)
```

<a id="Codicil.Exceptions.noFallThroughIntoFilterOrHandler"></a>

```lean
/-- `NoFallThroughIntoFilterOrHandler`, computed. -/
def noFallThroughIntoFilterOrHandler (t : Table Tok) (src next : Nat) : Bool :=
  t.blocks.all fun b => decide (b.IsFilterOrHandler → Encloses b next → Encloses b src)
```

<a id="Codicil.Exceptions.fallThroughEntryStackEmpty"></a>

```lean
/-- `FallThroughEntryStackEmpty`, computed. -/
def fallThroughEntryStackEmpty (t : Table Tok) (src next : Nat) (stackEmpty : Bool) : Bool :=
  t.blocks.all fun b =>
    decide (b.IsProtected → Encloses b next → ¬ Encloses b src → stackEmpty = true)
```

<a id="Codicil.Exceptions.noFallThroughExit"></a>

```lean
/-- `NoFallThroughExit`, computed. -/
def noFallThroughExit (t : Table Tok) (src next : Nat) : Bool :=
  t.blocks.all fun b => decide (Encloses b src → Encloses b next)
```

<a id="Codicil.Exceptions.rethrowSource"></a>

```lean
/-- `RethrowSource`, computed. -/
def rethrowSource (t : Table Tok) (src : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsHandlerOf .catch ∧ Encloses b src)
```

<a id="Codicil.Exceptions.retSource"></a>

```lean
/-- `RetSource`, computed. -/
def retSource (t : Table Tok) (src : Nat) : Bool := !withinAnyBlock t src
```

<a id="Codicil.Exceptions.endfilterSource"></a>

```lean
/-- `EndfilterSource`, computed. -/
def endfilterSource (t : Table Tok) (src next : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsFilter ∧ Encloses b src ∧ next = b.region.stop)
```

<a id="Codicil.Exceptions.endfinallySource"></a>

```lean
/-- `EndfinallySource`, computed. -/
def endfinallySource (t : Table Tok) (src : Nat) : Bool :=
  t.blocks.any fun b =>
    innermostEnclosing t src b && decide (b.IsHandlerOf .finally ∨ b.IsHandlerOf .fault)
```

<a id="Codicil.Exceptions.branchSource"></a>

```lean
/-- `BranchSource`, computed. -/
def branchSource (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b => decide (Encloses b src → Encloses b tgt)
```

<a id="Codicil.Exceptions.branchTarget1"></a>

```lean
/-- `BranchTarget1`, computed. -/
def branchTarget1 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b =>
    decide (b.IsProtected → Encloses b tgt → ¬ IsFirstInstruction tgt b → Encloses b src)
```

<a id="Codicil.Exceptions.branchTarget2"></a>

```lean
/-- `BranchTarget2`, computed. -/
def branchTarget2 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b => decide (b.IsFilterOrHandler → Encloses b tgt → Encloses b src)
```

<a id="Codicil.Exceptions.leaveSource1"></a>

```lean
/-- `LeaveSource1`, computed. -/
def leaveSource1 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b =>
    decide ((b.IsFilter ∨ b.IsHandlerOf .fault ∨ b.IsHandlerOf .finally) →
      Encloses b src → Encloses b tgt)
```

<a id="Codicil.Exceptions.leaveOutward"></a>

```lean
/-- `LeaveOutward`, computed. -/
def leaveOutward (t : Table Tok) (b : Block Tok) (tgt : Nat) : Bool :=
  (t.blocks.any fun q => enclosingProtected b q && decide (Encloses q tgt)) ||
    (t.blocks.any fun q => disjointProtected b q && decide (IsFirstInstruction tgt q)) ||
    !withinAnyProtected t tgt
```

<a id="Codicil.Exceptions.leaveSource2"></a>

```lean
/-- `LeaveSource2`, computed. -/
def leaveSource2 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b =>
    !decide (b.IsProtected ∧ Encloses b src) || decide (Encloses b tgt) || leaveOutward t b tgt
```

<a id="Codicil.Exceptions.leaveSource3"></a>

```lean
/-- `LeaveSource3`, computed. -/
def leaveSource3 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b =>
    !decide (b.IsCatchOrFiltered ∧ Encloses b src) || decide (Encloses b tgt) ||
      decide (Within tgt b.associatedProtected) || leaveOutward t b tgt
```

<a id="Codicil.Exceptions.leaveTarget1"></a>

```lean
/-- `LeaveTarget1`, computed. -/
def leaveTarget1 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b => decide (b.IsFilterOrHandler → Encloses b tgt → Encloses b src)
```

<a id="Codicil.Exceptions.leaveTarget2"></a>

```lean
/-- `LeaveTarget2`, computed. -/
def leaveTarget2 (t : Table Tok) (src tgt : Nat) : Bool :=
  t.blocks.all fun b =>
    !decide (b.IsProtected ∧ Encloses b tgt ∧ ¬ IsFirstInstruction tgt b) ||
      decide (Encloses b src) ||
      t.blocks.any fun h => decide (AssociatedCatchOrFiltered b h ∧ Encloses h src)
```

<a id="Codicil.Exceptions.tailCallSource"></a>

```lean
/-- `TailCallSource`, computed. -/
def tailCallSource (t : Table Tok) (src : Nat) : Bool := !withinAnyBlock t src
```

<a id="Codicil.Exceptions.handlerEndsNormally"></a>

```lean
/-- `HandlerEndsNormally`, computed. -/
def handlerEndsNormally (t : Table Tok) (src : Nat) (completes isEndfinally : Bool) : Bool :=
  !completes || (isEndfinally && endfinallySource t src)
```

<a id="Codicil.Exceptions.rethrowNotInEmbeddedHandler"></a>

```lean
/-- `RethrowNotInEmbeddedHandler`, computed. -/
def rethrowNotInEmbeddedHandler (t : Table Tok) (src : Nat) : Bool :=
  t.blocks.any fun c =>
    decide (c.IsHandlerOf .catch ∧ Encloses c src) &&
      t.blocks.all fun h =>
        !(decide (h.IsHandler ∧ h.index ≠ c.index) && regionWithin h.region c.region) ||
          decide (¬ Encloses h src)
```

<a id="Codicil.Exceptions.rethrowNotInFilterWithinCatch"></a>

```lean
/-- `RethrowNotInFilterWithinCatch`, computed. -/
def rethrowNotInFilterWithinCatch (t : Table Tok) (src : Nat) : Bool :=
  t.blocks.all fun c =>
    !decide (c.IsHandlerOf .catch ∧ Encloses c src) ||
      t.blocks.all fun f =>
        !(decide f.IsFilter && regionWithin f.region c.region) || decide (¬ Encloses f src)
```

### `Codicil/Exceptions/Regions.lean`

<a id="Codicil.Exceptions.Region"></a>

```lean
/-- A region: an address and a length (§I.12.4.2.7, paragraph 1). -/
structure Region where
  start : Nat
  length : Nat
  deriving DecidableEq, Repr
```

<a id="Codicil.Exceptions.Region.stop"></a>

```lean
/-- The address immediately following the region's last instruction: the tryend
or handlerend of §I.12.4.2.7, paragraph 1. -/
def Region.stop (r : Region) : Nat := r.start + r.length
```

<a id="Codicil.Exceptions.Within"></a>

```lean
/-- Address `a` is within region `r`: from its start, inclusive, up to its end,
exclusive (F-066). A lookup; it is decidable. -/
def Within (a : Nat) (r : Region) : Prop := r.start ≤ a ∧ a < r.stop
```

<a id="Codicil.Exceptions.Overlap"></a>

```lean
/-- Two regions overlap: some address is within both (§I.12.4.2.7, paragraph 6,
bullet 2: "no addresses overlap"). -/
def Overlap (r s : Region) : Prop := ∃ a, Within a r ∧ Within a s
```

<a id="Codicil.Exceptions.overlaps"></a>

```lean
/-- `Overlap`, computed. -/
def overlaps (r s : Region) : Bool :=
  decide (0 < r.length ∧ 0 < s.length ∧ r.start < s.stop ∧ s.start < r.stop)
```

<a id="Codicil.Exceptions.Disjoint"></a>

```lean
/-- Two regions are disjoint: they do not overlap. -/
def Disjoint (r s : Region) : Prop := ¬ Overlap r s
```

<a id="Codicil.Exceptions.regionWithin"></a>

```lean
/-- `RegionWithin`, computed. An empty region is within every region. -/
def regionWithin (r s : Region) : Bool :=
  decide (r.length = 0 ∨ (s.start ≤ r.start ∧ r.stop ≤ s.stop))
```

<a id="Codicil.Exceptions.Entry.tryRegion"></a>

```lean
/-- The protected block (try block) of an entry. -/
def Entry.tryRegion (e : Entry Tok) : Region := ⟨e.tryStart, e.tryLength⟩
```

<a id="Codicil.Exceptions.Entry.handlerRegion"></a>

```lean
/-- The handler region of an entry. -/
def Entry.handlerRegion (e : Entry Tok) : Region := ⟨e.handlerStart, e.handlerLength⟩
```

<a id="Codicil.Exceptions.Entry.filterRegion"></a>

```lean
/-- The filter of an entry: from filterstart up to, not including, handlerstart
(§I.12.4.2.7, paragraph 3, sentence 2). "If there is no filterstart then the filter
is empty (hence it does not overlap with any region)" (sentence 4): it is then the
empty region at handlerstart (F-067). If filterstart does not precede handlerstart,
which the conditions on the table forbid, the region is empty too. -/
def Entry.filterRegion (e : Entry Tok) : Region :=
  match e.handler with
  | .filtered fs => ⟨fs, e.handlerStart - fs⟩
  | _ => ⟨e.handlerStart, 0⟩
```

<a id="Codicil.Exceptions.Entry.hasFilter"></a>

```lean
/-- Whether the entry has a filter (a filterstart). -/
def Entry.hasFilter (e : Entry Tok) : Bool := e.handler.filterStart?.isSome
```

<a id="Codicil.Exceptions.Entry.regions"></a>

```lean
/-- The three regions of an entry (§I.12.4.2.7, paragraph 4: "protected block,
filter, handler region"), the filter being empty when there is none. -/
def Entry.regions (e : Entry Tok) : List Region := [e.tryRegion, e.filterRegion, e.handlerRegion]
```

<a id="Codicil.Exceptions.BlockKind"></a>

```lean
/-- Which region of its entry a block is. -/
inductive BlockKind where
  | protectedBlock | filter | handler
  deriving DecidableEq, Repr
```

<a id="Codicil.Exceptions.Block"></a>

```lean
/-- An exception-handling block: the `index`-th entry of the table, and which of its
regions. -/
structure Block (Tok : Type) where
  index : Nat
  entry : Entry Tok
  kind : BlockKind
  deriving DecidableEq, Repr
```

<a id="Codicil.Exceptions.Block.region"></a>

```lean
/-- The region of a block. -/
def Block.region (b : Block Tok) : Region :=
  match b.kind with
  | .protectedBlock => b.entry.tryRegion
  | .filter => b.entry.filterRegion
  | .handler => b.entry.handlerRegion
```

<a id="Codicil.Exceptions.blocksFrom"></a>

```lean
/-- The blocks of the entries from the `i`-th on: for each entry, its protected
block, its filter if it has one, and its handler. -/
def blocksFrom : Nat → List (Entry Tok) → List (Block Tok)
  | _, [] => []
  | i, e :: es =>
    ⟨i, e, .protectedBlock⟩ ::
      ((if e.hasFilter then [⟨i, e, .filter⟩] else []) ++ ⟨i, e, .handler⟩ :: blocksFrom (i + 1) es)
```

<a id="Codicil.Exceptions.Table.blocks"></a>

```lean
/-- Every exception-handling block of a table. -/
def Table.blocks (t : Table Tok) : List (Block Tok) := blocksFrom 0 t
```

<a id="Codicil.Exceptions.Block.IsProtected"></a>

```lean
def Block.IsProtected (b : Block Tok) : Prop := b.kind = .protectedBlock
```

<a id="Codicil.Exceptions.Block.IsFilter"></a>

```lean
def Block.IsFilter (b : Block Tok) : Prop := b.kind = .filter
```

<a id="Codicil.Exceptions.Block.IsHandler"></a>

```lean
def Block.IsHandler (b : Block Tok) : Prop := b.kind = .handler
```

<a id="Codicil.Exceptions.Block.IsHandlerOf"></a>

```lean
/-- A handler region whose handler is of kind `k`. -/
def Block.IsHandlerOf (k : HandlerKind) (b : Block Tok) : Prop :=
  b.kind = .handler ∧ b.entry.handler.kind = k
```

<a id="Codicil.Exceptions.Block.IsFilterOrHandler"></a>

```lean
/-- A filter or a handler: the blocks that only the exception system may enter
(§I.12.4.2.8.1). -/
def Block.IsFilterOrHandler (b : Block Tok) : Prop := b.IsFilter ∨ b.IsHandler
```

<a id="Codicil.Exceptions.Block.IsCatchOrFiltered"></a>

```lean
/-- A catch handler or a filtered handler: the handlers of leave source rule 3. The
filter of a filtered handler is not part of it. -/
def Block.IsCatchOrFiltered (b : Block Tok) : Prop :=
  b.IsHandlerOf .catch ∨ b.IsHandlerOf .filtered
```

<a id="Codicil.Exceptions.Encloses"></a>

```lean
/-- Block `b` encloses address `a`: `a` is within the block's region
(§I.12.4.2.8.2, paragraph 2). A lookup; it is decidable. -/
def Encloses (b : Block Tok) (a : Nat) : Prop := Within a b.region
```

<a id="Codicil.Exceptions.withinAnyBlock"></a>

```lean
/-- `WithinAnyBlock`, computed. -/
def withinAnyBlock (t : Table Tok) (a : Nat) : Bool := t.blocks.any fun b => decide (Encloses b a)
```

<a id="Codicil.Exceptions.withinAnyProtected"></a>

```lean
/-- `WithinAnyProtected`, computed. -/
def withinAnyProtected (t : Table Tok) (a : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsProtected ∧ Encloses b a)
```

<a id="Codicil.Exceptions.innermostEnclosing"></a>

```lean
/-- `InnermostEnclosing`, computed. -/
def innermostEnclosing (t : Table Tok) (a : Nat) (b : Block Tok) : Bool :=
  decide (Encloses b a) &&
    t.blocks.all fun b' => !decide (Encloses b' a) || regionWithin b.region b'.region
```

<a id="Codicil.Exceptions.Block.associatedProtected"></a>

```lean
/-- The associated protected block of a handler or filter: the protected block of
its entry. As a region, so that entries that mutually protect share it (F-077). -/
def Block.associatedProtected (h : Block Tok) : Region := h.entry.tryRegion
```

<a id="Codicil.Exceptions.AssociatedCatchOrFiltered"></a>

```lean
/-- `h` is an associated catch handler or filtered handler of protected block `p`
(F-077): it is a catch or filtered handler, and the protected block of its entry is
the region of `p`. A lookup; it is decidable. -/
def AssociatedCatchOrFiltered (p h : Block Tok) : Prop :=
  h.IsCatchOrFiltered ∧ h.entry.tryRegion = p.region
```

<a id="Codicil.Exceptions.enclosingProtected"></a>

```lean
/-- `EnclosingProtected`, computed. -/
def enclosingProtected (b q : Block Tok) : Bool :=
  decide q.IsProtected && regionWithin b.region q.region
```

<a id="Codicil.Exceptions.disjointProtected"></a>

```lean
/-- `DisjointProtected`, computed. -/
def disjointProtected (b q : Block Tok) : Bool :=
  decide q.IsProtected && !overlaps b.region q.region
```

<a id="Codicil.Exceptions.IsFirstInstruction"></a>

```lean
/-- Address `a` is the first instruction of block `q`: it is the block's start
(§I.12.4.2.7, paragraph 1: "the trystart is the address of the first instruction to
be protected"). A lookup; it is decidable. -/
def IsFirstInstruction (a : Nat) (q : Block Tok) : Prop := a = q.region.start
```

### `Codicil/Exceptions/Table.lean`

<a id="Codicil.Exceptions.HandlerKind"></a>

```lean
/-- The four kinds of handler region (§I.12.4.2.7, paragraph 2, bullet 3;
§I.12.4.2, paragraph 2). A *filtered handler* is "the code that runs if the filter
evaluates to true". -/
inductive HandlerKind where
  | catch | filtered | finally | fault
  deriving DecidableEq, Repr
```

<a id="Codicil.Exceptions.Handler"></a>

```lean
/-- The handler of an entry, with the optional datum of §I.12.4.2.7, paragraph 2,
bullet 1: a catch handler has a type token, a filtered handler a filterstart, and a
finally or fault handler neither (F-063). The form makes true what §I.12.4.2.7,
paragraph 7 says the file format guarantees: "only a filtered handler (not a catch
handler, fault handler or finally handler) can have a filter". -/
inductive Handler (Tok : Type) where
  | catch (classToken : Tok)
  | filtered (filterStart : Nat)
  | finally
  | fault
  deriving DecidableEq, Repr
```

<a id="Codicil.Exceptions.Handler.kind"></a>

```lean
/-- The kind of a handler. -/
def Handler.kind {Tok : Type} : Handler Tok → HandlerKind
  | .catch _ => .catch
  | .filtered _ => .filtered
  | .finally => .finally
  | .fault => .fault
```

<a id="Codicil.Exceptions.Handler.filterStart?"></a>

```lean
/-- The filterstart of a filtered handler. -/
def Handler.filterStart? {Tok : Type} : Handler Tok → Option Nat
  | .filtered fs => some fs
  | _ => none
```

<a id="Codicil.Exceptions.Entry"></a>

```lean
/-- One exception entry (§I.12.4.2.7, paragraphs 1 and 2): its protected block,
given by trystart and trylength, its handler region, given by handlerstart and
handlerlength, and its handler with the optional datum. Its filter is not given
separately: it runs from filterstart up to handlerstart (§I.12.4.2.7, paragraph 3,
sentence 2). -/
structure Entry (Tok : Type) where
  tryStart : Nat
  tryLength : Nat
  handlerStart : Nat
  handlerLength : Nat
  handler : Handler Tok
  deriving DecidableEq, Repr
```

<a id="Codicil.Exceptions.Table"></a>

```lean
/-- A method's exception table: its entries, in order. One handler belongs to each
entry, and several entries may share a protected block (F-062). -/
abbrev Table (Tok : Type) := List (Entry Tok)
```

<a id="Codicil.Exceptions.Code"></a>

```lean
/-- What is given about the method's code: the addresses at which an instruction
begins (§III.1.7.1; §III.1.7.2: "The set of addresses composed of the first byte
of each instruction … defines the only valid instruction targets"), and the length
of the instruction block (§III.1.7.1, paragraph 1). An instruction with prefixes
begins at its first prefix (§III.1.7.1). -/
structure Code where
  starts : List Nat
  size : Nat
  deriving DecidableEq, Repr
```

### `Codicil/Exceptions/WellFormed.lean`

<a id="Codicil.Exceptions.PairwiseDisjoint"></a>

```lean
/-- The regions of the list are pairwise disjoint. -/
def PairwiseDisjoint : List Region → Prop
  | [] => True
  | r :: rs => (∀ s ∈ rs, Disjoint r s) ∧ PairwiseDisjoint rs
```

<a id="Codicil.Exceptions.pairwiseDisjoint"></a>

```lean
/-- `PairwiseDisjoint`, computed. -/
def pairwiseDisjoint : List Region → Bool
  | [] => true
  | r :: rs => (rs.all fun s => !overlaps r s) && pairwiseDisjoint rs
```

<a id="Codicil.Exceptions.Entry.regionsPresent"></a>

```lean
/-- The regions an entry has: its protected block, its filter if it has a
filterstart, and its handler region. -/
def Entry.regionsPresent (e : Entry Tok) : List Region :=
  e.tryRegion :: ((if e.hasFilter then [e.filterRegion] else []) ++ [e.handlerRegion])
```

<a id="Codicil.Exceptions.beginsOnInstruction"></a>

```lean
/-- `BeginsOnInstruction`, computed. -/
def beginsOnInstruction (c : Code) (e : Entry Tok) : Bool :=
  e.regionsPresent.all fun r => c.starts.contains r.start
```

<a id="Codicil.Exceptions.endsOnBoundary"></a>

```lean
/-- `EndsOnBoundary`, computed. -/
def endsOnBoundary (c : Code) (e : Entry Tok) : Bool :=
  e.regionsPresent.all fun r => c.starts.contains r.stop || r.stop == c.size
```

<a id="Codicil.Exceptions.NonEmpty"></a>

```lean
/-- The protected block and the handler region each contain an instruction
(F-065). A lookup; it is decidable. -/
def NonEmpty (e : Entry Tok) : Prop := 0 < e.tryLength ∧ 0 < e.handlerLength
```

<a id="Codicil.Exceptions.filterPrecedesHandler"></a>

```lean
/-- `FilterPrecedesHandler`, computed. -/
def filterPrecedesHandler (e : Entry Tok) : Bool :=
  match e.handler.filterStart? with
  | some fs => decide (fs < e.handlerStart)
  | none => true
```

<a id="Codicil.Exceptions.filterEndsWithEndfilter"></a>

```lean
/-- `FilterEndsWithEndfilter`, computed. -/
def filterEndsWithEndfilter (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) : Bool :=
  match e.handler.filterStart? with
  | some fs =>
    c.starts.any fun s => decide (fs ≤ s ∧ s < e.handlerStart) && isEndfilter s &&
      c.starts.all fun s' => !decide (fs ≤ s' ∧ s' < e.handlerStart) || decide (s' ≤ s)
  | none => true
```

<a id="Codicil.Exceptions.singleEndfilter"></a>

```lean
/-- `SingleEndfilter`, computed. -/
def singleEndfilter (c : Code) (isEndfilter : Nat → Bool) (e : Entry Tok) : Bool :=
  match e.handler.filterStart? with
  | some fs =>
    c.starts.all fun s => !(decide (fs ≤ s ∧ s < e.handlerStart) && isEndfilter s) ||
      c.starts.all fun s' => !decide (fs ≤ s' ∧ s' < e.handlerStart) || decide (s' ≤ s)
  | none => true
```

<a id="Codicil.Exceptions.nestsWithin"></a>

```lean
/-- `NestsWithin`, computed. -/
def nestsWithin (e1 e2 : Entry Tok) : Bool :=
  [e2.tryRegion, e2.handlerRegion].any fun r => e1.regions.all fun x => regionWithin x r
```

<a id="Codicil.Exceptions.Entry.IsCatchOrFiltered"></a>

```lean
/-- The handler is a catch handler or a filtered handler. A lookup; it is decidable. -/
def Entry.IsCatchOrFiltered (e : Entry Tok) : Prop :=
  e.handler.kind = .catch ∨ e.handler.kind = .filtered
```

<a id="Codicil.Exceptions.mutuallyProtect"></a>

```lean
/-- `MutuallyProtect`, computed. -/
def mutuallyProtect (e1 e2 : Entry Tok) : Bool :=
  decide (e1.tryRegion = e2.tryRegion) &&
    pairwiseDisjoint [e1.filterRegion, e1.handlerRegion, e2.filterRegion, e2.handlerRegion] &&
    decide e1.IsCatchOrFiltered && decide e2.IsCatchOrFiltered
```

<a id="Codicil.Exceptions.pairAllowed"></a>

```lean
/-- `PairAllowed`, computed. -/
def pairAllowed (e1 e2 : Entry Tok) : Bool :=
  nestsWithin e1 e2 || nestsWithin e2 e1 || pairwiseDisjoint (e1.regions ++ e2.regions) ||
    mutuallyProtect e1 e2
```

<a id="Codicil.Exceptions.pairs"></a>

```lean
/-- The pairs of a list, each pair once, the earlier element first. "Every pair of
exception entries" is read over pairs of distinct positions in the table. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs
```

<a id="Codicil.Exceptions.everyPairAllowed"></a>

```lean
/-- `EveryPairAllowed`, computed. -/
def everyPairAllowed (t : Table Tok) : Bool := (pairs t).all fun p => pairAllowed p.1 p.2
```

<a id="Codicil.Exceptions.innerTryBlocksFirst"></a>

```lean
/-- `InnerTryBlocksFirst`, computed. -/
def innerTryBlocksFirst (t : Table Tok) : Bool :=
  (pairs t).all fun p =>
    !(regionWithin p.2.tryRegion p.1.tryRegion && decide (p.2.tryRegion ≠ p.1.tryRegion))
```

<a id="Codicil.Exceptions.handlerStartsDistinct"></a>

```lean
/-- `HandlerStartsDistinct`, computed. -/
def handlerStartsDistinct (t : Table Tok) : Bool :=
  (pairs t).all fun p => p.1.handlerStart != p.2.handlerStart
```

### `Codicil/Families/Branches.lean`

<a id="Codicil.Branches.OffsetForm"></a>

```lean
/-- The two forms of a branch: the long form, with an offset of 4 bytes, and the short form,
`.s`, with one of 1 byte. -/
inductive OffsetForm where
  | long | short
  deriving DecidableEq, Repr
```

<a id="Codicil.Branches.Fits"></a>

```lean
/-- The offset is one that the form can hold: a signed integer of 4 bytes or of 1 byte
(§III.1.7.2, paragraphs 2 and 3). -/
def Fits (form : OffsetForm) (offset : Int) : Prop :=
  match form with
  | .long => -2147483648 ≤ offset ∧ offset ≤ 2147483647
  | .short => -128 ≤ offset ∧ offset ≤ 127
```

<a id="Codicil.Branches.validTarget"></a>

```lean
/-- The executable form of `ValidTarget`: the target, if it is valid. -/
def validTarget (code : Code) (next : Nat) (offset : Int) : Option Nat :=
  if 0 ≤ (next : Int) + offset ∧ ((next : Int) + offset).toNat ∈ code.starts then
    some ((next : Int) + offset).toNat
  else none
```

<a id="Codicil.Branches.validTargets"></a>

```lean
/-- The executable form of `ValidTargets`: the targets, if every one is valid. -/
def validTargets (code : Code) (next : Nat) : List Int → Option (List Nat)
  | [] => some []
  | offset :: offsets =>
    match validTarget code next offset, validTargets code next offsets with
    | some target, some targets => some (target :: targets)
    | _, _ => none
```

<a id="Codicil.Branches.Site"></a>

```lean
/-- What a branch reads about the method and about its own place in it. All of it is given. -/
structure Site (Tok : Type) where
  /-- The addresses at which the instructions of the method begin. -/
  code : Code
  /-- The method's exception table. -/
  table : Table Tok
  /-- The addresses within the sequences that create a delegate, other than the first of each:
  those of the `ldvirtftn` and the `newobj` in `dup; ldvirtftn; newobj`, and that of the `newobj`
  in `ldftn; newobj` (§III.4.21). -/
  interior : List Nat
  /-- The address of the instruction, its source. -/
  address : Nat
  /-- The address of the instruction after it. -/
  next : Nat
```

<a id="Codicil.Branches.exits"></a>

```lean
/-- Control goes to no instruction of the method that the rule can name: it leaves the method, or
goes to the exception mechanism. -/
def exits {α : Type} : Succ α := ⟨none, []⟩
```

<a id="Codicil.Branches.fallThroughOrEach"></a>

```lean
/-- Control falls through in state `s`, or goes to any of `targets` in the same state. -/
def fallThroughOrEach {α : Type} (targets : List Nat) (s : State α) : Succ α :=
  ⟨some s, targets.map fun target => (target, s)⟩
```

<a id="Codicil.Branches.kindIn"></a>

```lean
/-- The executable form of `KindIn`. -/
def kindIn (ks : List Kind) (t : Ty) : Bool :=
  match kindOf t with
  | some k => ks.contains k
  | none => false
```

<a id="Codicil.Branches.brfalseKinds"></a>

```lean
/-- The kinds that brfalse takes: "int32, int64, object reference, managed pointer, unmanaged
pointer or native int" (§III.3.17). An unmanaged pointer has the kind native int. -/
def brfalseKinds : List Kind := [.int32, .int64, .nativeInt, .object, .managed]
```

<a id="Codicil.Branches.brtrueKinds"></a>

```lean
/-- The kinds that brtrue takes, by the working choice of finding F-204. -/
def brtrueKinds : List Kind := [.int32, .nativeInt, .object]
```

<a id="Codicil.Branches.switchKinds"></a>

```lean
/-- The kinds that switch takes, by the working choice of finding F-207. -/
def switchKinds : List Kind := [.int32, .int64, .nativeInt]
```

### `Codicil/Families/Call.lean`

<a id="Codicil.Call.ofInterface"></a>

```lean
/-- The method belongs to an interface. -/
def ofInterface (m : Callee) : Bool :=
  match m.owner with
  | some (.named .iface _ _) => true
  | _ => false
```

<a id="Codicil.Call.bound"></a>

```lean
/-- The executable form of `Bound`. -/
def bound (m : Callee) (a : Ty) : Bool :=
  m.isVirtual && !m.isFinal && decide (Numeric.kindOf a = some .object) && !Newobj.boxedValue a
```

### `Codicil/Families/Callvirt.lean`

<a id="Codicil.Callvirt.compared"></a>

```lean
/-- The executable form of `Compared`. -/
def compared (nullable : Ty → Option Ty) (owner : Option Ty) (t : Ty) : Ty :=
  if decide (some t = owner) && hasBoxedForm t then .boxed t
  else if boxable t then boxedForm nullable t else t
```

<a id="Codicil.Callvirt.comparedWith"></a>

```lean
/-- What it is compared with: the class that the method belongs to, a value type that can be boxed in its
boxed form; or the type of `this` that the signature gives, where that is explicit. -/
def comparedWith (m : Callee) : Option Ty :=
  match m.explicitThis with
  | some t => some t
  | none => m.owner.map fun o => if boxableValue o then .boxed o else o
```

<a id="Codicil.Callvirt.Decided"></a>

```lean
/-- The decisions that the rule needs for the method found: those of the shared lines, and
verifier-assignable-to for what is compared after `constrained.`, if anything is. -/
structure Decided (p : Program) (rd : Reading) (nullable : Ty → Option Ty) (pre : Prefixed)
    (m : Callee) (returns : Ty) (stack : List Ty) where
  shared : Decisions p rd pre m returns stack
  subclass : ∀ (t : {t // t ∈ pre.thisType}) (u : {u // u ∈ comparedWith m}), boxable t.val = true →
    Decidable (VerifierIn p rd (compared nullable m.owner t.val) u.val)
```

### `Codicil/Families/Conv.lean`

<a id="Codicil.Conv.Form"></a>

```lean
/-- The forms the rule covers: conv.i, conv.i8, conv.u, conv.u2 and conv.u8. -/
inductive Form where
  | i | i8 | u | u2 | u8
  deriving DecidableEq, Repr
```

<a id="Codicil.Conv.destination"></a>

```lean
/-- The executable form of `Destination`. -/
def destination : Form → ConvertRow × Ty
  | .i => (.nativeInt, .integer .native false)
  | .i8 => (.int64, .integer .w64 false)
  | .u => (.nativeUnsignedInt, .integer .native true)
  | .u2 => (.short, .integer .w16 true)
  | .u8 => (.unsignedInt64, .integer .w64 true)
```

### `Codicil/Families/Initobj.lean`

<a id="Codicil.Initobj.enumeration"></a>

```lean
/-- The executable form of `Enumeration`. -/
def enumeration : Ty → Bool
  | .enumeration _ _ _ | .boolEnum _ | .charEnum _ => true
  | _ => false
```

### `Codicil/Families/Ldind.lean`

<a id="Codicil.Ldind.Form"></a>

```lean
/-- The forms of the instruction. `ldind.u8` is an alias of `ldind.i8`, with one opcode. -/
inductive Form where
  | i1 | i2 | i4 | i8 | u1 | u2 | u4 | r4 | u8 | r8 | i | ref
  deriving DecidableEq, Repr
```

<a id="Codicil.Ldind.Form.name"></a>

```lean
/-- The assembly format. -/
def Form.name : Form → String
  | .i1 => "ldind.i1" | .i2 => "ldind.i2" | .i4 => "ldind.i4" | .i8 => "ldind.i8"
  | .u1 => "ldind.u1" | .u2 => "ldind.u2" | .u4 => "ldind.u4" | .u8 => "ldind.u8"
  | .r4 => "ldind.r4" | .r8 => "ldind.r8" | .i => "ldind.i" | .ref => "ldind.ref"
```

<a id="Codicil.Ldind.Form.type"></a>

```lean
/-- The <type> in the instruction: none for `ldind.ref`, which loads an object reference. -/
def Form.type : Form → Option Ty
  | .i1 => some (.integer .w8 false)
  | .i2 => some (.integer .w16 false)
  | .i4 => some (.integer .w32 false)
  | .i8 => some (.integer .w64 false)
  | .u1 => some (.integer .w8 true)
  | .u2 => some (.integer .w16 true)
  | .u4 => some (.integer .w32 true)
  | .u8 => some (.integer .w64 true)
  | .r4 => some .f32
  | .r8 => some .f64
  | .i => some (.integer .native false)
  | .ref => none
```

<a id="Codicil.Ldind.pushed"></a>

```lean
/-- The executable form of `Pushes`. -/
def pushed (rd : Reading) (f : Form) (t : Ty) : Ty :=
  match f.type with
  | none => verificationIn rd t
  | some u => intermediateIn rd u
```

### `Codicil/Families/Ldtoken.lean`

<a id="Codicil.Ldtoken.Handles"></a>

```lean
/-- The value types of the class library that `ldtoken` pushes. -/
structure Handles where
  /-- System.RuntimeMethodHandle. -/
  method : Ty
  /-- System.RuntimeTypeHandle. -/
  type : Ty
  /-- System.RuntimeFieldHandle. -/
  field : Ty
```

<a id="Codicil.Ldtoken.handleFor"></a>

```lean
/-- The executable form of `HandleFor`. -/
def handleFor (h : Handles) : TokenKind → Option Ty
  | .methodDef | .methodRef | .methodSpec => some h.method
  | .typeDef | .typeRef | .typeSpec => some h.type
  | .fieldDef | .fieldRef => some h.field
  | .other => none
```

### `Codicil/Families/LoadsStores.lean`

<a id="Codicil.LoadsStores.controlled"></a>

```lean
/-- The executable form of `Controlled`. -/
def controlled : Ty → Bool
  | .controlled _ => true
  | _ => false
```

<a id="Codicil.LoadsStores.Decision"></a>

```lean
/-- A decision of verifier-assignable-to for the value `src` and the slot type `dst` that a
store finds, if it finds both. No other pair needs one. -/
abbrev Decision (p : Program) (rd : Reading) (src dst : Option Ty) :=
  ∀ (x : {t // t ∈ src}) (y : {t // t ∈ dst}), Decidable (VerifierIn p rd x.val y.val)
```

### `Codicil/Families/Newobj.lean`

<a id="Codicil.Newobj.Each"></a>

```lean
/-- The two lists have the same length, and `R` relates each item of the first to the item of the
second in the same place. -/
inductive Each (R : Ty → Ty → Prop) : List Ty → List Ty → Prop where
  | nil : Each R [] []
  | cons {x y : Ty} {xs ys : List Ty} : R x y → Each R xs ys → Each R (x :: xs) (y :: ys)
```

<a id="Codicil.Newobj.EachDecision"></a>

```lean
/-- A decision of `R` for each two items in the same place of two lists. -/
def EachDecision (R : Ty → Ty → Prop) : List Ty → List Ty → Type
  | x :: xs, y :: ys => Decidable (R x y) × EachDecision R xs ys
  | _, _ => Unit
```

<a id="Codicil.Newobj.decideEach"></a>

```lean
/-- `Each` decided from a decision for each two items. -/
@[instance_reducible] def decideEach {R : Ty → Ty → Prop} :
    (xs ys : List Ty) → EachDecision R xs ys → Decidable (Each R xs ys)
  | [], [], _ => isTrue .nil
  | [], _ :: _, _ => isFalse nofun
  | _ :: _, [], _ => isFalse nofun
  | _ :: xs, _ :: ys, (d, ds) =>
    match d, decideEach xs ys ds with
    | isTrue h, isTrue hs => isTrue (.cons h hs)
    | isFalse h, _ => isFalse fun | .cons a _ => h a
    | _, isFalse h => isFalse fun | .cons _ a => h a
```

<a id="Codicil.Newobj.each"></a>

```lean
/-- The executable form of `Each`, for a test that computes `R`. -/
def each (test : Ty → Ty → Bool) : List Ty → List Ty → Bool
  | [], [] => true
  | x :: xs, y :: ys => test x y && each test xs ys
  | _, _ => false
```

<a id="Codicil.Newobj.Signature"></a>

```lean
/-- A signature as delegate-assignable-to compares it: the calling convention, the types of the
parameters without `this`, and the return type. "The delegate-assignable-to relation is defined in
terms of the parameter types, ignoring the this parameter, if any, the return type and calling
convention." -/
structure Signature where
  convention : ConventionKey
  params : List Ty
  result : Ty
  deriving DecidableEq
```

<a id="Codicil.Newobj.DelegateAssignable"></a>

```lean
/-- `DelegateAssignable p rd t d`: a target method of signature `t` is delegate-assignable-to a
delegate of signature `d`. "1. The calling conventions of T and D shall match exactly, ignoring the
distinction between static and instance methods"; "2. T and D have the same number of parameters";
"3. For each parameter type U of T, …, and corresponding type V of D, U is assignable-to (§I.8.7.3)
V."; "4. The return type U of T and return type V of D, V is assignable-to U." Rules 2 and 3 are
one condition here. The directions are those printed. -/
def DelegateAssignable (p : Program) (rd : Reading) (t d : Signature) : Prop :=
  t.convention = d.convention ∧
    Each (fun x y => Holds p rd (.assign x y)) t.params d.params ∧
    Holds p rd (.assign d.result t.result)
```

<a id="Codicil.Newobj.SignatureDecision"></a>

```lean
/-- The decisions that `DelegateAssignable` needs: one of assignable-to for each two parameters, and
one for the return types. -/
abbrev SignatureDecision (p : Program) (rd : Reading) (t d : Signature) : Type :=
  EachDecision (fun x y => Holds p rd (.assign x y)) t.params d.params ×
    Decidable (Holds p rd (.assign d.result t.result))
```

<a id="Codicil.Newobj.decideDelegateAssignable"></a>

```lean
/-- `DelegateAssignable` decided from them. -/
@[instance_reducible] def decideDelegateAssignable {p : Program} {rd : Reading} {t d : Signature}
    (h : SignatureDecision p rd t d) : Decidable (DelegateAssignable p rd t d) :=
  letI := decideEach _ _ h.1
  letI := h.2
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
```

<a id="Codicil.Newobj.delegateType"></a>

```lean
/-- The executable form of `DelegateType`. -/
def delegateType : Ty → Bool
  | .named .delegate _ _ => true
  | _ => false
```

<a id="Codicil.Newobj.Function"></a>

```lean
/-- What a rule reads of the method that the token of `ldftn` or `ldvirtftn` names. All of it is
input. -/
structure Function where
  /-- The kind of the token. -/
  kind : TokenKind
  /-- The this signature, the type of argument 0; none for a static method. -/
  this : Option Ty
  isVirtual : Bool
  isFinal : Bool
  signature : Signature
  deriving DecidableEq
```

<a id="Codicil.Newobj.Sequence"></a>

```lean
/-- The instructions before `newobj`. -/
inductive Sequence where
  /-- Neither of the two sequences. -/
  | other
  /-- `dup; ldvirtftn function; newobj`. `branchInside`: a branch instruction targets the
  `ldvirtftn` or the `newobj`. -/
  | dupLdvirtftn (function : Function) (branchInside : Bool)
  /-- `ldftn function; newobj`. `branchInside`: a branch instruction targets the `newobj`.
  `targetIsArgument0`: the target is the result of ldarg.s 0, ldarg 0 or ldarg.0, and the body of
  the method does not contain starg.s 0, starg 0, ldarga.s 0 or ldarga 0. -/
  | ldftn (function : Function) (branchInside targetIsArgument0 : Bool)
```

<a id="Codicil.Newobj.Sequence.virtualFunction"></a>

```lean
/-- The function of `dup; ldvirtftn; newobj`. -/
def Sequence.virtualFunction : Sequence → Option Function
  | .dupLdvirtftn f _ => some f
  | _ => none
```

<a id="Codicil.Newobj.Sequence.directFunction"></a>

```lean
/-- The function of `ldftn; newobj`. -/
def Sequence.directFunction : Sequence → Option Function
  | .ldftn f _ _ => some f
  | _ => none
```

<a id="Codicil.Newobj.Sequence.function"></a>

```lean
/-- The function of either sequence. -/
def Sequence.function : Sequence → Option Function
  | .dupLdvirtftn f _ | .ldftn f _ _ => some f
  | .other => none
```

<a id="Codicil.Newobj.Sequence.branchInside"></a>

```lean
/-- A branch instruction targets an instruction of the sequence after its first. -/
def Sequence.branchInside : Sequence → Bool
  | .dupLdvirtftn _ b | .ldftn _ b _ => b
  | .other => false
```

<a id="Codicil.Newobj.Sequence.targetIsArgument0"></a>

```lean
/-- The target of `ldftn; newobj` is argument 0, which the method neither stores to nor takes the
address of. -/
def Sequence.targetIsArgument0 : Sequence → Bool
  | .ldftn _ _ a => a
  | _ => false
```

<a id="Codicil.Newobj.ArgumentCorrect"></a>

```lean
/-- An argument is correct for a parameter (finding F-164). -/
def ArgumentCorrect (p : Program) (rd : Reading) (a t : Ty) : Prop :=
  VerifierIn p rd a t ∨ (Numeric.kindOf a = some .nativeInt ∧ managed rd t = true)
```

<a id="Codicil.Newobj.methodPointer"></a>

```lean
/-- `t` is a method pointer. -/
def methodPointer : Ty → Bool
  | .method _ _ _ _ => true
  | _ => false
```

<a id="Codicil.Newobj.delegateParams"></a>

```lean
/-- "The instance constructor … shall take exactly two parameters, the first having type
System.Object, and the second having type System.IntPtr." (§II.14.6) -/
def delegateParams (p : Program) : List Ty := [.named .classType p.objectName .nil, Numeric.nativeInt]
```

<a id="Codicil.Newobj.parameters"></a>

```lean
/-- The parameters of the constructor. For a delegate they are fixed. -/
def parameters (p : Program) (c : Ctor) : List Ty :=
  if delegateType c.owner then delegateParams p else c.params
```

<a id="Codicil.Newobj.ArgumentsCorrect"></a>

```lean
/-- The arguments are correct: for a delegate (`delegate`), the target for its parameter, and a
method pointer or a native int for the other (finding F-168); otherwise each for its parameter. -/
def ArgumentsCorrect (p : Program) (rd : Reading) (delegate : Bool) (args params : List Ty) :
    Prop :=
  match delegate, args with
  | true, [target, function] =>
    ArgumentCorrect p rd target (.named .classType p.objectName .nil) ∧
      (methodPointer function = true ∨ Numeric.kindOf function = some .nativeInt)
  | true, _ => False
  | false, _ => Each (ArgumentCorrect p rd) args params
```

<a id="Codicil.Newobj.compared"></a>

```lean
/-- The parameters that an argument is compared with by verifier-assignable-to: for a delegate only
the first. -/
def compared (p : Program) (delegate : Bool) (params : List Ty) : List Ty :=
  if delegate then [.named .classType p.objectName .nil] else params
```

<a id="Codicil.Newobj.eachCorrect"></a>

```lean
/-- `ArgumentCorrect` for each two items, decided from verifier-assignable-to. -/
def eachCorrect {p : Program} {rd : Reading} :
    (xs ys : List Ty) → EachDecision (VerifierIn p rd) xs ys →
      EachDecision (ArgumentCorrect p rd) xs ys
  | _ :: xs, _ :: ys, (d, ds) =>
    letI := d
    (inferInstanceAs (Decidable (_ ∨ _)), eachCorrect xs ys ds)
  | [], _, _ => ()
  | _ :: _, [], _ => ()
```

<a id="Codicil.Newobj.decideArguments"></a>

```lean
/-- `ArgumentsCorrect` decided from verifier-assignable-to. -/
@[instance_reducible] def decideArguments {p : Program} {rd : Reading} :
    (delegate : Bool) → (args params : List Ty) →
      EachDecision (VerifierIn p rd) args (compared p delegate params) →
      Decidable (ArgumentsCorrect p rd delegate args params)
  | true, [_, _], _, (d, _) =>
    letI := d
    inferInstanceAs (Decidable ((_ ∨ _) ∧ (_ ∨ _)))
  | true, [], _, _ => isFalse id
  | true, [_], _, _ => isFalse id
  | true, _ :: _ :: _ :: _, _, _ => isFalse id
  | false, args, params, d => decideEach args params (eachCorrect args params d)
```

<a id="Codicil.Newobj.ArgumentsVerifiable"></a>

```lean
/-- For an object that is not a delegate, each argument is verifier-assignable-to its parameter. -/
def ArgumentsVerifiable (p : Program) (rd : Reading) (delegate : Bool) (args params : List Ty) :
    Prop :=
  match delegate with
  | true => True
  | false => Each (VerifierIn p rd) args params
```

<a id="Codicil.Newobj.decideVerifiable"></a>

```lean
/-- `ArgumentsVerifiable` decided from verifier-assignable-to. -/
@[instance_reducible] def decideVerifiable {p : Program} {rd : Reading} :
    (delegate : Bool) → (args params : List Ty) →
      EachDecision (VerifierIn p rd) args (compared p delegate params) →
      Decidable (ArgumentsVerifiable p rd delegate args params)
  | true, _, _, _ => isTrue trivial
  | false, args, params, d => decideEach args params d
```

<a id="Codicil.Newobj.TargetSuits"></a>

```lean
/-- The target suits the function: for an instance method it is verifier-assignable-to the this
signature, and for a static method it is of the null type. -/
def TargetSuits (p : Program) (rd : Reading) (this : Option Ty) (target : Ty) : Prop :=
  match this with
  | none => target = .null
  | some t => VerifierIn p rd target t
```

<a id="Codicil.Newobj.boxedValue"></a>

```lean
/-- `t` is a boxed value type. -/
def boxedValue : Ty → Bool
  | .boxed v => boxableValue v
  | _ => false
```

<a id="Codicil.Newobj.taken"></a>

```lean
/-- The arguments that `newobj` takes from a stack, in the order they were pushed. -/
def taken (p : Program) (c : Ctor) (stack : List Ty) : List Ty :=
  (stack.take (parameters p c).length).reverse
```

<a id="Codicil.Newobj.Decisions"></a>

```lean
/-- The decisions the rule needs, for a constructor, the instructions before it, the signature of
`Invoke` and a stack: verifier-assignable-to for each argument, and for the target and the this
signature of the function; and what delegate-assignable-to needs. -/
structure Decisions (p : Program) (rd : Reading) (c : Ctor) (seq : Sequence) (invoke : Signature)
    (stack : List Ty) where
  arguments : EachDecision (VerifierIn p rd) (taken p c stack)
    (compared p (delegateType c.owner) c.params)
  target : Decides p rd (verifies rd) (taken p c stack).head? (seq.function.bind Function.this)
  signature : ∀ f : {f // f ∈ seq.function}, SignatureDecision p rd f.val.signature invoke
```

<a id="Codicil.Newobj.decideTarget"></a>

```lean
/-- `TargetSuits` for the function and the target that two lookups find, decided. -/
@[instance_reducible] def decideTarget {p : Program} {rd : Reading} {o : Option Function}
    {args : List Ty} {q : Option Function} (sub : ∀ f ∈ q, f ∈ o)
    (d : Decides p rd (verifies rd) args.head? (o.bind Function.this)) :
    Decidable (∀ f ∈ q, ∀ t ∈ args.head?, TargetSuits p rd f.this t) :=
  onFound q fun ⟨f, hf⟩ => onFound args.head? fun ⟨t, ht⟩ =>
    match h : f.this with
    | none => inferInstanceAs (Decidable (t = .null))
    | some r => d ⟨t, ht⟩ ⟨r, found (sub f hf) h⟩
```

### `Codicil/Families/Numeric.lean`

<a id="Codicil.Numeric.int32"></a>

```lean
/-- int32, as a type on the stack. -/
abbrev int32 : Ty := .integer .w32 false
```

<a id="Codicil.Numeric.int64"></a>

```lean
/-- int64, as a type on the stack. -/
abbrev int64 : Ty := .integer .w64 false
```

<a id="Codicil.Numeric.nativeInt"></a>

```lean
/-- native int, as a type on the stack. -/
abbrev nativeInt : Ty := .integer .native false
```

<a id="Codicil.Numeric.KindOf"></a>

```lean
/-- `KindOf t k`: for the operand type tables, a value of type `t` is one of the type `k` "as
tracked by the CLI" (§III.1.5, paragraph 1).

* An integer type has the kind of its size: int32 for one of 1, 2 or 4 bytes, int64 for one of 8,
  native int for one of native size, signed or not. "the CLI makes no distinction between signed
  and unsigned integers on the stack" (§III.1.5). `bool` and `char` are int32: "For the purpose of
  stack operations the bool (§III.1.1.2) and char types are treated as unsigned 1-byte and 2-byte
  integers respectively" (§III.1.1.1). An enumeration has the kind of its underlying type.
* An unmanaged pointer type is a native int (finding F-122).
* `float32`, `float64` and F are F.
* A managed pointer is a &, and a controlled-mutability managed pointer is one too; a clause of
  its own rejects it, where a table admits a &.
* The null type, the boxed form of a type that has one, and the reference types are O.

No other type has a kind. Of those the stack can hold, they are the method pointers (finding
F-121), the generic parameters (finding F-129), and the user-defined value types and the typed
reference (finding F-007). -/
def KindOf (t : Ty) (k : Kind) : Prop :=
  match k with
  | .int32 =>
    ∃ v, Underlying t v ∧ (v = .boolean ∨ v = .character ∨
      ∃ u, v = .integer .w8 u ∨ v = .integer .w16 u ∨ v = .integer .w32 u)
  | .int64 => ∃ u, Underlying t (.integer .w64 u)
  | .nativeInt => (∃ u, Underlying t (.integer .native u)) ∨ ∃ v, t = .unmanaged v
  | .float => t = .f32 ∨ t = .f64 ∨ t = .floating
  | .managed => ∃ v, t = .byref v ∨ t = .controlled v
  | .object => t = .null ∨ (∃ v, t = .boxed v ∧ HasBoxedForm v) ∨ Reference t
```

<a id="Codicil.Numeric.kindOf"></a>

```lean
/-- The executable form of `KindOf`. -/
def kindOf (t : Ty) : Option Kind :=
  match t with
  | .integer .w8 _ | .integer .w16 _ | .integer .w32 _ => some .int32
  | .integer .w64 _ => some .int64
  | .integer .native _ => some .nativeInt
  | .boolean | .character | .boolEnum _ | .charEnum _ => some .int32
  | .enumeration _ .w8 _ | .enumeration _ .w16 _ | .enumeration _ .w32 _ => some .int32
  | .enumeration _ .w64 _ => some .int64
  | .enumeration _ .native _ => some .nativeInt
  | .unmanaged _ => some .nativeInt
  | .f32 | .f64 | .floating => some .float
  | .byref _ => some .managed
  | .controlled _ => some .managed
  | .null => some .object
  | .boxed v => if hasBoxedForm v then some .object else none
  | t => if reference t then some .object else none
```

<a id="Codicil.Numeric.kindsOf"></a>

```lean
/-- The executable form of `KindsOf`. -/
def kindsOf (value1 value2 : Ty) : Option (Kind × Kind) :=
  match kindOf value1, kindOf value2 with
  | some a, some b => some (a, b)
  | _, _ => none
```

<a id="Codicil.Numeric.explicitAddress"></a>

```lean
/-- The executable form of `ExplicitAddress`. -/
def explicitAddress : Ty → Bool
  | .unmanaged _ => true
  | _ => false
```

<a id="Codicil.Numeric.stackType"></a>

```lean
/-- The executable form of `StackType`. -/
def stackType : Kind → Option Ty
  | .int32 => some int32
  | .int64 => some int64
  | .nativeInt => some nativeInt
  | .float => some .floating
  | .managed => none
  | .object => none
```

<a id="Codicil.Numeric.white"></a>

```lean
/-- The executable form of `White`. -/
def white (box : NumericBox) : Option Ty :=
  if box.shaded then none else stackType box.result
```

### `Codicil/Families/Objects.lean`

<a id="Codicil.Objects.TokenKind"></a>

```lean
/-- The kind of a metadata token, as the sections of the instructions name it (§III.1.9). A
fieldref and a methodref are rows of one table (§II.22.25), and the sections tell them apart. -/
inductive TokenKind where
  | typeDef | typeRef | typeSpec
  | fieldDef | fieldRef
  | methodDef | methodRef | methodSpec
  /-- Any other table, or the heap of user strings. -/
  | other
  deriving DecidableEq, Repr
```

<a id="Codicil.Objects.TokenKind.isType"></a>

```lean
/-- "a typedef, typeref, or typespec" -/
def TokenKind.isType : TokenKind → Bool
  | .typeDef | .typeRef | .typeSpec => true
  | _ => false
```

<a id="Codicil.Objects.TokenKind.isField"></a>

```lean
/-- "a fieldref or fielddef" -/
def TokenKind.isField : TokenKind → Bool
  | .fieldDef | .fieldRef => true
  | _ => false
```

<a id="Codicil.Objects.TokenKind.isMethod"></a>

```lean
/-- "a methoddef, methodref or methodspec" -/
def TokenKind.isMethod : TokenKind → Bool
  | .methodDef | .methodRef | .methodSpec => true
  | _ => false
```

<a id="Codicil.Objects.Field"></a>

```lean
/-- What a rule reads of the field that a token names. All of it is input. -/
structure Field where
  /-- "the Class of field": the type that declares it. -/
  owner : Ty
  /-- The type of the field. -/
  type : Ty
  isStatic : Bool
  /-- Marked `literal` (§II.16.1.2): the field is a constant, and does not exist at run time. -/
  literal : Bool
  /-- Marked `initonly` (§II.16.1.2). -/
  initOnly : Bool
  /-- It holds an object reference, and another field overlaps it. -/
  overlappedObjectRef : Bool
  /-- It is accessible from the method that holds the instruction (§I.8.5.3). For family access
  the additional requirement of §I.8.5.3.2 on the item it is reached through is not included. -/
  accessible : Bool
  /-- Every field that overlaps it is accessible from that method. -/
  overlapsAccessible : Bool
  deriving DecidableEq
```

<a id="Codicil.Objects.Ctor"></a>

```lean
/-- What a rule reads of the constructor that a token names. All of it is input. -/
structure Ctor where
  /-- The type that declares it. -/
  owner : Ty
  /-- The types of its parameters, without `this`. -/
  params : List Ty
  /-- It is marked as an instance constructor (§II.10.5.1). -/
  isCtor : Bool
  /-- Its type is abstract (§II.10.1.4). -/
  isAbstract : Bool
  /-- It is accessible from the site of the instruction (§I.8.5.3). -/
  accessible : Bool
  deriving DecidableEq
```

<a id="Codicil.Objects.points"></a>

```lean
/-- The executable form of `Points`. -/
def points : Ty → Option Ty
  | .byref v | .controlled v => some v
  | _ => none
```

<a id="Codicil.Objects.address"></a>

```lean
/-- The executable form of `Address`. -/
def address (t : Ty) : Bool :=
  match Numeric.kindOf t with
  | some .nativeInt | some .managed => true
  | _ => false
```

<a id="Codicil.Objects.count"></a>

```lean
/-- The executable form of `Count`. -/
def count (t : Ty) : Bool :=
  match Numeric.kindOf t with
  | some .int32 | some .nativeInt => true
  | _ => false
```

<a id="Codicil.Objects.holder"></a>

```lean
/-- The executable form of `Holder`. -/
def holder (obj : Ty) : Ty := (points obj).getD obj
```

<a id="Codicil.Objects.ObjectSuits"></a>

```lean
/-- `obj` suits the class of the field (finding F-152): it is of the null type and the class is a
reference type; or it is a native int, of which nothing is tested; or the type it reaches is
compatible-with the class. -/
def ObjectSuits (p : Program) (rd : Reading) (obj owner : Ty) : Prop :=
  (obj = .null ∧ Reference owner) ∨ Numeric.KindOf obj .nativeInt ∨
    Holds p rd (.sig (holder obj) owner)
```

<a id="Codicil.Objects.HasField"></a>

```lean
/-- `obj` has the field (finding F-153). For an instance field the type it reaches is
verifier-assignable-to the class that declares it, which the null type is where that is a
reference type. For a static field the two types are the same: they have one verification type,
since that is how a managed pointer names what it points to. -/
def HasField (p : Program) (rd : Reading) (obj : Ty) (f : Field) : Prop :=
  if f.isStatic then
    (obj = .null ∧ Reference f.owner) ∨ verificationIn rd (holder obj) = verificationIn rd f.owner
  else VerifierIn p rd (holder obj) f.owner
```

<a id="Codicil.Objects.parameter"></a>

```lean
/-- The executable form of `Parameter`. -/
def parameter : Ty → Bool
  | .param _ => true
  | _ => false
```

<a id="Codicil.Objects.boxedForm"></a>

```lean
/-- The executable form of `BoxedForm`. -/
def boxedForm (nullable : Ty → Option Ty) (t : Ty) : Ty :=
  match nullable t with
  | some a => .boxed a
  | none => if valueType t || parameter t then .boxed t else t
```

<a id="Codicil.Objects.boxable"></a>

```lean
/-- The executable form of `Boxable`. -/
def boxable (t : Ty) : Bool := hasBoxedForm t || reference t
```

<a id="Codicil.Objects.top3"></a>

```lean
/-- The three top items, the topmost first, and the rest. -/
def top3 : List Ty → Option (Ty × Ty × Ty × List Ty)
  | c :: b :: a :: rest => some (c, b, a, rest)
  | _ => none
```

<a id="Codicil.Objects.Decides"></a>

```lean
/-- A decision of one relation for the types that two lookups find, if both find one. No other
pair needs one. -/
abbrev Decides (p : Program) (rd : Reading) (judge : Ty → Ty → Fact) (src dst : Option Ty) :=
  ∀ (x : {t // t ∈ src}) (y : {t // t ∈ dst}), Decidable (Holds p rd (judge x.val y.val))
```

<a id="Codicil.Objects.verifies"></a>

```lean
/-- The judgment of verifier-assignable-to, which compares verification types. `Decides` for it is
`LoadsStores.Decision`. -/
abbrev verifies (rd : Reading) (q r : Ty) : Fact :=
  .ver (verificationIn rd q) (verificationIn rd r)
```

<a id="Codicil.Objects.onFound"></a>

```lean
/-- A condition on what a lookup finds, decided from a decision for what it finds. -/
@[instance_reducible] def onFound {α : Type} {P : α → Prop} (o : Option α)
    (d : ∀ x : {t // t ∈ o}, Decidable (P x.val)) : Decidable (∀ t ∈ o, P t) :=
  match o, d with
  | none, _ => isTrue fun _ h => nomatch h
  | some t, d =>
    match d ⟨t, rfl⟩ with
    | isTrue h => isTrue fun u e => by cases e; exact h
    | isFalse h => isFalse fun a => h (a t rfl)
```

<a id="Codicil.Objects.decideSuits"></a>

```lean
/-- `ObjectSuits` decided from a decision of compatible-with for the type reached. -/
@[instance_reducible] def decideSuits {p : Program} {rd : Reading} {obj owner : Ty}
    (d : Decidable (Holds p rd (.sig (holder obj) owner))) :
    Decidable (ObjectSuits p rd obj owner) :=
  letI : Decidable (Reference owner) := decidable_of_iff _ (reference_iff owner).symm
  letI : Decidable (Numeric.KindOf obj .nativeInt) := decidable_of_iff _ (Numeric.kindOf_iff obj _).symm
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))
```

<a id="Codicil.Objects.decideHasField"></a>

```lean
/-- `HasField` decided from a decision of verifier-assignable-to for the type reached. -/
@[instance_reducible] def decideHasField {p : Program} {rd : Reading} {obj : Ty} {f : Field}
    (d : Decidable (VerifierIn p rd (holder obj) f.owner)) : Decidable (HasField p rd obj f) :=
  letI : Decidable (Reference f.owner) := decidable_of_iff _ (reference_iff f.owner).symm
  if h : f.isStatic = true then
    decidable_of_iff ((obj = .null ∧ Reference f.owner) ∨
      verificationIn rd (holder obj) = verificationIn rd f.owner) (by simp [HasField, h])
  else decidable_of_iff (VerifierIn p rd (holder obj) f.owner) (by simp [HasField, h])
```

### `Codicil/Families/Ret.lean`

<a id="Codicil.Ret.valueReturned"></a>

```lean
/-- The value that a method with the return type returns from the stack, if there is one. -/
def valueReturned (retType : Ty) (stack : List Ty) : Option Ty :=
  match retType with
  | .void => none
  | _ => stack.head?
```

<a id="Codicil.Ret.returned"></a>

```lean
/-- The executable form of `Returned`: `none` if there has to be a value and the stack is empty. -/
def returned (retType : Ty) (stack : List Ty) : Option (Option Ty × List Ty) :=
  match retType, stack with
  | .void, stack => some (none, stack)
  | _, x :: rest => some (some x, rest)
  | _, [] => none
```

<a id="Codicil.Ret.decideReturned"></a>

```lean
/-- Whether the value `v`, if there is one, is verifier-assignable-to the return type: decided from
a decision for the value `w`, which is the same. -/
@[instance_reducible] def decideReturned {p : Program} {rd : Reading} {retType : Ty}
    {v w : Option Ty} (e : v = w) (d : Decision p rd w (some retType)) :
    Decidable (∀ t ∈ v, VerifierIn p rd t retType) :=
  match v, e with
  | none, _ => isTrue fun _ h => nomatch h
  | some x, e =>
    match d ⟨x, e.symm⟩ ⟨retType, rfl⟩ with
    | isTrue h => isTrue fun t ht => by cases ht; exact h
    | isFalse h => isFalse fun g => h (g x rfl)
```

<a id="Codicil.Ret.holdsAddress"></a>

```lean
/-- The executable form of `HoldsAddress`. -/
def holdsAddress (retType : Ty) (otherByrefLike : Bool) : Bool :=
  match retType with
  | .byref _ | .typedref => true
  | _ => otherByrefLike
```

### `Codicil/Families/Stelem.lean`

<a id="Codicil.Stelem.vectorElement"></a>

```lean
/-- The executable form of `Vector`. -/
def vectorElement : Ty → Option Ty
  | .array .vector v => some v
  | _ => none
```

### `Codicil/Families/Stind.lean`

<a id="Codicil.Stind.Form"></a>

```lean
/-- The forms that the rule covers. -/
inductive Form where
  | i4 | i8
  deriving DecidableEq, Repr
```

<a id="Codicil.Stind.Form.type"></a>

```lean
/-- The type that the form names. -/
def Form.type : Form → Ty
  | .i4 => .integer .w32 false
  | .i8 => .integer .w64 false
```

### `Codicil/Groups/Calls.lean`

<a id="Codicil.Calls.Callee"></a>

```lean
/-- What the rules read of the method that the token names. All of it is input. -/
structure Callee where
  /-- The type that the method reference names as its class; none for a method outside any type. -/
  owner : Option Ty
  /-- The method takes a `this` pointer: it is an instance method, virtual or not. -/
  takesThis : Bool
  /-- The type of `this` that the signature gives, if its calling convention is `instance explicit`. -/
  explicitThis : Option Ty := none
  /-- The types of the parameters, in order, without `this`. For a call with a variable argument list
  they include those that the call site gives. -/
  params : List Ty
  /-- The return type; `void` for none. -/
  ret : Ty
  isVirtual : Bool := false
  isFinal : Bool := false
  isAbstract : Bool := false
  /-- Its visibility and accessibility allow a use from the site of the instruction (§I.8.5.3). For family
  access the additional requirement of §I.8.5.3.2 on the item it is called through is not included. -/
  accessible : Bool := true
  /-- The return type is a byref-like type other than the typed reference, or a generic parameter that
  allows byref-like types. -/
  returnsByrefLike : Bool := false
  /-- The type of some parameter is such a type. -/
  takesByrefLike : Bool := false
  /-- It is the `Address` method of an array type (§II.14.2). -/
  isArrayAddress : Bool := false
  /-- It is the `BeginInvoke` method of a delegate type (§II.14.6.3.1). -/
  isBeginInvoke : Bool := false
  /-- It is an instance constructor of the class of the calling method, or of its base class. -/
  isChainConstructor : Bool := false
  deriving DecidableEq
```

<a id="Codicil.Calls.Caller"></a>

```lean
/-- What the rules read of the method that holds the instruction, and of the instructions around it.
All of it is input. -/
structure Caller (Tok : Type) where
  /-- The exception table of the method. -/
  table : Exceptions.Table Tok
  /-- The address of the instruction, which is that of its first prefix (§III.1.7.1). -/
  address : Nat
  /-- The declared return type of the method; `void` for none. -/
  returns : Ty
  /-- The instruction that follows is `ret`. -/
  nextIsRet : Bool
  /-- The `this` pointer on the stack is the result of `ldarg.s 0`, `ldarg 0` or `ldarg.0`. -/
  thisIsArgument0 : Bool
  /-- The body contains `starg.s 0`, `starg 0`, `ldarga.s 0` or `ldarga 0`. -/
  writesArgument0 : Bool
```

<a id="Codicil.Calls.thisSig"></a>

```lean
/-- The executable form of `ThisSig`. -/
def thisSig (m : Callee) : Option Ty :=
  if m.takesThis then
    match m.explicitThis with
    | some t => some t
    | none => m.owner.map fun t => if valueType t then .byref t else t
  else none
```

<a id="Codicil.Calls.Popped"></a>

```lean
/-- What a call takes from the stack: `this`, if the method takes one, and the arguments in the order
they were pushed; and what it leaves beneath them. -/
structure Popped where
  this : Option Ty
  args : List Ty
  rest : List Ty
  deriving DecidableEq
```

<a id="Codicil.Calls.Popped.taken"></a>

```lean
/-- The values taken, in the order they were pushed. -/
def Popped.taken (q : Popped) : List Ty := q.this.toList ++ q.args
```

<a id="Codicil.Calls.pop"></a>

```lean
/-- The executable form of `Pops`. -/
def pop (m : Callee) (stack : List Ty) : Option Popped :=
  if m.takesThis then
    (popCall m.params.length stack).map fun (this, args, rest) => ⟨some this, args, rest⟩
  else (popN m.params.length stack).map fun (args, rest) => ⟨none, args, rest⟩
```

<a id="Codicil.Calls.taken"></a>

```lean
/-- The arguments that a call of `m` takes from a stack, if it holds enough. -/
def taken (m : Callee) (stack : List Ty) : List Ty := (stack.take m.params.length).reverse
```

<a id="Codicil.Calls.receiver"></a>

```lean
/-- The `this` that a call of `m` takes from a stack, if it holds enough. -/
def receiver (m : Callee) (stack : List Ty) : Option Ty :=
  if m.takesThis then stack[m.params.length]? else none
```

<a id="Codicil.Calls.seen"></a>

```lean
/-- A controlled-mutability managed pointer as `this` is judged as the ordinary managed pointer to the
same type (finding F-270). -/
def seen : Ty → Ty
  | .controlled v => .byref v
  | t => t
```

<a id="Codicil.Calls.ThisCorrect"></a>

```lean
/-- `this` is correct for the type that the signature gives (findings F-001 and F-270). For an argument
the condition is `Newobj.ArgumentCorrect`: verifier-assignable-to, or a native int for a managed
pointer. -/
def ThisCorrect (p : Program) (rd : Reading) (a t : Ty) : Prop :=
  Newobj.ArgumentCorrect p rd (seen a) t
```

<a id="Codicil.Calls.pointer"></a>

```lean
/-- The executable form of `Pointer`. -/
def pointer : Ty → Bool
  | .byref _ | .controlled _ | .typedref => true
  | _ => false
```

<a id="Codicil.Calls.pushed"></a>

```lean
/-- The executable form of `Pushed`. -/
def pushed (rd : Reading) (readonly : Bool) (r : Ty) : Option Ty :=
  match r, readonly with
  | .void, _ => none
  | .byref v, true => some (intermediateIn rd (.controlled v))
  | r, _ => some (intermediateIn rd r)
```

<a id="Codicil.Calls.after"></a>

```lean
/-- The successor of a call that takes `q` from the stack and pushes `u`. -/
def after (s : State Ty) (q : Popped) (u : Option Ty) : Succ Ty :=
  .fallThrough (s.withStack (u.toList ++ q.rest))
```

<a id="Codicil.Calls.Decisions"></a>

```lean
/-- The decisions that the shared lines need, for the method found: assignable-to for the return types,
if `tail.` is there; verifier-assignable-to for `this`, unless `constrained.` is there, whatever its
operand names, and for each argument. -/
structure Decisions (p : Program) (rd : Reading) (pre : Prefixed) (m : Callee) (returns : Ty)
    (stack : List Ty) where
  result : pre.tail = true → Decidable (Holds p rd (.assign m.ret returns))
  this : pre.constrained = none →
    Decides p rd (verifies rd) ((receiver m stack).map seen) (thisSig m)
  arguments : Newobj.EachDecision (VerifierIn p rd) (taken m stack) m.params
```

<a id="Codicil.Calls.decideThis"></a>

```lean
/-- A condition on `this`, decided from verifier-assignable-to. -/
@[instance_reducible] def decideThis {p : Program} {rd : Reading} {a sig : Option Ty}
    {R : Ty → Ty → Prop} (d : Decides p rd (verifies rd) (a.map seen) sig)
    (r : ∀ x t, Decidable (VerifierIn p rd (seen x) t) → Decidable (R x t)) :
    Decidable (∀ x ∈ a, ∀ t ∈ sig, R x t) :=
  onFound a fun ⟨x, hx⟩ => onFound sig fun ⟨t, ht⟩ => r x t (d ⟨seen x, mapped hx⟩ ⟨t, ht⟩)
```

<a id="Codicil.Calls.beforeLines"></a>

```lean
/-- The lines that read neither the method named nor the stack. -/
def beforeLines (emb : Clause → D) (pre : Prefixed) (c : Caller Tok) {rest : Shape D}
    (next : Rule D σ rest) : Rule D σ (beforeShape emb rest) :=
  .test (emb .tailRet) (pre.tail = true → c.nextIsRet = true) <|
  .test (emb .tailOutside)
    (pre.tail = true → Exceptions.tailCallSource c.table c.address = true) <|
  .note (emb .tailElse) <|
  .note (emb .delegates) <|
  next
```

<a id="Codicil.Calls.methodLines"></a>

```lean
/-- The lines on the method named. The lines below may use it. -/
def methodLines (emb : Clause → D) (p : Program) (rd : Reading) (pre : Prefixed)
    (callee : Option Callee) (returns : Ty)
    (d : ∀ m : {m // m ∈ callee}, pre.tail = true → Decidable (Holds p rd (.assign m.val.ret returns)))
    {rest : Shape D} (next : {m // m ∈ callee} → Rule D σ rest) : Rule D σ (methodShape emb rest) :=
  .bind (emb .method) callee.attach fun m =>
  letI : ∀ _ : pre.tail = true, Decidable (Holds p rd (.assign m.val.ret returns)) := d m
  .test (emb .global) (m.val.owner = none → m.val.takesThis = false) <|
  .test (emb .accessible) (m.val.accessible = true) <|
  .test (emb .address) (pre.readonly = true → m.val.isArrayAddress = true) <|
  .test (emb .byrefReturn) (Ret.holdsAddress m.val.ret m.val.returnsByrefLike = false) <|
  .test (emb .tailResult) (pre.tail = true → Holds p rd (.assign m.val.ret returns)) <|
  next m
```

<a id="Codicil.Calls.stackLines"></a>

```lean
/-- The lines on the values that a call of `m` takes from the stack. The lines below may use them.
`argumentIsUninitThis`: some argument is an uninitialized `this`. -/
def stackLines (emb : Clause → D) (p : Program) (rd : Reading) (pre : Prefixed) (m : Callee)
    (stack : List Ty) (argumentIsUninitThis : Bool) {returns : Ty}
    (d : Decisions p rd pre m returns stack) {rest : Shape D} (next : Popped → Rule D σ rest) :
    Rule D σ (stackShape emb rest) :=
  .bind (emb .stack) (pop m stack).attach fun ⟨q, hq⟩ =>
  letI : ∀ _ : pre.constrained = none,
      Decidable (∀ a ∈ q.this, ∀ t ∈ thisSig m, ThisCorrect p rd a t) := fun h =>
    decideThis (R := ThisCorrect p rd) (a := q.this) (pop_this hq ▸ d.this h) fun _ _ e =>
      @instDecidableOr _ _ e inferInstance
  letI : ∀ _ : pre.constrained = none,
      Decidable (∀ a ∈ q.this, ∀ t ∈ thisSig m, VerifierIn p rd (seen a) t) := fun h =>
    decideThis (R := fun a t => VerifierIn p rd (seen a) t) (a := q.this) (pop_this hq ▸ d.this h)
      fun _ _ e => e
  letI : Decidable (Newobj.Each (Newobj.ArgumentCorrect p rd) q.args m.params) :=
    Newobj.decideEach _ _ (Newobj.eachCorrect _ _ (pop_args hq ▸ d.arguments))
  letI : Decidable (Newobj.Each (VerifierIn p rd) q.args m.params) :=
    Newobj.decideEach _ _ (pop_args hq ▸ d.arguments)
  .test (emb .initialized) (argumentIsUninitThis = false) <|
  .test (emb .thisCorrect)
    (pre.constrained = none → ∀ a ∈ q.this, ∀ t ∈ thisSig m, ThisCorrect p rd a t) <|
  .test (emb .thisVerifiable)
    (pre.constrained = none → ∀ a ∈ q.this, ∀ t ∈ thisSig m, VerifierIn p rd (seen a) t) <|
  .test (emb .correct) (Newobj.Each (Newobj.ArgumentCorrect p rd) q.args m.params) <|
  .test (emb .verifiable) (Newobj.Each (VerifierIn p rd) q.args m.params) <|
  .test (emb .tailStack) (pre.tail = true → q.rest = []) <|
  .test (emb .tailPointers)
    (pre.tail = true → m.takesByrefLike = false ∧ q.taken.all (fun v => !pointer v) = true) <|
  next q
```

<a id="Codicil.Calls.resultLine"></a>

```lean
/-- The last line. -/
def resultLine (emb : Clause → D) (rd : Reading) (pre : Prefixed) (m : Callee) (s : State Ty)
    (q : Popped) : Rule D (Succ Ty) (.done (emb .result)) :=
  .done (emb .result) (after s q (pushed rd pre.readonly m.ret))
```

### `Codicil/Groups/Prefixes.lean`

<a id="Codicil.Prefixes.Kind"></a>

```lean
/-- The kind of a prefix, without its operand. -/
inductive Kind where
  | constrained | no | readonly | tail | unaligned | volatile
  deriving DecidableEq, Repr
```

<a id="Codicil.Prefixes.kind"></a>

```lean
def kind : Prefix → Kind
  | .constrained _ => .constrained
  | .no _ => .no
  | .readonly => .readonly
  | .tail => .tail
  | .unaligned _ => .unaligned
  | .volatile => .volatile
```

<a id="Codicil.Prefixes.Check"></a>

```lean
/-- The checks that `no.` can name (§III.2.2). -/
inductive Check where
  | typecheck | rangecheck | nullcheck
  deriving DecidableEq, Repr
```

<a id="Codicil.Prefixes.names"></a>

```lean
/-- The flags name the check: "0x01: typecheck", "0x02: rangecheck", "0x04: nullcheck". -/
def names (flags : Nat) : Check → Bool
  | .typecheck => flags.testBit 0
  | .rangecheck => flags.testBit 1
  | .nullcheck => flags.testBit 2
```

<a id="Codicil.Prefixes.CheckOn"></a>

```lean
/-- The instructions listed with a check. Of the list for typecheck none is in the slice
(finding F-263). -/
def CheckOn (f : Follower) : Check → Prop
  | .typecheck => False
  | .rangecheck => f = .stelem
  | .nullcheck => f = .stfld ∨ f = .callvirt ∨ f = .stelem
```

<a id="Codicil.Prefixes.checkOn"></a>

```lean
/-- The executable form of `CheckOn`. -/
def checkOn : Follower → Check → Bool
  | .stelem, .rangecheck | .stelem, .nullcheck | .stfld, .nullcheck | .callvirt, .nullcheck => true
  | _, _ => false
```

<a id="Codicil.Prefixes.MayPrecede"></a>

```lean
/-- The prefix may precede the instruction. For `no.`, each check that the flags name may be named on
it (finding F-262). -/
def MayPrecede (f : Follower) : Prefix → Prop
  | .constrained _ | .readonly | .tail => f = .call ∨ f = .callvirt
  | .no flags => ∀ c, names flags c = true → CheckOn f c
  | .unaligned _ => f = .ldind ∨ f = .stind ∨ f = .stfld ∨ f = .ldobj
  | .volatile => f = .ldind ∨ f = .stind ∨ f = .stfld ∨ f = .ldobj ∨ f = .ldsfld
```

<a id="Codicil.Prefixes.mayPrecede"></a>

```lean
/-- The executable form of `MayPrecede`. -/
def mayPrecede (f : Follower) : Prefix → Bool
  | .constrained _ | .readonly | .tail =>
    match f with
    | .call | .callvirt => true
    | _ => false
  | .no flags =>
    [Check.typecheck, .rangecheck, .nullcheck].all fun c => !names flags c || checkOn f c
  | .unaligned _ =>
    match f with
    | .ldind | .stind | .stfld | .ldobj => true
    | _ => false
  | .volatile =>
    match f with
    | .ldind | .stind | .stfld | .ldobj | .ldsfld => true
    | _ => false
```

<a id="Codicil.Prefixes.count"></a>

```lean
/-- How many prefixes of a kind the list has. -/
def count (k : Kind) (ps : List Prefix) : Nat := (ps.map kind).count k
```

<a id="Codicil.Prefixes.combined"></a>

```lean
/-- "The unaligned. and volatile. prefixes can be combined in either order." (§III.2.5, §III.2.6) -/
def combined : Kind → Kind → Bool
  | .unaligned, .volatile | .volatile, .unaligned => true
  | _, _ => false
```

<a id="Codicil.Prefixes.Together"></a>

```lean
/-- Every two different prefixes of the list are two that can be combined. -/
def Together (ps : List Prefix) : Prop :=
  ∀ x ∈ ps, ∀ y ∈ ps, kind x ≠ kind y → combined (kind x) (kind y) = true
```

<a id="Codicil.Prefixes.resolves"></a>

```lean
/-- The operand of a `constrained.` prefix resolves to a type. -/
def resolves (resolve : Nat → Option Ty) : Prefix → Bool
  | .constrained t => (resolve t).isSome
  | _ => true
```

<a id="Codicil.Prefixes.flagsDefined"></a>

```lean
/-- The flags of a `no.` prefix name one check or more, and nothing else: "The byte values can be
OR-ed" (§III.2.2). -/
def flagsDefined : Prefix → Bool
  | .no flags => decide (1 ≤ flags ∧ flags ≤ 7)
  | _ => true
```

<a id="Codicil.Prefixes.aligned"></a>

```lean
/-- "The value of alignment shall be 1, 2, or 4" (§III.2.5). -/
def aligned : Prefix → Bool
  | .unaligned a => decide (a = 1 ∨ a = 2 ∨ a = 4)
  | _ => true
```

<a id="Codicil.Prefixes.Prefixed"></a>

```lean
/-- What the prefixes of an instruction tell the rule for it. -/
structure Prefixed where
  /-- `tail.` stands on it. -/
  tail : Bool := false
  /-- `none`: `constrained.` does not stand on it. `some none`: it does, and its operand names no type,
  which is invalid. `some (some t)`: it does, and its operand names `t`. -/
  constrained : Option (Option Ty) := none
  /-- `readonly.` stands on it. -/
  readonly : Bool := false
  deriving DecidableEq
```

<a id="Codicil.Prefixes.Prefixed.thisType"></a>

```lean
/-- The type that the operand of `constrained.` names, if the prefix is there and names one. A
condition that reads the type looks here; one that asks only whether the prefix is there reads
`constrained`. -/
abbrev Prefixed.thisType (pre : Prefixed) : Option Ty := pre.constrained.join
```

<a id="Codicil.Prefixes.record"></a>

```lean
/-- The record of a list, whether or not the conditions on the list hold. If a prefix is repeated,
which is invalid, the first counts. `resolve`: what a type token names, if it names a type. -/
def record (resolve : Nat → Option Ty) (ps : List Prefix) : Prefixed :=
  { tail := ps.contains .tail
    constrained := ps.findSome? fun
      | .constrained t => some (resolve t)
      | _ => none
    readonly := ps.contains .readonly }
```

<a id="Codicil.Prefixes.kindLines"></a>

```lean
/-- The two lines for one kind of prefix: every prefix of the kind may precede the instruction, and
there is no more than one. -/
def kindLines (emb : Clause → D) (k : Kind) (ps : List Prefix) (f : Follower) {rest : Shape D}
    (next : Rule D σ rest) : Rule D σ (kindShape emb k rest) :=
  .test (emb (.permitted k)) (∀ q ∈ ps, kind q = k → mayPrecede f q = true) <|
  .test (emb (.once k)) (count k ps ≤ 1) <|
  next
```

<a id="Codicil.Prefixes.lines"></a>

```lean
/-- The lines on the list of prefixes `ps` that stands on an instruction of the family `f`, in front of
any rule. `emb`: the caller's name for each clause; `resolve`: what a type token names. -/
def lines (emb : Clause → D) (resolve : Nat → Option Ty) (ps : List Prefix) (f : Follower)
    {rest : Shape D} (next : Rule D σ rest) : Rule D σ (linesShape emb rest) :=
  kindLines emb .constrained ps f <|
  kindLines emb .no ps f <|
  kindLines emb .readonly ps f <|
  kindLines emb .tail ps f <|
  kindLines emb .unaligned ps f <|
  kindLines emb .volatile ps f <|
  .test (emb .together) (Together ps) <|
  .test (emb .thisType) (∀ q ∈ ps, resolves resolve q = true) <|
  .test (emb .flags) (∀ q ∈ ps, flagsDefined q = true) <|
  .test (emb .alignment) (∀ q ∈ ps, aligned q = true) <|
  .test (emb .noVerifiable) (∀ q ∈ ps, kind q ≠ .no) <|
  .note (emb .transparent) <|
  next
```

<a id="Codicil.Prefixes.rule"></a>

```lean
/-- The rule for the list alone: the lines, and then the record. -/
def rule (resolve : Nat → Option Ty) (ps : List Prefix) (f : Follower) :
    Rule Clause Prefixed shape :=
  lines id resolve ps f <|
  .done Clause.record (record resolve ps)
```

### `Codicil/Instr.lean`

<a id="Codicil.Method"></a>

```lean
/-- What is fixed for the method that holds the instruction. The fields that take a token say what the
token names, as the method that holds the instruction sees it: whether a field or a method is accessible
is part of what is looked up. -/
structure Method where
  /-- The declarations that the type relations read. -/
  program : Types.Program
  /-- The reading of the shared definitions in force. -/
  reading : Types.Reading
  /-- `some a` for the type `System.Nullable<a>` (§I.8.2.4), and `none` for any other. -/
  nullable : Types.Ty → Option Types.Ty
  /-- The type is byref-like, or a generic parameter that allows byref-like types. -/
  byrefLike : Types.Ty → Bool
  /-- The name that the program gives System.String. -/
  stringName : Nat
  /-- The three types that `ldtoken` pushes. -/
  handles : Ldtoken.Handles
  /-- The types of the method's arguments, `this` first for an instance method, the fixed arguments
  only. -/
  args : List Types.Ty
  /-- The types of the method's local variables, from the locals signature. -/
  locals : List Types.Ty
  /-- The `localsinit` flag of the method header. -/
  localsInit : Bool
  /-- The declared return type of the method; `void` for none. -/
  returns : Types.Ty
  /-- The return type is a byref-like type other than the typed reference, or a generic parameter that
  allows byref-like types. -/
  returnsByrefLike : Bool
  /-- The body contains `starg.s 0`, `starg 0`, `ldarga.s 0` or `ldarga 0`. -/
  writesArgument0 : Bool
  /-- The addresses at which the instructions of the method begin. -/
  code : Exceptions.Code
  /-- The method's exception table. -/
  table : Exceptions.Table Nat
  /-- The addresses within the sequences that create a delegate, other than the first of each. -/
  interior : List Nat
  /-- The address of the instruction after the one at an address. For a `switch` it is the address after
  its table of offsets. -/
  nextOf : Nat → Nat
  /-- The kind of a metadata token. -/
  kindOf : Nat → Objects.TokenKind
  /-- The type that a token names, if it names one. `constrained.` and the instructions that take a type
  token read the same lookup. -/
  typeOf : Nat → Option Types.Ty
  /-- The field that a token names, if it names one. -/
  fieldOf : Nat → Option Objects.Field
  /-- What `newobj` reads of the method that a token names, if it names one. -/
  ctorOf : Nat → Option Objects.Ctor
  /-- For a token that names the constructor of a delegate type, the signature of the `Invoke` method of
  that type. The rule for `newobj` reads it for such a constructor only. But the type of the decisions names
  a comparison with it for every function that the instructions before `newobj` load, whatever the
  constructor. So the search in `Codicil/Instr/Decide.lean` asks about it for any constructor that follows
  `ldftn` or `ldvirtftn`. -/
  invokeOf : Nat → Newobj.Signature
  /-- What `call` and `callvirt` read of the method that a token names, if it names one. -/
  calleeOf : Nat → Option Calls.Callee
  /-- The token is a valid string literal token of the module. -/
  stringLiteral : Nat → Bool
  /-- The token names something. `ldtoken` reads this. -/
  names : Nat → Bool
```

### `Codicil/Method/Flow/Definitions.lean`

<a id="Codicil.Method.Flow.isEndfilterAt"></a>

```lean
/-- Whether the instruction at `a` is endfilter. A lookup. -/
def isEndfilterAt (g : Given Ty) (a : Nat) : Bool :=
  (g.decoded a).any fun d => d.name == .endfilter
```

<a id="Codicil.Method.Flow.nameAt"></a>

```lean
/-- The family of the instruction at `a`, if one is decoded there. A lookup. -/
def nameAt (g : Given Ty) (a : Nat) : Option Slice.Follower := (g.decoded a).map (·.name)
```

<a id="Codicil.Method.Flow.tailAt"></a>

```lean
/-- Whether the instruction at `a` carries the tail. prefix. A lookup. -/
def tailAt (g : Given Ty) (a : Nat) : Bool :=
  (g.decoded a).any fun d => d.prefixes.contains .tail
```

<a id="Codicil.Method.Flow.follows"></a>

```lean
/-- `Follows`, computed. -/
def follows (g : Given Ty) (s : Nat) : Bool :=
  g.code.starts.any fun s' => (g.decoded s').any fun d => d.next == s
```

<a id="Codicil.Method.Flow.codeComplete"></a>

```lean
/-- `CodeComplete`, computed. -/
def codeComplete (g : Given Ty) : Bool :=
  g.code.starts.all fun s =>
    decide (s < g.code.size) && (s == 0 || follows g s) &&
      (g.decoded s).any fun d =>
        decide (s < d.next) && (g.code.starts.contains d.next || d.next == g.code.size)
```

<a id="Codicil.Method.Flow.catchTokensNamed"></a>

```lean
/-- `CatchTokensNamed`, computed. -/
def catchTokensNamed (g : Given Ty) : Bool :=
  g.table.all fun e =>
    match e.handler with
    | .catch tok => (g.typeOf tok).isSome
    | _ => true
```

<a id="Codicil.Method.Flow.catchable"></a>

```lean
/-- `Catchable`, computed. -/
def catchable (t : Ty) : Bool := objectType t || boxableValue t
```

<a id="Codicil.Method.Flow.catchTypesSuit"></a>

```lean
/-- `CatchTypesSuit`, computed. -/
def catchTypesSuit (g : Given Ty) : Bool :=
  g.table.all fun e =>
    match e.handler with
    | .catch tok => (g.typeOf tok).all catchable
    | _ => true
```

<a id="Codicil.Method.Flow.CaughtAs"></a>

```lean
/-- The type of the exception object with which the handler for a catch of `t` is entered (F-314):
the boxed form of a value type that can be boxed, since exception objects "can be boxed value types"
and not "unboxed value types" (§I.12.4.2, paragraph 1); otherwise `t`. -/
def CaughtAs (t u : Ty) : Prop := (BoxableValue t ∧ u = .boxed t) ∨ (¬ BoxableValue t ∧ u = t)
```

<a id="Codicil.Method.Flow.caughtAs"></a>

```lean
/-- `CaughtAs`, computed. -/
def caughtAs (t : Ty) : Ty := if boxableValue t then .boxed t else t
```

<a id="Codicil.Method.Flow.conditionalFamilies"></a>

```lean
/-- "I1 is a switch or conditional branch." The families of the slice that are. -/
def conditionalFamilies : List Slice.Follower :=
  [ .brfalse, .brtrue, .beq, .bge, .bgeUn, .bgt, .bgtUn, .ble, .bleUn, .blt, .bltUn, .bneUn
  , .switch ]
```

<a id="Codicil.Method.Flow.callFamilies"></a>

```lean
/-- "I1 is a method call instruction." The families of the slice that are: call and callvirt
(§I.12.4.1.2, "The CIL has three call instructions"; the third, calli, is not in the slice). -/
def callFamilies : List Slice.Follower := [.call, .callvirt]
```

<a id="Codicil.Method.Flow.otherTransferFamilies"></a>

```lean
/-- The other control-flow instructions of the slice, which do not fall through: "only
unconditional branches, ret, jmp, leave(.s), endfinally, endfault, endfilter, throw, and rethrow do
not" (§I.12.4.2.8.1, the second note; F-217). -/
def otherTransferFamilies : List Slice.Follower :=
  [.br, .ret, .leave, .throw, .rethrow, .endfilter, .endfinally]
```

<a id="Codicil.Method.Flow.fallClass"></a>

```lean
/-- `FallClassOf`, computed. -/
def fallClass (f : Slice.Follower) : FallThroughClass :=
  if f ∈ conditionalFamilies then .switchOrConditional
  else if f ∈ callFamilies then .methodCall
  else if f ∈ otherTransferFamilies then .otherControlFlow
  else .notControlFlow
```

<a id="Codicil.Method.Flow.fallsIntoTryEmpty"></a>

```lean
/-- `FallsIntoTryEmpty`, computed. -/
def fallsIntoTryEmpty (t : Table Nat) (pc next : Nat) (after : Flow Ty X) : Bool :=
  after.next.all fun f => fallThroughEntryStackEmpty t pc next f.state.stack.isEmpty
```

<a id="Codicil.Method.Flow.completes"></a>

```lean
/-- `Completes`, computed. -/
def completes (t : Table Nat) (pc : Nat) (i : Decoded) (after : Flow Ty X) : Bool :=
  endfinallySource t pc && after.next.isNone && after.jumps.isEmpty && i.name != .throw
    && i.name != .rethrow
```

<a id="Codicil.Method.Flow.endFamilies"></a>

```lean
/-- The families at which a path may end: ret and throw, by restriction 6 of §I.12.4; rethrow
(F-222); endfilter and endfinally (F-312). The restriction also names jmp, which is not in the
slice, and a call after tail., which `EndsPath` has. -/
def endFamilies : List Slice.Follower := [.ret, .throw, .rethrow, .endfilter, .endfinally]
```

<a id="Codicil.Method.Flow.endsPath"></a>

```lean
/-- `EndsPath`, computed. -/
def endsPath (i : Decoded) (after : Flow Ty X) : Bool :=
  after.next.isSome || !after.jumps.isEmpty || endFamilies.contains i.name
    || i.prefixes.contains .tail
```

<a id="Codicil.Method.Flow.exceptionObject"></a>

```lean
/-- System.Object, as a type: that of the exception object at the entry of a filter or a filtered
handler (F-315). -/
def exceptionObject (p : Program) : Ty := .named .classType p.objectName .nil
```

<a id="Codicil.Method.Flow.entryTarget"></a>

```lean
/-- Where the exception mechanism enters an entry: at its filter, for a filtered handler, and at its
handler otherwise. A lookup. -/
def entryTarget (e : Entry Nat) : Nat :=
  match e.handler with
  | .filtered fs => fs
  | _ => e.handlerStart
```

<a id="Codicil.Method.Flow.EntryStack"></a>

```lean
/-- The stack with which the exception mechanism enters an entry. For a catch handler: one slot, the
type that its class token names, or the boxed form of it (F-314). For a filter: one slot that holds
System.Object (F-315). For a finally or fault handler: none (F-316). Where the class token names no
type there is no such stack. -/
def EntryStack (g : Given Ty) (p : Program) (e : Entry Nat) (s : List Ty) : Prop :=
  match e.handler with
  | .catch tok => ∃ t u, g.typeOf tok = some t ∧ CaughtAs t u ∧ s = [u]
  | .filtered _ => s = [exceptionObject p]
  | .finally | .fault => s = []
```

<a id="Codicil.Method.Flow.entryStack"></a>

```lean
/-- `EntryStack`, computed. -/
def entryStack (g : Given Ty) (p : Program) (e : Entry Nat) : Option (List Ty) :=
  match e.handler with
  | .catch tok => (g.typeOf tok).map fun t => [caughtAs t]
  | .filtered _ => some [exceptionObject p]
  | .finally | .fault => some []
```

<a id="Codicil.Method.Flow.entryEntered"></a>

```lean
/-- What the exception mechanism enters at an entry: its filter, for a filtered entry, and its handler
otherwise (`entryTarget`). A lookup. -/
def entryEntered (e : Entry Nat) : Entered :=
  match e.handler with
  | .catch _ => .catchHandler
  | .filtered _ => .filter
  | .finally => .finallyHandler
  | .fault => .faultHandler
```

<a id="Codicil.Method.Flow.enter"></a>

```lean
/-- The frame with which a filter or a handler is entered from the frame `f`: the open component as
`Carry.intoHandler` gives it for what is entered, and the stack replaced. -/
def enter (k : Carry X) (what : Entered) (f : Frame Ty X) (stack : List Ty) : Frame Ty X :=
  Frame.withStack stack { state := f.state, more := k.intoHandler what f.more }
```

<a id="Codicil.Method.Flow.withinFilter"></a>

```lean
/-- `WithinFilter`, computed. -/
def withinFilter (t : Table Nat) (a : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsFilter ∧ Encloses b a)
```

<a id="Codicil.Method.Flow.exceptionArrivals"></a>

```lean
/-- The arrivals of `ExceptionArrival`, one for each entry, in the order of the table. -/
def exceptionArrivals (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (before : Frame Ty X) :
    List (Arrival Ty X) :=
  if withinFilter g.table pc then []
  else
    g.table.filterMap fun e =>
      if Within pc e.tryRegion then
        (entryStack g p e).map fun s => (entryTarget e, enter k (entryEntered e) before s)
      else none
```

<a id="Codicil.Method.Flow.filteredArrivals"></a>

```lean
/-- The arrivals of `FilteredArrival`, in the order of the table. -/
def filteredArrivals (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) : List (Arrival Ty X) :=
  if i.name = .endfilter then
    g.table.filterMap fun e =>
      if e.hasFilter = true ∧ Within pc e.filterRegion then
        some (e.handlerStart, enter k .filteredHandler before [exceptionObject p])
      else none
  else []
```

<a id="Codicil.Method.Flow.finallyArrivals"></a>

```lean
/-- The arrivals of `FinallyArrival`, in the order of the table. -/
def finallyArrivals (g : Given Ty) (k : Carry X) (pc : Nat) (i : Decoded) (after : Flow Ty X) :
    List (Arrival Ty X) :=
  if i.name = .leave then
    after.jumps.flatMap fun j =>
      g.table.filterMap fun e =>
        if e.handler = .finally ∧ Within pc e.tryRegion ∧ ¬ Within j.1 e.tryRegion then
          some (e.handlerStart, enter k .finallyHandler j.2 [])
        else none
  else []
```

<a id="Codicil.Method.Flow.arrivalsFrom"></a>

```lean
/-- The arrivals of `ArrivesFrom`: the fall through first, then the targets, then those through the
exception mechanism. -/
def arrivalsFrom (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (after : Flow Ty X) : List (Arrival Ty X) :=
  (match after.next with
    | some f => [(i.next, f)]
    | none => []) ++
  after.jumps ++ exceptionArrivals g k p pc before ++ filteredArrivals g k p pc i before ++
    finallyArrivals g k pc i after
```

<a id="Codicil.Method.Flow.restrictedFamilies"></a>

```lean
/-- The unconditional control transfer instructions of the restriction that are in the slice: "br,
br.s, ret, jmp, throw, endfilter, endfault, or endfinally" (§I.12.4, restriction 5; F-323). br.s is
a form of br, endfault is a further name of endfinally, and jmp is not in the slice. -/
def restrictedFamilies : List Slice.Follower := [.br, .ret, .throw, .endfilter, .endfinally]
```

<a id="Codicil.Method.Flow.afterTransfer"></a>

```lean
/-- `AfterTransfer`, computed. -/
def afterTransfer (g : Given Ty) (a : Nat) : Bool :=
  g.code.starts.any fun s =>
    (g.decoded s).any fun d => d.next == a && restrictedFamilies.contains d.name
```

<a id="Codicil.Method.Flow.beginsHandler"></a>

```lean
/-- `BeginsHandler`, computed. -/
def beginsHandler (t : Table Nat) (a : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsFilterOrHandler ∧ IsFirstInstruction a b)
```

<a id="Codicil.Method.Flow.earlierBranch"></a>

```lean
/-- `EarlierBranch`, computed. -/
def earlierBranch (g : Given Ty) (a : Nat) : Bool :=
  g.code.starts.any fun s => decide (s < a) && (g.decoded s).any fun d => d.targets.contains a
```

<a id="Codicil.Method.Flow.emptyAfterTransfer"></a>

```lean
/-- `EmptyAfterTransfer`, computed. -/
def emptyAfterTransfer (g : Given Ty) (a : Nat) (stack : List Ty) : Bool :=
  !afterTransfer g a || stack.isEmpty || beginsHandler g.table a || earlierBranch g a
```

<a id="Codicil.Method.Flow.SlotKind"></a>

```lean
/-- The kind of the value in a slot, for §I.12.3.2.1 and restriction 4 of §I.12.4. -/
inductive SlotKind where
  /-- One of the six types that the CLI tracks: int32, int64, native int, F, & and O. -/
  | tracked (k : Kind)
  /-- A kind of its own: that of a value of one value type, of a typed reference, or of one generic
  parameter (F-129). -/
  | itself (t : Ty)
  deriving DecidableEq
```

<a id="Codicil.Method.Flow.kindOnStack"></a>

```lean
/-- The kind of a type that is its own intermediate type. -/
def kindOnStack (u : Ty) : SlotKind :=
  match kindOf u with
  | some k => .tracked k
  | none =>
    match u with
    | .method .. => .tracked .nativeInt
    | _ => .itself u
```

<a id="Codicil.Method.Flow.slotKind"></a>

```lean
/-- `SlotKindOf`, computed. -/
def slotKind (t : Ty) : SlotKind := kindOnStack (intermediate t)
```

<a id="Codicil.Method.Flow.sameKinds"></a>

```lean
/-- `SameKinds`, computed. -/
def sameKinds (kept arriving : StackState) : Bool :=
  kept.length != arriving.length ||
    (kept.zip arriving).all fun q => slotKind q.1 == slotKind q.2
```

<a id="Codicil.Method.Flow.combineMore"></a>

```lean
/-- The component to keep: the one that arrives, where none is kept; otherwise what `Carry.combine`
gives. A lookup. -/
def combineMore (k : Carry X) (kept : Option (Frame Ty X)) (arriving : Frame Ty X) : Option X :=
  match kept with
  | none => some arriving.more
  | some f => k.combine f.more arriving.more
```

### `Codicil/Method/Frame.lean`

<a id="Codicil.Method.Frame"></a>

```lean
/-- What is kept for one instruction: the state that the rule of the instruction reads, and
one more component, `more`. What `more` holds is not settled by this file. A judgment that
is not about that component does not look into it: it moves it with the operations of
`Carry`, and with nothing else. A judgment on the component says what it holds. -/
structure Frame (Ty X : Type) where
  state : State Ty
  more : X
  deriving DecidableEq, Repr
```

<a id="Codicil.Method.Frame.withStack"></a>

```lean
/-- The frame with the stack replaced, and the rest as it was. -/
def Frame.withStack {Ty X : Type} (stack : List Ty) (f : Frame Ty X) : Frame Ty X :=
  { f with state := f.state.withStack stack }
```

<a id="Codicil.Method.Entered"></a>

```lean
/-- What control enters, where it enters a filter or a handler: the handler of a catch entry
of the exception table, the filter of a filtered entry, the handler of a filtered entry, a
finally handler or a fault handler. It names the place, and not the way in which control
comes there. -/
inductive Entered where
  | catchHandler | filter | filteredHandler | finallyHandler | faultHandler
  deriving DecidableEq, Repr
```

<a id="Codicil.Method.Carry"></a>

```lean
/-- The operations on the component `more` of a frame. A judgment that is not about the
component takes them as given. -/
structure Carry (X : Type) where
  /-- The component at the first instruction of the method. -/
  atEntry : X
  /-- The component to keep where control arrives at an instruction for which a frame is
  already kept: from the component kept and the one that arrives. `none` where the two
  cannot be combined. -/
  combine : (kept arriving : X) → Option X
  /-- The component with which control enters a filter or a handler, from what is entered
  and the component of the frame from which control enters it. -/
  intoHandler : Entered → X → X
```

<a id="Codicil.Method.Flow"></a>

```lean
/-- Where control goes after an instruction that its rule accepts, and with what frame. It
is the result of the rule (`Succ`), with the component `more` as the instruction leaves it.
It gives a frame for falling through, where the instruction falls through, and a frame for
each target that the operand of the instruction names, and nothing else. -/
structure Flow (Ty X : Type) where
  /-- The frame on falling through to the next instruction; `none` when the instruction
  does not fall through. -/
  next : Option (Frame Ty X)
  /-- The frame carried to each branch target. -/
  jumps : List (Nat × Frame Ty X)
  deriving DecidableEq, Repr
```

<a id="Codicil.Method.Arrival"></a>

```lean
/-- Control arriving at the instruction at an address, with a frame. -/
abbrev Arrival (Ty X : Type) := Nat × Frame Ty X
```

<a id="Codicil.Method.Decoded"></a>

```lean
/-- One instruction as decoded, as far as a judgment on a method is given it. The operand
is given only where it names addresses. -/
structure Decoded where
  /-- The prefixes on the instruction, in order. -/
  prefixes : List Slice.Prefix
  /-- The family of the instruction. -/
  name : Slice.Follower
  /-- The addresses that the operand names: one for a branch or a `leave`, each of the
  targets of a `switch`, and none for any other instruction. -/
  targets : List Nat
  /-- The address just past the instruction. -/
  next : Nat
  deriving DecidableEq, Repr
```

<a id="Codicil.Method.Given"></a>

```lean
/-- What is given about the method. It is taken as decoded: nothing here is computed from
the file. Every instruction of the method is of the first slice; a method with another
instruction is given no judgment. -/
structure Given (Ty : Type) where
  /-- The addresses at which the instructions begin, and the length of the instruction
  block. -/
  code : Exceptions.Code
  /-- The method's exception table. The type token of a catch handler is a metadata
  token. -/
  table : Exceptions.Table Nat
  /-- The maximum depth of the evaluation stack that the method header declares. For a
  method with a tiny header it is the depth that the format gives such a method. -/
  maxStack : Nat
  /-- The `localsinit` flag of the method header. -/
  localsInit : Bool
  /-- The instruction that begins at an address, if one does. -/
  decoded : Nat → Option Decoded
  /-- The type that a metadata token names, if it names one. -/
  typeOf : Nat → Option Ty
```

### `Codicil/Method/Marks.lean`

<a id="Codicil.Method.Marks.Mark"></a>

```lean
/-- What is kept of one item of the stack. -/
structure Mark where
  /-- On every path the item is the result of `ldarg 0`, copied at most by `dup`. §III.3.19 asks it of
  the `this` pointer of some calls, and it makes sure that a constructor is called on `this`. -/
  direct : Bool
  /-- On some path the item is `this`, loaded while a constructor was owed, and none has been called
  on `this` since. §III.1.8.1.4 restricts what may be done with such a value. -/
  raw : Bool
  deriving DecidableEq, Repr
```

<a id="Codicil.Method.Marks.Mark.neutral"></a>

```lean
/-- The mark of a value of which nothing is known: it is not the result of `ldarg 0`, and not an
uninitialized `this`. -/
def Mark.neutral : Mark := ⟨false, false⟩
```

<a id="Codicil.Method.Marks.Tracked"></a>

```lean
/-- The open component of a frame. -/
structure Tracked where
  /-- A constructor is *owed*: the method is a constructor, and on some path to the instruction no
  call has counted as a call of a constructor on `this`. Which calls count is in F-332 and F-333: a
  call of the method itself does not, nor a call on a value that is not the result of `ldarg 0` on
  every path to it. So one can be owed although each path, taken alone, has called a constructor on
  `this`: what holds on each path is not kept apart (F-335). §III.1.8.1.4 asks that a constructor be
  called before the method returns. -/
  owed : Bool
  /-- One mark for each item of the stack, the top first. -/
  stack : List Mark
  deriving DecidableEq, Repr
```

<a id="Codicil.Method.Marks.markAt"></a>

```lean
/-- The mark of the item `n` places below the top. An item with no mark is read as neutral. A
lookup. -/
def markAt (t : Tracked) (n : Nat) : Mark := t.stack.getD n .neutral
```

<a id="Codicil.Method.Marks.owesAtStart"></a>

```lean
/-- `OwesAtStart`, computed. -/
def owesAtStart (d : Declared) : Bool := d.instanceConstructor && !d.declaredByValueType
```

<a id="Codicil.Method.Marks.atEntry"></a>

```lean
/-- `AtEntry`, computed. -/
def atEntry (d : Declared) : Tracked := { owed := owesAtStart d, stack := [] }
```

<a id="Codicil.Method.Marks.loadsArgument0"></a>

```lean
/-- `LoadsArgument0`, computed. -/
def loadsArgument0 (i : Seen) : Bool := i.decoded.name == .ldarg && i.operand == .argument 0
```

<a id="Codicil.Method.Marks.callsConstructor"></a>

```lean
/-- `CallsConstructor`, computed. -/
def callsConstructor (i : Seen) : Bool :=
  i.decoded.name == .call &&
    match i.operand with
    | .method m =>
      match m.standing with
      | .constructorOfBase => true
      | .constructorOfOwn itself => !itself
      | .other => false
    | _ => false
```

<a id="Codicil.Method.Marks.constructs"></a>

```lean
/-- `Constructs`, computed. -/
def constructs (i : Seen) (t : Tracked) : Bool :=
  callsConstructor i && decide (1 ≤ i.taken) && (markAt t (i.taken - 1)).direct
```

<a id="Codicil.Method.Marks.putMark"></a>

```lean
/-- `PutMark`, computed. -/
def putMark (i : Seen) (t : Tracked) : Mark :=
  if loadsArgument0 i then { direct := true, raw := t.owed }
  else if i.decoded.name = .dup then markAt t 0
  else .neutral
```

<a id="Codicil.Method.Marks.Mark.cleared"></a>

```lean
/-- The mark once `this` is constructed: the item is no uninitialized `this` any more, and is the
result of `ldarg 0` if it was. -/
def Mark.cleared (m : Mark) : Mark := { m with raw := false }
```

<a id="Codicil.Method.Marks.leftMarks"></a>

```lean
/-- `LeftMarks`, computed. -/
def leftMarks (i : Seen) (t : Tracked) : List Mark :=
  if constructs i t then (t.stack.drop i.taken).map Mark.cleared else t.stack.drop i.taken
```

<a id="Codicil.Method.Marks.afterInstruction"></a>

```lean
/-- `AfterInstruction`, computed. -/
def afterInstruction (i : Seen) (t : Tracked) : Tracked :=
  { owed := t.owed && !constructs i t
    stack := List.replicate i.put (putMark i t) ++ leftMarks i t }
```

<a id="Codicil.Method.Marks.Mark.meet"></a>

```lean
/-- `Mark.Meets`, computed. -/
def Mark.meet (a b : Mark) : Mark := { direct := a.direct && b.direct, raw := a.raw || b.raw }
```

<a id="Codicil.Method.Marks.meetStacks"></a>

```lean
/-- `StacksMeet`, computed. -/
def meetStacks (xs ys : List Mark) : List Mark := List.zipWith Mark.meet xs ys
```

<a id="Codicil.Method.Marks.combine"></a>

```lean
/-- `Combined`, computed. It never fails. -/
def combine (kept arriving : Tracked) : Tracked :=
  { owed := kept.owed || arriving.owed, stack := meetStacks kept.stack arriving.stack }
```

<a id="Codicil.Method.Marks.entryMarks"></a>

```lean
/-- `EntryMarks`, computed. -/
def entryMarks : Entered → List Mark
  | .catchHandler | .filter | .filteredHandler => [.neutral]
  | .finallyHandler | .faultHandler => []
```

<a id="Codicil.Method.Marks.intoHandler"></a>

```lean
/-- `IntoHandler`, computed. -/
def intoHandler (what : Entered) (entering : Tracked) : Tracked :=
  { owed := entering.owed, stack := entryMarks what }
```

### `Codicil/Method/Tracked.lean`

<a id="Codicil.Method.Declared"></a>

```lean
/-- What is given about the declaration of the method that is checked. -/
structure Declared where
  /-- The method is called on an instance: it is an instance method or an instance
  constructor, and not a static method. -/
  hasThis : Bool
  /-- The method is an instance constructor. -/
  instanceConstructor : Bool
  /-- The type that declares the method is a value type. -/
  declaredByValueType : Bool
  deriving DecidableEq, Repr
```

<a id="Codicil.Method.Standing"></a>

```lean
/-- How a method that an instruction names stands to the method that is checked. -/
inductive Standing where
  /-- It is an instance constructor of the base class of the class that declares the method
  that is checked. -/
  | constructorOfBase
  /-- It is an instance constructor of the class that declares the method that is checked.
  `itself` says whether it is that very method. -/
  | constructorOfOwn (itself : Bool)
  /-- It is neither. -/
  | other
  deriving DecidableEq, Repr
```

<a id="Codicil.Method.Called"></a>

```lean
/-- What is given about a method that an instruction names by a metadata token. -/
structure Called where
  /-- The method is called on an instance. -/
  hasThis : Bool
  /-- The method is declared virtual. -/
  virtual : Bool
  /-- The method is declared final. -/
  final : Bool
  /-- How it stands to the method that is checked. -/
  standing : Standing
  deriving DecidableEq, Repr
```

<a id="Codicil.Method.Operand"></a>

```lean
/-- What is given of the operand of an instruction. An operand that names addresses is in
`Decoded.targets`, and not here. -/
inductive Operand where
  /-- The number of the argument that the instruction names. For the families `ldarg`,
  `ldarga` and `starg`, in each of their forms. -/
  | argument (index : Nat)
  /-- The number of the local variable that the instruction names. For the families `ldloc`,
  `ldloca` and `stloc`, in each of their forms. -/
  | localVariable (index : Nat)
  /-- The method that the instruction names. For the families `call`, `callvirt` and
  `newobj`. -/
  | method (called : Called)
  /-- Any other operand, and no operand. It is not given. -/
  | other
  deriving DecidableEq, Repr
```

<a id="Codicil.Method.Seen"></a>

```lean
/-- One instruction, as a judgment on the open component is given it.

`taken` and `put` are given, and come from the rule of the instruction. The rule gives a stack
for the next instruction, where the instruction falls through, and one for each target that
its operand names. Each is the stack before the instruction without its top `taken` items, and
with `put` items on top. Where the rule gives a stack to neither, the two counts are given no
meaning. -/
structure Seen where
  /-- The instruction as `Frame.lean` gives it. -/
  decoded : Decoded
  /-- Its operand, as far as it is given. -/
  operand : Operand
  /-- How many items the instruction takes from the top of the stack. -/
  taken : Nat
  /-- How many items it puts on the stack. -/
  put : Nat
  deriving DecidableEq, Repr
```

### `Codicil/Slice.lean`

<a id="Codicil.Slice.Prefix"></a>

```lean
/-- An instruction prefix (§III.2.1 to §III.2.6), with its operand as decoded. -/
inductive Prefix where
  /-- `constrained. thisType` (§III.2.1). The operand is a metadata token. -/
  | constrained (thisType : Nat)
  /-- `no.` (§III.2.2). The operand is an unsigned int8, the flags. -/
  | no (flags : Nat)
  /-- `readonly.` (§III.2.3). No operand. -/
  | readonly
  /-- `tail.` (§III.2.4). No operand. -/
  | tail
  /-- `unaligned. alignment` (§III.2.5). The operand is an unsigned int8. -/
  | unaligned (alignment : Nat)
  /-- `volatile.` (§III.2.6). No operand. -/
  | volatile
  deriving DecidableEq, Repr
```

<a id="Codicil.Slice.Follower"></a>

```lean
/-- The family of the instruction that a list of prefixes stands on. Each name covers every
form of its family: `ldarg` is `ldarg`, `ldarg.s` and `ldarg.0` to `ldarg.3`; `ldind` is
every `ldind.*` of the slice; `stelem` is `stelem.ref`. -/
inductive Follower where
  -- loads and stores
  | ldarg | ldarga | starg | ldloc | ldloca | stloc | ldcI4 | ldcI8 | ldnull | ldstr
  | dup | pop | nop
  -- numeric
  | add | sub | mul | bitAnd | bitOr | bitXor | shl | ceq | conv
  -- branches
  | br | brfalse | brtrue | beq | bge | bgeUn | bgt | bgtUn | ble | bleUn | blt | bltUn
  | bneUn | switch | ret | leave | throw | rethrow | endfilter | endfinally
  -- objects
  | box | initobj | isinst | ldflda | ldsfld | stfld | ldobj | ldind | stind | newarr
  | newobj | stelem | ldtoken
  -- calls
  | call | callvirt
  deriving DecidableEq, Repr
```

### `Codicil/Stack.lean`

<a id="Codicil.top1"></a>

```lean
/-- The top item of a stack and the rest, if the stack is not empty. -/
def top1 {α : Type} : List α → Option (α × List α)
  | a :: rest => some (a, rest)
  | [] => none
```

<a id="Codicil.top2"></a>

```lean
/-- The top two items of a stack and the rest: the top item first. -/
def top2 {α : Type} : List α → Option (α × α × List α)
  | a :: b :: rest => some (a, b, rest)
  | _ => none
```

<a id="Codicil.popN"></a>

```lean
/-- The top `n` items of a stack, in the order they were pushed, and the rest. -/
def popN {α : Type} (n : Nat) (stack : List α) : Option (List α × List α) :=
  if n ≤ stack.length then some ((stack.take n).reverse, stack.drop n) else none
```

<a id="Codicil.popCall"></a>

```lean
/-- For a call through an object: the object, the `n` arguments above it in the
order they were pushed, and the rest of the stack. -/
def popCall {α : Type} (n : Nat) (stack : List α) : Option (α × List α × List α) :=
  match popN (n + 1) stack with
  | some (obj :: args, rest) => some (obj, args, rest)
  | _ => none
```

### `Codicil/State.lean`

<a id="Codicil.State"></a>

```lean
/-- The verification state at one instruction. The top of the stack is the head
of the list. -/
structure State (Ty : Type) where
  stack : List Ty
  deriving DecidableEq, Repr
```

<a id="Codicil.State.push"></a>

```lean
/-- The state with one more item on the stack. -/
def State.push {Ty : Type} (t : Ty) (s : State Ty) : State Ty :=
  { s with stack := t :: s.stack }
```

<a id="Codicil.State.withStack"></a>

```lean
/-- The state with the stack replaced. -/
def State.withStack {Ty : Type} (stack : List Ty) (s : State Ty) : State Ty :=
  { s with stack := stack }
```

<a id="Codicil.Succ"></a>

```lean
/-- Where control goes after an instruction, and with what state. -/
structure Succ (Ty : Type) where
  /-- The state on falling through to the next instruction; `none` when the
  instruction does not fall through. -/
  next : Option (State Ty)
  /-- The state carried to each branch target. -/
  jumps : List (Nat × State Ty)
  deriving DecidableEq, Repr
```

<a id="Codicil.Succ.fallThrough"></a>

```lean
/-- Control falls through to the next instruction, in state `s`. -/
def Succ.fallThrough {Ty : Type} (s : State Ty) : Succ Ty := ⟨some s, []⟩
```

<a id="Codicil.Succ.branchTo"></a>

```lean
/-- Control goes to `target` only, in state `s`. -/
def Succ.branchTo {Ty : Type} (target : Nat) (s : State Ty) : Succ Ty := ⟨none, [(target, s)]⟩
```

<a id="Codicil.Succ.fallThroughOr"></a>

```lean
/-- Control falls through in state `s`, or goes to `target` in the same state. -/
def Succ.fallThroughOr {Ty : Type} (target : Nat) (s : State Ty) : Succ Ty :=
  ⟨some s, [(target, s)]⟩
```

### `Codicil/Tables/Numeric.lean`

<a id="Codicil.Numeric.Kind"></a>

```lean
/-- "The types tracked by the CLI are: int32, int64, native int, F, O, and &." (§III.1.5,
paragraph 1). They are the headings of the rows and columns of the tables. `float` is the
tables' F, `managed` their & and `object` their O. -/
inductive Kind where
  | int32 | int64 | nativeInt | float | managed | object
  deriving DecidableEq, Repr
```

<a id="Codicil.Numeric.BinaryOp"></a>

```lean
/-- The instructions Table III.2 is for: "Table III.2 shows the result type for A op B—where
op is add, div, mul, rem, or sub" (§III.1.5, paragraph 2). -/
inductive BinaryOp where
  | add | div | mul | rem | sub
  deriving DecidableEq, Repr
```

<a id="Codicil.Numeric.NumericBox"></a>

```lean
/-- A box of Table III.2 that is not marked ✗: the result type; the instructions the box is
restricted to, or `none` for a box "holding simply a result type", which applies "to all five
instructions"; and whether it is shaded. No box of the table has a footnote. -/
structure NumericBox where
  result : Kind
  only : Option (List BinaryOp) := none
  shaded : Bool := false
  deriving DecidableEq, Repr
```

<a id="Codicil.Numeric.binaryTable"></a>

```lean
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
```

<a id="Codicil.Numeric.NumericBox.admits"></a>

```lean
/-- The executable form of `NumericBox.Admits`. -/
def NumericBox.admits (box : NumericBox) (op : BinaryOp) : Bool :=
  match box.only with
  | none => true
  | some ops => ops.contains op
```

<a id="Codicil.Numeric.binaryFor"></a>

```lean
/-- The executable form of `BinaryFor`. -/
def binaryFor (op : BinaryOp) (a b : Kind) : Option NumericBox :=
  match binaryTable a b with
  | none => none
  | some box => if box.admits op then some box else none
```

<a id="Codicil.Numeric.CompareOp"></a>

```lean
/-- The instructions Table III.4 is for: "Used for beq, beq.s, bge, bge.s, bge.un, bge.un.s,
bgt, bgt.s, bgt.un, bgt.un.s, ble, ble.s, ble.un, ble.un.s, blt, blt.s, blt.un, blt.un.s,
bne.un, bne.un.s, ceq, cgt, cgt.un, clt, clt.un." (§III.1.5) -/
inductive CompareOp where
  | beq | beq_s | bge | bge_s | bge_un | bge_un_s | bgt | bgt_s | bgt_un | bgt_un_s
  | ble | ble_s | ble_un | ble_un_s | blt | blt_s | blt_un | blt_un_s | bne_un | bne_un_s
  | ceq | cgt | cgt_un | clt | clt_un
  deriving DecidableEq, Repr
```

<a id="Codicil.Numeric.CompareBox"></a>

```lean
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
```

<a id="Codicil.Numeric.equalityOps"></a>

```lean
/-- The instructions that every box of Table III.4 with a list lists: "beq[.s], bne.un[.s],
ceq". -/
def equalityOps : List CompareOp := [.beq, .beq_s, .bne_un, .bne_un_s, .ceq]
```

<a id="Codicil.Numeric.comparisonTable"></a>

```lean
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
```

<a id="Codicil.Numeric.CompareBox.admits"></a>

```lean
/-- The executable form of `CompareBox.Admits`. -/
def CompareBox.admits (box : CompareBox) (op : CompareOp) : Bool :=
  match box.only with
  | none => true
  | some ops => ops.contains op || (box.footnote == some 2 && op == .cgt_un)
```

<a id="Codicil.Numeric.compareFor"></a>

```lean
/-- The executable form of `CompareFor`. -/
def compareFor (op : CompareOp) (a b : Kind) : Option CompareBox :=
  match comparisonTable a b with
  | none => none
  | some box => if box.admits op then some box else none
```

<a id="Codicil.Numeric.integerTable"></a>

```lean
/-- Table III.5 as a function, box by box. -/
def integerTable : Kind → Kind → Option Kind
  | .int32, .int32 => some .int32
  | .int32, .nativeInt => some .nativeInt
  | .int64, .int64 => some .int64
  | .nativeInt, .int32 => some .nativeInt
  | .nativeInt, .nativeInt => some .nativeInt
  | _, _ => none
```

<a id="Codicil.Numeric.shiftTable"></a>

```lean
/-- Table III.6 as a function, box by box. -/
def shiftTable : Kind → Kind → Option Kind
  | .int32, .int32 => some .int32
  | .int32, .nativeInt => some .int32
  | .int64, .int32 => some .int64
  | .int64, .nativeInt => some .int64
  | .nativeInt, .int32 => some .nativeInt
  | .nativeInt, .nativeInt => some .nativeInt
  | _, _ => none
```

<a id="Codicil.Numeric.ConvertRow"></a>

```lean
/-- The rows of Table III.8, "Convert-To", as printed: `short` is "int8, unsigned int8, int16,
unsigned int16", `word` is "int32, unsigned int32", and `floats` is "All Float Types". -/
inductive ConvertRow where
  | short | word | int64 | unsignedInt64 | nativeInt | nativeUnsignedInt | floats
  deriving DecidableEq, Repr
```

<a id="Codicil.Numeric.ConvertAction"></a>

```lean
/-- What the boxes of Table III.8 say: "Truncate", "Nop", "Sign extend", "Zero extend",
"Truncate to zero", "Stop GC tracking", "To Float" and "Change precision". -/
inductive ConvertAction where
  | truncate | nop | signExtend | zeroExtend | truncateToZero | stopGCTracking | toFloat
  | changePrecision
  deriving DecidableEq, Repr
```

<a id="Codicil.Numeric.ConvertBox"></a>

```lean
/-- A box of Table III.8 that is not marked ✗: what it says, its footnote mark, and whether it
is shaded. -/
structure ConvertBox where
  action : ConvertAction
  footnote : Option Nat := none
  shaded : Bool := false
  deriving DecidableEq, Repr
```

<a id="Codicil.Numeric.truncateBox"></a>

```lean
/-- "Truncate", with the mark 1. -/
def truncateBox : Option ConvertBox := some { action := .truncate, footnote := some 1 }
```

<a id="Codicil.Numeric.toZeroBox"></a>

```lean
/-- "Truncate to zero", with the mark 2. -/
def toZeroBox : Option ConvertBox := some { action := .truncateToZero, footnote := some 2 }
```

<a id="Codicil.Numeric.stopGCBox"></a>

```lean
/-- "Stop GC tracking", shaded. -/
def stopGCBox : Option ConvertBox := some { action := .stopGCTracking, shaded := true }
```

<a id="Codicil.Numeric.conversionTable"></a>

```lean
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
```

### `Codicil/Types/Functions.lean`

<a id="Codicil.Types.Underlying"></a>

```lean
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
```

<a id="Codicil.Types.underlying"></a>

```lean
def underlying (t : Ty) : Ty :=
  match t with
  | .boolEnum _ => .boolean
  | .charEnum _ => .character
  | .enumeration _ w s => .integer w s
  | _ => t
```

<a id="Codicil.Types.Reduced"></a>

```lean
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
```

<a id="Codicil.Types.reduced"></a>

```lean
def reduced (t : Ty) : Ty :=
  match underlying t with
  | .integer w _ => .integer w false
  | v => v
```

<a id="Codicil.Types.Scalar"></a>

```lean
/-- The table that rules 1 and 2 of the verification type share: "a. int8 or bool,
then … int8. b. int16 or character, then … int16. c. int32 … d. int64 … e. native
int". It is applied to a reduced type, so the integer types here are signed. -/
def Scalar (t u : Ty) : Prop :=
  match t with
  | .boolean => u = .integer .w8 false
  | .character => u = .integer .w16 false
  | .integer w _ => u = .integer w false
  | _ => u = t
```

<a id="Codicil.Types.scalar"></a>

```lean
def scalar (t : Ty) : Ty :=
  match t with
  | .boolean => .integer .w8 false
  | .character => .integer .w16 false
  | .integer w _ => .integer w false
  | _ => t
```

<a id="Codicil.Types.Pointee"></a>

```lean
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
```

<a id="Codicil.Types.pointee"></a>

```lean
/-- The executable form of `Pointee`. -/
def pointee (rd : Reading) (s : Ty) : Ty :=
  match s, rd.unmanaged with
  | .unmanaged _, .atVerification => .integer .native false
  | s, _ => scalar (reduced s)
```

<a id="Codicil.Types.Verification"></a>

```lean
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
* An unmanaged pointer type (the library's finding F-011). §I.12.1.1.1, last
  paragraph: "The metadata allows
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
```

<a id="Codicil.Types.verificationIn"></a>

```lean
/-- The executable form of the verification type, under a reading. -/
def verificationIn (rd : Reading) (t : Ty) : Ty :=
  match t, rd.controlledAsManaged, rd.unmanaged with
  | .byref s, _, _ => .byref (pointee rd s)
  | .controlled s, true, _ => .controlled (pointee rd s)
  | .controlled s, false, _ => .controlled s
  | .unmanaged _, _, .atVerification => .integer .native false
  | .unmanaged s, _, _ => .unmanaged s
  | t, _, _ => scalar (reduced t)
```

<a id="Codicil.Types.Intermediate"></a>

```lean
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
```

<a id="Codicil.Types.intermediateIn"></a>

```lean
/-- The executable form of the intermediate type, under a reading. -/
def intermediateIn (rd : Reading) (t : Ty) : Ty :=
  match verificationIn rd t with
  | .integer .w8 _ | .integer .w16 _ | .integer .w32 _ => .integer .w32 false
  | .f32 | .f64 | .floating => .floating
  | .unmanaged s => if rd.unmanaged = .atIntermediate then .integer .native false else .unmanaged s
  | v => v
```

<a id="Codicil.Types.intermediate"></a>

```lean
/-- The intermediate type under the working choices. -/
abbrev intermediate : Ty → Ty := intermediateIn Reading.working
```

<a id="Codicil.Types.DirectBase"></a>

```lean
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
```

<a id="Codicil.Types.directBase"></a>

```lean
def directBase (p : Program) (t : Ty) : Option Ty :=
  match t with
  | .array .. => some (.named .classType p.arrayName .nil)
  | .named .iface _ _ => some (.named .classType p.objectName .nil)
  | .named .classType n a | .named .delegate n a => p.extendsAt n a
  | .boxed (.enumeration ..) | .boxed (.boolEnum _) | .boxed (.charEnum _) =>
    some (.named .classType p.enumName .nil)
  | .boxed v => if boxableValue v then some (.named .classType p.valueName .nil) else none
  | _ => none
```

<a id="Codicil.Types.Interfaces"></a>

```lean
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
```

<a id="Codicil.Types.interfaces"></a>

```lean
def interfaces (p : Program) (t : Ty) : List Ty :=
  match t with
  | .named .. | .integer .. | .boolean | .character | .typedref | .f32 | .f64 => p.implementsAt t
  | _ => []
```

<a id="Codicil.Types.Reference"></a>

```lean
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
```

<a id="Codicil.Types.reference"></a>

```lean
def reference : Ty → Bool
  | .named k _ _ => decide (k ≠ .value)
  | .array .. => true
  | _ => false
```

### `Codicil/Types/Merge.lean`

<a id="Codicil.Types.ObjectType"></a>

```lean
/-- An object type, for rule 3 of the merge: "Array types, explicitly defined object
types, and boxed types are object types" (§I.8.9, note); "object types (including
delegates)" (§I.8.9). Interface types and the null type are not. Under the working
choice of finding F-029 a boxed generic parameter is not either, although a generic
parameter has a boxed form (§III.1.8.1.1). A typed reference has no boxed form (finding
F-033, ruled), so its `boxed` is not an object type under either reading of F-029. -/
def ObjectType : Ty → Prop
  | .named k _ _ => k = .classType ∨ k = .delegate
  | .array .. => True
  | .boxed v => BoxableValue v
  | _ => False
```

<a id="Codicil.Types.objectType"></a>

```lean
def objectType : Ty → Bool
  | .named .classType .. | .named .delegate .. | .array .. => true
  | .boxed v => boxableValue v
  | _ => false
```

<a id="Codicil.Types.Line"></a>

```lean
/-- `Line p t ts`: `ts` is the chain of base classes from `t` up: `t`, its direct base
class, that one's, and so on, to a type that has none. -/
inductive Line (p : Program) : Ty → List Ty → Prop
  | root {t} : directBase p t = none → Line p t [t]
  | step {t b bs} : directBase p t = some b → Line p b bs → Line p t (t :: bs)
```

<a id="Codicil.Types.Height"></a>

```lean
/-- A measure that decreases along every base-class edge: what the executable chain
needs to terminate. In a valid program "The graph of the inherits-relation shall form
a singly rooted tree with System.Object at the base" (§I.8.9.9); the input supplies
the measure. -/
structure Height (p : Program) where
  depth : Ty → Nat
  decreases : ∀ t b, directBase p t = some b → depth b < depth t
```

<a id="Codicil.Types.lineage"></a>

```lean
/-- The executable chain of base classes. -/
def lineage (h : Height p) (t : Ty) : List Ty :=
  match _e : directBase p t with
  | none => [t]
  | some b => t :: lineage h b
termination_by h.depth t
decreasing_by apply h.decreases; assumption
```

<a id="Codicil.Types.FirstCommon"></a>

```lean
/-- `FirstCommon ys xs u`: `u` is the first element of `xs` that is in `ys`. -/
inductive FirstCommon (ys : List Ty) : List Ty → Ty → Prop
  | hit {x xs} : x ∈ ys → FirstCommon ys (x :: xs) x
  | skip {x xs u} : x ∉ ys → FirstCommon ys xs u → FirstCommon ys (x :: xs) u
```

<a id="Codicil.Types.firstCommon"></a>

```lean
def firstCommon (ys xs : List Ty) : Option Ty := xs.find? (· ∈ ys)
```

<a id="Codicil.Types.Closest"></a>

```lean
/-- The closest common supertype of `s` and `t`, under the working choice of finding
F-028: the first type on the chain of base classes of `s` that is also on the chain of
`t`. Object types form "a singly rooted tree with System.Object at the base"
(§I.8.9.9), and "Object types form a single inheritance tree; interface types do not"
(§I.8.9.11), so among object types this is the nearest common base class, it exists,
and it is unique. An interface is never the result. -/
def Closest (p : Program) (s t u : Ty) : Prop :=
  ∃ xs ys, Line p s xs ∧ Line p t ys ∧ FirstCommon ys xs u
```

<a id="Codicil.Types.closest"></a>

```lean
def closest (h : Height p) (s t : Ty) : Option Ty :=
  firstCommon (lineage h t) (lineage h s)
```

<a id="Codicil.Types.MergeBy"></a>

```lean
/-- "Let T be the type from the slot on the newly computed state and S be the type from
the corresponding slot on the previously stored state. The merged type, U, shall be
computed as follows (recall that S := T is the compatibility function defined in
§III.1.8.1.2.2):
1. if S := T then U=S
2. Otherwise, if T := S then U=T
3. Otherwise, if S and T are both object types, then let V be the closest common
   supertype of S and T then U=V.
4. Otherwise, the merge shall fail." (§III.1.8.1.3, paragraph 2)

`MergeBy p obj closest s t u`: the merge of the stored `s` and the new `t` is `u`, with
`obj` for "object types" and `closest` for "the closest common supertype". Where no
case holds, the merge fails (rule 4). "S := T" is read as: T is verifier-assignable-to S (the
library's finding F-008). -/
def MergeBy (p : Program) (obj : Ty → Prop) (closest : Ty → Ty → Ty → Prop) (s t u : Ty) : Prop :=
  (Verifier p t s ∧ u = s) ∨
  (¬ Verifier p t s ∧ Verifier p s t ∧ u = t) ∨
  (¬ Verifier p t s ∧ ¬ Verifier p s t ∧ obj s ∧ obj t ∧ closest s t u)
```

<a id="Codicil.Types.Merge"></a>

```lean
/-- The merge of two types under the working choices of findings F-028 and F-029. -/
abbrev Merge (p : Program) : Ty → Ty → Ty → Prop := MergeBy p ObjectType (Closest p)
```

<a id="Codicil.Types.merge"></a>

```lean
/-- The executable merge of two types, under the working choices, given a test for
verifier-assignable-to. -/
def merge (s t : Ty) : Option Ty :=
  if test t s then some s
  else if test s t then some t
  else if objectType s && objectType t then closest h s t
  else none
```

<a id="Codicil.Types.StackState"></a>

```lean
/-- A stack state: "The stack state specifies the number of slots on the CIL stack at
that point in the code and for each slot a required type that shall be present in that
slot" (§III.1.8.1.1). Top first. -/
abbrev StackState := List Ty
```

<a id="Codicil.Types.StackMergeBy"></a>

```lean
/-- "The merge shall be computed by comparing the number of slots in each stack state.
If they differ, the merge shall fail. If they match, then the overall merge shall be
computed by merging the states slot-by-slot" (§III.1.8.1.3, paragraph 2). -/
inductive StackMergeBy (merge : Ty → Ty → Ty → Prop) : StackState → StackState → StackState → Prop
  | empty : StackMergeBy merge [] [] []
  | slot {s t u ss ts us} : merge s t u → StackMergeBy merge ss ts us →
      StackMergeBy merge (s :: ss) (t :: ts) (u :: us)
```

<a id="Codicil.Types.StackMerge"></a>

```lean
/-- The merge of two stack states under the working choices. -/
abbrev StackMerge (p : Program) := StackMergeBy (Merge p)
```

<a id="Codicil.Types.stackMerge"></a>

```lean
def stackMerge : StackState → StackState → Option StackState
  | [], [] => some []
  | s :: ss, t :: ts => do
    let u ← merge h test s t
    let us ← stackMerge ss ts
    return u :: us
  | _, _ => none
```

<a id="Codicil.Types.Store"></a>

```lean
/-- What is stored at an instruction: the new stack state, if none was stored before
("If there is no existing stack state, the simulated stack state is stored for future
use"); otherwise the merge of the stored state and the new one. -/
def Store (p : Program) (old : Option StackState) (new result : StackState) : Prop :=
  match old with
  | none => result = new
  | some ss => StackMerge p ss new result
```

<a id="Codicil.Types.store"></a>

```lean
def store (old : Option StackState) (new : StackState) : Option StackState :=
  match old with
  | none => some new
  | some ss => stackMerge h test ss new
```

### `Codicil/Types/Relations.lean`

<a id="Codicil.Types.rank"></a>

```lean
/-- The rank of an array (§II.14.2): 1 for a vector. -/
def rank : ArrayShape → Nat
  | .vector => 1
  | .general n => n + 1
```

<a id="Codicil.Types.Rule6Shapes"></a>

```lean
/-- The two array shapes that rule 6 of compatible-with relates: "T is an array with
rank r … and U is an array with the same rank r". Under the working choice of finding
F-030 rule 6 is about general arrays, and vectors are left to rules 5 and 7; under
`Reading.vectorsInRule6` it relates any two arrays of the same rank. -/
def Rule6Shapes (rd : Reading) (s z : ArrayShape) : Prop :=
  rank s = rank z ∧ (rd.rule6Vectors = true ∨ (s ≠ .vector ∧ z ≠ .vector))
```

<a id="Codicil.Types.managed"></a>

```lean
/-- The executable form of `Managed`. -/
def managed (rd : Reading) : Ty → Bool
  | .byref _ => true
  | .controlled _ => rd.controlledAsManaged
  | _ => false
```

<a id="Codicil.Types.Fact"></a>

```lean
/-- The judgments the relations are made of. `ver t u` is a rule of
verifier-assignable-to applied to `t` and `u`, which are already verification types. -/
inductive Fact where
  /-- compatible-with on signature types, §I.8.7.1 -/
  | sig (t u : Ty)
  /-- rule 8 of compatible-with: the arguments `a` and `b` agree under the variances `ds` -/
  | args (ds : List Variance) (a b : Args)
  /-- array-element-compatible-with, §I.8.7.1 -/
  | elem (t u : Ty)
  /-- method-signature compatible-with, §I.8.7.1 -/
  | method (t u : Ty)
  /-- rule 3 of method-signature compatible-with: each parameter is assignable-to its
  counterpart -/
  | params (a b : Args)
  /-- compatible-with on location types, §I.8.7.2 -/
  | loc (t u : Ty)
  /-- pointer-element-compatible-with, §I.8.7.2 -/
  | pointer (t u : Ty)
  /-- assignable-to, §I.8.7.3 -/
  | assign (t u : Ty)
  /-- the rules of verifier-assignable-to, §III.1.8.1.2.3, on verification types -/
  | ver (t u : Ty)
  deriving DecidableEq
```

<a id="Codicil.Types.Holds"></a>

```lean
/-- The relations of §I.8.7 and §III.1.8.1.2.3, rule by rule. -/
inductive Holds (p : Program) (rd : Reading) : Fact → Prop where
  /- §I.8.7.1: "A signature type T is compatible-with a signature type U if and only
  if at least one of the following holds. [Formally, the compatible-with relation is
  the smallest relation that is closed under the following rules.]" -/
  /-- "1. T is identical to U." -/
  | same {t : Ty} : Holds p rd (.sig t t)
  /-- "2. There exists some V such that T is compatible-with V and V is
  compatible-with U." -/
  | through {t v u : Ty} : Holds p rd (.sig t v) → Holds p rd (.sig v u) → Holds p rd (.sig t u)
  /-- "3. T is a reference type, and U is the direct base class of T." -/
  | parent {t u : Ty} : reference t = true → directBase p t = some u → Holds p rd (.sig t u)
  /-- "4. T is a reference type, and U is an interface directly implemented by T." -/
  | implements {t u : Ty} : reference t = true → u ∈ interfaces p t → Holds p rd (.sig t u)
  /-- "5. T is a zero-based rank-1 array V[], and U is a zero-based rank-1 array W[],
  and V is array-element-compatible-with W." -/
  | vectors {v w : Ty} : Holds p rd (.elem v w) →
      Holds p rd (.sig (.array .vector v) (.array .vector w))
  /-- "6. T is an array with rank r and element type V, and U is an array with the
  same rank r and element type W, and V is array-element-compatible-with W."
  (finding F-030) -/
  | arrays {s z : ArrayShape} {v w : Ty} : Rule6Shapes rd s z → Holds p rd (.elem v w) →
      Holds p rd (.sig (.array s v) (.array z w))
  /-- "7. T is a zero-based rank-1 array V[], and U is IList<W>, and V is
  array-element-compatible-with W." -/
  | list {v w : Ty} : Holds p rd (.elem v w) →
      Holds p rd (.sig (.array .vector v) (.named .iface p.listName (.cons w .nil)))
  /-- "8. T is D<T1,…,Tn> and U is D<U1,…,Un> for some interface or delegate type D
  with variance declarations var_1 to var_n, and for each i from 1 to n, one of the
  following holds: …" -/
  | variant {k : TypeKind} {n : Nat} {a b : Args} : (k = .iface ∨ k = .delegate) →
      Holds p rd (.args (p.variance n) a b) → Holds p rd (.sig (.named k n a) (.named k n b))
  /-- Rule 8, when no parameter is left. -/
  | empty : Holds p rd (.args [] .nil .nil)
  /-- "a. var_i = none (no variance), and Ti is identical to Ui" -/
  | invariant {ds : List Variance} {t : Ty} {a b : Args} : Holds p rd (.args ds a b) →
      Holds p rd (.args (.invariant :: ds) (.cons t a) (.cons t b))
  /-- "b. var_i = + (covariance), and Ti is compatible-with Ui" -/
  | covariant {ds : List Variance} {t u : Ty} {a b : Args} : Holds p rd (.sig t u) →
      Holds p rd (.args ds a b) → Holds p rd (.args (.covariant :: ds) (.cons t a) (.cons u b))
  /-- "c. var_i = - (contravariance), and Ui is compatible-with Ti" -/
  | contravariant {ds : List Variance} {t u : Ty} {a b : Args} : Holds p rd (.sig u t) →
      Holds p rd (.args ds a b) → Holds p rd (.args (.contravariant :: ds) (.cons t a) (.cons u b))
  /-- "9. T and U are method signatures and T is method-signature compatible-with U." -/
  | methods {t u : Ty} : Holds p rd (.method t u) → Holds p rd (.sig t u)
  /- §I.8.7.1: "A signature type T is array-element-compatible-with a signature type U
  if and only if T has underlying type V and U has underlying type W and either:" -/
  /-- "1. V is compatible-with W; or" -/
  | elements {t u : Ty} : Holds p rd (.sig (underlying t) (underlying u)) → Holds p rd (.elem t u)
  /-- "2. V and W have the same reduced type." -/
  | bits {t u : Ty} : reduced (underlying t) = reduced (underlying u) → Holds p rd (.elem t u)
  /-- §I.8.7.1: "A method signature type T is method-signature compatible-with a method
  signature type U if and only if: 1. For each signature, independently, if the
  signature is for an instance method it carries the type of this. […] 2. The calling
  conventions of T and U shall match exactly, ignoring the distinction between static
  and instance methods … 3. For each parameter type of P of T, and corresponding type Q
  of U, P is assignable-to Q. 4. For the return type P of T, and return type Q of U, Q
  is assignable-to P."

  Rule 1: each receiver is static or carried as the first parameter (finding F-046).
  Rule 2: the two share one convention key (finding F-044). Rule 3: the parameter lists
  are paired off to the end of both, so they have the same length (finding F-043). The
  directions of rules 3 and 4 are the standard's, as printed. -/
  | signature {c : ConventionKey} {i j : Receiver} {a b : Args} {t u : Ty} :
      (i = .staticMethod ∨ i = .included) → (j = .staticMethod ∨ j = .included) →
      Holds p rd (.params a b) → Holds p rd (.assign u t) →
      Holds p rd (.method (.method c i a t) (.method c j b u))
  /-- Rule 3 of method-signature compatible-with, when no parameter is left. -/
  | noParams : Holds p rd (.params .nil .nil)
  /-- Rule 3, for one pair of corresponding parameters. -/
  | nextParam {t u : Ty} {a b : Args} : Holds p rd (.assign t u) → Holds p rd (.params a b) →
      Holds p rd (.params (.cons t a) (.cons u b))
  /- §I.8.7.2: "A location type T is compatible-with a location type U if and only if
  one of the following holds." -/
  /-- "1. T and U are not managed pointer types and T is compatible-with U according to
  the definition in §I.8.7.1." -/
  | ordinary {t u : Ty} : managed rd t = false → managed rd u = false → Holds p rd (.sig t u) →
      Holds p rd (.loc t u)
  /-- "2. T and U are both managed pointer types and T is pointer-element-compatible-with
  U." -/
  | pointers {v w : Ty} : Holds p rd (.pointer (.byref v) (.byref w)) →
      Holds p rd (.loc (.byref v) (.byref w))
  /-- "A managed pointer type T is pointer-element-compatible-with a managed pointer type
  U if and only if T has verification type V and U has verification type W and V is
  identical to W." (§I.8.7.2) -/
  | pointerEq {v w : Ty} : verificationIn rd (.byref v) = verificationIn rd (.byref w) →
      Holds p rd (.pointer (.byref v) (.byref w))
  /- §I.8.7.3: "A location type T is assignable-to a location type U if one of the
  following holds:" -/
  /-- "1. T is identical to U." -/
  | identity {t : Ty} : Holds p rd (.assign t t)
  /-- "2. There exists some V such that T is assignable-to V and V is assignable-to U." -/
  | chain {t v u : Ty} : Holds p rd (.assign t v) → Holds p rd (.assign v u) →
      Holds p rd (.assign t u)
  /-- "3. T has intermediate type V, U has intermediate type W, and V is identical to W." -/
  | representation {t u : Ty} : intermediateIn rd t = intermediateIn rd u → Holds p rd (.assign t u)
  /-- "4. T has intermediate type native int and U has intermediate type int32, or
  vice-versa." The first half. -/
  | native32 {t u : Ty} : intermediateIn rd t = .integer .native false →
      intermediateIn rd u = .integer .w32 false → Holds p rd (.assign t u)
  /-- Rule 4, "or vice-versa". -/
  | toNative {t u : Ty} : intermediateIn rd t = .integer .w32 false →
      intermediateIn rd u = .integer .native false → Holds p rd (.assign t u)
  /-- "5. T is compatible-with U." Compatible-with on location types (§I.8.7.2). -/
  | compatible {t u : Ty} : Holds p rd (.loc t u) → Holds p rd (.assign t u)
  /- §III.1.8.1.2.3: "A type Q is verifier-assignable-to R (sometimes written R := Q)
  if and only if T is the verification type of Q, and U is the verification type of R,
  and at least one of the following holds:" -/
  /-- "1. T is identical to U." -/
  | equal {t : Ty} : Holds p rd (.ver t t)
  /-- "2. There exists some V such that T is verifier-assignable-to V and V is
  verifier-assignable-to U." Verifier-assignable-to is the rules applied to
  verification types, so each of the three is taken to its verification type. -/
  | via {t v u : Ty} : Holds p rd (.ver (verificationIn rd t) (verificationIn rd v)) →
      Holds p rd (.ver (verificationIn rd v) (verificationIn rd u)) → Holds p rd (.ver t u)
  /-- "3. T is assignable-to U according to the rules in §I.8.7.3." -/
  | assignment {t u : Ty} : Holds p rd (.assign t u) → Holds p rd (.ver t u)
  /-- "4. T is a controlled-mutability managed pointer type to type V and U is a
  controlled-mutability managed pointer type to type W and V is
  pointer-element-assignable-to W." Pointer-element-assignable-to is read as
  pointer-element-compatible-with on V& and W& (finding F-039). -/
  | controlled {v w : Ty} : Holds p rd (.pointer (.byref v) (.byref w)) →
      Holds p rd (.ver (.controlled v) (.controlled w))
  /-- "5. T is a managed pointer type V& and U is a controlled-mutability managed
  pointer type to type W and V is pointer-element-assignable-to W." -/
  | restrict {v w : Ty} : Holds p rd (.pointer (.byref v) (.byref w)) →
      Holds p rd (.ver (.byref v) (.controlled w))
  /-- "6. T is boxed V and U is the immediate base class of V." The immediate base
  class of V is the base class of its boxed form (finding F-045), which exists only
  when V is a value type that can be boxed (finding F-033, ruled). -/
  | boxParent {v u : Ty} : directBase p (.boxed v) = some u → Holds p rd (.ver (.boxed v) u)
  /-- "7. T is boxed V and U is an interface directly implemented by V." Only when V is
  a value type that can be boxed (finding F-033, ruled). -/
  | boxInterface {v u : Ty} : boxableValue v = true → u ∈ interfaces p v →
      Holds p rd (.ver (.boxed v) u)
  /-- "8. T is boxed X for a generic parameter X and V is a generic constraint declared
  on parameter X." V is read as U (finding F-040). -/
  | constraintType {n : Nat} {u : Ty} : u ∈ p.constraints n → Holds p rd (.ver (.boxed (.param n)) u)
  /-- "9. T is the null type, and U is a reference type." -/
  | nullRef {u : Ty} : reference u = true → Holds p rd (.ver .null u)
```

<a id="Codicil.Types.VerifierIn"></a>

```lean
/-- Verifier-assignable-to under a reading: "Q is verifier-assignable-to R … if and
only if T is the verification type of Q, and U is the verification type of R, and" one
of the rules holds of T and U (§III.1.8.1.2.3). -/
abbrev VerifierIn (p : Program) (rd : Reading) (q r : Ty) : Prop :=
  Holds p rd (.ver (verificationIn rd q) (verificationIn rd r))
```

<a id="Codicil.Types.Verifier"></a>

```lean
/-- Verifier-assignable-to under the working choices. "U := T" means that T is
verifier-assignable-to U. -/
abbrev Verifier (p : Program) (q r : Ty) : Prop := VerifierIn p Reading.working q r
```

### `Codicil/Types/Types.lean`

<a id="Codicil.Types.Width"></a>

```lean
/-- The width of a built-in integer type (Table I.1, §I.8.2.2). -/
inductive Width where
  | w8 | w16 | w32 | w64 | native
  deriving DecidableEq, Repr
```

<a id="Codicil.Types.TypeKind"></a>

```lean
/-- The kind of a declared type that is named: a class, a delegate, an interface,
or a value type (§I.8.9). Enumerations have their own constructors of `Ty`. -/
inductive TypeKind where
  | classType | delegate | iface | value
  deriving DecidableEq, Repr
```

<a id="Codicil.Types.ArrayShape"></a>

```lean
/-- An array type is a vector, one of the "single dimensional, zero-based arrays
(also known as vectors)", or a general array of some rank (§I.8.9.1). The rank of a
general array is `rankMinusOne + 1`: "Zero-dimensional arrays are not supported"
(§I.8.9.1). -/
inductive ArrayShape where
  | vector
  | general (rankMinusOne : Nat)
  deriving DecidableEq, Repr
```

<a id="Codicil.Types.ConventionKey"></a>

```lean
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
```

<a id="Codicil.Types.Receiver"></a>

```lean
/-- How a method signature carries `this` (§I.8.7.1, method-signature
compatible-with, rule 1 and its note). `included`: the signature is for an instance
method and its first parameter is the type of `this`. `explicitVariable`: a variable
whose signature has HASTHIS with EXPLICITTHIS, which the note says is "unsupported by
method-signature compatible-with" (finding F-046). `missing`: the type of `this` is not
known. -/
inductive Receiver where
  | staticMethod | included | missing | explicitVariable
  deriving DecidableEq, Repr
```

<a id="Codicil.Types.Ty"></a>

```lean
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
```

<a id="Codicil.Types.Args"></a>

```lean
/-- A list of types. -/
inductive Args where
  | nil
  | cons (head : Ty) (tail : Args)
  deriving DecidableEq
```

<a id="Codicil.Types.Variance"></a>

```lean
/-- The variance declared on a generic parameter (§I.8.7.1, rule 8; §II.9.5). -/
inductive Variance where
  | invariant | covariant | contravariant
  deriving DecidableEq, Repr
```

<a id="Codicil.Types.Program"></a>

```lean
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
```

<a id="Codicil.Types.ValueType"></a>

```lean
/-- Is the type a value type? The built-in value types of Table I.1, the
enumerations, and the declared value types. F is not: it is not a storage type
(§I.8.7, informative text, "intermediate types"). -/
def ValueType : Ty → Prop
  | .integer .. | .enumeration .. | .boolEnum _ | .charEnum _ | .boolean | .character
  | .f32 | .f64 | .typedref => True
  | .named k _ _ => k = .value
  | _ => False
```

<a id="Codicil.Types.valueType"></a>

```lean
/-- The executable form of `ValueType`. -/
def valueType : Ty → Bool
  | .integer .. | .enumeration .. | .boolEnum _ | .charEnum _ | .boolean | .character
  | .f32 | .f64 | .typedref => true
  | .named k _ _ => k == .value
  | _ => false
```

<a id="Codicil.Types.BoxableValue"></a>

```lean
/-- The value types that can be boxed: every value type except a typed reference.
§I.8.2.4 lists the boxable types, and the first is "A value type (including
instantiations of generic value types) excluding typed references". §I.8.6.1.3 says of
the typed reference type that "It shall not be boxed", and the augments document,
under "Ref Fields", moves that sentence to §I.8.6.1.1 and keeps those words. The
maintainer ruled on finding F-033 that a typed reference has no boxed form (R-002). -/
def BoxableValue : Ty → Prop
  | .typedref => False
  | t => ValueType t
```

<a id="Codicil.Types.boxableValue"></a>

```lean
/-- The executable form of `BoxableValue`. -/
def boxableValue : Ty → Bool
  | .typedref => false
  | t => valueType t
```

<a id="Codicil.Types.HasBoxedForm"></a>

```lean
/-- The types whose boxed form is defined: "For every value type, the CTS defines a
corresponding reference type called the boxed type" (§I.8.2.4, paragraph 1), and
"This notion of boxed type is extended to generic parameters" (§III.1.8.1.1). By the
ruling on finding F-033 (R-002) no other type has a boxed form, and a typed reference,
although it is a value type, has none either (`BoxableValue`).

This is not the standard's notion of a *boxable* type, the types the box instruction
can be applied to (§I.8.2.4): that includes the reference types other than managed
pointers, whose boxing gives the same type (§III.4.1). -/
def HasBoxedForm (t : Ty) : Prop := BoxableValue t ∨ ∃ x, t = .param x
```

<a id="Codicil.Types.hasBoxedForm"></a>

```lean
/-- The executable form of `HasBoxedForm`. -/
def hasBoxedForm (t : Ty) : Bool :=
  boxableValue t || match t with
    | .param _ => true
    | _ => false
```

<a id="Codicil.Types.UnmanagedReading"></a>

```lean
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
```

<a id="Codicil.Types.Reading"></a>

```lean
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
```

<a id="Codicil.Types.Reading.working"></a>

```lean
/-- The working choices: rule 6 does not relate vectors; the rules of §I.8.7 for
managed pointers do not apply to controlled-mutability pointers; an unmanaged pointer
type has the verification type native int. -/
def Reading.working : Reading :=
  { rule6Vectors := false, controlledAsManaged := false, unmanaged := .atVerification }
```

