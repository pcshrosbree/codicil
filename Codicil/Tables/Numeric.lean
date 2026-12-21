import Codicil.Family

/-!
# The operand type tables (§III.1.5)

The standard gives, for each numeric instruction, a table of the operand types it
accepts. A table is transcribed here twice: as relations that list its cells one
to a line, to be read beside the printed table, and as a function, with proofs
that the two agree.

The plain-text copy of the standard loses the tables' marks and shading, so every
cell is read from the PDF.
-/

namespace Codicil

/-- The numeric types "tracked by the CLI" (§III.1.5, paragraph 1). -/
inductive Num where
  | int32 | int64 | nativeInt | F
  deriving DecidableEq, Repr

/-- The six types "tracked by the CLI" (§III.1.5, paragraph 1): the row and
column headings of the operand type tables. `byref` is the tables' `&` and `obj`
their `O`. -/
inductive Kind where
  | num (n : Num) | byref | obj
  deriving DecidableEq, Repr

/-- A cell of an operand type table. -/
inductive Cell where
  /-- The cell holds a result type and is not shaded. -/
  | verifiable (result : Num)
  /-- The cell is shaded: "a CIL instruction that is not verifiable". -/
  | unverifiable
  /-- The cell is marked ✗, or lists instructions that do not include this one. -/
  | invalid
  deriving DecidableEq, Repr

/-- The result type of a cell that is not shaded and not marked ✗. -/
def Cell.result? : Cell → Option Num
  | .verifiable r => some r
  | _ => none

/-- What a cell gives an instruction. A cell that holds a result type `r` and is
not shaded gives `some (some r)`. A shaded cell admits the instruction and holds
no result type that verification uses: it gives `some none`. A cell that is
marked ✗, or that does not admit the instruction, gives `none`. -/
def Cell.valid? : Cell → Option (Option Num)
  | .verifiable r => some (some r)
  | .unverifiable => some none
  | .invalid => none

/-- A cell admits the instruction exactly when it is not the invalid cell. -/
theorem Cell.valid?_isSome_iff (c : Cell) : c.valid?.isSome = true ↔ c ≠ .invalid := by
  cases c <;> simp [Cell.valid?]

/-- A cell that admits the instruction gives a result type exactly when it is not
shaded, and then it is the cell's result type. -/
theorem Cell.valid?_eq_some_some_iff (c : Cell) (r : Num) :
    c.valid? = some (some r) ↔ c = .verifiable r := by
  cases c <;> simp [Cell.valid?]

/-! ## Table III.2: Binary Numeric Operations, read for `add`

Printed page 302. `A` is the type of value1 (the row) and `B` the type of value2
(the column). -/

/-- The cells of Table III.2 that give `add` a result type and are not shaded. -/
inductive AddResult : Kind → Kind → Num → Prop
  | int32_int32 : AddResult (.num .int32) (.num .int32) .int32
  | int32_nativeInt : AddResult (.num .int32) (.num .nativeInt) .nativeInt
  | int64_int64 : AddResult (.num .int64) (.num .int64) .int64
  | nativeInt_int32 : AddResult (.num .nativeInt) (.num .int32) .nativeInt
  | nativeInt_nativeInt : AddResult (.num .nativeInt) (.num .nativeInt) .nativeInt
  | F_F : AddResult (.num .F) (.num .F) .F

/-- The cells of Table III.2 that are shaded and admit `add`: each has the result
type `&` and is not verifiable. -/
inductive AddShaded : Kind → Kind → Prop
  | int32_byref : AddShaded (.num .int32) .byref
  | nativeInt_byref : AddShaded (.num .nativeInt) .byref
  | byref_int32 : AddShaded .byref (.num .int32)
  | byref_nativeInt : AddShaded .byref (.num .nativeInt)

/-- Table III.2 as a function, for `add`. Every cell not listed is marked ✗ or
admits only another instruction. -/
def addCell : Kind → Kind → Cell
  | .num .int32,     .num .int32     => .verifiable .int32
  | .num .int32,     .num .nativeInt => .verifiable .nativeInt
  | .num .int32,     .byref          => .unverifiable
  | .num .int64,     .num .int64     => .verifiable .int64
  | .num .nativeInt, .num .int32     => .verifiable .nativeInt
  | .num .nativeInt, .num .nativeInt => .verifiable .nativeInt
  | .num .nativeInt, .byref          => .unverifiable
  | .num .F,         .num .F         => .verifiable .F
  | .byref,          .num .int32     => .unverifiable
  | .byref,          .num .nativeInt => .unverifiable
  | _,               _               => .invalid

/-- **The function gives a result type exactly where the table does.** -/
theorem addCell_verifiable_iff (a b : Kind) (r : Num) :
    addCell a b = .verifiable r ↔ AddResult a b r := by
  constructor
  · intro h
    cases a with
    | num m =>
      cases b with
      | num n => cases m <;> cases n <;> simp [addCell] at h <;> subst h <;> constructor
      | byref => cases m <;> simp [addCell] at h
      | obj => cases m <;> simp [addCell] at h
    | byref =>
      cases b with
      | num n => cases n <;> simp [addCell] at h
      | byref => simp [addCell] at h
      | obj => simp [addCell] at h
    | obj => cases b <;> simp [addCell] at h
  · intro h
    cases h <;> rfl

/-- **The function says "not verifiable" exactly where the table is shaded.** -/
theorem addCell_unverifiable_iff (a b : Kind) :
    addCell a b = .unverifiable ↔ AddShaded a b := by
  constructor
  · intro h
    cases a with
    | num m =>
      cases b with
      | num n => cases m <;> cases n <;> simp [addCell] at h
      | byref => cases m <;> simp [addCell] at h <;> constructor
      | obj => cases m <;> simp [addCell] at h
    | byref =>
      cases b with
      | num n => cases n <;> simp [addCell] at h <;> constructor
      | byref => simp [addCell] at h
      | obj => simp [addCell] at h
    | obj => cases b <;> simp [addCell] at h
  · intro h
    cases h <;> rfl

/-- **Every other cell is invalid for `add`.** -/
theorem addCell_invalid_iff (a b : Kind) :
    addCell a b = .invalid ↔ (∀ r, ¬ AddResult a b r) ∧ ¬ AddShaded a b := by
  constructor
  · intro h
    refine ⟨fun r hr => ?_, fun hs => ?_⟩
    · rw [(addCell_verifiable_iff a b r).2 hr] at h; cases h
    · rw [(addCell_unverifiable_iff a b).2 hs] at h; cases h
  · rintro ⟨h1, h2⟩
    cases hc : addCell a b with
    | verifiable r => exact absurd ((addCell_verifiable_iff a b r).1 hc) (h1 r)
    | unverifiable => exact absurd ((addCell_unverifiable_iff a b).1 hc) h2
    | invalid => rfl

/-- What the transcription of Table III.2 for `add` is written from. -/
def addTable : Definition where
  name := "Codicil.addCell"
  defines := "Table III.2, Binary Numeric Operations, as it applies to add"
  cites :=
    [ .standard .III [1, 5] "Table III.2: Binary Numeric Operations"
    , .standard .III [1, 5] "paragraph 1 (the types tracked by the CLI)"
    , .standard .III [1, 5] "the sentences on Table III.2 (boxes marked ✗; shaded boxes)" ]
  authorship := .thirdDraft

end Codicil
