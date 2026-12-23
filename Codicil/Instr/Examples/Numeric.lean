import Codicil.Instr.Examples.Method

/-!
# Examples of the rule for an instruction: numeric instructions

One group for each family, in the order of `Slice.Follower`. They run in the method of
`Codicil/Instr/Examples/Method.lean`. A passing example shows only that the checker agrees with what its
author expected.

The rules on two operands read the marks on both, in one condition that does not tell them apart. So no
example can show which mark is given for which operand. Each shows that either is read, and that the mark
on the third item is not.
-/

namespace Codicil.Instr.Examples

open Types.Siblings (left)
open Codicil.Numeric (int32 int64 nativeInt)

/-! ### add -/

example : run [] .add [int32, int32, .null] = leaves [int32, .null] := by decide
example : (run [] .add [left, int32]).failed = [.add .table] := by decide
-- The two marks are symmetric: an example cannot notice a swap.
example : (run [] .add [int32, int32] topMark).failed = [.add .initialized] := by decide
example : (run [] .add [int32, int32] belowMark).failed = [.add .initialized] := by decide
example : run [] .add [int32, int32, .null] thirdMark = leaves [int32, .null] := by decide

/-! ### sub -/

example : run [] .sub [int32, int32, .null] = leaves [int32, .null] := by decide
-- The two marks are symmetric: an example cannot notice a swap.
example : (run [] .sub [int32, int32] topMark).failed = [.sub .initialized] := by decide
example : (run [] .sub [int32, int32] belowMark).failed = [.sub .initialized] := by decide
example : run [] .sub [int32, int32, .null] thirdMark = leaves [int32, .null] := by decide

/-! ### mul -/

example : run [] .mul [int32, int32, .null] = leaves [int32, .null] := by decide
-- The two marks are symmetric: an example cannot notice a swap.
example : (run [] .mul [int32, int32] topMark).failed = [.mul .initialized] := by decide
example : (run [] .mul [int32, int32] belowMark).failed = [.mul .initialized] := by decide
example : run [] .mul [int32, int32, .null] thirdMark = leaves [int32, .null] := by decide

/-! ### and -/

example : run [] .bitAnd [int32, int32, .null] = leaves [int32, .null] := by decide
-- The two marks are symmetric: an example cannot notice a swap.
example : (run [] .bitAnd [int32, int32] topMark).failed = [.bitAnd .initialized] := by decide
example : (run [] .bitAnd [int32, int32] belowMark).failed = [.bitAnd .initialized] := by decide
example : run [] .bitAnd [int32, int32, .null] thirdMark = leaves [int32, .null] := by decide

/-! ### or -/

example : run [] .bitOr [int32, int32, .null] = leaves [int32, .null] := by decide
-- The two marks are symmetric: an example cannot notice a swap.
example : (run [] .bitOr [int32, int32] topMark).failed = [.bitOr .initialized] := by decide
example : (run [] .bitOr [int32, int32] belowMark).failed = [.bitOr .initialized] := by decide
example : run [] .bitOr [int32, int32, .null] thirdMark = leaves [int32, .null] := by decide

/-! ### xor -/

example : run [] .bitXor [int32, int32, .null] = leaves [int32, .null] := by decide
-- The two marks are symmetric: an example cannot notice a swap.
example : (run [] .bitXor [int32, int32] topMark).failed = [.bitXor .initialized] := by decide
example : (run [] .bitXor [int32, int32] belowMark).failed = [.bitXor .initialized] := by decide
example : run [] .bitXor [int32, int32, .null] thirdMark = leaves [int32, .null] := by decide

/-! ### shl -/

example : run [] .shl [int32, int32, .null] = leaves [int32, .null] := by decide
-- The two marks are symmetric: an example cannot notice a swap.
example : (run [] .shl [int32, int32] topMark).failed = [.shl .initialized] := by decide
example : (run [] .shl [int32, int32] belowMark).failed = [.shl .initialized] := by decide
example : run [] .shl [int32, int32, .null] thirdMark = leaves [int32, .null] := by decide

/-! ### ceq -/

example : run [] .ceq [int32, int32, .null] = leaves [int32, .null] := by decide
-- The two marks are symmetric: an example cannot notice a swap.
example : (run [] .ceq [int32, int32] topMark).failed = [.ceq .initialized] := by decide
example : (run [] .ceq [int32, int32] belowMark).failed = [.ceq .initialized] := by decide
example : run [] .ceq [int32, int32, .null] thirdMark = leaves [int32, .null] := by decide

/-! ### conv -/

-- The form gives the type. No type that a form names depends on the reading, so no example notices which
-- reading is given.
example : run [] (.conv .i) [int32, .null] = leaves [nativeInt, .null] := by decide
example : run [] (.conv .i8) [int32, .null] = leaves [int64, .null] := by decide
example : (run [] (.conv .i) [int32] topMark).failed = [.conv .initialized] := by decide
example : run [] (.conv .i) [int32, .null] belowMark = leaves [nativeInt, .null] := by decide

end Codicil.Instr.Examples
