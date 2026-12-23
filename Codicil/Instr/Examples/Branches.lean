import Codicil.Instr.Examples.Method

/-!
# Examples of the rule for an instruction: branches and other transfers of control

One group for each family, in the order of `Slice.Follower`. They run in the method of
`Codicil/Instr/Examples/Method.lean`. A passing example shows only that the checker agrees with what its
author expected.

Each branch is run from the address 0 to 9, outside every block, and from 3, within the protected block over
3 and 4, to 9. The second is invalid, and shows that the rule is given the address of the instruction.
-/

namespace Codicil.Instr.Examples

open Types.Siblings (left root)
open Codicil.Numeric (int32)
open Codicil.Numeric.Examples (value)
open Codicil.LoadsStores.Examples (yes noTop)

/-! ### br -/

example : run [] (.br .long 8) [.null] = .ok (.branchTo 9 ⟨[.null]⟩) := by decide
example : (run [] (.br .long 5) [.null] (pc := 3)).failed = [.br .source] := by decide
-- From 2, the last address before the protected block.
example : run [] (.br .long 6) [.null] (pc := 2) = .ok (.branchTo 9 ⟨[.null]⟩) := by decide
-- An offset is counted from the next instruction. Here the br is five addresses long.
example : run [] (.br .long 4) [.null] (method := { M with nextOf := (· + 5) })
    = .ok (.branchTo 9 ⟨[.null]⟩) := by decide
-- The form limits the offset. No instruction begins at 12, and 8 is within a sequence for a delegate.
example : (run [] (.br .short 500) []).failed = [.br .offset, .br .target] := by decide
example : (run [] (.br .long 11) []).failed = [.br .target] := by decide
example : (run [] (.br .long 7) []).failed = [.br .delegate] := by decide

/-! ### brfalse -/

example : run [] (.brfalse .long 8) [int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.brfalse .long 5) [int32] (pc := 3)).failed = [.brfalse .source] := by decide
example : (run [] (.brfalse .long 8) [int32] topMark).failed = [.brfalse .initialized] := by decide
example : run [] (.brfalse .long 8) [int32, .null] belowMark = orTo 9 [.null] := by decide

/-! ### brtrue -/

example : run [] (.brtrue .long 8) [int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.brtrue .long 5) [int32] (pc := 3)).failed = [.brtrue .source] := by decide
example : (run [] (.brtrue .long 8) [int32] topMark).failed = [.brtrue .initialized] := by decide
example : run [] (.brtrue .long 8) [int32, .null] belowMark = orTo 9 [.null] := by decide

/-! ### beq -/

example : run [] (.beq .long 8) [int32, int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.beq .long 5) [int32, int32] (pc := 3)).failed = [.beq .source] := by decide
-- The two marks are symmetric: an example cannot notice a swap.
example : (run [] (.beq .long 8) [int32, int32] topMark).failed = [.beq .initialized] := by decide
example : (run [] (.beq .long 8) [int32, int32] belowMark).failed = [.beq .initialized] := by decide
example : run [] (.beq .long 8) [int32, int32, .null] thirdMark = orTo 9 [.null] := by decide

/-! ### bge -/

example : run [] (.bge .long 8) [int32, int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.bge .long 5) [int32, int32] (pc := 3)).failed = [.bge .source] := by decide

/-! ### bge.un -/

example : run [] (.bgeUn .long 8) [int32, int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.bgeUn .long 5) [int32, int32] (pc := 3)).failed = [.bgeUn .source] := by decide

/-! ### bgt -/

example : run [] (.bgt .long 8) [int32, int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.bgt .long 5) [int32, int32] (pc := 3)).failed = [.bgt .source] := by decide

/-! ### bgt.un -/

example : run [] (.bgtUn .long 8) [int32, int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.bgtUn .long 5) [int32, int32] (pc := 3)).failed = [.bgtUn .source] := by decide

/-! ### ble -/

example : run [] (.ble .long 8) [int32, int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.ble .long 5) [int32, int32] (pc := 3)).failed = [.ble .source] := by decide

/-! ### ble.un -/

example : run [] (.bleUn .long 8) [int32, int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.bleUn .long 5) [int32, int32] (pc := 3)).failed = [.bleUn .source] := by decide

/-! ### blt -/

example : run [] (.blt .long 8) [int32, int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.blt .long 5) [int32, int32] (pc := 3)).failed = [.blt .source] := by decide

/-! ### blt.un -/

example : run [] (.bltUn .long 8) [int32, int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.bltUn .long 5) [int32, int32] (pc := 3)).failed = [.bltUn .source] := by decide

/-! ### bne.un -/

example : run [] (.bneUn .long 8) [int32, int32, .null] = orTo 9 [.null] := by decide
example : (run [] (.bneUn .long 5) [int32, int32] (pc := 3)).failed = [.bneUn .source] := by decide
-- The two marks are symmetric: an example cannot notice a swap.
example : (run [] (.bneUn .long 8) [int32, int32] topMark).failed = [.bneUn .initialized] := by decide
example : (run [] (.bneUn .long 8) [int32, int32] belowMark).failed = [.bneUn .initialized] := by decide
example : run [] (.bneUn .long 8) [int32, int32, .null] thirdMark = orTo 9 [.null] := by decide

/-! ### switch -/

-- Control falls through or goes to any of the targets, in their order.
example : run [] (.switch [8, 1]) [int32] = .ok ⟨some ⟨[]⟩, [(9, ⟨[]⟩), (2, ⟨[]⟩)]⟩ := by decide
example : (run [] (.switch [5]) [int32] (pc := 3)).failed = [.switch .source] := by decide

/-! ### ret -/

/-- A method that returns an object. -/
def returnsObject : Method := { M with returns := root }

-- From a method that returns nothing, and from one that returns an object.
example : run [] .ret [] (d := noTop _) = leavesMethod := by decide
example : run [] .ret [left] (method := returnsObject) (d := yes Types.Siblings.upper.1)
    = leavesMethod := by decide
-- The place of the instruction: just before the protected block, and at its first address.
example : run [] .ret [] (pc := 2) (d := noTop _) = leavesMethod := by decide
example : (run [] .ret [] (pc := 3) (d := noTop _)).failed = [.ret .outside] := by decide
-- The return type is byref-like, by the field of the method for it.
example : run [] .ret [value] (method := { M with returns := value }) (d := yes .equal)
    = leavesMethod := by decide
example : (run [] .ret [value] (method := { M with returns := value, returnsByrefLike := true })
    (d := yes .equal)).failed = [.ret .holdsNoAddress] := by decide
-- The pending constructor and the mark on the value are two conditions. The mark on the item below is
-- none.
example : (run [] .ret [left] { F with constructorPending := true } returnsObject
    (d := yes Types.Siblings.upper.1)).failed = [.ret .constructed] := by decide
example : (run [] .ret [left] topMark returnsObject (d := yes Types.Siblings.upper.1)).failed
    = [.ret .initialized] := by decide
example : run [] .ret [left] belowMark returnsObject (d := yes Types.Siblings.upper.1)
    = leavesMethod := by decide

/-! ### leave -/

-- The stack is emptied. From the protected block it is accepted.
example : run [] (.leave .long 8) [int32] = .ok (.branchTo 9 ⟨[]⟩) := by decide
example : run [] (.leave .short 5) [int32] (pc := 3) = .ok (.branchTo 9 ⟨[]⟩) := by decide
example : (run [] (.leave .short 11) [int32]).failed = [.leave .target] := by decide

/-- A protected block over 3 and 4 with a finally handler over 5 and 6. -/
def withFinally : Method := { M with table := [⟨3, 2, 5, 2, .finally⟩] }

-- The place of the instruction: out of the protected block, and out of the finally handler.
example : run [] (.leave .long 5) [] (method := withFinally) (pc := 3) = .ok (.branchTo 9 ⟨[]⟩) := by
  decide
example : (run [] (.leave .long 3) [] (method := withFinally) (pc := 5)).failed = [.leave .srcSealed] := by
  decide

/-! ### throw -/

example : run [] .throw [left, .null] = leavesMethod := by decide
example : (run [] .throw [left] topMark).failed = [.throw .initialized] := by decide
example : run [] .throw [left, .null] belowMark = leavesMethod := by decide

/-! ### rethrow -/

/-- The exception table of the examples of `rethrow`: a catch handler over 2 to 9, for a protected block over 0
and 1. -/
def withCatch : Method := { M with table := catchingLeft Rethrow.Examples.table }

-- In the catch handler, and in the protected block.
example : run [] .rethrow [] (method := withCatch) (pc := 2) = leavesMethod := by decide
example : (run [] .rethrow [] (method := withCatch) (pc := 1)).failed
    = [.rethrow .inCatch, .rethrow .notEmbedded] := by decide

/-! ### endfilter -/

/-- The exception table of the examples of `endfilter`: a filter over 2 and 3. -/
def withFilter : Method := { M with table := Endfilter.Examples.table }

-- At the address 3, with the next instruction at 4, where the filter ends; and at 2, with the next at 3.
example : run [] .endfilter [int32] (method := withFilter) (pc := 3) = leavesMethod := by decide
example : (run [] .endfilter [int32] (method := withFilter) (pc := 2)).failed = [.endfilter .last] := by
  decide
-- At 2, where the instruction is two addresses long.
example : run [] .endfilter [int32] (method := { withFilter with nextOf := (· + 2) }) (pc := 2)
    = leavesMethod := by decide

/-! ### endfinally -/

/-- The exception table of the examples of `endfinally`: a finally handler over 2 to 6, with a protected block at
3 within it. -/
def withinFinally : Method := { M with table := catchingLeft Endfinally.Examples.table }

example : run [] .endfinally [] (method := withinFinally) (pc := 2) = leavesMethod := by decide
example : (run [] .endfinally [] (method := withinFinally) (pc := 3)).failed = [.endfinally .innermost] := by
  decide

end Codicil.Instr.Examples
