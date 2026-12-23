import Codicil.Instr.Examples.Method

/-!
# Examples of the rule for an instruction: loads and stores

One group for each family, in the order of `Slice.Follower`. They run in the method of
`Codicil/Instr/Examples/Method.lean`. A passing example shows only that the checker agrees with what its
author expected.
-/

namespace Codicil.Instr.Examples

open Types.Siblings (left)
open Codicil.Numeric (int32 int64 nativeInt)
open Codicil.LoadsStores.Examples (yes no)

/-! ### ldarg -/

-- The types are those of the arguments, and not of the local variables.
example : run [] (.ldarg 0) [.null] = leaves [left, .null] := by decide
example : (run [] (.ldarg 2) []).failed = [.ldarg .index] := by decide
-- An int32* gives a native int, and a type of its own under another reading.
example : run [] (.ldarg 1) [] = leaves [nativeInt] := by decide
example : run [] (.ldarg 1) [] (method := ownPointers) = leaves [.unmanaged int32] := by decide

/-! ### ldarga -/

example : run [] (.ldarga 0) [.null] = leaves [.byref left, .null] := by decide
example : (run [] (.ldarga 2) []).failed = [.ldarga .index] := by decide
example : run [] (.ldarga 1) [] = leaves [.byref nativeInt] := by decide
example : run [] (.ldarga 1) [] (method := ownPointers) = leaves [.byref (.unmanaged int32)] := by decide
-- The mark on argument 0 counts, and the one on the top of the stack does not.
example : (run [] (.ldarga 0) [.null] argument0Mark).failed = [.ldarga .early] := by decide
example : run [] (.ldarga 0) [.null] topMark = leaves [.byref left, .null] := by decide

/-! ### starg -/

example : run [] (.starg 0) [left, .null] (d := yes .equal) = leaves [.null] := by decide
-- The marks on argument 0 and on the value are two conditions.
example : (run [] (.starg 0) [left] argument0Mark (d := yes .equal)).failed = [.starg .early] := by decide
example : (run [] (.starg 0) [left] topMark (d := yes .equal)).failed = [.starg .sourceThis] := by decide
example : run [] (.starg 0) [left] belowMark (d := yes .equal) = leaves [] := by decide

/-! ### ldloc -/

-- The types are those of the local variables, and not of the arguments.
example : run [] (.ldloc 0) [.null] = leaves [int32, .null] := by decide
example : (run [] (.ldloc 4) []).failed = [.ldloc .index] := by decide
example : run [] (.ldloc 3) [] = leaves [nativeInt] := by decide
example : run [] (.ldloc 3) [] (method := ownPointers) = leaves [.unmanaged int32] := by decide
-- Without `localsinit`.
example : (run [] (.ldloc 0) [] (method := { M with localsInit := false })).failed = [.ldloc .init] := by
  decide

/-! ### ldloca -/

example : run [] (.ldloca 0) [.null] = leaves [.byref int32, .null] := by decide
example : run [] (.ldloca 3) [] = leaves [.byref nativeInt] := by decide
example : run [] (.ldloca 3) [] (method := ownPointers) = leaves [.byref (.unmanaged int32)] := by decide
example : (run [] (.ldloca 0) [] (method := { M with localsInit := false })).failed = [.ldloca .init] := by
  decide

/-! ### stloc -/

-- An object to a local variable of its class, and an int32 to the same.
example : run [] (.stloc 1) [left, .null] (d := yes .equal) = leaves [.null] := by decide
example : (run [] (.stloc 1) [int32] (d := no Newobj.Examples.int32_not_left)).failed
    = [.stloc .verifiable] := by decide
-- The mark on the value counts, and the one on argument 0 does not.
example : (run [] (.stloc 1) [left] topMark (d := yes .equal)).failed = [.stloc .sourceThis] := by decide
example : run [] (.stloc 1) [left] argument0Mark (d := yes .equal) = leaves [] := by decide

/-! ### ldc.i4, ldc.i8 and ldnull -/

-- These rules read the stack only. The constant is not read.
example : run [] (.ldcI4 5) [.null] = leaves [int32, .null] := by decide
example : run [] (.ldcI8 5) [.null] = leaves [int64, .null] := by decide
example : run [] .ldnull [.floating] = leaves [.null, .floating] := by decide

/-! ### ldstr -/

-- The type pushed has the name that the program gives System.String, 30 here, and not the token.
example : run [] (.ldstr 22) [.null] = leaves [.named .classType 30 .nil, .null] := by decide
-- A token that names a type is no string literal.
example : (run [] (.ldstr 2) []).failed = [.ldstr .token] := by decide

/-! ### dup -/

example : run [] .dup [left, .null] = leaves [left, left, .null] := by decide
-- The mark on the top of the stack counts, and the one below it does not.
example : (run [] .dup [left, .null] topMark).failed = [.dup .early] := by decide
example : run [] .dup [left, .null] belowMark = leaves [left, left, .null] := by decide

/-! ### pop -/

example : run [] .pop [left, .null] = leaves [.null] := by decide
example : (run [] .pop [left, .null] topMark).failed = [.pop .early] := by decide
example : run [] .pop [left, .null] belowMark = leaves [.null] := by decide

/-! ### nop -/

example : run [] .nop [.null, .floating] = leaves [.null, .floating] := by decide

end Codicil.Instr.Examples
