import Codicil.Instr.Examples.Method

/-!
# Examples of the rule for an instruction: objects, fields, arrays and addresses

One group for each family, in the order of `Slice.Follower`. They run in the method of
`Codicil/Instr/Examples/Method.lean`. A passing example shows only that the checker agrees with what its
author expected.

For each instruction that takes a token there is an example with a token of a kind that the instruction does
not take. It fails the clause on the kind. Where the rule also looks up what the token names as a type, a field
or a method, the token names none, and that clause fails as well.
-/

namespace Codicil.Instr.Examples

open Types.Siblings (left right root)
open Codicil.Numeric (int32 int64 nativeInt)
open Codicil.Numeric.Examples (value ftn)
open Codicil.Objects.Examples (pair noFirst noSecond)

/-! ### box -/

example : run [] (.box 1) [value, .null] (d := pair) = leaves [.boxed value, .null] := by decide
-- A nullable type, whose boxed form is that of its argument.
example : run [] (.box 9) [nullableInt] (d := pair) = leaves [.boxed int32] := by decide
example : (run [] (.box 10) [byrefLikeValue] (d := pair)).failed = [.box .byrefLike] := by decide
-- A token that names nothing, and one that names a field.
example : (run [] (.box 3) [value] (d := noSecond)).failed = [.box .type] := by decide
example : (run [] (.box 4) [value] (d := noSecond)).failed = [.box .token, .box .type] := by decide
example : (run [] (.box 1) [value] topMark (d := pair)).failed = [.box .initialized] := by decide
example : run [] (.box 1) [value] belowMark (d := pair) = leaves [.boxed value] := by decide

/-! ### initobj -/

example : run [] (.initobj 1) [.byref value, .null] (d := pair) = leaves [.null] := by decide
example : (run [] (.initobj 4) [.byref value] (d := noFirst)).failed
    = [.initobj .token, .initobj .type] := by decide

/-! ### isinst -/

example : run [] (.isinst 2) [root, .null] = leaves [left, .null] := by decide
example : run [] (.isinst 9) [root] = leaves [.boxed int32] := by decide
example : (run [] (.isinst 4) [root]).failed = [.isinst .token, .isinst .type] := by decide
example : (run [] (.isinst 2) [root] topMark).failed = [.isinst .initialized] := by decide
example : run [] (.isinst 2) [root] belowMark = leaves [left] := by decide

/-! ### ldflda -/

example : run [] (.ldflda 4) [left, .null] (d := ⟨pair, pair⟩) = leaves [.byref int32, .null] := by decide
example : (run [] (.ldflda 1) [left] (d := ⟨noSecond, noSecond⟩)).failed
    = [.ldflda .token, .ldflda .field] := by decide
example : (run [] (.ldflda 4) [left] topMark (d := ⟨pair, pair⟩)).failed = [.ldflda .initialized] := by
  decide
example : run [] (.ldflda 4) [left] belowMark (d := ⟨pair, pair⟩) = leaves [.byref int32] := by decide

/-! ### ldsfld -/

example : run [] (.ldsfld 11) [.null] = leaves [int32, .null] := by decide
example : (run [] (.ldsfld 1) []).failed = [.ldsfld .token, .ldsfld .field] := by decide
-- A field of type int32*, under two readings.
example : run [] (.ldsfld 14) [] = leaves [nativeInt] := by decide
example : run [] (.ldsfld 14) [] (method := ownPointers) = leaves [.unmanaged int32] := by decide

/-! ### stfld -/

example : run [] (.stfld 4) [int32, left, .null] (d := ⟨pair, pair, pair⟩) = leaves [.null] := by decide
example : (run [] (.stfld 1) [int32, left] (d := ⟨noSecond, noSecond, noSecond⟩)).failed
    = [.stfld .token, .stfld .field] := by decide
-- The mark on the value counts. The one on obj counts for a static field only.
example : (run [] (.stfld 4) [int32, left] topMark (d := ⟨pair, pair, pair⟩)).failed
    = [.stfld .valueInitialized] := by decide
example : run [] (.stfld 4) [int32, left] belowMark (d := ⟨pair, pair, pair⟩) = leaves [] := by decide
example : (run [] (.stfld 11) [int32, left] belowMark (d := ⟨pair, pair, pair⟩)).failed
    = [.stfld .objInitialized] := by decide
example : run [] (.stfld 11) [int32, left] thirdMark (d := ⟨pair, pair, pair⟩) = leaves [] := by decide

/-- The instruction stands in the type initializer. -/
def inType : Facts := { F with inTypeInitializer := true }
/-- The instruction stands in an instance constructor. -/
def inInstance : Facts := { F with inInstanceConstructor := true }

-- An init-only instance field is stored to in an instance constructor, and a static one in the type
-- initializer.
example : run [] (.stfld 12) [int32, left] inInstance (d := ⟨pair, pair, pair⟩) = leaves [] := by decide
example : (run [] (.stfld 12) [int32, left] inType (d := ⟨pair, pair, pair⟩)).failed
    = [.stfld .initializer] := by decide
example : run [] (.stfld 13) [int32, left] inType (d := ⟨pair, pair, pair⟩) = leaves [] := by decide
example : (run [] (.stfld 13) [int32, left] inInstance (d := ⟨pair, pair, pair⟩)).failed
    = [.stfld .initializer] := by decide

/-! ### ldobj -/

example : run [] (.ldobj 1) [.byref value, .null] (d := pair) = leaves [value, .null] := by decide
example : (run [] (.ldobj 4) [.byref value] (d := noSecond)).failed = [.ldobj .token, .ldobj .type] := by
  decide

/-! ### ldind -/

-- The form gives the type.
example : run [] (.ldind .i4) [.byref int32, .null] (d := pair) = leaves [int32, .null] := by decide
example : run [] (.ldind .i8) [.byref int64, .null] (d := pair) = leaves [int64, .null] := by decide

/-! ### stind -/

example : run [] (.stind .i4) [int32, .byref int32, .null] (d := ⟨pair, pair⟩) = leaves [.null] := by
  decide
example : run [] (.stind .i8) [int64, .byref int64, .null] (d := ⟨pair, pair⟩) = leaves [.null] := by
  decide
-- The two marks are symmetric: an example cannot notice a swap.
example : (run [] (.stind .i4) [int32, .byref int32] topMark (d := ⟨pair, pair⟩)).failed
    = [.stind .initialized] := by decide
example : (run [] (.stind .i4) [int32, .byref int32] belowMark (d := ⟨pair, pair⟩)).failed
    = [.stind .initialized] := by decide
example : run [] (.stind .i4) [int32, .byref int32] thirdMark (d := ⟨pair, pair⟩) = leaves [] := by decide

/-! ### newarr -/

example : run [] (.newarr 2) [int32, .null] = leaves [.array .vector left, .null] := by decide
example : (run [] (.newarr 10) [int32]).failed = [.newarr .notByrefLike] := by decide
example : (run [] (.newarr 4) [int32]).failed = [.newarr .token, .newarr .type] := by decide

/-! ### newobj -/

open Newobj.Examples (forCtor noFunction settledEach) in
example : run [] (.newobj 5) [.null] (d := forCtor ⟨(), noSecond, noFunction⟩) = leaves [right, .null] := by
  decide
-- A token that names a type, and so no method.
example : (run [] (.newobj 1) [] (d := fun c => nomatch c.property)).failed
    = [.newobj .token, .newobj .method] := by decide
-- Tokens that name a method that is no constructor: a static one, an instance one, and a static one of the
-- interface, which is abstract.
open Newobj.Examples (forCtor noFunction) in
example : (run [] (.newobj 7) [] (d := forCtor ⟨(), noSecond, noFunction⟩)).failed
    = [.newobj .constructor] := by decide
open Newobj.Examples (forCtor noFunction) in
example : (run [] (.newobj 19) [] (d := forCtor ⟨(), noSecond, noFunction⟩)).failed
    = [.newobj .constructor] := by decide
open Newobj.Examples (forCtor noFunction) in
example : (run [] (.newobj 8) [] (d := forCtor ⟨(), noSecond, noFunction⟩)).failed
    = [.newobj .constructor, .newobj .concrete] := by decide
-- The constructor of the base class. `Calls.lean` calls the same tokens 5, 7, 19 and 21.
open Newobj.Examples (forCtor noFunction) in
example : run [] (.newobj 21) [] (d := forCtor ⟨(), noSecond, noFunction⟩) = leaves [root] := by decide

open Newobj.Examples (forCtor noFunction settledEach) in
/-- newobj of the constructor that takes a `left`. -/
def newobjOfLeft (facts : Facts)
    (d : ∀ c : {c // c ∈ ctorOf 15}, Newobj.Decisions Types.Siblings.program .working c.val facts.sequence
      Newobj.Examples.plain [left]) : Result Clause (Succ Types.Ty) :=
  run [] (.newobj 15) [left] facts (d := d)

open Newobj.Examples (forCtor noFunction settledEach) in
-- The mark on some argument counts, and the one on the top of the stack is not the one that is read.
example : (newobjOfLeft argumentMark
    (forCtor ⟨settledEach _ _ (by decide), noSecond, noFunction⟩)).failed = [.newobj .initialized] := by
  decide
open Newobj.Examples (forCtor noFunction settledEach) in
example : newobjOfLeft topMark (forCtor ⟨settledEach _ _ (by decide), noSecond, noFunction⟩)
    = leaves [right] := by decide

/-- ldftn of a static method before the `newobj`. -/
def afterLdftn : Facts := { F with sequence := .ldftn Newobj.Examples.static false false }

/-- A method in which the `Invoke` method of the delegate takes an int32. -/
def otherInvoke : Method :=
  { M with invokeOf := fun _ => { Newobj.Examples.plain with params := [int32] } }

open Newobj.Examples (forCtor forFunction noFunction settledEach del) in
-- A delegate, after ldftn of a static method; and outside the sequences.
example : run [] (.newobj 16) [ftn, .null] afterLdftn
    (d := forCtor ⟨settledEach _ _ (by decide), noSecond,
      forFunction (settledEach _ _ (by decide), Objects.Examples.settled (by decide))⟩)
    = leaves [del] := by decide
open Newobj.Examples (forCtor noFunction settledEach) in
example : (run [] (.newobj 16) [ftn, .null]
    (d := forCtor ⟨settledEach _ _ (by decide), noSecond, noFunction⟩)).failed
    = [.newobj .sequence] := by decide
open Newobj.Examples (forCtor forFunction settledEach) in
-- The signature of `Invoke` is looked up from the token.
example : (run [] (.newobj 16) [ftn, .null] afterLdftn otherInvoke
    (d := forCtor ⟨settledEach _ _ (by decide), noSecond,
      forFunction (settledEach _ _ (by decide), Objects.Examples.settled (by decide))⟩)).failed
    = [.newobj .signature] := by decide

/-! ### stelem -/

/-- `left[]`. -/
def lefts : Types.Ty := Stelem.Examples.lefts

example : run [] .stelem [left, int32, lefts, .null] (d := pair) = leaves [.null] := by decide
-- The array is the third item: its mark counts, and that of the index, the second item, does not.
example : (run [] .stelem [left, int32, lefts] thirdMark (d := pair)).failed = [.stelem .initialized] := by
  decide
example : run [] .stelem [left, int32, lefts] belowMark (d := pair) = leaves [] := by decide
-- So does the mark on the value. The two marks are symmetric: an example cannot notice a swap.
example : (run [] .stelem [left, int32, lefts] topMark (d := pair)).failed = [.stelem .initialized] := by
  decide

/-! ### ldtoken -/

-- A type, a field and a method, each with its handle; and a token that names nothing.
example : run [] (.ldtoken 2) [.null] = leaves [.named .value 21 .nil, .null] := by decide
example : run [] (.ldtoken 4) [.null] = leaves [.named .value 22 .nil, .null] := by decide
example : run [] (.ldtoken 7) [.null] = leaves [.named .value 20 .nil, .null] := by decide
example : (run [] (.ldtoken 3) []).failed = [.ldtoken .valid] := by decide
-- A string literal. The token names something, and its kind has no handle.
example : (run [] (.ldtoken 22) []).failed = [.ldtoken .token] := by decide

end Codicil.Instr.Examples
