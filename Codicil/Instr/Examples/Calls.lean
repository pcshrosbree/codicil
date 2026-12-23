import Codicil.Instr.Examples.Method

/-!
# Examples of the rule for an instruction: call and callvirt

They run in the method of `Codicil/Instr/Examples/Method.lean`. A passing example shows only that the checker
agrees with what its author expected. More examples of the two, with prefixes, are in
`Codicil/Instr/Examples/Prefixes.lean`.
-/

namespace Codicil.Instr.Examples

open Types.Siblings (left right root)
open Codicil.Numeric (int32)
open Codicil.Objects.Examples (pair noFirst settled)

/-! ### call -/

/-- The decisions for a static method that is called without `tail.`, and takes nothing. -/
local macro "noThis" : term => `(
  Call.Examples.forMethod ⟨fun h => absurd h (by decide), fun _ => noFirst, ()⟩)

/-- The decisions for an instance method that is called without `tail.`, and takes nothing more. -/
local macro "onThis" : term => `(
  Call.Examples.forMethod ⟨fun h => absurd h (by decide), fun _ => pair, ()⟩)

/-- The decisions for a static method that is called after `tail.`, and takes nothing. -/
local macro "afterTail" : term => `(
  Call.Examples.forMethod ⟨fun _ => settled (by decide), fun _ => noFirst, ()⟩)

example : run [] (.call 7) [.null] (d := noThis) = leaves [.null] := by decide
example : (run [] (.call 2) [] (d := fun m => nomatch m.property)).failed = [.call (.calls .method)] := by
  decide

/-- call of a static method that takes a `left`. -/
def callOfLeft (facts : Facts) : Result Clause (Succ Types.Ty) :=
  run [] (.call 17) [left] facts (d := Call.Examples.forMethod
    ⟨fun h => absurd h (by decide), fun _ => noFirst, Newobj.Examples.settledEach _ _ (by decide)⟩)

-- The mark on some argument counts, and the one on the top of the stack is not the one that is read.
example : callOfLeft topMark = leaves [] := by decide
example : (callOfLeft argumentMark).failed = [.call (.calls .initialized)] := by decide

-- The mark on `this` is another condition. A constructor of the base class may be called on one.
example : run [] (.call 19) [left, .null] (d := onThis) = leaves [.null] := by decide
example : (run [] (.call 19) [left] receiverMark (d := onThis)).failed = [.call .chain] := by decide
example : run [] (.call 21) [left] receiverMark (d := onThis) = leaves [] := by decide

-- call of a constructor, on an object of its class. `newobj` takes the same token (`Objects.lean`). On an
-- uninitialized `this`, the constructor of `right` is rejected: `right` is neither the class of the calling method
-- nor its base class.
example : run [] (.call 5) [right, .null] (d := onThis) = leaves [.null] := by decide
example : (run [] (.call 5) [right] receiverMark (d := onThis)).failed = [.call .chain] := by decide
example : run [] (.call 21) [left] (d := onThis) = leaves [] := by decide

/-- The `this` pointer is the result of ldarg.0. -/
def onArgument0 : Facts := { F with receiverIsArgument0 := true }

-- A virtual method that is not final: accepted where `this` is the result of ldarg.0, in a body that
-- neither stores to argument 0 nor takes its address.
example : run [] (.call 20) [left] onArgument0 (d := onThis) = leaves [] := by decide
example : (run [] (.call 20) [left] (d := onThis)).failed = [.call .argument0] := by decide
example : (run [] (.call 20) [left] onArgument0 { M with writesArgument0 := true } (d := onThis)).failed
    = [.call .argument0] := by decide

/-- The type that `constrained.` names implements the interface of the method. -/
def implementing : Facts := { F with implementsInterface := true }

-- constrained. call of a static virtual method of an interface.
example : run [.constrained 2] (.call 8) [] implementing (d := noThis) = leaves [] := by decide
example : (run [.constrained 2] (.call 8) [] (d := noThis)).failed = [.call .implementor] := by decide

-- tail. call: with a ret after it, without, and just before the protected block and in it.
example : run [.tail] (.call 7) [] beforeRet (d := afterTail) = leaves [] := by decide
example : run [.tail] (.call 7) [] beforeRet (pc := 2) (d := afterTail) = leaves [] := by decide
example : (run [.tail] (.call 7) [] (d := afterTail)).failed = [.call (.calls .tailRet)] := by decide
example : (run [.tail] (.call 7) [] beforeRet (pc := 3) (d := afterTail)).failed
    = [.call (.calls .tailOutside)] := by decide
-- The return type is that of the method that holds the call.
example : run [.tail] (.call 18) [] beforeRet { M with returns := root } (d := afterTail)
    = leaves [left] := by decide
example : (run [.tail] (.call 18) [] beforeRet { M with returns := right } (d := afterTail)).failed
    = [.call (.calls .tailResult)] := by decide

/-! ### callvirt -/

/-- The decisions for a method that takes nothing more than `this`, without a prefix. -/
local macro "virtually" : term => `(
  Callvirt.Examples.forCallee
    ⟨⟨fun h => absurd h (by decide), fun _ => pair, ()⟩, fun t => nomatch t.property⟩)

/-- The same, after `tail.`. -/
local macro "virtuallyAfterTail" : term => `(
  Callvirt.Examples.forCallee
    ⟨⟨fun _ => settled (by decide), fun _ => pair, ()⟩, fun t => nomatch t.property⟩)

example : run [] (.callvirt 20) [left, .null] (d := virtually) = leaves [.null] := by decide
example : (run [] (.callvirt 2) [] (d := fun m => nomatch m.property)).failed
    = [.callvirt (.calls .method)] := by decide

-- The marks on some argument and on `this` are two conditions. The one on the top of the stack is not read.
example : (run [] (.callvirt 20) [left] argumentMark (d := virtually)).failed
    = [.callvirt (.calls .initialized)] := by decide
example : (run [] (.callvirt 20) [left] receiverMark (d := virtually)).failed
    = [.callvirt .notUninit] := by decide
example : run [] (.callvirt 20) [left] topMark (d := virtually) = leaves [] := by decide

-- constrained. with a nullable type: what is compared is the boxed form of its argument.
example : run [.constrained 9] (.callvirt 6) [int32, .byref nullableInt]
    (d := Callvirt.Examples.forCallee ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      Newobj.Examples.settledEach _ _ (by decide)⟩, Callvirt.Examples.forTwo fun _ => settled (by decide)⟩)
    = leaves [] := by decide

-- tail. callvirt: with a ret after it, without, and in a protected block.
example : run [.tail] (.callvirt 20) [left] beforeRet (d := virtuallyAfterTail) = leaves [] := by decide
example : (run [.tail] (.callvirt 20) [left] (d := virtuallyAfterTail)).failed
    = [.callvirt (.calls .tailRet)] := by decide
example : (run [.tail] (.callvirt 20) [left] beforeRet (pc := 3) (d := virtuallyAfterTail)).failed
    = [.callvirt (.calls .tailOutside)] := by decide

end Codicil.Instr.Examples
