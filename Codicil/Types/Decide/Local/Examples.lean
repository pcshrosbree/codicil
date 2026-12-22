import Codicil.Types.Decide.Local.Agreement
import Codicil.Types.Laws

/-!
# Examples of the search from the goal

Drafted by author 2. Lean's kernel checks each by evaluation. They show what the
procedure computes, not that it agrees with the relations.
-/

namespace Codicil.Types.Decide.Local.Examples

def i : Ty := .integer .w32 false
def unsigned : Ty := .integer .w32 true
def natInt : Ty := .integer .native false
def c := Miss.cls 5
def root := Miss.cls 0
def vec := Ty.array .vector
def single (t : Ty) := Args.cons t .nil
def check := test bare .working
def intList := Ty.named .iface bare.listName (single i)

/- Signature identity, transitivity, parent and interface. -/
example : compatible bare i i = true := by decide
example : compatible Vectors.program Vectors.c1 Vectors.root = true := by decide
example : compatible bare c root = true := by decide
example : compatible Siblings.program Siblings.left Siblings.shared = true := by decide
example : run bare .working [] 0 (.sig i i) = false := by decide
example : run bare .working [] 1 (.sig i i) = true := by decide

/- Vectors, rule 6 under both readings, list and variance. -/
example : compatible bare (vec c) (vec root) = true := by decide
example : compatible bare (vec i) (.array (.general 0) i) = false := by decide
example : test bare .vectorsInRule6 (.sig (vec i) (.array (.general 0) i)) = true := by decide
example : compatible bare (.array (.general 2) i) (.array (.general 2) unsigned) = true := by decide
example : test bare .vectorsInRule6
    (.sig (.array (.general 2) i) (.array (.general 2) unsigned)) = true := by decide
example : compatible bare (vec unsigned) intList = true := by decide
example : compatible Miss.prog (Miss.inst 1) (Miss.inst 0) = true := by decide
example : run Miss.prog .working [Miss.inst 0] 4 (.sig (Miss.inst 1) Miss.target) = true := by decide
example : composes Miss.prog .working (Miss.inst 1) (Miss.inst 0) Miss.target = false := by decide

example : check (.args [] .nil .nil) = true := by decide
example : check (.args [.invariant] (single i) (single i)) = true := by decide
example : check (.args [.covariant] (single c) (single root)) = true := by decide
example : check (.args [.contravariant] (single root) (single c)) = true := by decide
example : check (.elem c root) = true := by decide
example : check (.elem i unsigned) = true := by decide

/- Signature rule 9 and the parameter and result directions. -/
def method (x y : Ty) := Ty.method ⟨true,0,none⟩ .staticMethod (single x) y
example : compatible bare (method c root) (method root c) = true := by decide
example : check (.method (method c root) (method root c)) = true := by decide
example : check (.method (method root c) (method c root)) = false := by decide
example : check (.params .nil .nil) = true := by decide
example : check (.params (single c) (single root)) = true := by decide
example : check (.params (single c) .nil) = false := by decide

example : location bare c root = true := by decide
example : location bare (.byref unsigned) (.byref i) = true := by decide
example : check (.pointer (.byref unsigned) (.byref i)) = true := by decide
example : location bare (.controlled i) (.controlled i) = true := by decide
example : test bare .controlledAsOrdinary (.loc (.controlled i) (.controlled i)) = false := by decide

/- Assignment, including an explicit bridge from a class to an integer
in an unrestricted Program, followed by a representation change. -/
def oddBase : Program := { bare with extendsAt := fun _ _ => some i }
example : assignable bare i i = true := by decide
example : run oddBase .working [i] 4 (.assign c unsigned) = true := by decide
example : assignable bare i unsigned = true := by decide
example : assignable bare natInt i = true := by decide
example : assignable bare i natInt = true := by decide
example : assignable bare c root = true := by decide
example : assignable bare (.unmanaged i) (.integer .native true) = true := by decide
example : test bare .unmanagedAsOwnType (.assign (.unmanaged i) (.integer .native true)) = false :=
  by decide
example : assignable bare (.controlled unsigned) (.controlled i) = false := by decide
example : test bare .controlledAsOrdinary (.assign (.controlled unsigned) (.controlled i)) = true :=
  by decide
example : assignable bare (.boxed (.param 0)) c = false := by decide

/- Verifier rules 1 through 9. -/
example : verifier bare i i = true := by decide
example : verifier bare (.boxed (.param 0)) root = true := by decide
example : verifier bare natInt i = true := by decide
example : verifier bare i natInt = true := by decide
example : verifier bare (.controlled unsigned) (.controlled i) = true := by decide
example : verifier bare (.byref unsigned) (.controlled i) = true := by decide
example : verifier bare (.byref i) (.controlled i) = true := by decide
example : verifier bare (.controlled i) (.byref i) = false := by decide
example : verifier bare (.boxed c) root = false := by decide
example : verifier bare (.boxed i) (Miss.cls 2) = true := by decide
def impl : Program := { bare with implementsAt := fun _ => [Siblings.shared] }
example : verifier impl (.boxed i) Siblings.shared = true := by decide
example : verifier impl (.boxed .typedref) Siblings.shared = false := by decide
example : verifier bare (.boxed (.param 0)) c = true := by decide
example : verifier bare .null c = true := by decide

def unmanagedCases (r : Reading) :=
  verifierIn bare r (.unmanaged i) natInt &&
  verifierIn bare r natInt (.unmanaged i) &&
  verifierIn bare r (.unmanaged i) (.unmanaged unsigned)
example : unmanagedCases .working = true := by decide
example : unmanagedCases .unmanagedNativeAtIntermediate = true := by decide
example : unmanagedCases .unmanagedAsOwnType = false := by decide

open Siblings in
example : [verifier program left right, verifier program right left, verifier program root shared,
    verifier program left shared, verifier program right shared, verifier program left root,
    verifier program right root, verifier program shared root] =
    [false,false,false,true,true,true,true,true] := by decide

open Interfaces in
example : [verifier program i1 i2, verifier program i2 i1, verifier program i1 i0,
    verifier program i2 i0, verifier program i0 Interfaces.root] =
    [false,false,true,true,true] := by decide

open Vectors in
example : [verifier program (vec c1) (vec b), verifier program (vec c2) (vec b),
    verifier program (vec c1) arr, verifier program (vec c2) arr,
    verifier program arr (vec b)] = [true,true,true,true,false] := by decide

/- The raw via conclusion can have a non-normalized target. -/
def byteConstraint : Program := { bare with constraints := fun _ => [.integer .w8 false] }
example : test byteConstraint .working (.ver (.boxed (.param 0)) .boolean) = true := by decide

/- Finite negative certificates and an inconclusive result. -/
example : answer Siblings.program .working (.sig Siblings.left Siblings.right) =
    some false := by decide
example : answer Interfaces.program .working (.ver Interfaces.i1 Interfaces.i2) =
    some false := by decide
example : answer bare .working (.pointer i i) = some false := by decide
example : answer bare .working (.ver .null root) = some true := by decide
example : answer Miss.prog .working (.sig (Miss.inst 1) Miss.target) = none := by decide
example : ¬ Assignable Siblings.program Siblings.left Siblings.right :=
  answer_false (by decide)

def late := Chain.prog (fun n => decide (n = 18))
example : test late .working (.sig (Chain.node 0) Chain.goal) = false := by decide
example : run late .working [] 19 (.sig (Chain.node 0) Chain.goal) = true := by decide

end Codicil.Types.Decide.Local.Examples
