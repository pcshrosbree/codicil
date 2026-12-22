import Codicil.Types.Decide.Universe.Search
import Codicil.Types.Laws

/-!
# The procedure that searches a computed universe

Drafted by author 1.

`Holds p rd f` (`Codicil/Types/Relations.lean`) is the least relation closed under the
rules of §I.8.7.1-§I.8.7.3 and §III.1.8.1.2.3. Every rule but three has premises that
the conclusion fixes: the types in its premises are parts of the types in its
conclusion, or functions of them, and its side conditions are computable. The three
rules of transitivity (rule 2 of compatible-with, `through`; rule 2 of assignable-to,
`chain`; rule 2 of verifier-assignable-to, `via`) each name an intermediate type V that
the conclusion does not fix, and V ranges over every type.

The procedure therefore takes the intermediate types from a finite list, the
*universe*, and searches for a derivation whose intermediate types all lie in it:

* `instances p rd U g` lists, for a goal `g`, the ways to conclude it, each with the
  goals it needs. There are two kinds of goal. `Goal.step f` is the judgment `f`
  concluded by one rule other than a rule of transitivity. `Goal.fact f` is the
  judgment `f` concluded by one step, or by a step to some V of the universe followed
  by `fact` from V. Every chain of transitivity can be rewritten in that form, keeping
  its intermediate types (`Universe/Instances.lean`).
* `search` (`Universe/Search.lean`) looks for a derivation, with fuel and a loop check.
* `universeOf p rd fuel f` computes the universe for a judgment: the types of the
  judgment closed under the parts of a type, its underlying and verification types, its
  direct base class and directly implemented interfaces, the base class, interfaces and
  constraints of a boxed type, and `IList<W>` for the element types W of vectors; then
  once more under `IList<W>` for every type W found, if a vector was found. The closure
  is computed by iteration, with fuel; it closes when an iteration adds nothing.

The procedure, `judge`, answers one of four things (`Answer`):

* `holds`: a derivation was found. The answer is right for every program and every
  reading (`judge_sound`).
* `noDerivation`: no derivation exists whose intermediate types lie in the universe.
  That is proved for every program and reading (`judge_noDerivation`). Whether it means
  that the judgment does not hold depends on the program: see `Universe/Conditions.lean`
  and `Universe/Agreement.lean`.
* `outOfFuel`: the search ran out of fuel. More fuel may give another answer.
* `noUniverse`: the closure of the types did not close within the fuel. In a program
  whose chains of base types are infinite it never closes.

The fuel bounds the number of iterations of the closure and the depth of the search.
Every judgment of every kind of `Fact` is covered: no kind is left out.
-/

namespace Codicil.Types.Decide.Universe

open Codicil Codicil.Types

/-! ## Goals and instances -/

/-- A goal of the search. `step f`: `f` by one rule that is not a rule of
transitivity. `fact f`: `f` by any derivation whose intermediate types are in the
universe. -/
inductive Goal where
  | step (f : Fact)
  | fact (f : Fact)
  deriving DecidableEq

/-- The judgment a goal is about. -/
def Goal.judgment : Goal → Fact
  | .step f => f
  | .fact f => f

/-- Rule 5 of compatible-with: two vectors. -/
def vectorsInst : Ty → Ty → List (List Goal)
  | .array .vector v, .array .vector w => [[.fact (.elem v w)]]
  | _, _ => []

/-- Rule 6 of compatible-with: two arrays whose shapes `Rule6Shapes` relates. -/
def arraysInst (rd : Reading) : Ty → Ty → List (List Goal)
  | .array s v, .array z w => if rule6Shapes rd s z = true then [[.fact (.elem v w)]] else []
  | _, _ => []

/-- Rule 7 of compatible-with: a vector and `IList<W>`. -/
def listInst (p : Program) : Ty → Ty → List (List Goal)
  | .array .vector v, .named .iface n (.cons w .nil) =>
    if n = p.listName then [[.fact (.elem v w)]] else []
  | _, _ => []

/-- Rule 8 of compatible-with: two instances of one interface or delegate type. -/
def variantInst (p : Program) : Ty → Ty → List (List Goal)
  | .named k n a, .named k' n' b =>
    if k = k' ∧ n = n' ∧ (k = .iface ∨ k = .delegate) then [[.fact (.args (p.variance n) a b)]]
    else []
  | _, _ => []

/-- Rule 8 of compatible-with, a., b. and c., one parameter at a time. -/
def argsInst : List Variance → Args → Args → List (List Goal)
  | [], .nil, .nil => [[]]
  | .invariant :: ds, .cons t a, .cons t' b => if t = t' then [[.fact (.args ds a b)]] else []
  | .covariant :: ds, .cons t a, .cons u b => [[.fact (.sig t u), .fact (.args ds a b)]]
  | .contravariant :: ds, .cons t a, .cons u b => [[.fact (.sig u t), .fact (.args ds a b)]]
  | _, _, _ => []

/-- Rule 1 of method-signature compatible-with, as `Holds` states it: the receiver is
static or carried as the first parameter. -/
def receiverOk : Receiver → Bool
  | .staticMethod | .included => true
  | _ => false

/-- Method-signature compatible-with. -/
def methodInst : Ty → Ty → List (List Goal)
  | .method c i a t, .method c' j b u =>
    if c = c' ∧ receiverOk i = true ∧ receiverOk j = true then
      [[.fact (.params a b), .fact (.assign u t)]]
    else []
  | _, _ => []

/-- Rule 3 of method-signature compatible-with, one parameter at a time. -/
def paramsInst : Args → Args → List (List Goal)
  | .nil, .nil => [[]]
  | .cons t a, .cons u b => [[.fact (.assign t u), .fact (.params a b)]]
  | _, _ => []

/-- Rule 2 of §I.8.7.2: two managed pointers. -/
def pointersInst : Ty → Ty → List (List Goal)
  | .byref v, .byref w => [[.fact (.pointer (.byref v) (.byref w))]]
  | _, _ => []

/-- Pointer-element-compatible-with. -/
def pointerInst (rd : Reading) : Ty → Ty → List (List Goal)
  | .byref v, .byref w =>
    if verificationIn rd (.byref v) = verificationIn rd (.byref w) then [[]] else []
  | _, _ => []

/-- Rules 4 and 5 of verifier-assignable-to. -/
def mutabilityInst : Ty → Ty → List (List Goal)
  | .controlled v, .controlled w => [[.fact (.pointer (.byref v) (.byref w))]]
  | .byref v, .controlled w => [[.fact (.pointer (.byref v) (.byref w))]]
  | _, _ => []

/-- Rule 8 of verifier-assignable-to: a boxed generic parameter and its constraints. -/
def constraintInst (p : Program) : Ty → Ty → List (List Goal)
  | .param n, u => if u ∈ p.constraints n then [[]] else []
  | _, _ => []

/-- Rules 6, 7 and 8 of verifier-assignable-to: a boxed type. -/
def boxInst (p : Program) : Ty → Ty → List (List Goal)
  | .boxed v, u =>
    (if directBase p (.boxed v) = some u then [[]] else [])
    ++ (if boxableValue v = true ∧ u ∈ interfaces p v then [[]] else [])
    ++ constraintInst p v u
  | _, _ => []

/-- Rule 9 of verifier-assignable-to: the null type. -/
def nullInst : Ty → Ty → List (List Goal)
  | .null, u => if reference u = true then [[]] else []
  | _, _ => []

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

/-- The instances of every goal, with the universe `U`. -/
def instances (p : Program) (rd : Reading) (U : List Ty) : Goal → List (List Goal)
  | .step f => stepInst p rd f
  | .fact f => [.step f] :: chainInst rd U f

/-- The judgments that have a derivation whose intermediate types lie in `U`. -/
def HoldsIn (p : Program) (rd : Reading) (U : List Ty) (f : Fact) : Prop :=
  Derives (instances p rd U) (.fact f)

/-! ## The universe -/

/-- The types of a list. -/
def argsList : Args → List Ty
  | .nil => []
  | .cons t a => t :: argsList a

/-- The types a type is built from. -/
def parts : Ty → List Ty
  | .array _ e | .unmanaged e | .byref e | .controlled e | .boxed e => [e]
  | .named _ _ a => argsList a
  | .method _ _ a r => r :: argsList a
  | _ => []

/-- Where rules 3 and 4 of compatible-with lead from a type. -/
def ups (p : Program) (t : Ty) : List Ty :=
  if reference t = true then (directBase p t).toList ++ interfaces p t else []

/-- Where rules 6, 7 and 8 of verifier-assignable-to lead from a boxed type. -/
def boxUps (p : Program) : Ty → List Ty
  | .boxed v =>
    (directBase p (.boxed v)).toList ++ interfaces p v
    ++ (match v with
        | .param n => p.constraints n
        | _ => [])
  | _ => []

/-- `IList<V>` for a vector `V[]` (rule 7 of compatible-with). -/
def listOf (p : Program) : Ty → List Ty
  | .array .vector v => [.named .iface p.listName (.cons v .nil)]
  | _ => []

/-- The types one step from a type, for the closure. -/
def neighbors (p : Program) (rd : Reading) (t : Ty) : List Ty :=
  parts t ++ [underlying t, verificationIn rd t] ++ ups p t ++ boxUps p t ++ listOf p t

/-- The closure of a list of types under `neighbors`, with at most `fuel` rounds:
`some` when a round adds nothing, `none` when the fuel runs out first. -/
def closure (p : Program) (rd : Reading) (fuel : Nat) (l : List Ty) : Option (List Ty) :=
  closeBy (neighbors p rd) fuel l

/-- The types of a judgment. -/
def factTypes : Fact → List Ty
  | .sig t u | .elem t u | .method t u | .loc t u | .pointer t u | .assign t u | .ver t u =>
    [t, u]
  | .args _ a b | .params a b => argsList a ++ argsList b

/-- Is the type a vector? -/
def isVector : Ty → Bool
  | .array .vector _ => true
  | _ => false

/-- The universe for a judgment: the closure of its types; then, if a vector was found,
the closure again with `IList<W>` for every type W found. -/
def universeOf (p : Program) (rd : Reading) (fuel : Nat) (f : Fact) : Option (List Ty) :=
  match closure p rd fuel (addNew [] (factTypes f)) with
  | none => none
  | some B =>
    if B.any isVector then
      closure p rd fuel (addNew B (B.map fun w => .named .iface p.listName (.cons w .nil)))
    else some B

/-! ## The procedure -/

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

def Answer.ofTri : Tri → Answer
  | .yes => .holds
  | .no => .noDerivation
  | .cut => .outOfFuel

/-- The search with a universe given. -/
def judgeIn (p : Program) (rd : Reading) (U : List Ty) (fuel : Nat) (f : Fact) : Answer :=
  .ofTri (search (instances p rd U) fuel [] (.fact f))

/-- The procedure: compute the universe of the judgment, and search. -/
def judge (p : Program) (rd : Reading) (fuel : Nat) (f : Fact) : Answer :=
  match universeOf p rd fuel f with
  | none => .noUniverse
  | some U => judgeIn p rd U fuel f

end Codicil.Types.Decide.Universe
