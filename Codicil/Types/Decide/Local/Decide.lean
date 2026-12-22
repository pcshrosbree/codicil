import Codicil.Types.Relations

/-!
# The procedure that searches from the goal

Drafted by author 2. It covers all nine forms of `Fact`, under every reading.

`plans` lists, for a judgment, the premises of each rule that can conclude it, apart from
the three rules of transitivity. `bridges` adds those three, with an intermediate type
taken from the types one declaration away from the source, or from a list that the caller
gives. `run` searches with a bound on the height of the proof; `test` is `run` with no
list and with the bound `budget`, computed from the judgment.

**A bare `false` from `test` or `run` reports an exhausted search and can miss a true
judgment.** The form to use is `answer` (`Codicil/Types/Decide/Local/Agreement.lean`),
when no hypothesis on the program is available: its two definite answers are proved
correct, and it returns `none` when the search fails and the finite negative checks do
not settle the query.

The weights in `budget` are this procedure's own choice. They make the bound strictly
decrease from conclusion to premise for every rule except the three of transitivity. They
give no general bound on the length of a chain of declarations.
-/

namespace Codicil.Types.Decide.Local

/-- Alternatives for the last rule. Each inner list must be proved in full. -/
abbrev Plans := List (List Fact)

def whenTrue (b : Bool) (goals : List Fact := []) : Plans :=
  if b then [goals] else []

def arrayPlan (r : Reading) : Ty → Ty → Plans
  | .array s v, .array z w =>
    whenTrue ((s == .vector && z == .vector) || rule6Shapes r s z) [.elem v w]
  | _, _ => []

def listPlan (p : Program) : Ty → Ty → Plans
  | .array .vector v, .named .iface n (.cons w .nil) =>
    whenTrue (n == p.listName) [.elem v w]
  | _, _ => []

def variancePlan (p : Program) : Ty → Ty → Plans
  | .named k n a, .named j m b =>
    whenTrue ((k == .iface || k == .delegate) && k == j && n == m)
      [.args (p.variance n) a b]
  | _, _ => []

def argPlan : List Variance → Args → Args → Plans
  | [], .nil, .nil => [[]]
  | .invariant :: ds, .cons t a, .cons u b => whenTrue (t == u) [.args ds a b]
  | .covariant :: ds, .cons t a, .cons u b => [[.sig t u, .args ds a b]]
  | .contravariant :: ds, .cons t a, .cons u b => [[.sig u t, .args ds a b]]
  | _, _, _ => []

def methodPlan : Ty → Ty → Plans
  | .method c i a t, .method d j b u =>
    whenTrue ((i == .staticMethod || i == .included) &&
      (j == .staticMethod || j == .included) && c == d) [.params a b, .assign u t]
  | _, _ => []

def paramPlan : Args → Args → Plans
  | .nil, .nil => [[]]
  | .cons t a, .cons u b => [[.assign t u, .params a b]]
  | _, _ => []

def locPlan : Ty → Ty → Plans
  | .byref v, .byref w => [[.pointer (.byref v) (.byref w)]]
  | _, _ => []

def pointerPlan (r : Reading) : Ty → Ty → Plans
  | .byref v, .byref w =>
    whenTrue (verificationIn r (.byref v) == verificationIn r (.byref w))
  | _, _ => []

def controlPlan : Ty → Ty → Plans
  | .controlled v, .controlled w | .byref v, .controlled w =>
    [[.pointer (.byref v) (.byref w)]]
  | _, _ => []

def boxPlan (p : Program) : Ty → Ty → Plans
  | .boxed v, u => whenTrue (directBase p (.boxed v) == some u ||
      (boxableValue v && decide (u ∈ interfaces p v)))
  | _, _ => []

def constraintPlan (p : Program) : Ty → Ty → Plans
  | .boxed (.param x), u => whenTrue (decide (u ∈ p.constraints x))
  | _, _ => []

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

def nextTypes (p : Program) (t : Ty) : List Ty :=
  (directBase p t).toList ++ interfaces p t

def boxedTargets (p : Program) : Ty → List Ty
  | .boxed (.param n) => p.constraints n
  | .boxed v => (directBase p (.boxed v)).toList ++ interfaces p v
  | _ => []

/-- Extra pivots are tried at every node, after likely local witnesses. -/
def bridges (p : Program) (r : Reading) (extra : List Ty) : Fact → Plans
  | .sig t u => (nextTypes p t ++ extra).map fun v => [.sig t v, .sig v u]
  | .assign t u => extra.map fun v => [.assign t v, .assign v u]
  | .ver t u => (boxedTargets p t ++ extra).map fun v =>
    [.ver (verificationIn r t) (verificationIn r v),
     .ver (verificationIn r v) (verificationIn r u)]
  | _ => []

/-- A positive answer witnesses a proof of height at most the fuel.
A negative answer reports exhaustion of these alternatives at this height. -/
def run (p : Program) (r : Reading) (extra : List Ty) : Nat → Fact → Bool
  | 0, _ => false
  | n+1, f => (plans p r f ++ bridges p r extra f).any fun gs =>
      gs.all (run p r extra n)

mutual
def weight : Ty → Nat
  | .array _ v => weight v + 6
  | .named _ _ a => argsWeight a + 6
  | .method _ _ a v => argsWeight a + weight v + 6
  | _ => 0
def argsWeight : Args → Nat
  | .nil => 0
  | .cons t a => weight t + argsWeight a + 6
end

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

def test (p : Program) (r : Reading) (f : Fact) : Bool :=
  run p r [] (budget f) f

end Codicil.Types.Decide.Local
