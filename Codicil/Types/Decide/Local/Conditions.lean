import Codicil.Types.Decide.Local.Decide
import Codicil.Types.Laws

/-!
# The conditions under which the search from the goal is complete

Drafted by author 2. `Adequate` is a condition on a program and a reading: the answers of
`test` compose, at every triple of types, as the three rules of transitivity ask. It can
be checked at one triple (`composes`) and not over all types. `conclusive` is a check that
can be computed for one judgment. Both are requirements of this procedure; neither is
attributed to the standard.
-/

namespace Codicil.Types.Decide.Local

/-- A finite check of the three composition obligations at one triple.
The verifier obligation uses normalized premises and a raw conclusion. -/
def composes (p : Program) (r : Reading) (t v u : Ty) : Bool :=
  let yes := test p r
  let norm := verificationIn r
  (!(yes (.sig t v) && yes (.sig v u)) || yes (.sig t u)) &&
  (!(yes (.assign t v) && yes (.assign v u)) || yes (.assign t u)) &&
  (!(yes (.ver (norm t) (norm v)) && yes (.ver (norm v) (norm u))) || yes (.ver t u))

/-- A property of the program at a reading, expressed entirely in terms of
finite computations. Quantification over arbitrary types remains external. -/
structure ComposesAt (p : Program) (r : Reading) (t v u : Ty) : Prop where
  sig : test p r (.sig t v) = true → test p r (.sig v u) = true → test p r (.sig t u) = true
  assign : test p r (.assign t v) = true → test p r (.assign v u) = true →
    test p r (.assign t u) = true
  ver : test p r (.ver (verificationIn r t) (verificationIn r v)) = true →
    test p r (.ver (verificationIn r v) (verificationIn r u)) = true →
    test p r (.ver t u) = true

theorem composes_iff (p : Program) (r : Reading) (t v u : Ty) :
    ComposesAt p r t v u ↔ composes p r t v u = true := by
  simp only [composes, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  constructor
  · rintro ⟨a,b,c⟩
    grind
  · intro h
    constructor <;> grind

def Adequate (p : Program) (r : Reading) : Prop := ∀ t v u, ComposesAt p r t v u

/- A finite sufficient condition for a negative answer on a named pair.
The region contains the source and its immediate declared successors.
A caller can also give a larger region to separates. -/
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
    Separates p l t u ↔ separates p l t u = true := by
  simp only [Separates, separates, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Option.all_eq_true]
  grind

def covered (p : Program) (t u : Ty) : Bool :=
  separates p (t :: nextTypes p t) t u

def ruledOut (p : Program) (r : Reading) (f : Fact) : Bool :=
  r == Reading.working && match f with
  | .sig t u | .loc t u | .assign t u | .ver t u => covered p t u
  | _ => false

/-- A finite sufficient check for a conclusive answer on a single query. -/
def conclusive (p : Program) (r : Reading) (f : Fact) : Bool :=
  test p r f || ruledOut p r f || match f with
  | .pointer .. => true
  | _ => false

end Codicil.Types.Decide.Local
