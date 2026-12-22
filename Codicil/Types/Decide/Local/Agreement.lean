import Codicil.Types.Decide.Local.Conditions

/-!
# How far the search from the goal agrees with `Holds`

Drafted by author 2.

* Soundness, for every program and reading: `run_sound`, `sound`.
* Completeness fails for some programs, under every reading (`Miss.incomplete_each`), and
  the bound on the height can be too small (`Chain.depthMiss`). Under `Adequate` it is a
  theorem (`complete`), and `Adequate` is also necessary (`adequate_iff`).
* A judgment holds exactly when some finite list of intermediate types and some height
  suffice to find it (`eventual`).
* `answer` gives three answers. `some true` and `some false` are right for every program
  (`answer_sound`, `answer_false`); `none` leaves the judgment open.
* No exact test can depend on finitely many declarations only
  (`Chain.no_finite_observation`).
-/

namespace Codicil.Types.Decide.Local

variable {p : Program} {r : Reading} {f : Fact} {xs ys : List Ty} {n m : Nat}

theorem run_succ :
    run p r xs (n+1) f = true ↔
    ∃ gs ∈ plans p r f ++ bridges p r xs f, ∀ g ∈ gs, run p r xs n g = true := by
  simp only [run, List.any_eq_true, List.all_eq_true]

@[simp] theorem mem_when {b : Bool} {gs l : List Fact} :
    gs ∈ whenTrue b l ↔ b = true ∧ gs = l := by
  cases b <;> simp [whenTrue]

theorem plans_sound {gs : List Fact} (h : gs ∈ plans p r f)
    (ih : ∀ g ∈ gs, Holds p r g) : Holds p r f := by
  cases f <;> simp [plans] at h
  case sig t u =>
    rcases h with ⟨a, rfl⟩ | a | a | a | rfl
    · rcases a with e | ⟨e, b | b⟩
      · subst u; exact .same
      · exact .parent e b
      · exact .implements e b
    · unfold arrayPlan at a
      split at a <;> simp at a
      obtain ⟨e, rfl⟩ := a
      rcases e with ⟨rfl, rfl⟩ | e
      · exact .vectors (ih _ (by simp))
      · exact .arrays ((rule6Shapes_iff ..).mpr e) (ih _ (by simp))
    · unfold listPlan at a
      split at a <;> simp at a
      obtain ⟨e, rfl⟩ := a
      subst_vars
      exact .list (ih _ (by simp))
    · unfold variancePlan at a
      split at a <;> simp at a
      obtain ⟨⟨⟨e, rfl⟩, rfl⟩, rfl⟩ := a
      exact .variant e (ih _ (by simp))
    · exact .methods (ih _ (by simp))
  case args =>
    unfold argPlan at h
    split at h <;> simp at h
    · subst gs; exact .empty
    · obtain ⟨rfl, rfl⟩ := h; exact .invariant (ih _ (by simp))
    · subst gs; exact .covariant (ih _ (by simp)) (ih _ (by simp))
    · subst gs; exact .contravariant (ih _ (by simp)) (ih _ (by simp))
  case elem =>
    rcases h with ⟨e, _⟩ | rfl
    · exact .bits e
    · exact .elements (ih _ (by simp))
  case method =>
    unfold methodPlan at h
    split at h <;> simp at h
    obtain ⟨⟨⟨i, j⟩, rfl⟩, rfl⟩ := h
    exact .signature i j (ih _ (by simp)) (ih _ (by simp))
  case params =>
    unfold paramPlan at h
    split at h <;> simp at h
    · exact .noParams
    · subst gs; exact .nextParam (ih _ (by simp)) (ih _ (by simp))
  case loc =>
    rcases h with ⟨⟨e,b⟩,rfl⟩ | h
    · exact .ordinary e b (ih _ (by simp))
    · unfold locPlan at h
      split at h <;> simp at h
      subst gs; exact .pointers (ih _ (by simp))
  case pointer =>
    unfold pointerPlan at h
    split at h <;> simp at h
    exact .pointerEq h.1
  case assign =>
    rcases h with ⟨((e | e) | ⟨e,b⟩) | ⟨e,b⟩, _⟩ | rfl
    · subst_vars; exact .identity
    · exact .representation e
    · exact .native32 e b
    · exact .toNative e b
    · exact .compatible (ih _ (by simp))
  case ver =>
    rcases h with ⟨e | ⟨e,b⟩, _⟩ | h | h | h | rfl
    · subst_vars; exact .equal
    · subst_vars; exact .nullRef b
    · unfold controlPlan at h
      split at h <;> simp at h
      · subst gs; exact .controlled (ih _ (by simp))
      · subst gs; exact .restrict (ih _ (by simp))
    · unfold boxPlan at h
      split at h <;> simp at h
      rcases h.1 with e | ⟨e,b⟩
      · exact .boxParent e
      · exact .boxInterface e b
    · unfold constraintPlan at h
      split at h <;> simp at h
      exact .constraintType h.1
    · exact .assignment (ih _ (by simp))

theorem run_sound (h : run p r xs n f = true) : Holds p r f := by
  induction n generalizing f with
  | zero => cases h
  | succ n ih =>
    obtain ⟨gs, hg, hall⟩ := run_succ.mp h
    have ok := fun g hg => ih (hall g hg)
    rcases List.mem_append.mp hg with a | a
    · exact plans_sound a ok
    cases f <;> simp only [bridges, List.mem_map, List.not_mem_nil] at a <;> try contradiction
    all_goals obtain ⟨v, _, rfl⟩ := a
    · exact .through (v := v) (ok _ (by simp)) (ok _ (by simp))
    · exact .chain (v := v) (ok _ (by simp)) (ok _ (by simp))
    · exact .via (v := v) (ok _ (by simp)) (ok _ (by simp))

theorem sound (h : test p r f = true) : Holds p r f := run_sound h

/- A change of argument exposes an interface declaration invisible
at the source. The default pivots miss the instantiated interface. -/
namespace Miss
def cls (i : Nat) : Ty := .named .classType i .nil
def inst (i : Nat) : Ty := .named .iface 8 (.cons (cls i) .nil)
def target : Ty := .named .iface 9 .nil
def prog : Program := { bare with
  variance := fun _ => [.covariant]
  implementsAt := fun t => if t = inst 0 then [target] else [] }

theorem incomplete :
    Holds prog .working (.sig (inst 1) target) ∧
    test prog .working (.sig (inst 1) target) = false :=
  ⟨.through (v := inst 0) (.variant (.inl rfl)
    (.covariant (.parent rfl rfl) .empty)) (.implements rfl (by decide)), by decide⟩
theorem incomplete_each (r : Reading) :
    Holds prog r (.sig (inst 1) target) ∧
    test prog r (.sig (inst 1) target) = false := by
  refine ⟨.through (v := inst 0) (.variant (.inl rfl)
    (.covariant (.parent rfl rfl) .empty)) (.implements rfl (by decide)), ?_⟩
  obtain ⟨a,b,d⟩ := r
  cases a <;> cases b <;> cases d <;> decide
end Miss

theorem mono (inc : xs ⊆ ys) (le : n ≤ m) (h : run p r xs n f = true) :
    run p r ys m f = true := by
  induction n generalizing m f with
  | zero => cases h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨gs, a, b⟩ := run_succ.mp h
      refine run_succ.mpr ⟨gs, ?_, fun g hg => ih (by omega) (b g hg)⟩
      rcases List.mem_append.mp a with e | e
      · exact List.mem_append_left _ e
      apply List.mem_append_right
      cases f <;> simp only [bridges, List.mem_map, List.mem_append] at e ⊢
      all_goals first
        | exact e
        | obtain ⟨v, hv, eq⟩ := e
          exact ⟨v, Or.imp_right (fun h => inc h) hv, eq⟩
        | obtain ⟨v, hv, eq⟩ := e
          exact ⟨v, inc hv, eq⟩

/-- A common induction principle for the two completeness arguments. -/
structure Closed (p : Program) (r : Reading) (P : Fact → Prop) : Prop where
  leaf : ∀ {f}, [] ∈ plans p r f → P f
  one : ∀ {f g}, [g] ∈ plans p r f → budget g < budget f → P g → P f
  two : ∀ {f g k}, [g,k] ∈ plans p r f → budget g < budget f →
    budget k < budget f → P g → P k → P f
  through : ∀ {t v u}, P (.sig t v) → P (.sig v u) → P (.sig t u)
  chain : ∀ {t v u}, P (.assign t v) → P (.assign v u) → P (.assign t u)
  via : ∀ {t v u}, P (.ver (verificationIn r t) (verificationIn r v)) →
    P (.ver (verificationIn r v) (verificationIn r u)) → P (.ver t u)

@[simp] theorem underlying_weight (t : Ty) : weight (underlying t) = weight t := by
  cases t <;> rfl

theorem of_closed {P : Fact → Prop} (c : Closed p r P) (h : Holds p r f) : P f := by
  induction h with
  | same => apply c.leaf; simp [plans]
  | through _ _ a b => exact c.through a b
  | parent a b => apply c.leaf; simp [plans, a, b]
  | implements a b => apply c.leaf; simp [plans, a, b]
  | vectors _ a => refine c.one ?_ ?_ a; simp [plans, arrayPlan]; simp [budget, weight]; omega
  | arrays e _ a =>
    refine c.one ?_ ?_ a
    · simp [plans, arrayPlan, (rule6Shapes_iff ..).mp e]
    · simp [budget, weight]; omega
  | list _ a => refine c.one ?_ ?_ a; simp [plans, listPlan]; simp [budget, weight, argsWeight]; omega
  | variant e _ a =>
    refine c.one ?_ ?_ a
    · simp [plans, variancePlan, e]
    · simp [budget, weight]; omega
  | empty => apply c.leaf; simp [plans, argPlan]
  | invariant _ a =>
    refine c.one ?_ ?_ a
    · simp [plans, argPlan]
    · simp [budget, argsWeight]; omega
  | covariant _ _ a b | contravariant _ _ a b =>
    refine c.two ?_ ?_ ?_ a b
    · simp [plans, argPlan]
    all_goals simp [budget, argsWeight]; omega
  | methods _ a => refine c.one ?_ ?_ a <;> simp [plans, budget]
  | elements _ a => refine c.one ?_ ?_ a <;> simp [plans, budget]
  | bits e => apply c.leaf; simp [plans, e]
  | signature i j _ _ a b =>
    refine c.two ?_ ?_ ?_ a b
    · simp [plans, methodPlan, i, j]
    all_goals simp [budget, weight]; omega
  | noParams => apply c.leaf; simp [plans, paramPlan]
  | nextParam _ _ a b =>
    refine c.two ?_ ?_ ?_ a b
    · simp [plans, paramPlan]
    all_goals simp [budget, argsWeight]; omega
  | ordinary i j _ a => refine c.one ?_ ?_ a <;> simp [plans, i, j, budget]
  | pointers _ a => refine c.one ?_ ?_ a <;> simp [plans, locPlan, budget, weight]
  | pointerEq e => apply c.leaf; simp [plans, pointerPlan, e]
  | identity => apply c.leaf; simp [plans]
  | chain _ _ a b => exact c.chain a b
  | representation e => apply c.leaf; simp [plans, e]
  | native32 i j | toNative i j => apply c.leaf; simp [plans, i, j]
  | compatible _ a => refine c.one ?_ ?_ a <;> simp [plans, budget]
  | equal => apply c.leaf; simp [plans]
  | via _ _ a b => exact c.via a b
  | assignment _ a => refine c.one ?_ ?_ a <;> simp [plans, budget]
  | controlled _ a | restrict _ a =>
    refine c.one ?_ ?_ a <;> simp [plans, controlPlan, budget, weight]
  | boxParent e => apply c.leaf; simp [plans, boxPlan, e]
  | boxInterface i j => apply c.leaf; simp [plans, boxPlan, i, j]
  | constraintType e => apply c.leaf; simp [plans, constraintPlan, e]
  | nullRef e => apply c.leaf; simp [plans, e]

def Found (p : Program) (r : Reading) (f : Fact) : Prop :=
  ∃ xs n, run p r xs n f = true

theorem combine {g k : Fact} (zs : List Ty)
    (h : ∀ xs, zs ⊆ xs → [g,k] ∈ plans p r f ++ bridges p r xs f)
    (a : Found p r g) (b : Found p r k) : Found p r f := by
  obtain ⟨xs,n,ha⟩ := a
  obtain ⟨ys,m,hb⟩ := b
  let l := zs ++ (xs ++ ys)
  have ix : xs ⊆ l := fun _ e => List.mem_append_right _ (List.mem_append_left _ e)
  have iy : ys ⊆ l := fun _ e => List.mem_append_right _ (List.mem_append_right _ e)
  refine ⟨l,n+m+1,run_succ.mpr ⟨_, h l (fun _ e => List.mem_append_left _ e), ?_⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl)
  · exact mono ix (by omega) ha
  · exact mono iy (by omega) hb

theorem eventual : Holds p r f ↔ Found p r f := by
  refine ⟨of_closed ?_, fun ⟨_,_,e⟩ => run_sound e⟩
  constructor
  · intro f h
    exact ⟨[],1,run_succ.mpr ⟨[], List.mem_append_left _ h, by simp⟩⟩
  · rintro f g h _ ⟨xs,n,e⟩
    exact ⟨xs,n+1,run_succ.mpr ⟨[g], List.mem_append_left _ h, by simpa using e⟩⟩
  · intro f g k h _ _
    exact combine [] (fun _ _ => List.mem_append_left _ h)
  · intro t v u a b
    refine combine [v] ?_ a b
    intro xs inc
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨v,List.mem_append_right _ (inc (by simp)),rfl⟩
  · intro t v u a b
    refine combine [v] ?_ a b
    intro xs inc
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨v,inc (by simp),rfl⟩
  · intro t v u a b
    refine combine [v] ?_ a b
    intro xs inc
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨v,List.mem_append_right _ (inc (by simp)),rfl⟩

theorem positive (f : Fact) : 0 < budget f := by
  cases f <;> simp [budget]

theorem introduce {gs : List Fact} (a : gs ∈ plans p r f)
    (b : ∀ g ∈ gs, budget g < budget f ∧ test p r g = true) : test p r f = true := by
  unfold test
  have pos := positive f
  cases e : budget f with
  | zero => omega
  | succ n =>
    refine run_succ.mpr ⟨gs, List.mem_append_left _ a, ?_⟩
    intro g hg
    obtain ⟨lt,h⟩ := b g hg
    exact mono (fun _ i => i) (by omega) h

theorem complete (ok : Adequate p r) (h : Holds p r f) : test p r f = true := by
  refine of_closed (P := fun g => test p r g = true) ?_ h
  constructor
  · intro f e; exact introduce e (by simp)
  · intro f g e lt a; exact introduce e (by simp [lt,a])
  · intro f g k e i j a b
    apply introduce e
    simp [i,j,a,b]
  · exact fun {t v u} => (ok t v u).sig
  · exact fun {t v u} => (ok t v u).assign
  · exact fun {t v u} => (ok t v u).ver

theorem adequate_iff :
    Adequate p r ↔ ∀ f, Holds p r f ↔ test p r f = true := by
  refine ⟨fun ok _ => ⟨complete ok, sound⟩, ?_⟩
  intro iff t v u
  constructor
  · exact fun a b => (iff _).mp (.through (sound a) (sound b))
  · exact fun a b => (iff _).mp (.chain (sound a) (sound b))
  · exact fun a b => (iff _).mp (.via (sound a) (sound b))

theorem pointer_iff (t u : Ty) :
    Holds p r (.pointer t u) ↔ test p r (.pointer t u) = true := by
  refine ⟨fun h => ?_, sound⟩
  cases h with
  | pointerEq e => exact introduce (gs := []) (by simp [plans,pointerPlan,e]) (by simp)

/- A program can hide an unbounded existential question behind base edges.
The chain uses classes numbered from 10 and a single distinguished interface. -/
namespace Chain

def node (n : Nat) : Ty := .named .classType (10+n) .nil
def goal : Ty := .named .iface 7 .nil
def prog (b : Nat → Bool) : Program := { bare with
  extendsAt := fun n _ => some (node (n-10+1))
  implementsAt := fun t => match t with
    | .named .classType n _ => if b (n-10) then [goal] else []
    | _ => [] }

theorem reach (b : Nat → Bool) (r : Reading) (n : Nat) :
    Holds (prog b) r (.sig (node 0) (node n)) := by
  induction n with
  | zero => exact .same
  | succ n ih =>
    exact .through ih (.parent rfl (by simp [node, directBase, prog]))

theorem stays {b : Nat → Bool} (no : ∀ n, b n ≠ true) (h : Holds (prog b) r f) :
    match f with
    | .sig t u | .method t u => ∀ n, t = node n → ∃ m, u = node m
    | _ => True := by
  induction h with
  | same => exact fun n e => ⟨n,e⟩
  | through _ _ i j =>
    intro n e
    obtain ⟨m,d⟩ := i n e
    exact j m d
  | parent _ e =>
    rintro n rfl
    exact ⟨n+1, by simpa [node, directBase, prog] using e.symm⟩
  | implements _ e =>
    rintro n rfl
    simp [interfaces, node, prog, no] at e
  | vectors | arrays | list | signature => intro n e; cases e
  | variant k _ =>
    intro n e
    rcases k with rfl | rfl <;> cases e
  | methods _ i => exact i
  | _ => trivial

theorem exists_iff (b : Nat → Bool) (r : Reading) :
    (∃ n, b n = true) ↔ Holds (prog b) r (.sig (node 0) goal) := by
  constructor
  · rintro ⟨n,h⟩
    exact .through (reach b r n) (.implements rfl (by simp [node, interfaces, prog, h]))
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨_,e⟩ := stays (fun n a => no ⟨n,a⟩) h 0 rfl
    cases e

/-- The same finite query has opposite answers on programs agreeing
on every predicate input below a prescribed cutoff. -/
theorem beyond (n : Nat) (r : Reading) :
    ∃ a b : Nat → Bool, (∀ i < n, a i = b i) ∧
      (¬ Holds (prog a) r (.sig (node 0) goal)) ∧
      Holds (prog b) r (.sig (node 0) goal) := by
  refine ⟨fun _ => false, fun i => decide (i = n), ?_, ?_, ?_⟩
  · intro i hi; simp [Nat.ne_of_lt hi]
  · rw [← exists_iff]; simp
  · exact (exists_iff _ _).mp ⟨n, by simp⟩

/-- Any exact test must fail the finite observation property even at the
all-false input. Any finite collection of indices lies below some n. -/
theorem no_finite_observation (r : Reading) (d : Program → Bool)
    (correct : ∀ p, Holds p r (.sig (node 0) goal) ↔ d p = true) :
    ¬ ∃ n : Nat, ∀ b : Nat → Bool, (∀ i < n, b i = false) →
      d (prog b) = d (prog (fun _ => false)) := by
  rintro ⟨n,stable⟩
  let b := fun i : Nat => decide (i = n)
  have yes := (correct _).mp ((exists_iff b r).mp ⟨n, by simp [b]⟩)
  rw [stable b (by intro i hi; simp [b, Nat.ne_of_lt hi])] at yes
  obtain ⟨_,e⟩ := (exists_iff _ _).mpr ((correct _).mpr yes)
  cases e

theorem depthMiss :
    let b := fun i : Nat => decide (i = 18)
    Holds (prog b) .working (.sig (node 0) goal) ∧
    test (prog b) .working (.sig (node 0) goal) = false :=
  ⟨(exists_iff _ _).mp ⟨18, by decide⟩, by decide⟩
end Chain

/- Named tests for instruction conditions. -/
def compatible (p : Program) (t u : Ty) := test p .working (.sig t u)
def location (p : Program) (t u : Ty) := test p .working (.loc t u)
def assignable (p : Program) (t u : Ty) := test p .working (.assign t u)
def verifierIn (p : Program) (r : Reading) (t u : Ty) :=
  test p r (.ver (verificationIn r t) (verificationIn r u))
def verifier (p : Program) (t u : Ty) := verifierIn p .working t u

theorem compatible_iff (ok : Adequate p .working) (t u : Ty) :
    Compatible p t u ↔ compatible p t u = true := adequate_iff.mp ok _
theorem location_iff (ok : Adequate p .working) (t u : Ty) :
    Location p t u ↔ location p t u = true := adequate_iff.mp ok _
theorem assignable_iff (ok : Adequate p .working) (t u : Ty) :
    Assignable p t u ↔ assignable p t u = true := adequate_iff.mp ok _
theorem verifierIn_iff (ok : Adequate p r) (t u : Ty) :
    VerifierIn p r t u ↔ verifierIn p r t u = true := adequate_iff.mp ok _
theorem verifier_iff (ok : Adequate p .working) (t u : Ty) :
    Verifier p t u ↔ verifier p t u = true := verifierIn_iff ok t u

def decision (ok : Adequate p r) (f : Fact) : Decidable (Holds p r f) :=
  decidable_of_iff (test p r f = true) (adequate_iff.mp ok f).symm

/- Finite, per-query alternative to a proof of global adequacy. -/
theorem separated {t u : Ty} {l : List Ty} (sep : separates p l t u = true) :
    ¬ Compatible p t u ∧ ¬ Location p t u ∧ ¬ Assignable p t u ∧
    ¬ Holds p .working (.ver t u) := by
  simp only [separates, Bool.and_eq_true, decide_eq_true_eq] at sep
  obtain ⟨⟨⟨⟨⟨⟨ht,hu⟩,nu⟩,named⟩,base⟩,impl⟩,vari⟩ := sep
  have nt := List.all_eq_true.mp named t ht
  have neg : ¬ Verifier p t u :=
    fun h => hu (region_list p l named base impl vari h ht)
  cases t <;> simp [isNamed] at nt
  cases u <;> simp [isNamed] at nu
  exact ⟨fun h => neg (.assignment (.compatible (.ordinary rfl rfl h))),
    fun h => neg (.assignment (.compatible h)), fun h => neg (.assignment h), neg⟩

theorem ruledOut_sound (h : ruledOut p r f = true) : ¬ Holds p r f := by
  simp only [ruledOut, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl,e⟩ := h
  cases f <;> simp [covered] at e
  · exact (separated e).1
  · exact (separated e).2.1
  · exact (separated e).2.2.1
  · exact (separated e).2.2.2

theorem local_iff (h : conclusive p r f = true) :
    Holds p r f ↔ test p r f = true := by
  refine ⟨fun a => ?_, sound⟩
  simp only [conclusive, Bool.or_eq_true] at h
  rcases h with (e | e) | e
  · exact e
  · exact (ruledOut_sound e a).elim
  · cases f <;> try cases e
    exact (pointer_iff ..).mp a

def localDecision (h : conclusive p r f = true) : Decidable (Holds p r f) :=
  decidable_of_iff (test p r f = true) (local_iff h).symm

/-- Both Boolean answers here are unconditional. -/
def answer (p : Program) (r : Reading) (f : Fact) : Option Bool :=
  if conclusive p r f then some (test p r f) else none

theorem answer_true : answer p r f = some true ↔ test p r f = true := by
  by_cases h : test p r f = true <;> simp [answer, conclusive, h]

theorem answer_sound (h : answer p r f = some true) : Holds p r f :=
  sound (answer_true.mp h)

theorem answer_complete (ok : Adequate p r) (h : Holds p r f) :
    answer p r f = some true := answer_true.mpr (complete ok h)

theorem answer_false (h : answer p r f = some false) : ¬ Holds p r f := by
  unfold answer at h
  split at h
  · rename_i ok
    rw [local_iff ok, Option.some.inj h]
    decide
  · contradiction

end Codicil.Types.Decide.Local
