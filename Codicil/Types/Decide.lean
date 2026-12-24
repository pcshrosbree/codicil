import Codicil.Types.Decide.Universe.Fragment
import Codicil.Types.Decide.Universe.Counterexamples
import Codicil.Types.Decide.Local.Agreement
import Codicil.Types.Decide.Apart.Tests

/-!
# Deciding the relations on types

`Holds p rd f` (`Codicil/Types/Relations.lean`) says when a judgment `f` holds in a program
`p` under a reading `rd`. The rules for instructions need a procedure that answers whether it
does. Two were drafted, each by an author who had not seen the other's, and both are kept:

* `Universe.judge` first computes a finite list of types, the *universe*: those of the
  judgment, closed under their parts, base classes, interfaces and the like. Then it searches
  for a derivation whose intermediate types all lie in that list. Its caller gives the fuel.
* `Local.answer` searches from the goal. It takes intermediate types only from the
  declarations of the type it stands on, to a depth it computes from the judgment. For some
  judgments it also checks, by a finite set of types, that no derivation exists.

`decide` asks in three steps, and each only where the one before does not know:

1. `Local.answer`;
2. for verifier-assignable-to, three tests that show that a judgment does not hold
   (`Apart.refutesIn`, in `Codicil/Types/Decide/Apart/Tests.lean`);
3. `Universe.judge`.

**The tests were added after the two drafts were joined, and are not the work of the two
authors.** They need nothing of the program. For every other kind of judgment they are not
asked, and `decide` is what it was without them (`decide_other`). For verifier-assignable-to
they can only turn `undecided` into `doesNotHold` (`decide_or`). `decideWithout` is `decide`
without them, as it was when the drafts were joined.

The answer `holds` of `decide` is right, and its answer `doesNotHold` is right, for every
program, reading and fuel (`decide_holds`, `decide_doesNotHold`). The answer `noDerivation` of
`Universe.judge` speaks only of the universe, so `decide` takes it as "no" only where a check
that can be computed shows that the universe suffices (`flatChecked`). That check does not
cover verifier-assignable-to, so for that relation `doesNotHold`
comes from the first two steps only.

**`undecided` is not "no".** The judgment may hold and may not; examples of both are below. A
caller must not treat it as a refusal. More fuel may turn it into `holds` or `doesNotHold`,
since fuel is what `Universe.judge` can lack, and one of the tests; for some judgments no fuel
does.

## What is not complete, and under what conditions it is

Both procedures are sound for every program. Neither is complete for every program:

* `Universe.judge` never finds a judgment that holds in `Universe.Endless` (its universe
  never closes), `Universe.Exotic` and `Universe.Invalid` (the universe leaves out the one
  intermediate type that is needed); `Universe.judge_not_complete` states the result.
* `Local.test`, on which `Local.answer` rests, misses one in `Local.Miss` (an intermediate
  type that is not declared by the type it stands on) and in `Local.Chain.depthMiss` (a chain
  longer than its depth).

Each is proved complete under conditions:

* `Universe.judge` for a judgment, with enough fuel, if its universe closes
  (`Universe.UniverseCloses`) and holds the intermediate types of some derivation of it, if it
  has one (`Universe.Suffices`): `Universe.judge_complete`. That it then also answers
  `noDerivation` for a judgment that does not hold is proved if the goals it can reach are
  finitely many as well (`Universe.GoalsClose`).
* `Local.test` for a program and a reading, if its own answers compose as the three rules of
  transitivity ask (`Local.Adequate`): `Local.complete`. The condition is also necessary
  (`Local.adequate_iff`).

These conditions are requirements of the procedures. Neither author found a condition on a
program's declarations that the standard asks and that would make a procedure complete. The
passages that come nearest are §I.8.9.9 (the inherits-relation forms a tree), §II.9.1, item 3
of the restrictions (no cycles in the hierarchy) and §II.9.2 (a finite instantiation
closure); `Universe.conditionSources` quotes them. `Program` carries functions, not
declarations, so the link from these passages to the conditions could not be stated.
-/

namespace Codicil.Types.Decide

/-- The combined answer. -/
inductive Outcome where
  /-- The judgment holds. -/
  | holds
  /-- The judgment does not hold. -/
  | doesNotHold
  /-- Neither procedure settled the judgment, and nor did a test. It may hold and it may not. -/
  | undecided
  deriving DecidableEq, Repr

/-- A check, by evaluation, that the universe of a judgment suffices: the universe closes
within the fuel, the first type of the judgment is flat, and the base classes and
interfaces of the flat types of the universe are named reference types without generic
arguments (`Codicil/Types/Decide/Universe/Fragment.lean`).
It covers compatible-with on signature types and on location types, and assignable-to; for
every other kind of judgment it is `false`. -/
def flatChecked (p : Program) (rd : Reading) (fuel : Nat) (f : Fact) : Bool :=
  match f with
  | .sig t _ | .loc t _ | .assign t _ =>
    Universe.flat t && (Universe.universeOf p rd fuel f).any (Universe.upsFlat p)
  | _ => false

/-- Does the judgment hold? The search from the goal is asked first. Where it does not know,
the tests of `Apart.refutesIn` are asked: they are for verifier-assignable-to, and say
`doesNotHold` or nothing. Where none refutes, the search of a universe is asked. Its answer
`holds` is used, and its answer `noDerivation` where the universe is checked to suffice. The
fuel is for the search of a universe and for the list that one of the tests computes.

The two searches are the two authors' drafts. The tests were added later, and are not their
work. They come before the search of a universe because they cost much less. -/
def decide (p : Program) (rd : Reading) (fuel : Nat) (f : Fact) : Outcome :=
  match Local.answer p rd f with
  | some true => .holds
  | some false => .doesNotHold
  | none =>
    if Apart.refutesIn p rd fuel f = true then .doesNotHold else
    match Universe.judge p rd fuel f with
    | .holds => .holds
    | .noDerivation => if flatChecked p rd fuel f = true then .doesNotHold else .undecided
    | .outOfFuel | .noUniverse => .undecided

/-- `decide` without the tests: the combined answer as it was when the two drafts were joined.
It is kept so that what the tests add can be stated (`decide_or`, `decide_other`), and nothing
is decided with it. -/
def decideWithout (p : Program) (rd : Reading) (fuel : Nat) (f : Fact) : Outcome :=
  match Local.answer p rd f with
  | some true => .holds
  | some false => .doesNotHold
  | none =>
    match Universe.judge p rd fuel f with
    | .holds => .holds
    | .noDerivation => if flatChecked p rd fuel f = true then .doesNotHold else .undecided
    | .outOfFuel | .noUniverse => .undecided

/-! ## Soundness and completeness -/

section
variable {p : Program} {rd : Reading} {fuel : Nat} {f : Fact}

/-- Where the check succeeds, the answer `noDerivation` of the search of a universe means
that the judgment does not hold. That the goals of the search are finitely many is not
needed: that bears on whether the search ends with an answer, not on the answer. -/
theorem not_holds_of_flatChecked (c : flatChecked p rd fuel f = true)
    (h : Universe.judge p rd fuel f = .noDerivation) : ¬ Holds p rd f := by
  obtain ⟨U, hU, no⟩ := Universe.judge_noDerivation h
  intro yes
  apply no
  cases f <;> simp only [flatChecked, hU, Option.any_some, Bool.and_eq_true,
    Bool.false_eq_true] at c
  · exact Universe.flat_sig_suffices ((Universe.flat_iff _).2 c.1) fuel U hU
      (Universe.upsFlat_sound c.2) yes
  · exact Universe.flat_loc_suffices ((Universe.flat_iff _).2 c.1) fuel U hU
      (Universe.upsFlat_sound c.2) yes
  · exact Universe.flat_assign_suffices ((Universe.flat_iff _).2 c.1) fuel U hU
      (Universe.upsFlat_sound c.2) yes

/-- **Soundness of `holds`**, for every program, reading, fuel and judgment. -/
theorem decide_holds (h : decide p rd fuel f = .holds) : Holds p rd f := by
  unfold decide at h
  split at h
  · exact Local.answer_sound (by assumption)
  · cases h
  · split at h
    · cases h
    · split at h
      · exact Universe.judge_sound (by assumption)
      · split at h <;> cases h
      · cases h
      · cases h

/-- **Soundness of `doesNotHold`**, for every program, reading, fuel and judgment. -/
theorem decide_doesNotHold (h : decide p rd fuel f = .doesNotHold) : ¬ Holds p rd f := by
  unfold decide at h
  split at h
  · cases h
  · exact Local.answer_false (by assumption)
  · split at h
    · exact Apart.refutesIn_sound (by assumption)
    · split at h
      · cases h
      · split at h
        · exact not_holds_of_flatChecked (by assumption) (by assumption)
        · cases h
      · cases h
      · cases h

/-- Where the search from the goal answers `some true`, `decide` answers `holds`. -/
theorem decide_of_answer (h : Local.answer p rd f = some true) :
    decide p rd fuel f = .holds := by
  simp [decide, h]

/-- Where the search of a universe answers `holds`, `decide` does too. -/
theorem decide_of_judge (h : Universe.judge p rd fuel f = .holds) :
    decide p rd fuel f = .holds := by
  unfold decide
  split
  · rfl
  · exact absurd (Universe.judge_sound h) (Local.answer_false (by assumption))
  · split
    · exact absurd (Universe.judge_sound h) (Apart.refutesIn_sound (by assumption))
    · rw [h]

/-- Where the search from the goal answers `some false`, `decide` answers `doesNotHold`. -/
theorem decide_of_answer_false (h : Local.answer p rd f = some false) :
    decide p rd fuel f = .doesNotHold := by
  simp [decide, h]

/-- Completeness where the search from the goal is complete: at any fuel. -/
theorem decide_complete_of_adequate (ok : Local.Adequate p rd) (h : Holds p rd f) :
    decide p rd fuel f = .holds :=
  decide_of_answer (Local.answer_complete ok h)

/-- Completeness where the search of a universe is complete: with enough fuel, and with any
more. -/
theorem decide_complete_of_universe (closes : Universe.UniverseCloses p rd f)
    (suff : Universe.Suffices p rd f) (h : Holds p rd f) :
    ∃ n, ∀ m, n ≤ m → decide p rd m f = .holds := by
  obtain ⟨n, hn⟩ := Universe.judge_complete closes suff h
  exact ⟨n, fun m hm => decide_of_judge (hn m hm)⟩

/-! ## What the tests add -/

/-- Where a test refutes, `decide` answers `doesNotHold`, whatever else is asked. -/
theorem decide_of_refutes (h : Apart.refutesIn p rd fuel f = true) :
    decide p rd fuel f = .doesNotHold := by
  unfold decide
  split
  · exact absurd (Local.answer_sound (by assumption)) (Apart.refutesIn_sound h)
  · rfl
  · rw [ite_eq_left h]

/-- Where no test refutes, `decide` is what it was without them. -/
theorem decide_of_not_refutes (h : Apart.refutesIn p rd fuel f = false) :
    decide p rd fuel f = decideWithout p rd fuel f := by
  simp only [decide, decideWithout, h, Bool.false_eq_true, ite_false]

/-- **For every judgment that is not one of verifier-assignable-to, `decide` is what it was
without the tests**, for every program, reading and fuel. -/
theorem decide_other (h : ∀ t u, f ≠ .ver t u) :
    decide p rd fuel f = decideWithout p rd fuel f :=
  decide_of_not_refutes (Apart.refutesIn_other h)

theorem decideWithout_holds (h : decideWithout p rd fuel f = .holds) : Holds p rd f := by
  unfold decideWithout at h
  split at h
  · exact Local.answer_sound (by assumption)
  · cases h
  · split at h
    · exact Universe.judge_sound (by assumption)
    · split at h <;> cases h
    · cases h
    · cases h

/-- **All that the tests change is `undecided`, and they change it to `doesNotHold` only**, for
every program, reading, fuel and judgment. -/
theorem decide_or : decide p rd fuel f = decideWithout p rd fuel f ∨
    decideWithout p rd fuel f = .undecided ∧ decide p rd fuel f = .doesNotHold := by
  cases h : Apart.refutesIn p rd fuel f with
  | false => exact .inl (decide_of_not_refutes h)
  | true =>
    have no := decide_of_refutes h
    cases e : decideWithout p rd fuel f with
    | holds => exact absurd (decideWithout_holds e) (Apart.refutesIn_sound h)
    | doesNotHold => exact .inl no
    | undecided => exact .inr ⟨rfl, no⟩

end

/-! ## The relations as the rules use them -/

/-- Compatible-with on signature types (§I.8.7.1), under the working choices. -/
def compatible (p : Program) (fuel : Nat) (t u : Ty) : Outcome :=
  decide p Reading.working fuel (.sig t u)

/-- Compatible-with on location types (§I.8.7.2), under the working choices. -/
def location (p : Program) (fuel : Nat) (t u : Ty) : Outcome :=
  decide p Reading.working fuel (.loc t u)

/-- Assignable-to (§I.8.7.3), under the working choices. -/
def assignable (p : Program) (fuel : Nat) (t u : Ty) : Outcome :=
  decide p Reading.working fuel (.assign t u)

/-- Verifier-assignable-to (§III.1.8.1.2.3) under a reading: the rules applied to the
verification types of the two types. -/
def verifierIn (p : Program) (rd : Reading) (fuel : Nat) (q r : Ty) : Outcome :=
  decide p rd fuel (.ver (verificationIn rd q) (verificationIn rd r))

/-- Verifier-assignable-to under the working choices. -/
def verifier (p : Program) (fuel : Nat) (q r : Ty) : Outcome :=
  verifierIn p Reading.working fuel q r

section
variable {p : Program} {rd : Reading} {fuel : Nat} {t u : Ty}

theorem compatible_holds (h : compatible p fuel t u = .holds) : Compatible p t u :=
  decide_holds h
theorem compatible_doesNotHold (h : compatible p fuel t u = .doesNotHold) :
    ¬ Compatible p t u :=
  decide_doesNotHold h

theorem location_holds (h : location p fuel t u = .holds) : Location p t u :=
  decide_holds h
theorem location_doesNotHold (h : location p fuel t u = .doesNotHold) : ¬ Location p t u :=
  decide_doesNotHold h

theorem assignable_holds (h : assignable p fuel t u = .holds) : Assignable p t u :=
  decide_holds h
theorem assignable_doesNotHold (h : assignable p fuel t u = .doesNotHold) :
    ¬ Assignable p t u :=
  decide_doesNotHold h

theorem verifierIn_holds (h : verifierIn p rd fuel t u = .holds) : VerifierIn p rd t u :=
  decide_holds h
theorem verifierIn_doesNotHold (h : verifierIn p rd fuel t u = .doesNotHold) :
    ¬ VerifierIn p rd t u :=
  decide_doesNotHold h

theorem verifier_holds (h : verifier p fuel t u = .holds) : Verifier p t u :=
  decide_holds h
theorem verifier_doesNotHold (h : verifier p fuel t u = .doesNotHold) : ¬ Verifier p t u :=
  decide_doesNotHold h

end

/-! ## Examples: where the two procedures differ

Lean's kernel checks most of them by evaluation. `ladder_judge` is proved by induction, and
the example after it and `ladder_not_adequate` are proved from theorems. An example shows
what the procedures compute, not that the relations read the standard correctly. -/

namespace Examples

private def i32 : Ty := .integer .w32 false
private def i64 : Ty := .integer .w64 false
private def cls (n : Nat) : Ty := .named .classType n .nil

/-! ### A chain of base classes longer than the depth of the search from the goal -/

/-- Classes 10 to 28, each extending the next; class 28 extends System.Object (0). The chain
is finite, has no cycle and ends at System.Object. -/
def ladder : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ :=
    if n = 0 then none else if 10 ≤ n ∧ n < 28 then some (cls (n + 1)) else some (cls 0)
  implementsAt _ := []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []

-- From class 11 System.Object is 18 steps away, and the search from the goal finds it.
example : Local.test ladder .working (.sig (cls 11) (cls 0)) = true := by decide
-- From class 10 it is 19 steps away, one more than the depth of that search.
example : Local.budget (.sig (cls 10) (cls 0)) = 18 := by decide
example : Local.test ladder .working (.sig (cls 10) (cls 0)) = false := by decide
example : Local.answer ladder .working (.sig (cls 10) (cls 0)) = none := by decide
/-- The universe of that judgment: its types, and the other classes of the chain. -/
def ladderUniverse : List Ty :=
  cls 10 :: cls 0 :: (List.range 18).map fun i => cls (i + 11)

example : Universe.universeOf ladder .working 21 (.sig (cls 10) (cls 0)) = some ladderUniverse := by
  decide

/-- One goal of the search is found, if one of its instances is. -/
private theorem found {n : Nat} {path : List Universe.Goal} {g : Universe.Goal}
    {inst : List Universe.Goal} (hg : g ∉ path)
    (hi : inst ∈ Universe.instances ladder .working ladderUniverse g)
    (h : ∀ x ∈ inst, Universe.search (Universe.instances ladder .working ladderUniverse) n
      (g :: path) x = .yes) :
    Universe.search (Universe.instances ladder .working ladderUniverse) (n + 1) path g = .yes := by
  simp only [Universe.search, hg, ite_false]
  exact Universe.anyTri_yes.2 ⟨inst, hi, Universe.allTri_yes.2 h⟩

/-- Rule 3 of compatible-with needs no goal. -/
private theorem parentInst {t u : Ty} (hr : reference t = true)
    (hb : directBase ladder t = some u) :
    [] ∈ Universe.instances ladder .working ladderUniverse (.step (.sig t u)) := by
  simp [Universe.instances, Universe.stepInst, hr, hb]

/-- The search climbs the chain from class `28 - k`, whatever classes below it are being
sought further up the branch. -/
private theorem climbs : ∀ (k n : Nat) (path : List Universe.Goal), k ≤ 18 → k + 2 ≤ n →
    (∀ g ∈ path, ∃ j, j < 28 - k ∧ g = .fact (.sig (cls j) (cls 0))) →
    Universe.search (Universe.instances ladder .working ladderUniverse) n path
      (.fact (.sig (cls (28 - k)) (cls 0))) = .yes := by
  intro k
  induction k with
  | zero =>
    intro n path _ hn hp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    refine found (inst := [.step (.sig (cls 28) (cls 0))]) (fun h => ?_)
      (by simp [Universe.instances]) fun x hx => ?_
    · obtain ⟨j, hj, e⟩ := hp _ h
      simp [cls] at e; omega
    · obtain rfl := List.mem_singleton.1 hx
      refine found (inst := []) (fun h => ?_) (parentInst rfl rfl) (by simp)
      rcases List.mem_cons.1 h with e | h
      · cases e
      · obtain ⟨j, _, e⟩ := hp _ h; cases e
  | succ k ih =>
    intro n path hk hn hp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    have next : 28 - (k + 1) + 1 = 28 - k := by omega
    have base : directBase ladder (cls (28 - (k + 1))) = some (cls (28 - k)) := by
      have h0 : ¬ 28 - (k + 1) = 0 := by omega
      have h1 : 10 ≤ 28 - (k + 1) ∧ 28 - (k + 1) < 28 := by omega
      simp only [directBase, ladder, cls, h0, h1, and_self, ite_true, ite_false, next]
    have mem : cls (28 - k) ∈ ladderUniverse := by
      simp only [ladderUniverse, List.mem_cons, List.mem_map, List.mem_range]
      exact .inr (.inr ⟨17 - k, by omega, by congr 1; omega⟩)
    refine found (inst := [.step (.sig (cls (28 - (k + 1))) (cls (28 - k))),
        .fact (.sig (cls (28 - k)) (cls 0))]) (fun h => ?_)
      (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, mem, rfl⟩)) fun x hx => ?_
    · obtain ⟨j, hj, e⟩ := hp _ h
      simp [cls] at e; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine found (inst := []) (fun h => ?_) (parentInst rfl base) (by simp)
        rcases List.mem_cons.1 h with e | h
        · cases e
        · obtain ⟨j, _, e⟩ := hp _ h; cases e
      · refine ih (m + 1) _ (by omega) (by omega) fun g hg => ?_
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨_, by omega, rfl⟩
        · obtain ⟨j, hj, e⟩ := hp _ hg
          exact ⟨j, by omega, e⟩

/-- The search of a universe finds it, with fuel 21. This is proved, not evaluated: Lean's
evaluation of the search in a universe of twenty types goes past its default limit on the
depth of recursion. -/
theorem ladder_judge : Universe.judge ladder .working 21 (.sig (cls 10) (cls 0)) = .holds := by
  have hu : Universe.universeOf ladder .working 21 (.sig (cls 10) (cls 0))
      = some ladderUniverse := by decide
  have hs := climbs 18 21 [] (by omega) (by omega) (by simp)
  simp only [Universe.judge, hu, Universe.judgeIn]
  rw [show cls 10 = cls (28 - 18) from rfl, hs]
  rfl

example : decide ladder .working 21 (.sig (cls 10) (cls 0)) = .holds :=
  decide_of_judge ladder_judge

/-- So the answers of the search from the goal do not compose in this program, although its
chain of base classes is finite and has no cycle. -/
theorem ladder_not_adequate : ¬ Local.Adequate ladder .working := fun ok =>
  absurd (Local.complete ok (Universe.judge_sound ladder_judge)) (by decide)

/-! ### A vector, `IList<T>`, and an interface that `IList<T>` requires -/

/-- `IList<T>` (4), invariant, requires `IEnumerable<T>` (13), covariant. -/
def lists : Program := { bare with
  implementsAt := fun t => match t with
    | .named .iface 4 a => [.named .iface 13 a]
    | _ => []
  variance := fun n => if n = 4 then [.invariant] else if n = 13 then [.covariant] else [] }

private def list (t : Ty) : Ty := .named .iface 4 (.cons t .nil)
private def enumerable (t : Ty) : Ty := .named .iface 13 (.cons t .nil)

-- `int32[]` reaches `IEnumerable<int32>` through `IList<int32>`, by rules 7 and 4 of
-- compatible-with. The search from the goal does not try `IList<int32>` unless it is given.
example : Local.test lists .working (.sig (.array .vector i32) (enumerable i32)) = false := by
  decide
example : Local.answer lists .working (.sig (.array .vector i32) (enumerable i32)) = none := by
  decide
example : Local.run lists .working [list i32] 6 (.sig (.array .vector i32) (enumerable i32))
    = true := by decide
example : Universe.judge lists .working 8 (.sig (.array .vector i32) (enumerable i32))
    = .holds := by decide

/-! ### An intermediate type of assignable-to -/

-- In a program in which every class extends int32, a class is assignable-to unsigned int32
-- through int32. `Program` allows it; a valid program does not declare it, since value types
-- are sealed (§II.10.1.4).
private def oddBase : Program := { bare with extendsAt := fun _ _ => some i32 }
example : Local.test oddBase .working (.assign (cls 5) (.integer .w32 true)) = false := by decide
example : Universe.judge oddBase .working 10 (.assign (cls 5) (.integer .w32 true)) = .holds := by
  decide

/-! ### A universe that does not close -/

-- The search of a universe gives up at every fuel (`Universe.Endless.judge_never_holds`), on
-- a judgment that one rule proves. The search from the goal answers.
example : Universe.judge Universe.Endless.program .working 20 Universe.Endless.judgment
    = .noUniverse := by decide
example : Local.answer Universe.Endless.program .working Universe.Endless.judgment
    = some true := by decide
-- The same for a pointer judgment.
example : Universe.judge Universe.Endless.program .working 20
    (.pointer (.byref (cls 10)) (.byref (cls 10))) = .noUniverse := by decide
example : Local.answer Universe.Endless.program .working
    (.pointer (.byref (cls 10)) (.byref (cls 10))) = some true := by decide

/-! ### The counterexamples of each procedure, given to the other -/

example : Local.test Universe.Exotic.program .working Universe.Exotic.judgment = false := by
  decide
example : Local.answer Universe.Exotic.program .working Universe.Exotic.judgment = none := by
  decide
example : Local.test Universe.Invalid.program .working Universe.Invalid.judgment = false := by
  decide
example : Local.answer Universe.Invalid.program .working Universe.Invalid.judgment = none := by
  decide

private def miss : Fact := .sig (Local.Miss.inst 1) Local.Miss.target
-- The universe has four types. The one that is needed is not among them.
example : (Universe.universeOf Local.Miss.prog .working 10 miss).map
    (fun l => (l.length, l.contains (Local.Miss.inst 0))) = some (4, false) := by decide
example : Universe.judge Local.Miss.prog .working 20 miss = .noDerivation := by decide

private def deep : Program := Local.Chain.prog (fun i => i == 18)
example : Universe.judge deep .working 20 (.sig (Local.Chain.node 0) Local.Chain.goal)
    = .noUniverse := by decide

/-! ### Judgments that do not hold -/

-- int32 and int64: the search of a universe finds no derivation, and the check that the
-- universe suffices succeeds. The finite check of the other covers named types only.
example : Universe.judge bare .working 10 (.sig i32 i64) = .noDerivation := by decide
example : flatChecked bare .working 10 (.sig i32 i64) = true := by decide
example : Local.answer bare .working (.sig i32 i64) = none := by decide
-- A generic class: the finite check covers it, and `Universe.Flat` does not.
private def generic : Ty := .named .classType 5 (.cons i32 .nil)
example : Local.answer bare .working (.sig generic (cls 6)) = some false := by decide
example : Universe.flat generic = false := by decide
-- A raw judgment of verifier-assignable-to between named types.
example : Local.answer Siblings.program .working (.ver Siblings.left Siblings.right)
    = some false := by decide

/-! ### A judgment on types that are not verification types -/

private def byteConstraint : Program :=
  { bare with constraints := fun _ => [.integer .w8 false] }
example : Universe.judge byteConstraint .working 10 (.ver (.boxed (.param 0)) .boolean)
    = .holds := by decide

/-! ### Each answer of `decide` -/

-- `holds`, from the search from the goal and from the search of a universe.
example : decide Universe.Endless.program .working 0 Universe.Endless.judgment = .holds := by
  decide
example : decide lists .working 8 (.sig (.array .vector i32) (enumerable i32)) = .holds := by
  decide
-- `doesNotHold`, from the search from the goal, and from the search of a universe that is
-- checked to suffice, for each of the three relations the check covers.
example : verifier Siblings.program 0 Siblings.left Siblings.right = .doesNotHold := by decide
example : compatible bare 10 i32 i64 = .doesNotHold := by decide
example : location bare 10 i32 i64 = .doesNotHold := by decide
example : assignable bare 10 i32 i64 = .doesNotHold := by decide
-- `undecided`, for a judgment that holds (`Local.Miss.incomplete`): `noDerivation` is not
-- taken as "no", since the check fails.
example : flatChecked Local.Miss.prog .working 20 miss = false := by decide
example : decide Local.Miss.prog .working 20 miss = .undecided := by decide
-- `undecided`, for a judgment that does not hold, for want of fuel: with fuel 10 the answer
-- is `doesNotHold`, above.
example : compatible bare 0 i32 i64 = .undecided := by decide
example : location bare 0 i32 i64 = .undecided := by decide
example : assignable bare 0 i32 i64 = .undecided := by decide
-- `doesNotHold` for verifier-assignable-to, from a test. The two searches leave the pair
-- `undecided`: the search of a universe answers `noDerivation`, and the check that the universe
-- suffices does not cover this relation. The first test needs no fuel.
example : Universe.verifierQ bare 10 i32 i64 = .noDerivation := by decide
example : decideWithout bare .working 10 (.ver i32 i64) = .undecided := by decide
example : verifier bare 10 i32 i64 = .doesNotHold := by decide
example : verifier bare 0 i32 i64 = .doesNotHold := by decide
-- `undecided` for verifier-assignable-to, where the search of a universe answers `noDerivation`
-- and no test applies: two instances of an interface whose parameter is covariant.
example : Universe.verifierQ lists 14 (enumerable i32) (enumerable i64) = .noDerivation := by
  decide
example : verifier lists 14 (enumerable i32) (enumerable i64) = .undecided := by decide

/-! ### Which test is asked under which reading -/

-- The test for a numeric type, and that for a class, are asked under every reading. That for a
-- managed pointer is asked under the working reading only: under another, the pair is
-- `undecided`.
example : verifierIn bare .vectorsInRule6 6 i32 i64 = .doesNotHold := by decide
example : verifierIn bare .vectorsInRule6 6 (cls 5) .null = .doesNotHold := by decide
example : verifier bare 6 (cls 5) .null = .doesNotHold := by decide
example : verifier bare 6 (.byref i32) (.byref i64) = .doesNotHold := by decide
example : verifierIn bare .vectorsInRule6 6 (.byref i32) (.byref i64) = .undecided := by decide

end Examples

/-! ## Sources -/

/-- The rules that both searches apply. -/
def ruleSources : List Place :=
  [ .standard .I [8, 7, 1] "rules 1-9 and the definitions after them"
  , .standard .I [8, 7, 2] "rules 1-2"
  , .standard .I [8, 7, 3] "rules 1-5"
  , .standard .III [1, 8, 1, 2, 3] "rules 1-9" ]

/-- The three rules whose intermediate type the text does not bound. -/
def transitivitySources : List Place :=
  [ .standard .I [8, 7, 1] "rule 2"
  , .standard .I [8, 7, 3] "rule 2"
  , .standard .III [1, 8, 1, 2, 3] "rule 2" ]

/-- What the two procedures, the combined answer and their conditions rest on: the rules
that the searches apply. The tests that the combined answer asks as well have a record of their
own, in `Codicil/Types/Decide/Apart.lean`. No condition is asked by the standard, and each record of one says
so. That each heading of the augments document which amends a section cited here has been
looked at is recorded in `Codicil/Registry.lean`. -/
def decideStated : List (Stated FindingId) :=
  [ { declarations := [ "Codicil.Types.Decide.decide", "Codicil.Types.Decide.Outcome", "Codicil.Types.Decide.decide_holds", "Codicil.Types.Decide.decide_doesNotHold", "Codicil.Types.Decide.decide_of_answer", "Codicil.Types.Decide.decide_of_judge", "Codicil.Types.Decide.decide_of_answer_false", "Codicil.Types.Decide.decide_complete_of_adequate", "Codicil.Types.Decide.decide_complete_of_universe", "Codicil.Types.Decide.decide_other", "Codicil.Types.Decide.decide_or", "Codicil.Types.Decide.decideWithout", "Codicil.Types.Decide.compatible", "Codicil.Types.Decide.location", "Codicil.Types.Decide.assignable", "Codicil.Types.Decide.verifierIn", "Codicil.Types.Decide.verifier", "Codicil.Types.Decide.flatChecked", "Codicil.Types.Decide.not_holds_of_flatChecked" ]
      defines := "the combined answer to whether a judgment of the relations holds: holds, does not hold, or undecided. It asks the two procedures below. For verifier-assignable-to it also asks, between the two, three tests that were added after the two drafts were joined and that show that a judgment does not hold; they have a record of their own. Its answers are proved from the theorems of the procedures and of the tests"
      cites := ruleSources
      authorship := .joined
      findings := [ .leastRelation ]
      leftOut := some "It does not decide every judgment. The answer undecided says nothing about the judgment, which may hold." }
  , { declarations := [ "Codicil.Types.Decide.Universe.judge", "Codicil.Types.Decide.Universe.Answer", "Codicil.Types.Decide.Universe.judgeIn", "Codicil.Types.Decide.Universe.universeOf", "Codicil.Types.Decide.Universe.stepInst", "Codicil.Types.Decide.Universe.chainInst", "Codicil.Types.Decide.Universe.HoldsIn", "Codicil.Types.Decide.Universe.judge_sound", "Codicil.Types.Decide.Universe.judge_noDerivation", "Codicil.Types.Decide.Universe.judge_complete", "Codicil.Types.Decide.Universe.judge_noDerivation_iff", "Codicil.Types.Decide.Universe.judge_not_complete" ]
      defines := "the procedure that searches for a derivation whose intermediate types lie in a finite list of types computed from the judgment. It is one author's draft; the other author drafted the search from the goal"
      cites := ruleSources
      authorship := .oneDraft
      findings := [ .leastRelation ]
      leftOut := some "It is not complete for every program. Its answer noDerivation says that no derivation has its intermediate types in the computed list, not that the judgment does not hold." }
  , { declarations := [ "Codicil.Types.Decide.Local.answer", "Codicil.Types.Decide.Local.answer_sound", "Codicil.Types.Decide.Local.answer_false", "Codicil.Types.Decide.Local.answer_complete" ]
      defines := "the search from the goal with three answers: yes and no, each right for every program, and none, which leaves the judgment open. It is one author's draft; the other author drafted the search of a computed list"
      cites := ruleSources
      authorship := .oneDraft
      findings := [ .leastRelation ]
      leftOut := some "It does not decide every judgment: it answers none where the search fails and its finite negative check does not apply." }
  , { declarations := [ "Codicil.Types.Decide.Local.test", "Codicil.Types.Decide.Local.run", "Codicil.Types.Decide.Local.plans", "Codicil.Types.Decide.Local.bridges", "Codicil.Types.Decide.Local.budget", "Codicil.Types.Decide.Local.run_sound", "Codicil.Types.Decide.Local.sound", "Codicil.Types.Decide.Local.eventual", "Codicil.Types.Decide.Local.complete", "Codicil.Types.Decide.Local.adequate_iff", "Codicil.Types.Decide.Local.Miss.incomplete_each", "Codicil.Types.Decide.Local.Chain.depthMiss" ]
      defines := "the search from the goal, to a depth computed from the judgment, that answers true or false"
      cites := ruleSources
      authorship := .oneDraft
      findings := [ .leastRelation ]
      leftOut := some "It is not complete for every program. A bare false reports an exhausted search and can miss a true judgment." }
  , { declarations := [ "Codicil.Types.Decide.Universe.UniverseCloses", "Codicil.Types.Decide.Universe.universeCloses", "Codicil.Types.Decide.Universe.universeCloses_sound" ]
      defines := "a condition on a judgment, for the search of a universe: the computation of the list of types from it reaches a fixed point at some fuel. The standard does not ask it; the passages that come nearest are quoted in Universe.conditionSources"
      cites := transitivitySources
      authorship := .oneDraft
      findings := [ .leastRelation ] }
  , { declarations := [ "Codicil.Types.Decide.Universe.Suffices" ]
      defines := "a condition on a judgment, for the search of a universe: if it holds, some derivation of it has its intermediate types in the computed list. The standard does not ask it"
      cites := transitivitySources
      authorship := .oneDraft
      findings := [ .leastRelation ] }
  , { declarations := [ "Codicil.Types.Decide.Universe.GoalsClose", "Codicil.Types.Decide.Universe.goalsOf" ]
      defines := "a condition on a judgment, for the search of a universe: the goals the search can reach are finitely many. The standard does not ask it"
      cites := transitivitySources
      authorship := .oneDraft
      findings := [ .leastRelation ] }
  , { declarations := [ "Codicil.Types.Decide.Universe.UpsFlat", "Codicil.Types.Decide.Universe.upsFlat", "Codicil.Types.Decide.Universe.upsFlat_sound", "Codicil.Types.Decide.Universe.Flat", "Codicil.Types.Decide.Universe.flat", "Codicil.Types.Decide.Universe.flat_iff", "Codicil.Types.Decide.Universe.flat_sig_suffices", "Codicil.Types.Decide.Universe.flat_loc_suffices", "Codicil.Types.Decide.Universe.flat_assign_suffices" ]
      defines := "a condition that can be checked by evaluation and that implies Suffices, for compatible-with, compatible-with on location types and assignable-to: the first type is flat (not an array or a method signature type, and without generic arguments), and the base classes and interfaces of the flat types of the computed list are non-generic. The standard does not ask it"
      cites :=
        [ .standard .I [8, 7, 1] "rules 1-9 and the definitions after them"
        , .standard .I [8, 7, 2] "rules 1-2"
        , .standard .I [8, 7, 3] "rules 1-5" ]
      authorship := .oneDraft
      findings := [ .leastRelation ] }
  , { declarations := [ "Codicil.Types.Decide.Local.Adequate", "Codicil.Types.Decide.Local.ComposesAt", "Codicil.Types.Decide.Local.composes", "Codicil.Types.Decide.Local.composes_iff" ]
      defines := "a condition on a program and a reading, for the search from the goal: its answers compose as the three rules of transitivity ask. It can be checked at one triple of types, not at all of them. The standard does not ask it"
      cites := transitivitySources
      authorship := .oneDraft
      findings := [ .leastRelation ] }
  , { declarations := [ "Codicil.Types.Decide.Local.conclusive", "Codicil.Types.Decide.Local.ruledOut", "Codicil.Types.Decide.Local.covered", "Codicil.Types.Decide.Local.Separates", "Codicil.Types.Decide.Local.separates", "Codicil.Types.Decide.Local.separates_iff", "Codicil.Types.Decide.Local.separated", "Codicil.Types.Decide.Local.local_iff" ]
      defines := "a condition on one judgment that can be checked by evaluation, under which the search from the goal is right both ways. The standard does not ask it"
      cites := ruleSources
      authorship := .oneDraft
      findings := [ .leastRelation ] } ]

/-- Every record names a declaration and cites at least one place. -/
theorem decideStated_sourced : Stated.allSourced decideStated = true := by decide

end Codicil.Types.Decide
