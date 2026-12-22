import Codicil.Types.Decide.Universe.Conditions

/-!
# How far the search of a universe agrees with `Holds`

Drafted by author 1.

Every law here is about `judge` and `judgeIn` (`Universe/Decide.lean`) and `Holds` as
`Codicil/Types/Relations.lean` gives it, under any reading unless a law names one.

## The procedure with a universe given (`judgeIn`)

* Soundness, a theorem for every program and reading: `judgeIn_sound`.
* The answer `noDerivation` is right about the universe, a theorem for every program and
  reading: `judgeIn_noDerivation`.
* Completeness relative to the universe, a theorem for every program and reading: a
  judgment that has a derivation with its intermediate types in `U` is answered `holds`
  with enough fuel, and with any more (`judgeIn_complete`).
* The relations are semi-decidable, a theorem for every program and reading: a judgment
  holds exactly when, for some universe and some fuel, `judgeIn` answers `holds`
  (`holds_iff_judgeIn`).

## The procedure (`judge`)

1. Soundness: a theorem, for every program, reading, fuel and judgment (`judge_sound`).
2. Completeness: refuted, by three proved counterexamples
   (`Universe/Counterexamples.lean`): a program whose chain of base classes does not end,
   for which `judge` gives no answer at any fuel (`Endless.judge_never_holds`), and two
   programs whose universe closes but leaves out the one intermediate type a derivation
   needs, for which `judge` answers `noDerivation` (`Exotic.judge_never_holds`,
   `Invalid.judge_never_holds`). Under the conditions of `Universe/Conditions.lean` it is a
   theorem (`judge_complete`), and so is the rightness of `noDerivation`
   (`judge_noDerivation_iff`); `Universe/Fragment.lean` gives a checkable condition that
   implies one of those conditions, `Suffices`, for three relations; `GoalsClose` remains a
   hypothesis there.

## The five relations

`compatibleQ`, `locationQ`, `assignableQ`, `verifierInQ` and `verifierQ`, each with the
same laws, derived from those of `judge`.
-/

namespace Codicil.Types.Decide.Universe

open Codicil Codicil.Types

section
variable {p : Program} {rd : Reading}

/-! ## The procedure with a universe given -/

theorem Answer.ofTri_holds {t : Tri} : Answer.ofTri t = .holds ↔ t = .yes := by
  cases t <;> simp [Answer.ofTri]

theorem Answer.ofTri_noDerivation {t : Tri} : Answer.ofTri t = .noDerivation ↔ t = .no := by
  cases t <;> simp [Answer.ofTri]

/-- Soundness of the search with a given universe. -/
theorem judgeIn_sound {U : List Ty} {n : Nat} {f : Fact} (h : judgeIn p rd U n f = .holds) :
    Holds p rd f :=
  HoldsIn.sound (search_yes (Answer.ofTri_holds.1 h))

/-- `noDerivation` is right: no derivation has its intermediate types in the universe. -/
theorem judgeIn_noDerivation {U : List Ty} {n : Nat} {f : Fact}
    (h : judgeIn p rd U n f = .noDerivation) : ¬ HoldsIn p rd U f :=
  search_no_not_derives (Answer.ofTri_noDerivation.1 h)

/-- Completeness relative to the universe. -/
theorem judgeIn_complete {U : List Ty} {f : Fact} (h : HoldsIn p rd U f) :
    ∃ n, ∀ m, n ≤ m → judgeIn p rd U m f = .holds := by
  obtain ⟨n, hn⟩ := derives_search h
  exact ⟨n, fun m hm => by simp [judgeIn, hn m hm, Answer.ofTri]⟩

/-- `judgeIn` decides `HoldsIn`, given fuel enough. -/
theorem holdsIn_iff_judgeIn {U : List Ty} {f : Fact} :
    HoldsIn p rd U f ↔ ∃ n, judgeIn p rd U n f = .holds :=
  ⟨fun h => let ⟨n, hn⟩ := judgeIn_complete h; ⟨n, hn n (Nat.le_refl n)⟩,
   fun ⟨_, h⟩ => search_yes (Answer.ofTri_holds.1 h)⟩

/-- A judgment holds exactly when it has a derivation in some finite universe. -/
theorem holds_iff_holdsIn {f : Fact} : Holds p rd f ↔ ∃ U, HoldsIn p rd U f :=
  ⟨holds_derives, fun ⟨_, h⟩ => h.sound⟩

/-- The relations are semi-decidable: a judgment holds exactly when, for some universe
and some fuel, the search finds it. -/
theorem holds_iff_judgeIn {f : Fact} :
    Holds p rd f ↔ ∃ U n, judgeIn p rd U n f = .holds := by
  rw [holds_iff_holdsIn]
  exact ⟨fun ⟨U, h⟩ => ⟨U, holdsIn_iff_judgeIn.1 h⟩,
    fun ⟨U, h⟩ => ⟨U, holdsIn_iff_judgeIn.2 h⟩⟩

/-- `judgeIn` never answers `noUniverse`. -/
theorem judgeIn_ne_noUniverse {U : List Ty} {n : Nat} {f : Fact} :
    judgeIn p rd U n f ≠ .noUniverse := by
  simp only [judgeIn]; cases search (instances p rd U) n [] (.fact f) <;> simp [Answer.ofTri]

/-! ## The procedure -/

theorem judge_eq {n : Nat} {f : Fact} {a : Answer} (h : judge p rd n f = a) (ha : a ≠ .noUniverse) :
    ∃ U, universeOf p rd n f = some U ∧ judgeIn p rd U n f = a := by
  simp only [judge] at h
  split at h
  · exact absurd h.symm ha
  · exact ⟨_, by assumption, h⟩

/-- **Soundness.** Whenever the procedure answers that a judgment holds,
it holds: for every program, every reading and every fuel. -/
theorem judge_sound {n : Nat} {f : Fact} (h : judge p rd n f = .holds) : Holds p rd f := by
  obtain ⟨U, -, h⟩ := judge_eq h (by simp)
  exact judgeIn_sound h

/-- What `noDerivation` means, for every program and reading: no derivation has its
intermediate types in the universe the procedure computed. -/
theorem judge_noDerivation {n : Nat} {f : Fact} (h : judge p rd n f = .noDerivation) :
    ∃ U, universeOf p rd n f = some U ∧ ¬ HoldsIn p rd U f := by
  obtain ⟨U, hu, h⟩ := judge_eq h (by simp)
  exact ⟨U, hu, judgeIn_noDerivation h⟩

/-- **Completeness, under conditions.** If the universe
of the judgment closes and suffices, a judgment that holds is answered `holds`, with
enough fuel and with any more. -/
theorem judge_complete {f : Fact} (closes : UniverseCloses p rd f) (suff : Suffices p rd f)
    (h : Holds p rd f) : ∃ n, ∀ m, n ≤ m → judge p rd m f = .holds := by
  obtain ⟨n0, U, hu⟩ := closes
  obtain ⟨n1, hn1⟩ := judgeIn_complete (suff n0 U hu h)
  refine ⟨max n0 n1, fun m hm => ?_⟩
  have hu' := universeOf_mono hu (show n0 ≤ m by omega)
  simp only [judge, hu']
  exact hn1 m (by omega)

/-- Under the condition `Suffices`, `noDerivation` means that the judgment does not
hold. -/
theorem judge_noDerivation_not {n : Nat} {f : Fact} (suff : Suffices p rd f)
    (h : judge p rd n f = .noDerivation) : ¬ Holds p rd f := by
  obtain ⟨U, hu, hn⟩ := judge_noDerivation h
  exact fun hh => hn (suff n U hu hh)

/-- Under the three conditions the procedure decides the judgment: with enough
fuel it answers `holds` or `noDerivation`, and `holds` exactly when the judgment
holds. -/
theorem judge_noDerivation_iff {f : Fact} (closes : UniverseCloses p rd f)
    (suff : Suffices p rd f) (goals : GoalsClose p rd f) :
    ∃ n, (judge p rd n f = .holds ∨ judge p rd n f = .noDerivation) ∧
      (judge p rd n f = .holds ↔ Holds p rd f) := by
  obtain ⟨n0, U, hu⟩ := closes
  obtain ⟨k, G, hG⟩ := goals n0 U hu
  obtain ⟨m, hm⟩ : ∃ m, m = max n0 (G.length + 1) := ⟨_, rfl⟩
  have hu' := universeOf_mono hu (show n0 ≤ m by omega)
  have hfuel : judgeIn p rd U m f ≠ .outOfFuel := judgeIn_more_fuel hG (by omega)
  have hans : judge p rd m f = judgeIn p rd U m f := by simp only [judge, hu']
  refine ⟨m, ?_, ?_⟩
  · rw [hans]
    cases e : judgeIn p rd U m f
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd e hfuel
    · exact absurd e judgeIn_ne_noUniverse
  · rw [hans]
    constructor
    · exact judgeIn_sound
    · intro hh
      cases e : judgeIn p rd U m f
      · rfl
      · exact absurd (suff n0 U hu hh) (judgeIn_noDerivation e)
      · exact absurd e hfuel
      · exact absurd e judgeIn_ne_noUniverse

end

/-! ## The five relations -/

/-- Compatible-with on signature types (§I.8.7.1), under the working choices. -/
def compatibleQ (p : Program) (fuel : Nat) (t u : Ty) : Answer :=
  judge p Reading.working fuel (.sig t u)

/-- Compatible-with on location types (§I.8.7.2), under the working choices. -/
def locationQ (p : Program) (fuel : Nat) (t u : Ty) : Answer :=
  judge p Reading.working fuel (.loc t u)

/-- Assignable-to (§I.8.7.3), under the working choices. -/
def assignableQ (p : Program) (fuel : Nat) (t u : Ty) : Answer :=
  judge p Reading.working fuel (.assign t u)

/-- Verifier-assignable-to (§III.1.8.1.2.3) under a reading: the rules applied to the
verification types of the two types. -/
def verifierInQ (p : Program) (rd : Reading) (fuel : Nat) (q r : Ty) : Answer :=
  judge p rd fuel (.ver (verificationIn rd q) (verificationIn rd r))

/-- Verifier-assignable-to under the working choices. -/
def verifierQ (p : Program) (fuel : Nat) (q r : Ty) : Answer :=
  verifierInQ p Reading.working fuel q r

/-- The four laws of one relation, given by the judgment it asks about. -/
structure Agrees (p : Program) (rd : Reading) (R : Prop) (f : Fact) (q : Nat → Answer) : Prop where
  /-- `holds` is right. -/
  sound : ∀ n, q n = .holds → R
  /-- `noDerivation` is right about the universe the procedure computed. -/
  noDerivation : ∀ n, q n = .noDerivation → ∃ U, universeOf p rd n f = some U ∧ ¬ HoldsIn p rd U f
  /-- If the universe closes and suffices, a relation that holds is answered `holds`. -/
  complete : UniverseCloses p rd f → Suffices p rd f → R → ∃ n, ∀ m, n ≤ m → q m = .holds
  /-- Under the condition `Suffices`, `noDerivation` means the relation does not hold. -/
  exact : Suffices p rd f → ∀ n, q n = .noDerivation → ¬ R

theorem agrees_of {p : Program} {rd : Reading} {f : Fact} :
    Agrees p rd (Holds p rd f) f (fun n => judge p rd n f) :=
  ⟨fun _ h => judge_sound h, fun _ h => judge_noDerivation h,
   fun c s h => judge_complete c s h, fun s _ h => judge_noDerivation_not s h⟩

theorem compatibleQ_agrees (p : Program) (t u : Ty) :
    Agrees p Reading.working (Compatible p t u) (.sig t u) (fun n => compatibleQ p n t u) :=
  agrees_of

theorem locationQ_agrees (p : Program) (t u : Ty) :
    Agrees p Reading.working (Location p t u) (.loc t u) (fun n => locationQ p n t u) :=
  agrees_of

theorem assignableQ_agrees (p : Program) (t u : Ty) :
    Agrees p Reading.working (Assignable p t u) (.assign t u) (fun n => assignableQ p n t u) :=
  agrees_of

theorem verifierInQ_agrees (p : Program) (rd : Reading) (q r : Ty) :
    Agrees p rd (VerifierIn p rd q r) (.ver (verificationIn rd q) (verificationIn rd r))
      (fun n => verifierInQ p rd n q r) :=
  agrees_of

theorem verifierQ_agrees (p : Program) (q r : Ty) :
    Agrees p Reading.working (Verifier p q r)
      (.ver (verificationIn Reading.working q) (verificationIn Reading.working r))
      (fun n => verifierQ p n q r) :=
  agrees_of

/-- The pointer judgments need no intermediate type: for them the condition `Suffices`
holds in every program, under every reading. -/
theorem pointer_suffices (p : Program) (rd : Reading) (t u : Ty) : Suffices p rd (.pointer t u) := by
  intro n U _ h
  cases h with
  | pointerEq e => exact D.byAxiom (by simp [stepInst, pointerInst, e])

end Codicil.Types.Decide.Universe
