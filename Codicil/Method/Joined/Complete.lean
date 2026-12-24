import Codicil.Method.Joined.Ends

/-!
# The solver is complete with enough fuel

`Codicil/Method/Joined.lean` proves that what the solver for a whole method keeps is a certificate, and
that its refusals mean `Rejected`. `Codicil/Method/Joined/Ends.lean` proves that following a method ends,
with a bound on the visits. This module puts them together: with more fuel than the bound, the solver finds
a certificate of every accepted method.

**It reads no passage of the standard.** It argues from the definitions and theorems of the library.

**What is proved**, for a method of real instructions, with more fuel than `bound x`:

* `accepted_solved`: for an accepted method the solver ends with frames kept, and they are a certificate.
* `solve_answers`: for every method, accepted or not, the answer is one of four. Operands name addresses
  below 0; or instructions break the conditions that read no frame; or following is stopped; or frames are
  kept. The solver is never out of fuel, and its checker never finds a fault in what following kept.
* `solve_kept_iff`: the solver keeps frames exactly when no operand names an address below 0, every
  instruction obeys the conditions that read no frame, and following in the solver's own order ends with
  those frames.

The same three are proved first for a method whose rules are supplied (`Codicil/Method/Whole.lean`), under
the conditions `Whole.Ending` and `Settles`.

**The conditions.** Each theorem for real instructions asks for two:

* `Whole.TestRight (setting x)`: the test for verifier-assignable-to, which the merge uses, is right for
  every two types.
* `Whole.ObjectBases x.method.program`: every type that a class or delegate is declared to extend has the
  kind of an object reference.

Both are used with a right test throughout. That the fuel does not run out uses `NoPointerBase` of the
program, which follows from `ObjectBases`. That the checker finds no fault uses `ObjectBases` itself,
through `settles`.

**What this does not say.**

* The completeness is for the judgment `Accepted`: no operand names an address below 0, every instruction
  obeys the conditions that read no frame, following ends in some order, and it is stopped in none. The
  last part, which depends on the order, is the working choice of finding F-328. Which judgment the standard asks for is question W of
  `docs/differences/method-flow.md`. In particular, nothing here says that the solver finds every
  certificate: a method can have one and be stopped (`Codicil/Method/Whole/Examples.lean`).
* The converse of `solve_accepts` fails. The solver follows one order. It can keep frames where another
  order is stopped, and then the method is not accepted. `Codicil/Method/Joined/Complete/Examples.lean`
  has such a method, of real instructions with the rules of the library, which meets both conditions.
* Nothing is claimed for a test that can be run. No such test in the library is proved right for every two
  types, so nothing here is claimed of a run of the command-line driver.
-/

namespace Codicil.Method.Whole

open Codicil Codicil.Types

/-! ## With rules that are supplied -/

section Complete

variable {X R : Type} [DecidableEq X] [DecidableEq R] {s : Setting X R} {U : List Ty}
  {fits : Nat → X → Prop} {κ : X → Nat} {M fuel : Nat}

/-- **With more fuel than the bound the solver gives one of three answers,** where the conditions under
which following ends hold, and arrivals settle: faults against the conditions that read no frame, a stop,
or frames kept. -/
theorem solve_answers (h : Ending s U fits κ M) (hs : Settles (steps s))
    (hn : s.given.code.starts.length * (highest s U M + 1) < fuel) :
    (∃ faults, solve s fuel = .lexical faults) ∨ (∃ st, solve s fuel = .checked (.stopped st)) ∨
      ∃ k, solve s fuel = .checked (.kept k) := by
  cases e : solve s fuel with
  | lexical faults => exact .inl ⟨faults, rfl⟩
  | checked a =>
    cases a with
    | kept k => exact .inr (.inr ⟨k, rfl⟩)
    | stopped st => exact .inr (.inl ⟨st, rfl⟩)
    | outOfFuel w => exact absurd e (solve_not_outOfFuel h hn w)
    | unsettled k faults =>
      unfold solve at e
      split at e
      · exact absurd (Solved.checked.inj e) (solveChecked_settled hs _ _ _)
      · cases e

/-- **The solver is complete for the accepted methods,** under the same conditions: with more fuel than the
bound it ends with frames kept, and they are a certificate. -/
theorem accepted_solved (h : Ending s U fits κ M) (hs : Settles (steps s)) (a : Accepted s)
    (hn : s.given.code.starts.length * (highest s U M + 1) < fuel) :
    ∃ k, solve s fuel = .checked (.kept k) ∧ Certified s k := by
  rcases solve_answers h hs hn with ⟨_, e⟩ | ⟨_, e⟩ | ⟨k, e⟩
  · exact absurd ⟨a, solve_lexical e⟩ (not_accepted_and_rejected s)
  · exact absurd ⟨a, solve_rejected e⟩ (not_accepted_and_rejected s)
  · exact ⟨k, e, solve_certified e⟩

/-- **When the solver keeps frames,** under the same conditions: exactly when every instruction obeys the
conditions that read no frame, and following in the solver's own order ends with those frames. -/
theorem solve_kept_iff (h : Ending s U fits κ M) (hs : Settles (steps s))
    (hn : s.given.code.starts.length * (highest s U M + 1) < fuel) (k : Kept (Frame Ty X)) :
    solve s fuel = .checked (.kept k) ↔ Lexical s.given ∧ RunsBy (steps s) inOrder (.kept k) := by
  constructor
  · intro e
    refine ⟨(solve_certified e).1, (solve_iff_runs _ (.kept k)).1 ⟨fuel, ?_⟩⟩
    unfold solve at e
    split at e
    · have e := Solved.checked.inj e
      unfold solveChecked at e
      split at e
      · rename_i e'
        split at e
        · cases e
          exact e'
        · cases e
      · cases e
      · cases e
    · cases e
  · rintro ⟨hl, r⟩
    obtain ⟨n, e⟩ := (solve_iff_runs _ (.kept k)).2 r
    obtain ⟨o, e'⟩ := solve_ends (ends h) hn
    have same : o.answer = Outcome.answer (.kept k) :=
      (solve_fuel e' (Nat.le_max_right n fuel)).symm.trans (solve_fuel e (Nat.le_max_left n fuel))
    have found : Method.solve (steps s) fuel = .kept k := e'.trans same
    unfold solve
    rw [(lexical_iff_faults _).1 hl]
    simp only [solveChecked, found, (stable_iff_check _ _).1 (solve_stable hs found)]

end Complete

end Codicil.Method.Whole

namespace Codicil.Method.Joined

open Codicil Codicil.Types
open Codicil.Method.Marks (Tracked)

/-! ## With the rules of the library -/

section Complete

variable {x : Input} {fuel : Nat} (ht : Whole.TestRight (setting x))
  (hb : Whole.ObjectBases x.method.program)
include ht hb

/-- **With more fuel than the bound the solver gives one of four answers:** the addresses of the operands
that name an address below 0, faults against the conditions that read no frame, a stop, or frames kept. It
is never out of fuel, and it never answers that its checker found faults in what following kept
(`Checked.unsettled`). -/
theorem solve_answers (hn : bound x < fuel) :
    (∃ as, solve x fuel = .error as) ∨ (∃ faults, solve x fuel = .ok (.lexical faults)) ∨
      (∃ st, solve x fuel = .ok (.checked (.stopped st))) ∨
      ∃ k, solve x fuel = .ok (.checked (.kept k)) := by
  cases e : solve x fuel with
  | error as => exact .inl ⟨as, rfl⟩
  | ok a =>
    have h := Whole.solve_answers (ending ht (noPointerBase_of_objectBases hb)) (settles hb ht) hn
    rw [(solve_ok e).2] at h
    rcases h with ⟨f, rfl⟩ | ⟨st, rfl⟩ | ⟨k, rfl⟩
    · exact .inr (.inl ⟨f, rfl⟩)
    · exact .inr (.inr (.inl ⟨st, rfl⟩))
    · exact .inr (.inr (.inr ⟨k, rfl⟩))

/-- **The solver is complete for the accepted methods.** With a right test, bases of the kind of an object
reference (`ObjectBases`), and more fuel than the bound, the solver ends on an accepted method with frames
kept, and they are a certificate. -/
theorem accepted_solved (a : Accepted x) (hn : bound x < fuel) :
    ∃ k, solve x fuel = .ok (.checked (.kept k)) ∧ Certified x k := by
  obtain ⟨k, e, _⟩ :=
    Whole.accepted_solved (ending ht (noPointerBase_of_objectBases hb)) (settles hb ht) a.2 hn
  have e : solve x fuel = .ok (.checked (.kept k)) := by
    unfold solve
    rw [ite_eq_left a.1, e]
  exact ⟨k, e, solve_certified e⟩

/-- So the solver keeps frames wherever the method is accepted. The converse does not hold: the solver
follows one order, and another can be stopped
(`Complete.Examples.kept_not_accepted`). -/
theorem solve_accepts (a : Accepted x) (hn : bound x < fuel) :
    ∃ k, solve x fuel = .ok (.checked (.kept k)) :=
  (accepted_solved ht hb a hn).imp fun _ h => h.1

/-- **When the solver keeps frames:** exactly when no operand names an address below 0, every instruction
obeys the conditions that read no frame, and following in the solver's own order ends with those
frames. -/
theorem solve_kept_iff (hn : bound x < fuel) (k : Kept (Frame Ty Tracked)) :
    solve x fuel = .ok (.checked (.kept k)) ↔
      belowZero x = [] ∧ Whole.Lexical (given x) ∧
        RunsBy (Whole.steps (setting x)) inOrder (.kept k) := by
  have key := Whole.solve_kept_iff (ending ht (noPointerBase_of_objectBases hb)) (settles hb ht) hn k
  constructor
  · intro e
    exact ⟨(solve_ok e).1, key.1 (solve_ok e).2⟩
  · rintro ⟨h0, h⟩
    unfold solve
    rw [ite_eq_left h0, key.2 h]

end Complete

end Codicil.Method.Joined
