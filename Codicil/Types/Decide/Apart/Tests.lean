import Codicil.Types.Decide.Apart.Closure

/-!
# The three tests that need nothing of the program, as one function on judgments

`refutesIn` asks the tests of `Codicil/Types/Decide/Apart/Closure.lean`, each for the judgments and the
readings for which it is proved:

| Test | Judgment | Reading |
|---|---|---|
| `inert_not` | verifier-assignable-to | every reading |
| `list_not` | verifier-assignable-to | every reading |
| `pointer_not` | verifier-assignable-to | the working reading only |

For every other kind of judgment it is `false`. Where it is `true` the judgment does not hold
(`refutesIn_sound`), for every program. Where it is `false` nothing is said: the judgment may hold and may
not.

The combined answer of `Codicil/Types/Decide.lean` asks it between its two searches.
-/

namespace Codicil.Types.Decide.Apart

open Codicil.Types.Decide.Universe (key closeBy)

variable {p : Program} {rd : Reading} {fuel : Nat}

/-- Does one of the tests that need nothing of the program show that the judgment does not hold? The list
for `list_not` is found by adding what is `above` its types until nothing new comes, in as many rounds as
the fuel allows. -/
def refutesIn (p : Program) (rd : Reading) (fuel : Nat) : Fact → Bool
  | .ver t u =>
    (inert t && key rd t != key rd u) ||
    (rd == .working && isPointer t && !pointerRelated t u) ||
    (closeBy (above p) fuel [t]).any fun L =>
      Decidable.decide (t ∈ L) && Decidable.decide (u ∉ L) && closedList p L
  | _ => false

/-- **Where a test refutes, the judgment does not hold**, for every program, reading, fuel and judgment. -/
theorem refutesIn_sound {f : Fact} (h : refutesIn p rd fuel f = true) : ¬ Holds p rd f := by
  cases f with
  | ver t u =>
    simp only [refutesIn, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · simp only [Bool.and_eq_true, bne_iff_ne] at h; exact inert_not h.1 h.2
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact pointer_not h1 h2
    · cases e : closeBy (above p) fuel [t] with
      | none => simp [e] at h
      | some L =>
        simp only [e, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
        exact list_not h.2 h.1.1 h.1.2
  | _ => simp [refutesIn] at h

/-- The tests are asked of verifier-assignable-to only. -/
theorem refutesIn_other {f : Fact} (h : ∀ t u, f ≠ .ver t u) : refutesIn p rd fuel f = false := by
  cases f with
  | ver t u => exact absurd rfl (h t u)
  | _ => rfl

/-- The same for the relation of the working choices. Both types are verification types. -/
def refutes (p : Program) (fuel : Nat) (t u : Ty) : Bool := refutesIn p .working fuel (.ver t u)

theorem refutes_sound {fuel : Nat} {t u : Ty} (h : refutes p fuel t u = true) :
    ¬ Holds p .working (.ver t u) := refutesIn_sound h

/-- Where a type, or one that the program gives `above` it, may not stand in a list of `list_not`, that
test refutes nothing from the type, at any fuel. So the answer is that of the other two, which need no
fuel. -/
theorem refutesIn_of_not_fixed {t u : Ty} (h : (t :: above p t).all (fixed p) = false)
    (hi : (inert t && key rd t != key rd u) = false)
    (hp : (rd == .working && isPointer t && !pointerRelated t u) = false) (fuel : Nat) :
    refutesIn p rd fuel (.ver t u) = false := by
  simp only [refutesIn, hi, hp, Bool.false_or]
  cases e : closeBy (above p) fuel [t] with
  | none => rfl
  | some L =>
    rw [Option.any_some, Bool.eq_false_iff]
    intro k
    simp only [Bool.and_eq_true, decide_eq_true_eq, closedList, List.all_eq_true] at k
    obtain ⟨⟨ht, _⟩, hf, hc⟩ := k
    refine Bool.eq_false_iff.1 h (List.all_eq_true.2 fun x hx => ?_)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hf _ ht
    · exact hf _ (hc _ ht _ hx)

end Codicil.Types.Decide.Apart
