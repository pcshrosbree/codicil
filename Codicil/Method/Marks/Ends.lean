import Codicil.Method.Marks.Laws
import Codicil.Method.Whole.Ends

/-!
# The component of `method-marks` has a bounded rank

`Codicil/Method/Whole/Ends.lean` says when following a method ends, and asks of the open component of a
frame that it has a bounded rank which every change raises (`Whole.CarryRises`). This module proves that
of the component that the judgment `method-marks` keeps (`Codicil/Method/Marks.lean`), for every method.

**It reads no passage of the standard.**

The component holds whether a constructor is owed, and two facts of each item of the stack. Where paths
meet, each of these can change one way only: a constructor may come to be owed, an item may cease to be
the result of `ldarg 0` on every path, and may come to be an uninitialized `this` on some path. So beside
a stack of `n` items there are at most `1 + 2 * n` changes.

That holds where the component has one mark for each item of the stack. Two lists of marks meet as far as
the shorter goes, so with lists of other lengths a meeting can lose marks, and then the rank can fall
(`length_needed`). `Codicil/Method/Joined.lean` proves that the rules of the library keep one mark for
each item (`flow_in_step`). Nothing here is claimed of the types of the stack.
-/

namespace Codicil.Method.Marks

open Codicil Codicil.Types

/-- The rank of a mark: one for each of its two facts that has changed, or can change no more. -/
def markRank (m : Mark) : Nat := (if m.direct then 0 else 1) + (if m.raw then 1 else 0)

/-- The rank of a list of marks. -/
def marksRank : List Mark → Nat
  | [] => 0
  | m :: ms => markRank m + marksRank ms

/-- The rank of the component. -/
def rank (t : Tracked) : Nat := (if t.owed then 1 else 0) + marksRank t.stack

theorem marksRank_le (ms : List Mark) : marksRank ms ≤ 2 * ms.length := by
  induction ms with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    have : markRank m ≤ 2 := by
      obtain ⟨d, r⟩ := m
      cases d <;> cases r <;> decide
    simp only [marksRank, List.length_cons]
    omega

theorem rank_le (t : Tracked) : rank t ≤ 1 + 2 * t.stack.length := by
  have := marksRank_le t.stack
  unfold rank
  split <;> omega

/-- A mark that changes where it meets another rises. -/
theorem markRank_meet (a b : Mark) : Mark.meet a b = a ∨ markRank a < markRank (Mark.meet a b) := by
  obtain ⟨d, r⟩ := a
  obtain ⟨d', r'⟩ := b
  cases d <;> cases r <;> cases d' <;> cases r' <;> decide

/-- A list of marks that changes where it meets another of its length rises. -/
theorem marksRank_meet {xs ys : List Mark} (l : xs.length = ys.length) :
    meetStacks xs ys = xs ∨ marksRank xs < marksRank (meetStacks xs ys) := by
  induction xs generalizing ys with
  | nil => exact .inl rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases l
    | cons y ys =>
      have i := ih (Nat.succ.inj l)
      have e : meetStacks (x :: xs) (y :: ys) = Mark.meet x y :: meetStacks xs ys := rfl
      rw [e]
      simp only [marksRank]
      rcases markRank_meet x y with h | h
      · rcases i with i | i
        · exact .inl (by rw [h, i])
        · exact .inr (by rw [h]; omega)
      · rcases i with i | i
        · exact .inr (by rw [i]; omega)
        · exact .inr (by omega)

/-- **The component of `method-marks` meets `Whole.CarryRises`,** with one mark for each item of the
stack, and with the bound `1 + 2 * depth`. -/
theorem carry_rises (d : Declared) (depth : Nat) :
    Whole.CarryRises (carry d) (fun n t => t.stack.length = n) rank depth (1 + 2 * depth) where
  entry := rfl
  handler what _ _ _ := by cases what <;> rfl
  meets n a b r ha hb h := by
    cases Option.some.inj h
    show (meetStacks a.stack b.stack).length = n
    rw [meetStacks_length _ _ (ha.trans hb.symm), hb]
  bounded n x hn hx := by
    have := rank_le x
    omega
  rises n a b r ha hb h := by
    cases Option.some.inj h
    obtain ⟨o, xs⟩ := a
    obtain ⟨o', ys⟩ := b
    have hs := marksRank_meet (xs := xs) (ys := ys) (Eq.trans ha hb.symm)
    show combine ⟨o, xs⟩ ⟨o', ys⟩ = ⟨o, xs⟩ ∨ rank ⟨o, xs⟩ < rank (combine ⟨o, xs⟩ ⟨o', ys⟩)
    unfold combine rank
    dsimp only
    rcases hs with hs | hs
    · rw [hs]
      cases o <;> cases o' <;> simp
    · cases o <;> cases o' <;> simp <;> omega

/-- The bound is reached: with one item, the component can change three times. -/
example : rank ⟨false, [⟨true, false⟩]⟩ = 0 ∧ rank ⟨true, [⟨false, true⟩]⟩ = 1 + 2 * 1 := by decide

/-- That the two lists have one length is needed: where a component without a mark arrives, the marks
kept are lost, and the rank falls. -/
theorem length_needed :
    combine ⟨false, [⟨false, true⟩]⟩ ⟨false, []⟩ = ⟨false, []⟩ ∧
      rank ⟨false, []⟩ < rank ⟨false, [⟨false, true⟩]⟩ := by decide

end Codicil.Method.Marks
