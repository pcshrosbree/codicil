import Codicil

/-!
# A bound on the chains of base classes of a program that is given by tables

The merge of two types follows chains of base classes, and the library asks for a measure that
decreases along them (`Codicil.Types.Height`), with its proof. This file finds one for a program
whose table of base classes has finitely many rows, or finds that there is none.

* `heightOf` gives the measure, or `none`.
* `heightOf_none`: where it answers `none`, the program has no such measure.
* `heightOf_isSome_iff`: it answers exactly where the program has one.

Every step of a chain leads to one of finitely many types: the four classes that the relations on
types name (System.Array, System.Object, System.Enum and System.ValueType), and the types that the
rows give. So a chain that has more steps than there are such types has met one of them twice, and
does not end.

This file is part of the tools, not part of the specification. It states no condition of the
standard. `scripts/audit.sh` checks this file as it checks those of the library.
-/

namespace Codicil.Tools

open Codicil.Types

variable {p : Program}

/-- How many steps lead from a type to the end of its chain of base classes, if fewer than the
first number do. -/
def climb (p : Program) : Nat → Ty → Option Nat
  | 0, _ => none
  | n + 1, t =>
    match directBase p t with
    | none => some 0
    | some b => (climb p n b).map (· + 1)

/-- Where the end is reached, a larger bound changes nothing. -/
theorem climb_more {n m k : Nat} {t : Ty} (h : climb p n t = some k) (le : n ≤ m) :
    climb p m t = some k := by
  induction n generalizing m k t with
  | zero => cases h
  | succ n ih =>
    cases m with
    | zero => exact absurd le (Nat.not_succ_le_zero n)
    | succ m =>
      unfold climb at h ⊢
      split at h
      · exact h
      · obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 h
        exact Option.map_eq_some_iff.2 ⟨j, ih hj (Nat.le_of_succ_le_succ le), e⟩

/-- Finitely many types with every direct base class among them. -/
structure Bases (p : Program) where
  all : List Ty
  complete : ∀ t b, directBase p t = some b → b ∈ all

/-- What a table gives for an argument is the value of one of its rows. -/
theorem mem_of_lookup {κ ν : Type} [BEq κ] {rows : List (κ × ν)} {k : κ} {v : ν}
    (h : rows.lookup k = some v) : v ∈ rows.map (·.2) := by
  induction rows with
  | nil => cases h
  | cons r rows ih =>
    obtain ⟨k', v'⟩ := r
    rw [List.lookup_cons] at h
    split at h
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- They are given by the table of base classes, and by the four classes that the relations on types
name. -/
def basesOf (p : Program) (rows : List ((Nat × Args) × Ty))
    (h : ∀ n a, p.extendsAt n a = rows.lookup (n, a)) : Bases p where
  all := [p.arrayName, p.objectName, p.enumName, p.valueName].map (.named .classType · .nil)
    ++ rows.map (·.2)
  complete := by
    intro t b e
    have ofRow : ∀ n a, p.extendsAt n a = some b → b ∈ rows.map (·.2) := fun n a e =>
      mem_of_lookup (h n a ▸ e)
    unfold directBase at e
    split at e <;> first
      | exact List.mem_append_right _ (ofRow _ _ e)
      | (cases e; done)
      | (cases e; simp; done)
      | (split at e <;> cases e; simp)

/-- **The measure**, if there is one: 0 for a type with no direct base class, and else one more than
the number of steps from its direct base class to the end. -/
def heightOf (bs : Bases p) : Option (Height p) :=
  if h : ∀ b ∈ bs.all, (climb p bs.all.length b).isSome then
    some
      { depth := fun t =>
          match directBase p t with
          | none => 0
          | some b => (climb p bs.all.length b).getD 0 + 1
        decreases := by
          intro t b e
          obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h b (bs.complete t b e))
          simp only [e, hk, Option.getD_some]
          generalize bs.all.length = n at hk
          cases n with
          | zero => cases hk
          | succ n =>
            have hk' := hk
            unfold climb at hk
            split at hk
            · rename_i e'
              simp
            · rename_i c e'
              obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hk
              simp [climb_more hj (Nat.le_succ n)] }
  else none

/-- A list without repetitions is no longer than a list that has all of its items. -/
theorem length_le_of_mem {xs ys : List Ty} (d : xs.Nodup) (h : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx, d⟩ := List.nodup_cons.1 d
    have hm := h x List.mem_cons_self
    have := ih (ys := ys.erase x) d fun y hy =>
      (List.mem_erase_of_ne (by rintro rfl; exact hx hy)).2 (h y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hm] at this
    have := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

/-- With a measure at hand, a chain that has not ended after `n` steps has passed `n + 1` types, no
two of them the same. -/
theorem climb_none (bs : Bases p) (h : Height p) {n : Nat} {t : Ty} (ht : t ∈ bs.all)
    (e : climb p n t = none) :
    ∃ xs : List Ty, xs.length = n + 1 ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∈ bs.all ∧ h.depth x ≤ h.depth t := by
  induction n generalizing t with
  | zero => exact ⟨[t], rfl, by simp, by simp [ht]⟩
  | succ n ih =>
    unfold climb at e
    split at e
    · cases e
    · rename_i b hb
      obtain ⟨xs, hl, hd, hx⟩ := ih (bs.complete t b hb) (Option.map_eq_none_iff.1 e)
      have lt := h.decreases t b hb
      refine ⟨t :: xs, by simp [hl], List.nodup_cons.2 ⟨fun m => ?_, hd⟩, fun x m => ?_⟩
      · have := (hx t m).2
        omega
      · rcases List.mem_cons.1 m with rfl | m
        · exact ⟨ht, Nat.le_refl _⟩
        · have := (hx x m).2
          exact ⟨(hx x m).1, by omega⟩

/-- **Where no measure is found, the program has none.** -/
theorem heightOf_none {bs : Bases p} (e : heightOf bs = none) : ¬ Nonempty (Height p) := by
  rintro ⟨h⟩
  unfold heightOf at e
  split at e
  · cases e
  · rename_i no
    refine no fun b hb => ?_
    cases hc : climb p bs.all.length b with
    | some k => rfl
    | none =>
      obtain ⟨xs, hl, hd, hx⟩ := climb_none bs h hb hc
      have := length_le_of_mem hd fun x m => (hx x m).1
      omega

/-- A measure is found exactly where the program has one. -/
theorem heightOf_isSome_iff (bs : Bases p) : (heightOf bs).isSome ↔ Nonempty (Height p) := by
  cases e : heightOf bs with
  | some h => exact ⟨fun _ => ⟨h⟩, fun _ => rfl⟩
  | none => exact ⟨fun h => (nomatch h), fun h => absurd h (heightOf_none e)⟩

end Codicil.Tools
