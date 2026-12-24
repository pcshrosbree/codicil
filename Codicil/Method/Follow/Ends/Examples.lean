import Codicil.Method.Follow.Ends
import Codicil.Method.Follow.Examples

/-!
# When following a method ends: examples

Small machines for `Codicil/Method/Follow/Ends.lean`. In all of them a frame is a number and a refusal
is a string. **None of them says anything of the standard:** they are made up, to show what the bound
is and why each condition is asked. No passage of the standard is read.

* `loop_ends`: the loop of `Follow/Examples.lean` meets the conditions. The bound is 30, and the solver
  ends within it.
* `climbing_breaks_kept`: the machine that never ends, of `Follow/Examples.lean`. It meets every
  condition but the bound on the ranks, and no choice of rank, bound, good frames and addresses makes
  it meet them all.
* `entry_needed`, `after_needed`, `good_kept_needed` and `rises_needed`: for each other part of the
  conditions, a machine in which that part alone fails and the visits never end.
* `address_counts`: an address of the entry that is neither in `A` nor refused, and more visits than
  the bound.
* `leaving`: a visit that is refused can come after as many visits as the bound allows, so the strict
  bound of `solve_ends` cannot be made weak without a condition on the addresses.
* `idle`: a choice that takes an address that is not waiting makes any number of visits.
-/

namespace Codicil.Method.Follow.Ends.Examples

open Codicil.Method
open Codicil.Method.Follow.Examples (loop loopKept loop_solve climbing climbing_never_ends)

/-! ## A machine that meets the conditions -/

/-- `loop n` meets the conditions, wherever it begins below 10: the good frames are the numbers up to 9,
and the number is its own rank. Every arrival is at one of the three addresses. -/
theorem loop_rises {n : Nat} (hn : n ≤ 9) :
    Rises (loop n) (· ≤ 9) id 9 [0, 1, 2] ∧ Leads (loop n) (· ≤ 9) (· ∈ [0, 1, 2]) := by
  refine Rises.of_lands ?_ ?_ ?_ ?_
  · intro as h a ha
    cases h
    cases List.mem_singleton.1 ha
    exact ⟨by simp, hn⟩
  · intro pc f as hf h a ha
    match pc with
    | 0 =>
      cases h
      cases List.mem_singleton.1 ha
      exact ⟨by simp, hf⟩
    | 1 =>
      cases h
      cases ha with
      | head => exact ⟨by simp, by dsimp only; omega⟩
      | tail _ ha =>
        cases List.mem_singleton.1 ha
        exact ⟨by simp, hf⟩
    | 2 =>
      simp only [loop] at h
      split at h
      · cases h
      · cases h
        cases ha
    | _ + 3 => cases h
  · intro t f g r hf hg h
    simp only [loop] at h
    split at h
    · cases h
    · cases g with
      | none => cases h; exact ⟨hf, hf⟩
      | some k =>
        have := hg k rfl
        injection h with h
        show r ≤ 9 ∧ r ≤ 9
        omega
  · intro t f k r _ _ h
    simp only [loop] at h
    split at h
    · cases h
    · injection h with h
      show r = k ∨ k < r
      omega

/-- The bound is 30. -/
example : [0, 1, 2].length * (9 + 1) = 30 := by decide

/-- With fuel 30 the solver ends, by the theorem; -/
theorem loop_ends : ∃ o : Outcome Nat String, solve (loop 1) 30 = o.answer :=
  solve_ends_at (loop_rises (by decide)).1 (loop_rises (by decide)).2 (by decide)

/-- and it ends with the frames that six visits keep. The bound is far from tight here. -/
example : solve (loop 1) 30 = .kept loopKept := by decide

/-- In every order there are at most 30 visits, and one can always be made to an end. -/
example {n : Nat} {w₀ w : Work Nat} (hs : start (loop 1) = .ok w₀)
    (r : ReachesIn (loop 1) anyOrder n w₀ w) : n ≤ 30 :=
  visits_bounded (loop_rises (by decide)).1 anyOrder_proper.waits hs r
example : ∃ o, Runs (loop 1) o := ends_in_every_order (loop_rises (by decide)).1 anyOrder_proper

/-! ## The conditions, one by one -/

section Parts

variable (S : Steps Nat String) (good : Nat → Prop) (ρ : Nat → Nat) (H : Nat) (A : List Nat)

/-- The field `entry` of `Rises`. -/
def EntryPart : Prop :=
  ∀ as, S.entry = .ok as → ∀ a ∈ as, (a.1 ∈ A ∨ Refuses S good a.1) ∧ good a.2
/-- The field `after`. -/
def AfterPart : Prop :=
  ∀ pc f as, good f → S.after pc f = .ok as → ∀ a ∈ as, (a.1 ∈ A ∨ Refuses S good a.1) ∧ good a.2
/-- The first half of the field `kept`: what is left kept is good. -/
def GoodPart : Prop :=
  ∀ t f g r, good f → (∀ k, g = some k → good k) → S.arrive t f g = .ok r → good r
/-- The second half: its rank is within the bound. -/
def RankPart : Prop :=
  ∀ t f g r, good f → (∀ k, g = some k → good k) → S.arrive t f g = .ok r → ρ r ≤ H
/-- The field `rises`. -/
def RisesPart : Prop :=
  ∀ t f k r, good f → good k → S.arrive t f (some k) = .ok r → r = k ∨ ρ k < ρ r

/-- `Rises` is these five. -/
theorem rises_iff : Rises S good ρ H A ↔
    EntryPart S good A ∧ AfterPart S good A ∧ GoodPart S good ∧ RankPart S good ρ H ∧
      RisesPart S good ρ :=
  ⟨fun h => ⟨h.entry, h.after, fun t f g r a b c => (h.kept t f g r a b c).1,
      fun t f g r a b c => (h.kept t f g r a b c).2, h.rises⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨h1, h2, fun t f g r a b c => ⟨h3 t f g r a b c, h4 t f g r a b c⟩, h5⟩⟩

end Parts

/-- One instruction, which goes back to itself with what `next` makes of the frame. What is kept where a
frame arrives is what `meet` says. -/
def spinning (next : Nat → Nat) (meet : Nat → Nat → Nat) : Steps Nat String where
  entry := .ok [(0, 0)]
  after _ f := .ok [(0, next f)]
  arrive _ f o :=
    match o with
    | none => .ok f
    | some k => .ok (meet k f)

/-- Where the frame that comes back always changes what is kept, there is always one more visit. -/
theorem spinning_iterate {next : Nat → Nat} {meet : Nat → Nat → Nat}
    (h : ∀ k, meet k (next k) ≠ k) :
    ∀ (n : Nat) (k : Kept Nat) (f : Nat), k.frame 0 = some f →
      ∃ w, iterate (spinning next meet) n ⟨k, [0]⟩ = .outOfFuel w
  | 0, _, _, _ => ⟨_, rfl⟩
  | n + 1, k, f, hf => by
    have hne : ¬ f = meet f (next f) := fun e => h f e.symm
    have hv : visit (spinning next meet) ⟨k, [0]⟩ 0 = .ok ⟨k.set 0 (meet f (next f)), [0]⟩ := by
      simp [visit, hf, spinning, landAll, land, hne]
    obtain ⟨w, hw⟩ := spinning_iterate h n (k.set 0 (meet f (next f))) _ rfl
    exact ⟨w, by simpa [iterate, hv] using hw⟩

theorem spinning_never_ends {next : Nat → Nat} {meet : Nat → Nat → Nat}
    (h : ∀ k, meet k (next k) ≠ k) (n : Nat) : ∃ w, solve (spinning next meet) n = .outOfFuel w :=
  spinning_iterate h n [(0, 0)] 0 rfl

/-- **`climbing` meets every condition but the bound on the ranks,** with the number as its rank,
whatever the bound; -/
theorem climbing_breaks_kept (H : Nat) :
    EntryPart climbing (fun _ => True) [0] ∧ AfterPart climbing (fun _ => True) [0] ∧
      GoodPart climbing (fun _ => True) ∧ ¬ RankPart climbing (fun _ => True) id H ∧
      RisesPart climbing (fun _ => True) id := by
  refine ⟨?_, ?_, fun _ _ _ _ _ _ _ => trivial, fun h => ?_, ?_⟩
  · intro as h a ha
    cases h
    cases List.mem_singleton.1 ha
    exact ⟨.inl (by decide), trivial⟩
  · intro pc f as _ h a ha
    cases h
    cases List.mem_singleton.1 ha
    exact ⟨.inl (List.mem_singleton.2 rfl), trivial⟩
  · have := h 0 (H + 1) none (H + 1) trivial (fun _ _ => trivial) (by simp [climbing])
    simp only [id] at this
    omega
  · intro t f k r _ _ h
    simp only [climbing, Option.getD_some] at h
    injection h with h
    simp only [id]
    omega

/-- and there is no rank, with any bound, any good frames and any addresses, for which it meets them
all: it would end. -/
theorem climbing_not_rises (good : Nat → Prop) (ρ : Nat → Nat) (H : Nat) (A : List Nat) :
    ¬ Rises climbing good ρ H A := by
  intro h
  obtain ⟨o, e⟩ := solve_ends h (Nat.lt_succ_self _)
  obtain ⟨w, e'⟩ := climbing_never_ends (A.length * (H + 1) + 1)
  rw [e'] at e
  cases o <;> cases e

/-- The frames grow, and the larger is kept. -/
def growing : Steps Nat String := spinning (· + 1) max

theorem growing_never_ends (n : Nat) : ∃ w, solve growing n = .outOfFuel w :=
  spinning_never_ends (fun k => by omega) n

/-- The part `entry` alone fails: no frame is good, and one arrives. -/
theorem entry_needed :
    ¬ EntryPart growing (fun _ => False) [0] ∧ AfterPart growing (fun _ => False) [0] ∧
      GoodPart growing (fun _ => False) ∧ RankPart growing (fun _ => False) id 0 ∧
      RisesPart growing (fun _ => False) id ∧ ∀ n, ∃ w, solve growing n = .outOfFuel w :=
  ⟨fun h => (h _ rfl (0, 0) List.mem_cons_self).2, fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim,
    fun _ _ _ _ h => h.elim, fun _ _ _ _ h => h.elim, growing_never_ends⟩

/-- The part `after` alone fails: only 0 is good, and the instruction gives 1. -/
theorem after_needed :
    EntryPart growing (· = 0) [0] ∧ ¬ AfterPart growing (· = 0) [0] ∧ GoodPart growing (· = 0) ∧
      RankPart growing (· = 0) id 0 ∧ RisesPart growing (· = 0) id ∧
      ∀ n, ∃ w, solve growing n = .outOfFuel w := by
  have good : GoodPart growing (· = 0) := by
    intro t f g r hf hg h
    cases g with
    | none => cases h; exact hf
    | some k =>
      have := hg k rfl
      simp only [growing, spinning] at h
      injection h with h
      omega
  refine ⟨?_, fun h => ?_, good, fun t f g r hf hg h => ?_, fun t f k r hf hk h => .inl ?_,
    growing_never_ends⟩
  · intro as h a ha
    cases h
    cases List.mem_singleton.1 ha
    exact ⟨.inl (by decide), rfl⟩
  · exact absurd (h 0 0 _ rfl rfl (0, 1) List.mem_cons_self).2 (by decide)
  · exact Nat.le_of_eq (good t f g r hf hg h)
  · exact (good t f _ r hf (fun _ e => by cases e; exact hk) h).trans hk.symm

/-- The first half of `kept` alone fails: 0 always arrives, and what is kept is counted up. Only 0 is
good, and 1 is left kept. -/
theorem good_kept_needed (S : Steps Nat String) (hS : S = spinning (fun _ => 0) fun k _ => k + 1) :
    EntryPart S (· = 0) [0] ∧ AfterPart S (· = 0) [0] ∧ ¬ GoodPart S (· = 0) ∧
      RankPart S (· = 0) id 1 ∧ RisesPart S (· = 0) id ∧
      ∀ n, ∃ w, solve S n = .outOfFuel w := by
  subst hS
  refine ⟨?_, ?_, fun h => ?_, ?_, ?_, spinning_never_ends fun k => by omega⟩
  · intro as h a ha
    cases h
    cases List.mem_singleton.1 ha
    exact ⟨.inl (by decide), rfl⟩
  · intro pc f as _ h a ha
    cases h
    cases List.mem_singleton.1 ha
    exact ⟨.inl (List.mem_singleton.2 rfl), rfl⟩
  · exact absurd (h 0 0 (some 0) 1 rfl (fun _ e => by cases e; rfl) rfl) (by decide)
  · intro t f g r hf hg h
    cases g with
    | none => cases h; simp only [id]; omega
    | some k =>
      have := hg k rfl
      cases h
      simp only [id]
      omega
  · intro t f k r _ _ h
    cases h
    exact .inr (Nat.lt_succ_self k)

/-- The part `rises` alone fails: 0 and 1 take turns, and the frame that comes last is kept. Every frame
has the rank 0. -/
theorem rises_needed (S : Steps Nat String) (hS : S = spinning (1 - ·) fun _ f => f) :
    EntryPart S (fun _ => True) [0] ∧ AfterPart S (fun _ => True) [0] ∧
      GoodPart S (fun _ => True) ∧ RankPart S (fun _ => True) (fun _ => 0) 0 ∧
      ¬ RisesPart S (fun _ => True) (fun _ => 0) ∧ ∀ n, ∃ w, solve S n = .outOfFuel w := by
  subst hS
  refine ⟨?_, ?_, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => Nat.le_refl 0, fun h => ?_,
    spinning_never_ends fun k => by omega⟩
  · intro as h a ha
    cases h
    cases List.mem_singleton.1 ha
    exact ⟨.inl (by decide), trivial⟩
  · intro pc f as _ h a ha
    cases h
    cases List.mem_singleton.1 ha
    exact ⟨.inl (List.mem_singleton.2 rfl), trivial⟩
  · rcases h 0 1 0 1 trivial trivial rfl with e | e <;> exact absurd e (by decide)

/-! ## Ways to show that the visits never end

They are used in `Codicil/Method/Whole/Ends/Examples.lean`. -/

section NeverEnds

variable {Fr E : Type} [DecidableEq Fr] {S : Steps Fr E}

/-- Out of fuel, and then more fuel: the visits go on from the work that was left. -/
theorem iterate_add {m : Nat} :
    ∀ {n : Nat} {w w' : Work Fr}, iterate S n w = .outOfFuel w' → iterate S (n + m) w = iterate S m w'
  | 0, w, w', h => by
    unfold iterate at h
    split at h
    · cases h
    · cases h
      rw [Nat.zero_add]
  | n + 1, w, w', h => by
    rw [Nat.succ_add]
    cases e : w.todo with
    | nil => simp [iterate, e] at h
    | cons pc rest =>
      cases v : visit S w pc with
      | error s => simp [iterate, e, v] at h
      | ok w₁ =>
        have h' : iterate S n w₁ = .outOfFuel w' := by simpa [iterate, e, v] using h
        rw [← iterate_add h']
        simp only [iterate, e, v]

/-- Out of fuel with some fuel is out of fuel with less. -/
theorem iterate_less {n m : Nat} {w : Work Fr} (hnm : n ≤ m)
    (h : ∃ w', iterate S m w = .outOfFuel w') : ∃ w', iterate S n w = .outOfFuel w' := by
  obtain ⟨w', h⟩ := h
  cases e : iterate S n w with
  | outOfFuel w => exact ⟨w, rfl⟩
  | kept k => rw [iterate_fuel (o := .kept k) e hnm] at h; cases h
  | stopped s => rw [iterate_fuel (o := .stopped s) e hnm] at h; cases h

/-- Where the visits never end from what some visits lead to, the solver never ends. -/
theorem solve_never {p : Nat} {w : Work Fr} (h : solve S p = .outOfFuel w)
    (hw : ∀ n, ∃ w', iterate S n w = .outOfFuel w') (n : Nat) : ∃ w', solve S n = .outOfFuel w' := by
  unfold solve at h ⊢
  split at h
  · cases h
  · refine iterate_less (Nat.le_add_left n p) ?_
    rw [iterate_add h]
    exact hw n

/-- **One address, visited for ever.** The instruction at `t` goes back to itself, and what it gives at
the frame `F m` makes the next frame `F (m + 1)` of it, which is another. -/
theorem turns_never {t : Nat} {F a : Nat → Fr} (hafter : ∀ m, S.after t (F m) = .ok [(t, a m)])
    (harrive : ∀ m, S.arrive t (a m) (some (F m)) = .ok (F (m + 1))) (hne : ∀ m, F m ≠ F (m + 1)) :
    ∀ (n : Nat) (m : Nat) (k : Kept Fr), k.frame t = some (F m) →
      ∃ w, iterate S n ⟨k, [t]⟩ = .outOfFuel w
  | 0, _, _, _ => ⟨_, rfl⟩
  | n + 1, m, k, hk => by
    have hv : visit S ⟨k, [t]⟩ t = .ok ⟨k.set t (F (m + 1)), [t]⟩ := by
      simp [visit, hk, hafter, landAll, land, harrive, hne]
    obtain ⟨w, hw⟩ := turns_never hafter harrive hne n (m + 1) (k.set t (F (m + 1)))
      (by simp [Kept.frame_set])
    exact ⟨w, by simpa [iterate, hv] using hw⟩

/-- Two maps keep the same frames. What is kept is a list that grows, so two maps that keep the same
frames need not be one list. -/
def SameFrames (k k' : Kept Fr) : Prop := ∀ a, k.frame a = k'.frame a

omit [DecidableEq Fr] in
/-- It is enough to compare the addresses below a number that every address of either is below. -/
theorem sameFrames_below {k k' : Kept Fr} {b : Nat} (h : ∀ a < b, k.frame a = k'.frame a)
    (hk : ∀ a ∈ k.addresses, a < b) (hk' : ∀ a ∈ k'.addresses, a < b) : SameFrames k k' := by
  have none : ∀ {k : Kept Fr}, (∀ a ∈ k.addresses, a < b) → ∀ a, ¬ a < b → k.frame a = none := by
    intro k hk a ha
    cases e : k.frame a with
    | none => rfl
    | some f => exact absurd (hk a (Kept.mem_addresses e)) ha
  intro a
  by_cases ha : a < b
  · exact h a ha
  · rw [none hk a ha, none hk' a ha]

/-- The arrivals of an origin leave the same frames kept, from the same frames, and the same addresses to
visit. -/
theorem landAll_same {o : Origin} {as : List (Nat × Fr)} :
    ∀ {k k' : Kept Fr} {t : List Nat} {w : Work Fr}, SameFrames k k' →
      landAll S o ⟨k, t⟩ as = .ok w →
      ∃ k₂, landAll S o ⟨k', t⟩ as = .ok ⟨k₂, w.todo⟩ ∧ SameFrames w.kept k₂ := by
  induction as with
  | nil =>
    intro k k' t w hs h
    cases h
    exact ⟨k', rfl, hs⟩
  | cons a as ih =>
    intro k k' t w hs h
    unfold landAll at h ⊢
    split at h
    · cases h
    · rename_i w₁ h₁
      have key : ∃ k₂, land S o ⟨k', t⟩ a = .ok ⟨k₂, w₁.todo⟩ ∧ SameFrames w₁.kept k₂ := by
        unfold land at h₁ ⊢
        dsimp only at h₁ ⊢
        rw [← hs a.1]
        split at h₁
        · cases h₁
        · rename_i r hr
          split at h₁
          · rename_i e
            cases h₁
            exact ⟨k', by simp [e], hs⟩
          · rename_i e
            cases h₁
            refine ⟨k'.set a.1 r, by simp [e], fun b => ?_⟩
            dsimp only
            rw [Kept.frame_set, Kept.frame_set, hs b]
      obtain ⟨k₂, e, hs₂⟩ := key
      rw [e]
      exact ih hs₂ h

/-- So does any number of visits. -/
theorem iterate_same :
    ∀ {n : Nat} {k k' : Kept Fr} {t : List Nat} {w : Work Fr}, SameFrames k k' →
      iterate S n ⟨k, t⟩ = .outOfFuel w →
      ∃ k₂, iterate S n ⟨k', t⟩ = .outOfFuel ⟨k₂, w.todo⟩ ∧ SameFrames w.kept k₂
  | 0, k, k', t, w, hs, h => by
    cases t with
    | nil => cases h
    | cons a t => cases h; exact ⟨k', rfl, hs⟩
  | n + 1, k, k', t, w, hs, h => by
    cases t with
    | nil => cases h
    | cons a t =>
      unfold iterate at h ⊢
      dsimp only at h ⊢
      split at h
      · cases h
      · rename_i w₁ h₁
        have key : ∃ k₂, visit S ⟨k', a :: t⟩ a = .ok ⟨k₂, w₁.todo⟩ ∧ SameFrames w₁.kept k₂ := by
          unfold visit at h₁ ⊢
          dsimp only at h₁ ⊢
          rw [← hs a]
          split at h₁
          · cases h₁
            exact ⟨k', rfl, hs⟩
          · split at h₁
            · cases h₁
            · exact landAll_same hs h₁
        obtain ⟨k₂, e, hs₂⟩ := key
        rw [e]
        exact iterate_same hs₂ h

/-- **Visits that come round again never end.** After `p` visits the frames kept are those of the
beginning, and so are the addresses still to visit. -/
theorem round_never {p : Nat} (hp : 0 < p) {k k' : Kept Fr} {t : List Nat}
    (h : iterate S p ⟨k, t⟩ = .outOfFuel ⟨k', t⟩) (hs : SameFrames k k') (n : Nat) :
    ∃ w, iterate S n ⟨k, t⟩ = .outOfFuel w := by
  have rounds : ∀ (m : Nat) (k₁ : Kept Fr), SameFrames k k₁ →
      ∃ w, iterate S (m * p) ⟨k₁, t⟩ = .outOfFuel w := by
    intro m
    induction m with
    | zero =>
      intro k₁ _
      rw [Nat.zero_mul]
      cases t with
      | nil => cases p <;> cases h
      | cons a t => exact ⟨_, rfl⟩
    | succ m ih =>
      intro k₁ h₁
      obtain ⟨k₂, e, h₂⟩ := iterate_same h₁ h
      rw [Nat.succ_mul, Nat.add_comm, iterate_add e]
      exact ih k₂ fun a => (hs a).trans (h₂ a)
  exact iterate_less (Nat.le_mul_of_pos_right n hp) (rounds n k fun _ => rfl)

end NeverEnds

/-! ## The addresses -/

/-- One instruction that begins and ends the method. -/
def single : Steps Nat String where
  entry := .ok [(0, 0)]
  after _ _ := .ok []
  arrive _ f o := .ok (o.getD f)

/-- With no address in `A`, only the part `entry` fails, for the address of the arrival; the bound is 0,
and there is a visit. -/
theorem address_counts :
    ¬ EntryPart single (fun _ => True) [] ∧ AfterPart single (fun _ => True) [] ∧
      GoodPart single (fun _ => True) ∧ RankPart single (fun _ => True) (fun _ => 0) 0 ∧
      RisesPart single (fun _ => True) (fun _ => 0) ∧
      ([] : List Nat).length * (0 + 1) = 0 ∧
      ∃ w₀ w, start single = .ok w₀ ∧ ReachesIn single anyOrder 1 w₀ w := by
  refine ⟨fun h => ?_, ?_, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => Nat.le_refl 0, ?_,
    rfl, ⟨[(0, 0)], [0]⟩, ⟨[(0, 0)], []⟩, rfl,
    .visit (pc := 0) (List.mem_singleton.2 rfl) rfl (.here _)⟩
  · rcases (h _ rfl (0, 0) List.mem_cons_self).1 with e | e
    · cases e
    · obtain ⟨_, e⟩ := e 0 trivial
      cases e
  · intro pc f as _ h a ha
    cases h
    cases ha
  · intro t f k r _ _ h
    cases h
    exact .inl rfl

/-- The instruction at 0 goes to 5, where there is none. -/
def leaving : Steps Nat String where
  entry := .ok [(0, 0)]
  after pc _ := if pc = 0 then .ok [(5, 0)] else .error "no instruction here"
  arrive _ f o := .ok (o.getD f)

/-- It meets the conditions with 0 as the only address, and the bound is 1. With fuel 1 the solver is out
of fuel: the visit of 5, which stops it, is still to come. With one more it ends. -/
theorem leaving_strict :
    Rises leaving (fun _ => True) (fun _ => 0) 0 [0] ∧ [0].length * (0 + 1) = 1 ∧
      solve leaving 1 = .outOfFuel ⟨[(5, 0), (0, 0)], [5]⟩ ∧
      solve leaving 2 = .stopped (.refused (.instruction 5) "no instruction here") := by
  refine ⟨⟨?_, ?_, fun _ _ _ _ _ _ _ => ⟨trivial, Nat.le_refl 0⟩, ?_⟩, rfl, by decide, by decide⟩
  · intro as h a ha
    cases h
    cases List.mem_singleton.1 ha
    exact ⟨.inl (by decide), trivial⟩
  · intro pc f as _ h a ha
    simp only [leaving] at h
    split at h
    · cases h
      cases List.mem_singleton.1 ha
      exact ⟨.inr fun f _ => ⟨_, rfl⟩, trivial⟩
    · cases h
  · intro t f k r _ _ h
    cases h
    exact .inl rfl

/-- A choice that takes any address at all makes any number of visits at 7, where nothing is kept,
although the machine meets the conditions and the bound is 1. -/
theorem idle :
    Rises single (fun _ => True) (fun _ => 0) 0 [0] ∧
      ∃ w₀, start single = .ok w₀ ∧ ∀ n, ReachesIn single (fun _ _ => True) n w₀ w₀ := by
  refine ⟨⟨?_, ?_, fun _ _ _ _ _ _ _ => ⟨trivial, Nat.le_refl 0⟩, ?_⟩, ⟨[(0, 0)], [0]⟩, rfl,
    waits_needed (pc := 7) rfl (by decide)⟩
  · intro as h a ha
    cases h
    cases List.mem_singleton.1 ha
    exact ⟨.inl (by decide), trivial⟩
  · intro pc f as _ h a ha
    cases h
    cases ha
  · intro t f k r _ _ h
    cases h
    exact .inl rfl

end Codicil.Method.Follow.Ends.Examples
