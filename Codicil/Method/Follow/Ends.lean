import Codicil.Method.Follow

/-!
# When following a method ends

`Codicil/Method/Follow.lean` follows a method one visit at a time, and does not say that this ever
ends. This module gives conditions under which it ends, with a number of visits that can be computed
beforehand.

**It reads no passage of the standard.** Like the scheme, it is written over three functions that are
taken as given. Whether the functions of a method meet the conditions is asked where the scheme is
used (`Codicil/Method/Whole/Ends.lean`), and not here.

**The argument.** An address joins those still to visit only when the frame kept at it changes, and
a visit takes one address off. So the visits are bounded by the changes. If every change at an address
raises a rank, and no rank is above `H`, an address has at most `H + 1` changes, the first frame kept
there included. With `A` the list of the addresses that can be visited, there are at most
`A.length * (H + 1)` visits.

* `Rises`: the conditions. The frames are ranked, an arrival that changes the frame kept raises its
  rank, and the ranks are bounded.
* `ReachesIn`: following, with the visits counted.
* `visits_bounded`: in every order, at most `A.length * (H + 1)` visits.
* `solve_ends`: the solver with more fuel than that is never out of fuel; `solve_ends_at`: with just
  that much, where every arrival is at an address of `A`.
* `ends_in_every_order`: whatever address is taken next, following ends.

**An address outside `A`.** The conditions allow an arrival at an address outside `A` if the
instruction there is refused at every good frame (`Refuses`). A visit there stops everything, so it
adds nothing to the count. It is why `solve_ends` asks for one visit more: the last one may be the
visit that is refused (`Ends/Examples.lean` has a machine that needs it).

**What is needed.** `climbing_never_ends` of `Follow/Examples.lean` is the example without the
conditions. With the frame itself as its rank it meets all of them but one: no number bounds the
ranks, which is the second half of the field `kept`. No other rank does better, since the conditions
would make it end. `Codicil/Method/Follow/Ends/Examples.lean` proves both. For most of the fields it
has a machine in which that field alone fails and the visits never end, and it says for which it has
none.

**What is not claimed.** That the bound is ever reached, or that the conditions are necessary: a
method can end without them. The bound is on the number of visits, and not on the time of one visit.
-/

namespace Codicil.Method

variable {Fr E : Type}

/-! ## The conditions -/

/-- The instruction at the address is refused at every good frame. -/
def Refuses (S : Steps Fr E) (good : Fr → Prop) (t : Nat) : Prop :=
  ∀ f, good f → ∃ e, S.after t f = .error e

/-- Every arrival of the entry, and every arrival of an instruction at a good frame, is at an address
that has the property. -/
structure Leads (S : Steps Fr E) (good : Fr → Prop) (P : Nat → Prop) : Prop where
  entry : ∀ as, S.entry = .ok as → ∀ a ∈ as, P a.1
  after : ∀ pc f as, good f → S.after pc f = .ok as → ∀ a ∈ as, P a.1

/-- The conditions under which following a method ends. `good` says which frames are considered: every
frame that arrives or is kept is one of them. `ρ` is the rank of a frame, `H` the highest rank, and
`A` the addresses that can be visited without a stop. -/
structure Rises (S : Steps Fr E) (good : Fr → Prop) (ρ : Fr → Nat) (H : Nat) (A : List Nat) : Prop where
  /-- What the entry gives is good, and arrives at an address of `A`, or at one whose instruction is
  refused. -/
  entry : ∀ as, S.entry = .ok as → ∀ a ∈ as, (a.1 ∈ A ∨ Refuses S good a.1) ∧ good a.2
  /-- So is what an instruction gives at a good frame. -/
  after : ∀ pc f as, good f → S.after pc f = .ok as →
    ∀ a ∈ as, (a.1 ∈ A ∨ Refuses S good a.1) ∧ good a.2
  /-- What a good arrival leaves kept, where nothing or a good frame was kept, is good, and its rank is
  at most `H`. -/
  kept : ∀ t f g r, good f → (∀ k, g = some k → good k) → S.arrive t f g = .ok r → good r ∧ ρ r ≤ H
  /-- An arrival that changes the frame kept raises its rank. -/
  rises : ∀ t f k r, good f → good k → S.arrive t f (some k) = .ok r → r = k ∨ ρ k < ρ r

/-- The conditions with every arrival at an address of `A`. -/
theorem Rises.of_lands {S : Steps Fr E} {good : Fr → Prop} {ρ : Fr → Nat} {H : Nat} {A : List Nat}
    (entry : ∀ as, S.entry = .ok as → ∀ a ∈ as, a.1 ∈ A ∧ good a.2)
    (after : ∀ pc f as, good f → S.after pc f = .ok as → ∀ a ∈ as, a.1 ∈ A ∧ good a.2)
    (kept : ∀ t f g r, good f → (∀ k, g = some k → good k) → S.arrive t f g = .ok r →
      good r ∧ ρ r ≤ H)
    (rises : ∀ t f k r, good f → good k → S.arrive t f (some k) = .ok r → r = k ∨ ρ k < ρ r) :
    Rises S good ρ H A ∧ Leads S good (· ∈ A) :=
  ⟨⟨fun as h a ha => ⟨.inl (entry as h a ha).1, (entry as h a ha).2⟩,
      fun pc f as hf h a ha => ⟨.inl (after pc f as hf h a ha).1, (after pc f as hf h a ha).2⟩,
      kept, rises⟩,
    ⟨fun as h a ha => (entry as h a ha).1, fun pc f as hf h a ha => (after pc f as hf h a ha).1⟩⟩

/-! ## The two numbers that are weighed -/

/-- What an address adds: nothing where no frame is kept, and one more than the rank of the frame. -/
def weight (ρ : Fr → Nat) : Option Fr → Nat
  | none => 0
  | some f => ρ f + 1

/-- The sum of the weights of the addresses of a list. -/
def total (ρ : Fr → Nat) (k : Kept Fr) : List Nat → Nat
  | [] => 0
  | a :: A => weight ρ (k.frame a) + total ρ k A

/-- How many addresses of the list `A` are still to visit. -/
def waiting (A todo : List Nat) : Nat := todo.countP (· ∈ A)

theorem total_le {ρ : Fr → Nat} {H : Nat} {k : Kept Fr} (h : ∀ a f, k.frame a = some f → ρ f ≤ H)
    (A : List Nat) : total ρ k A ≤ A.length * (H + 1) := by
  induction A with
  | nil => exact Nat.zero_le _
  | cons a A ih =>
    have : weight ρ (k.frame a) ≤ H + 1 := by
      cases e : k.frame a with
      | none => exact Nat.zero_le _
      | some f => exact Nat.succ_le_succ (h a f e)
    simp only [total, List.length_cons, Nat.succ_mul]
    omega

/-- Keeping a frame that weighs more than what was there adds to the sum: at least one, where the
address is in the list. -/
theorem total_set {ρ : Fr → Nat} {k : Kept Fr} {t : Nat} {r : Fr}
    (h : weight ρ (k.frame t) < ρ r + 1) (A : List Nat) :
    total ρ k A + (if t ∈ A then 1 else 0) ≤ total ρ (k.set t r) A := by
  induction A with
  | nil => simp [total]
  | cons a A ih =>
    simp only [total, Kept.frame_set, List.mem_cons]
    by_cases e : a = t
    · subst e
      have hw : weight ρ (some r) = ρ r + 1 := rfl
      simp only [ite_true, true_or, hw]
      split at ih <;> omega
    · have e' : ¬ t = a := fun x => e x.symm
      simp only [e, e', ite_false, false_or]
      omega

section Run
variable [DecidableEq Fr]

/-! ## Following, with the visits counted -/

/-- `ReachesIn S pick n w w'`: from `w`, exactly `n` visits, each at an address that `pick` allows, none
of them stopped, lead to `w'`. -/
inductive ReachesIn (S : Steps Fr E) (pick : Choice) : Nat → Work Fr → Work Fr → Prop where
  | here (w : Work Fr) : ReachesIn S pick 0 w w
  | visit {n : Nat} {w w' w'' : Work Fr} {pc : Nat} :
      pick w.todo pc → visit S w pc = .ok w' → ReachesIn S pick n w' w'' →
      ReachesIn S pick (n + 1) w w''

/-- Some number of visits lead there exactly when some counted number of visits do. -/
theorem reaches_iff {S : Steps Fr E} {pick : Choice} {w w' : Work Fr} :
    Reaches S pick w w' ↔ ∃ n, ReachesIn S pick n w w' := by
  constructor
  · intro r
    induction r with
    | here w => exact ⟨0, .here w⟩
    | visit p v _ ih =>
      obtain ⟨n, h⟩ := ih
      exact ⟨n + 1, .visit p v h⟩
  · rintro ⟨n, r⟩
    induction r with
    | here w => exact .here w
    | visit p v _ ih => exact .visit p v ih

/-! ## What a choice of the next address has to do -/

/-- The next address is one of those still to visit, and where there are any, some address may be
taken. -/
structure Proper (pick : Choice) : Prop where
  waits : ∀ todo pc, pick todo pc → pc ∈ todo
  some : ∀ todo, todo ≠ [] → ∃ pc, pick todo pc

omit [DecidableEq Fr] in
theorem anyOrder_proper : Proper anyOrder where
  waits _ _ h := h
  some todo h := by
    cases todo with
    | nil => exact absurd rfl h
    | cons a _ => exact ⟨a, List.mem_cons_self⟩

omit [DecidableEq Fr] in
theorem inOrder_proper : Proper inOrder where
  waits _ _ h := anyOrder_of_inOrder h
  some todo h := by
    cases todo with
    | nil => exact absurd rfl h
    | cons a _ => exact ⟨a, rfl⟩

/-! ## What following keeps -/

/-- What holds of the work at every time: the frames kept are good, of rank at most `H`; and each
address still to visit has the property `P` and a frame kept. -/
structure Held (good : Fr → Prop) (ρ : Fr → Nat) (H : Nat) (P : Nat → Prop) (w : Work Fr) : Prop where
  frames : ∀ a f, w.kept.frame a = some f → good f ∧ ρ f ≤ H
  todo : ∀ a ∈ w.todo, P a ∧ ∃ f, w.kept.frame a = some f

variable {S : Steps Fr E} {good : Fr → Prop} {ρ : Fr → Nat} {H : Nat} {A : List Nat} {P : Nat → Prop}

/-- An arrival adds an address to those still to visit only where it adds to the sum. -/
theorem land_held (h : Rises S good ρ H A) {o : Origin} {w w' : Work Fr} {a : Nat × Fr}
    (hw : Held good ρ H P w) (ha : P a.1 ∧ good a.2) (hl : land S o w a = .ok w') :
    Held good ρ H P w' ∧
      waiting A w'.todo + total ρ w.kept A ≤ waiting A w.todo + total ρ w'.kept A := by
  unfold land at hl
  split at hl
  · cases hl
  · rename_i r hr
    split at hl
    · cases hl
      exact ⟨hw, Nat.le_refl _⟩
    · rename_i hne
      cases hl
      have hk := h.kept _ _ _ _ ha.2 (fun k e => (hw.frames _ _ e).1) hr
      have hr' : weight ρ (w.kept.frame a.1) < ρ r + 1 := by
        cases e : w.kept.frame a.1 with
        | none => exact Nat.succ_pos _
        | some k =>
          rw [e] at hr hne
          rcases h.rises _ _ _ _ ha.2 (hw.frames _ _ e).1 hr with rfl | hlt
          · exact absurd rfl hne
          · exact Nat.succ_lt_succ hlt
      refine ⟨⟨fun b f hf => ?_, fun b hb => ?_⟩, ?_⟩
      · dsimp only at hf
        rw [Kept.frame_set] at hf
        split at hf
        · cases hf
          exact hk
        · exact hw.frames b f hf
      · dsimp only at hb ⊢
        rw [Kept.frame_set]
        by_cases e : b = a.1
        · exact ⟨e ▸ ha.1, r, by simp [e]⟩
        · have hb' : b ∈ w.todo := by
            split at hb
            · exact hb
            · rcases List.mem_append.1 hb with hb | hb
              · exact hb
              · exact absurd (List.mem_singleton.1 hb) e
          simpa [e] using hw.todo b hb'
      · have ht := total_set hr' A
        dsimp only
        split
        · omega
        · simp only [waiting, List.countP_append, List.countP_singleton, decide_eq_true_eq] at *
          omega

/-- The same of a list of arrivals. -/
theorem landAll_held (h : Rises S good ρ H A) {o : Origin} {as : List (Nat × Fr)} :
    ∀ {w w' : Work Fr}, Held good ρ H P w → (∀ a ∈ as, P a.1 ∧ good a.2) →
      landAll S o w as = .ok w' →
      Held good ρ H P w' ∧
        waiting A w'.todo + total ρ w.kept A ≤ waiting A w.todo + total ρ w'.kept A := by
  induction as with
  | nil =>
    intro w w' hw _ hl
    cases hl
    exact ⟨hw, Nat.le_refl _⟩
  | cons a as ih =>
    intro w w' hw ha hl
    unfold landAll at hl
    split at hl
    · cases hl
    · rename_i w₁ h₁
      obtain ⟨g₁, l₁⟩ := land_held h hw (ha a List.mem_cons_self) h₁
      obtain ⟨g₂, l₂⟩ := ih g₁ (fun b hb => ha b (List.mem_cons_of_mem _ hb)) hl
      exact ⟨g₂, by omega⟩

/-- At the beginning no more addresses wait than the sum allows. -/
theorem start_held (h : Rises S good ρ H A) (hl : Leads S good P) {w : Work Fr}
    (hs : start S = .ok w) : Held good ρ H P w ∧ waiting A w.todo ≤ total ρ w.kept A := by
  unfold start at hs
  split at hs
  · cases hs
  · rename_i as he
    have h0 : Held good ρ H P (⟨[], []⟩ : Work Fr) :=
      ⟨fun _ _ x => (nomatch x), fun _ x => (nomatch x)⟩
    obtain ⟨g, l⟩ := landAll_held h h0 (fun a ha => ⟨hl.entry as he a ha, (h.entry as he a ha).2⟩) hs
    refine ⟨g, ?_⟩
    simp only [waiting, List.countP_nil, Nat.zero_add] at l ⊢
    omega

/-- A visit that is not stopped lowers what is weighed by at least one. -/
theorem visit_held (h : Rises S good ρ H A) (hl : Leads S good P)
    (hP : ∀ a, P a → a ∈ A ∨ Refuses S good a) {w w' : Work Fr} {pc : Nat}
    (hw : Held good ρ H P w) (hp : pc ∈ w.todo) (hv : visit S w pc = .ok w') :
    Held good ρ H P w' ∧
      waiting A w'.todo + total ρ w.kept A + 1 ≤ waiting A w.todo + total ρ w'.kept A := by
  obtain ⟨hpc, f, hf⟩ := hw.todo pc hp
  have hg := (hw.frames pc f hf).1
  unfold visit at hv
  rw [hf] at hv
  dsimp only at hv
  split at hv
  · cases hv
  · rename_i as ha
    have hA : pc ∈ A := by
      rcases hP pc hpc with hA | hr
      · exact hA
      · obtain ⟨e, he⟩ := hr f hg
        rw [ha] at he
        cases he
    have h0 : Held good ρ H P ⟨w.kept, w.todo.filter (· != pc)⟩ :=
      ⟨hw.frames, fun b hb => hw.todo b (List.mem_filter.1 hb).1⟩
    obtain ⟨g, l⟩ := landAll_held h h0
      (fun a hm => ⟨hl.after pc f as hg ha a hm, (h.after pc f as hg ha a hm).2⟩) hv
    refine ⟨g, ?_⟩
    have hc : waiting A (w.todo.filter (· != pc)) + 1 ≤ waiting A w.todo := by
      clear l g h0 hv ha
      unfold waiting
      generalize w.todo = l at hp
      induction l with
      | nil => cases hp
      | cons b l ih =>
        by_cases e : b = pc
        · subst e
          have : (l.filter (· != b)).countP (· ∈ A) ≤ l.countP (· ∈ A) :=
            List.Sublist.countP_le List.filter_sublist
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false,
            List.countP_cons, hA, decide_true, ite_true]
          omega
        · have hp' : pc ∈ l := by
            rcases List.mem_cons.1 hp with x | x
            · exact absurd x.symm e
            · exact x
          have := ih hp'
          have hb : (b != pc) = true := by simpa using e
          simp only [List.filter_cons, hb, ite_true, List.countP_cons]
          omega
    dsimp only at l
    omega

/-- After `n` visits, what is weighed has fallen by at least `n`. -/
theorem reachesIn_held (h : Rises S good ρ H A) (hl : Leads S good P)
    (hP : ∀ a, P a → a ∈ A ∨ Refuses S good a) {pick : Choice}
    (hpick : ∀ todo pc, pick todo pc → pc ∈ todo) {n : Nat} {w w' : Work Fr}
    (r : ReachesIn S pick n w w') (hw : Held good ρ H P w) :
    Held good ρ H P w' ∧
      n + waiting A w'.todo + total ρ w.kept A ≤ waiting A w.todo + total ρ w'.kept A := by
  induction r with
  | here => exact ⟨hw, by omega⟩
  | visit p v _ ih =>
    obtain ⟨g₁, l₁⟩ := visit_held h hl hP hw (hpick _ _ p) v
    obtain ⟨g₂, l₂⟩ := ih g₁
    exact ⟨g₂, by omega⟩

omit [DecidableEq Fr] in
/-- By the conditions, every arrival is at an address of `A`, or at one whose instruction is refused. -/
theorem Rises.leads (h : Rises S good ρ H A) :
    Leads S good fun a => a ∈ A ∨ Refuses S good a :=
  ⟨fun as e a ha => (h.entry as e a ha).1, fun pc f as hf e a ha => (h.after pc f as hf e a ha).1⟩

/-! ## The bound -/

/-- The visits made and the addresses of `A` that still wait are together within the bound. -/
theorem visits_and_waiting (h : Rises S good ρ H A) {pick : Choice}
    (hpick : ∀ todo pc, pick todo pc → pc ∈ todo) {n : Nat} {w₀ w : Work Fr}
    (hs : start S = .ok w₀) (r : ReachesIn S pick n w₀ w) :
    n + waiting A w.todo ≤ A.length * (H + 1) := by
  obtain ⟨g₀, l₀⟩ := start_held h h.leads hs
  obtain ⟨g, l⟩ := reachesIn_held h h.leads (fun _ x => x) hpick r g₀
  have := total_le (fun a f e => (g.frames a f e).2) A
  omega

/-- **In every order, following takes at most `A.length * (H + 1)` visits,** where the conditions hold
and the address taken is always one of those still to visit. -/
theorem visits_bounded (h : Rises S good ρ H A) {pick : Choice}
    (hpick : ∀ todo pc, pick todo pc → pc ∈ todo) {n : Nat} {w₀ w : Work Fr}
    (hs : start S = .ok w₀) (r : ReachesIn S pick n w₀ w) : n ≤ A.length * (H + 1) :=
  Nat.le_trans (Nat.le_add_right _ _) (visits_and_waiting h hpick hs r)

/-- That the address taken is one of those still to visit is needed. A choice that allows every address
can take one with no frame kept again and again, and such a visit does nothing: any number of visits
lead from the beginning to itself. -/
theorem waits_needed {w₀ : Work Fr} {pc : Nat} (hf : w₀.kept.frame pc = none)
    (hp : pc ∉ w₀.todo) (n : Nat) : ReachesIn S (fun _ _ => True) n w₀ w₀ := by
  induction n with
  | zero => exact .here w₀
  | succ n ih =>
    refine .visit (pc := pc) trivial ?_ ih
    have : w₀.todo.filter (· != pc) = w₀.todo :=
      List.filter_eq_self.2 fun a ha => by
        simp only [bne_iff_ne]
        rintro rfl
        exact hp ha
    simp [visit, hf, this]

/-! ## The solver -/

/-- Out of fuel after `n` visits means that `n` visits were made in order, and some address waits. -/
theorem iterate_outOfFuel :
    ∀ {n : Nat} {w w' : Work Fr}, iterate S n w = .outOfFuel w' →
      ReachesIn S inOrder n w w' ∧ w'.todo ≠ []
  | 0, w, w', h => by
    unfold iterate at h
    split at h
    · cases h
    · rename_i e
      cases h
      exact ⟨.here w, by simp [e]⟩
  | n + 1, w, w', h => by
    unfold iterate at h
    split at h
    · cases h
    · rename_i pc rest e
      split at h
      · cases h
      · rename_i w₁ v
        obtain ⟨r, t⟩ := iterate_outOfFuel h
        exact ⟨.visit (pc := pc) (by simp [inOrder, e]) v r, t⟩

theorem solve_outOfFuel {n : Nat} {w : Work Fr} (h : solve S n = .outOfFuel w) :
    ∃ w₀, start S = .ok w₀ ∧ ReachesIn S inOrder n w₀ w ∧ w.todo ≠ [] := by
  unfold solve at h
  split at h
  · cases h
  · rename_i w₀ hs
    exact ⟨w₀, hs, iterate_outOfFuel h⟩

omit [DecidableEq Fr] in
/-- An answer other than "out of fuel" is that of an outcome. -/
theorem Answer.outcome {a : Answer Fr E} (h : ∀ w, a ≠ .outOfFuel w) : ∃ o : Outcome Fr E, a = o.answer := by
  cases a with
  | kept k => exact ⟨.kept k, rfl⟩
  | stopped s => exact ⟨.stopped s, rfl⟩
  | outOfFuel w => exact absurd rfl (h w)

/-- **With more fuel than the bound, the solver is never out of fuel.** -/
theorem solve_ends (h : Rises S good ρ H A) {fuel : Nat} (hn : A.length * (H + 1) < fuel) :
    ∃ o : Outcome Fr E, solve S fuel = o.answer := by
  refine Answer.outcome fun w e => ?_
  obtain ⟨_, hs, r, _⟩ := solve_outOfFuel e
  have := visits_bounded h (fun _ _ => anyOrder_of_inOrder) hs r
  omega

/-- **With as much fuel as the bound, it is never out of fuel either,** where every arrival is at an
address of `A`. -/
theorem solve_ends_at (h : Rises S good ρ H A) (hl : Leads S good (· ∈ A)) {fuel : Nat}
    (hn : A.length * (H + 1) ≤ fuel) : ∃ o : Outcome Fr E, solve S fuel = o.answer := by
  refine Answer.outcome fun w e => ?_
  obtain ⟨w₀, hs, r, t⟩ := solve_outOfFuel e
  obtain ⟨g₀, l₀⟩ := start_held h hl hs
  obtain ⟨g, l⟩ := reachesIn_held h hl (fun _ => .inl) (fun _ _ => anyOrder_of_inOrder) r g₀
  have hb := total_le (fun a f e => (g.frames a f e).2) A
  have : 0 < waiting A w.todo := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ t
    exact List.countP_pos_iff.2 ⟨a, ha, by simpa using (g.todo a ha).1⟩
  omega

/-- Where the solver is not out of fuel, neither is the solver that ends with the checker. -/
theorem solveChecked_of_solve {fuel : Nat} (h : ∃ o : Outcome Fr E, solve S fuel = o.answer)
    (w : Work Fr) : solveChecked S fuel ≠ .outOfFuel w := by
  obtain ⟨o, h⟩ := h
  unfold solveChecked
  rw [h]
  cases o with
  | kept k =>
    simp only [Outcome.answer]
    split <;> exact fun e => nomatch e
  | stopped s => exact fun e => nomatch e

/-- The same of the solver that ends with the checker. -/
theorem solveChecked_ends (h : Rises S good ρ H A) {fuel : Nat} (hn : A.length * (H + 1) < fuel)
    (w : Work Fr) : solveChecked S fuel ≠ .outOfFuel w :=
  solveChecked_of_solve (solve_ends h hn) w

/-- And with as much fuel as the bound, where every arrival is at an address of `A`. -/
theorem solveChecked_ends_at (h : Rises S good ρ H A) (hl : Leads S good (· ∈ A)) {fuel : Nat}
    (hn : A.length * (H + 1) ≤ fuel) (w : Work Fr) : solveChecked S fuel ≠ .outOfFuel w :=
  solveChecked_of_solve (solve_ends_at h hl hn) w

/-! ## Every order -/

/-- From any work of which the invariant holds, visits that `pick` allows can be made to an end. -/
theorem endsBy_of_held (h : Rises S good ρ H A) {pick : Choice} (hpick : Proper pick) :
    ∀ (n : Nat) (w : Work Fr), Held good ρ H (fun a => a ∈ A ∨ Refuses S good a) w →
      waiting A w.todo + A.length * (H + 1) ≤ n + total ρ w.kept A → ∃ o, EndsBy S pick w o := by
  intro n
  induction n with
  | zero =>
    intro w hw hn
    by_cases ht : w.todo = []
    · exact ⟨_, w, .here w, .inl ⟨ht, rfl⟩⟩
    · obtain ⟨pc, hp⟩ := hpick.some _ ht
      cases v : visit S w pc with
      | error s => exact ⟨_, w, .here w, .inr ⟨pc, s, hp, v, rfl⟩⟩
      | ok w' =>
        obtain ⟨g, l⟩ := visit_held h h.leads (fun _ x => x) hw (hpick.waits _ _ hp) v
        have := total_le (fun a f e => (g.frames a f e).2) A
        omega
  | succ n ih =>
    intro w hw hn
    by_cases ht : w.todo = []
    · exact ⟨_, w, .here w, .inl ⟨ht, rfl⟩⟩
    · obtain ⟨pc, hp⟩ := hpick.some _ ht
      cases v : visit S w pc with
      | error s => exact ⟨_, w, .here w, .inr ⟨pc, s, hp, v, rfl⟩⟩
      | ok w' =>
        obtain ⟨g, l⟩ := visit_held h h.leads (fun _ x => x) hw (hpick.waits _ _ hp) v
        obtain ⟨o, w'', r, e⟩ := ih w' g (by omega)
        exact ⟨o, w'', .visit hp v r, e⟩

/-- **Following ends, whatever address is taken next.** With `visits_bounded` it says that no order goes
on without end: visits can always be made to an end, and there are never more than the bound. -/
theorem ends_in_every_order (h : Rises S good ρ H A) {pick : Choice} (hpick : Proper pick) :
    ∃ o, RunsBy S pick o := by
  cases hs : start S with
  | error s => exact ⟨_, .refusedAtEntry hs⟩
  | ok w =>
    obtain ⟨g, _⟩ := start_held h h.leads hs
    obtain ⟨o, e⟩ := endsBy_of_held h hpick _ w g (Nat.le_add_right _ _)
    exact ⟨o, runsBy_iff.2 (.inr ⟨w, hs, e⟩)⟩

end Run

end Codicil.Method
