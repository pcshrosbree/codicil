import Codicil.Method.Follow.Ends
import Codicil.Method.Whole

/-!
# When following a CIL method ends

`Codicil/Method/Whole.lean` follows a method with the four trees of the judgment on control flow, and
does not say that this ever ends. This module gives conditions under which it does, and a number of
visits that is enough. It is the general result of `Codicil/Method/Follow/Ends.lean`, at the merge of
types that the library uses.

**It reads no passage of the standard.** It argues from the definitions of the trees, of the merge and
of verifier-assignable-to, which carry their own sources.

**What is still given.** As in `Whole.lean`, the rule of each instruction is something supplied
(`Setting.rule`), and so are the test for verifier-assignable-to and the operations on the open
component of a frame.

**The conditions** (`Ending`):

* the test for verifier-assignable-to is right (`TestRight`);
* no class or delegate is declared to extend a managed pointer (`NoManagedBase`). It is weaker than
  `ObjectBases`, which `Whole.lean` needs for settling;
* there is a finite list `U` of types that following never leaves (`Within`): where the types of a frame
  are in `U`, so are those that the rule gives; so are the types with which a filter or a handler is
  entered; and `U` has the direct base class of each of its types, so that the merge stays in `U`;
* the open component has a rank that is bounded, and that every change where paths meet raises
  (`CarryRises`). A predicate `fits` says which components go with a stack of a given depth, for a
  component that has something for each item of the stack; and the rule keeps to it (`RuleFits`).

**What is proved.**

* `arrival_raises`: an arrival that changes the frame kept raises a slot of the stack, or leaves the
  stack and changes the component. A slot is raised to the arriving type, where the kept type is
  verifier-assignable-to it and not the other way round, or to a proper base class of the kept type.
* `rankType_raised`: with `U` finite, the types have a rank that both kinds of change raise. It counts
  the types of `U` that are verifier-assignable-to a type, and then how low the type stands on its chain
  of base classes. It serves also where a program makes a base class verifier-assignable-to its own
  subclass, which nothing forbids.
* `ends`: the conditions of `Follow/Ends.lean` hold, with an explicit bound on the ranks (`highest`).
* So in every order of the visits, and of the arrivals of each origin, following takes at most
  `starts.length * (highest + 1)` visits (`visits_within`), and visits can always be made to an end
  (`followed_or_stopped`); `Whole.solve` with more fuel is never out of fuel (`solve_not_outOfFuel`).
* `accepted_iff`: then a method is accepted exactly when it obeys the conditions that read no frame and
  is stopped in no order. That following ends in some order is no further demand. And every method is
  accepted or rejected (`accepted_or_rejected`).

**What is not proved.** That the rules of this library give only finitely many types for a method: no
list `U` is given for any of them. Until one is, nothing here says that following a method of real
instructions ends. It is not claimed either that the conditions are necessary, or that the bound is
near the number of visits that a method takes.

`Codicil/Method/Whole/Ends/Examples.lean` has methods that are never finished, each without one of the
conditions, and says of which conditions there is no such example. `Codicil/Method/Marks/Ends.lean`
proves `CarryRises` of the component of the judgment `method-marks`.
-/

namespace Codicil.Method.Whole

open Codicil Codicil.Types

variable {X R : Type}

/-! ## A changing arrival raises something -/

section Raising

variable {p : Program}

/-- What becomes of the type kept in a slot, `a`, where `c` arrives and the merge `b` is another type:
either `b` is the arriving type, and `a` is verifier-assignable-to it and not the other way round; or
`b` is a proper base class of `a`, further along its chain of base classes, and so of a smaller
height. -/
def Raised (h : Height p) (a c b : Ty) : Prop :=
  (b = c ∧ Verifier p a c ∧ ¬ Verifier p c a) ∨
    ((∃ ts, Line p a ts ∧ b ∈ ts) ∧ h.depth b < h.depth a)

/-- A type on the chain of base classes is the first one, or stands lower. -/
theorem line_depth (h : Height p) {a b : Ty} {ts : List Ty} (l : Line p a ts) (hb : b ∈ ts) :
    b = a ∨ h.depth b < h.depth a := by
  induction l with
  | root => exact .inl (List.mem_singleton.1 hb)
  | step e _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact .inl rfl
    · have := h.decreases _ _ e
      rcases ih hb with rfl | hlt
      · exact .inr this
      · exact .inr (Nat.lt_trans hlt this)

/-- The merge of two types keeps the type that was kept, or raises it. -/
theorem merge_raised (h : Height p) {a c b : Ty} (m : Merge p a c b) : b = a ∨ Raised h a c b := by
  rcases m with ⟨_, e⟩ | ⟨hn, hv, e⟩ | ⟨_, _, _, _, xs, ys, lx, _, f⟩
  · exact .inl e
  · exact .inr (.inl ⟨e, hv, hn⟩)
  · have hx := (firstCommon_mem f).1
    rcases line_depth h lx hx with e | hlt
    · exact .inl e
    · exact .inr (.inr ⟨⟨xs, lx, hx⟩, hlt⟩)

/-- The merge of two stacks keeps the stack that was kept, or raises a slot of it. -/
theorem stackMerge_raised (h : Height p) {ks ts us : StackState} (m : StackMerge p ks ts us) :
    us = ks ∨ ∃ (i : Nat) (a c b : Ty),
      ks[i]? = some a ∧ ts[i]? = some c ∧ us[i]? = some b ∧ Raised h a c b := by
  induction m with
  | empty => exact .inl rfl
  | @slot a c b _ _ _ e _ ih =>
    rcases merge_raised h e with rfl | hr
    · rcases ih with rfl | ⟨i, a', c', b', h1, h2, h3, h4⟩
      · exact .inl rfl
      · exact .inr ⟨i + 1, a', c', b', h1, h2, h3, h4⟩
    · exact .inr ⟨0, a, c, b, rfl, rfl, rfl, hr⟩

end Raising

/-- **An arrival that changes the frame kept.** Where the tree `arrival` replaces the frame `k` by
another frame `r`, the two stacks have one depth, and every slot of `k` is verifier-assignable-to the
slot of `r` at its place. And either some slot is raised, in one of the two ways of `Raised`, or the
stacks are equal and the open component has changed. -/
theorem arrival_raises {s : Setting X R} (hb : NoManagedBase s.program) (ht : TestRight s) {t : Nat}
    {f k r : Frame Ty X} (h : (steps s).arrive t f (some k) = .ok r) (hne : r ≠ k) :
    k.state.stack.length = r.state.stack.length ∧
    StackLE s.program k.state.stack r.state.stack ∧
    ((∃ (i : Nat) (a c b : Ty), k.state.stack[i]? = some a ∧ f.state.stack[i]? = some c ∧
        r.state.stack[i]? = some b ∧ Raised s.height a c b) ∨
      (r.state.stack = k.state.stack ∧ r.more ≠ k.more ∧
        s.carry.combine k.more f.more = some r.more)) := by
  obtain ⟨_, _, _, _, h5, h6⟩ := (arrive_ok_iff ht ..).1 h
  have m : StackMerge s.program k.state.stack f.state.stack r.state.stack := h5
  have c : s.carry.combine k.more f.more = some r.more := h6
  refine ⟨(stackMerge_length m).1, (stackMerge_upper hb m).1, ?_⟩
  rcases stackMerge_raised s.height m with e | hr
  · refine .inr ⟨e, fun hm => hne ?_, c⟩
    obtain ⟨⟨_⟩, _⟩ := r
    obtain ⟨⟨_⟩, _⟩ := k
    cases e
    cases hm
    rfl
  · exact .inl hr

/-! ## A rank on types -/

section Rank

variable {p : Program}

/-- The largest height of a type of the list. -/
def tallest (h : Height p) : List Ty → Nat
  | [] => 0
  | t :: U => max (h.depth t) (tallest h U)

theorem depth_le_tallest (h : Height p) {U : List Ty} {t : Ty} (ht : t ∈ U) :
    h.depth t ≤ tallest h U := by
  induction U with
  | nil => cases ht
  | cons u U ih =>
    simp only [tallest]
    rcases List.mem_cons.1 ht with rfl | ht
    · omega
    · have := ih ht
      omega

open Classical in
/-- How many types of the list are verifier-assignable-to a type. -/
noncomputable def countBelow (p : Program) (U : List Ty) (t : Ty) : Nat :=
  U.countP fun u => decide (Verifier p u t)

theorem countBelow_le (p : Program) (U : List Ty) (t : Ty) : countBelow p U t ≤ U.length :=
  List.countP_le_length

/-- What is verifier-assignable-to a type is so to every type above it. -/
theorem countBelow_mono {U : List Ty} {a b : Ty} (h : Verifier p a b) :
    countBelow p U a ≤ countBelow p U b := by
  refine List.countP_mono_left fun u _ hu => ?_
  have hu : Verifier p u a := by simpa using hu
  simpa using verifier_trans hu h

/-- A type of the list that is above another, and not below it, has more of the list below it: itself
at least. -/
theorem countBelow_lt {U : List Ty} {a b : Ty} (hb : b ∈ U) (h : Verifier p a b)
    (hn : ¬ Verifier p b a) : countBelow p U a < countBelow p U b := by
  induction U with
  | nil => cases hb
  | cons u U ih =>
    have hm : countBelow p U a ≤ countBelow p U b := countBelow_mono h
    by_cases e : u = b
    · subst e
      have h1 : countBelow p (u :: U) a = countBelow p U a := by simp [countBelow, hn]
      have h2 : countBelow p (u :: U) u = countBelow p U u + 1 := by
        have : Verifier p u u := .equal
        simp [countBelow, this]
      omega
    · have hb' : b ∈ U := by
        rcases List.mem_cons.1 hb with x | x
        · exact absurd x.symm e
        · exact x
      have hlt := ih hb'
      by_cases h1 : Verifier p u a
      · have h2 : Verifier p u b := verifier_trans h1 h
        simp only [countBelow, List.countP_cons, h1, h2, decide_true, ite_true] at hlt ⊢
        omega
      · simp only [countBelow, List.countP_cons, h1, decide_false, Bool.false_eq_true, ite_false]
          at hlt ⊢
        omega

/-- **The rank of a type** in a finite list `U`: first how many types of `U` are
verifier-assignable-to it, and then how far its height is from the largest. -/
noncomputable def rankType (h : Height p) (U : List Ty) (t : Ty) : Nat :=
  countBelow p U t * (tallest h U + 1) + (tallest h U - h.depth t)

/-- The highest rank that a type can have. -/
def topRank (h : Height p) (U : List Ty) : Nat := U.length * (tallest h U + 1) + tallest h U

theorem rankType_le (h : Height p) (U : List Ty) (t : Ty) : rankType h U t ≤ topRank h U := by
  have := Nat.mul_le_mul_right (tallest h U + 1) (countBelow_le p U t)
  unfold rankType topRank
  omega

/-- **Both ways in which a slot is raised raise the rank,** for a kept and an arriving type of `U`. It is
not asked that a base class is not verifier-assignable-to its subclass: then the two have the same number
of types below them, and the heights decide. -/
theorem rankType_raised (hp : NoManagedBase p) (h : Height p) {U : List Ty} {a c b : Ty} (ha : a ∈ U)
    (hc : c ∈ U) (hab : managed Reading.working a = false) (r : Raised h a c b) :
    rankType h U a < rankType h U b := by
  have hd := depth_le_tallest h ha
  unfold rankType
  rcases r with ⟨rfl, hv, hn⟩ | ⟨⟨ts, l, hb⟩, hlt⟩
  · have := Nat.mul_le_mul_right (tallest h U + 1) (countBelow_lt hc hv hn)
    rw [Nat.succ_mul] at this
    omega
  · have hm : managed Reading.working b = false := by
      clear hd hlt ha
      induction l with
      | root => rw [List.mem_singleton.1 hb]; exact hab
      | step e _ ih =>
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hab
        · exact ih (directBase_not_managed hp e) hb
    have := Nat.mul_le_mul_right (tallest h U + 1) (countBelow_mono (U := U) (verifier_line l hb hm))
    omega

/-- A managed pointer has no base class, so its slot is raised to the arriving type only. -/
theorem raised_managed {h : Height p} {a c b : Ty} (hm : managed Reading.working a = true)
    (r : Raised h a c b) : b = c ∧ Verifier p a c ∧ ¬ Verifier p c a := by
  rcases r with r | ⟨⟨ts, l, hb⟩, hlt⟩
  · exact r
  · exfalso
    have hn : directBase p a = none := by cases a <;> first | rfl | cases hm
    cases l with
    | root => rw [List.mem_singleton.1 hb] at hlt; exact Nat.lt_irrefl _ hlt
    | step e => rw [hn] at e; cases e

/-- The rank rises whatever the kept type is. -/
theorem rankType_lt (hp : NoManagedBase p) (h : Height p) {U : List Ty} {a c b : Ty} (ha : a ∈ U)
    (hc : c ∈ U) (r : Raised h a c b) : rankType h U a < rankType h U b := by
  cases hm : managed Reading.working a with
  | false => exact rankType_raised hp h ha hc hm r
  | true =>
    obtain ⟨rfl, hv, hn⟩ := raised_managed hm r
    have hd := depth_le_tallest h ha
    have := Nat.mul_le_mul_right (tallest h U + 1) (countBelow_lt hc hv hn)
    rw [Nat.succ_mul] at this
    unfold rankType
    omega

/-- The rank of a stack: the sum of the ranks of its types. -/
noncomputable def rankStack (h : Height p) (U : List Ty) : StackState → Nat
  | [] => 0
  | t :: ts => rankType h U t + rankStack h U ts

theorem rankStack_le (h : Height p) (U : List Ty) (ts : StackState) :
    rankStack h U ts ≤ ts.length * topRank h U := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    have := rankType_le h U t
    simp only [rankStack, List.length_cons, Nat.succ_mul]
    omega

/-- A merge that changes the stack kept raises its rank. -/
theorem stackMerge_rank (hp : NoManagedBase p) (h : Height p) {U : List Ty} {ks ts us : StackState}
    (m : StackMerge p ks ts us) (hk : ∀ t ∈ ks, t ∈ U) (ht : ∀ t ∈ ts, t ∈ U) :
    us = ks ∨ rankStack h U ks < rankStack h U us := by
  induction m with
  | empty => exact .inl rfl
  | slot e _ ih =>
    have i := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))
      fun x hx => ht x (List.mem_cons_of_mem _ hx)
    simp only [rankStack]
    rcases merge_raised h e with rfl | hr
    · rcases i with rfl | hlt
      · exact .inl rfl
      · exact .inr (by omega)
    · have := rankType_lt hp h (hk _ List.mem_cons_self) (ht _ List.mem_cons_self) hr
      rcases i with rfl | hlt <;> exact .inr (by omega)

/-- A list with the direct base class of each of its types has the merge of every two stacks over it. -/
theorem stackMerge_in {U : List Ty} (hU : ∀ t ∈ U, ∀ b, directBase p t = some b → b ∈ U)
    {ks ts us : StackState} (m : StackMerge p ks ts us) (hk : ∀ t ∈ ks, t ∈ U)
    (ht : ∀ t ∈ ts, t ∈ U) : ∀ t ∈ us, t ∈ U := by
  have line : ∀ {a ts}, Line p a ts → a ∈ U → ∀ b ∈ ts, b ∈ U := by
    intro a ts l
    induction l with
    | root => intro ha b hb; rw [List.mem_singleton.1 hb]; exact ha
    | step e _ ih =>
      intro ha b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ha
      · exact ih (hU _ ha _ e) b hb
  induction m with
  | empty => exact hk
  | slot e _ ih =>
    have i := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))
      fun x hx => ht x (List.mem_cons_of_mem _ hx)
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases e with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, xs, ys, lx, _, f⟩
      · exact hk _ List.mem_cons_self
      · exact ht _ List.mem_cons_self
      · exact line lx (hk _ List.mem_cons_self) _ (firstCommon_mem f).1
    · exact i x hx

end Rank

/-! ## The conditions -/

/-- Every type of the frame's stack is in the list. -/
def Over (U : List Ty) (f : Frame Ty X) : Prop := ∀ t ∈ f.state.stack, t ∈ U

/-- A property of every frame that a flow gives, to the next instruction or to a target. -/
def EachFrame (P : Frame Ty X → Prop) (fl : Flow Ty X) : Prop :=
  (∀ g, fl.next = some g → P g) ∧ ∀ j ∈ fl.jumps, P j.2

/-- Following stays within the list `U`. Of the entry of the method nothing is asked, since its stack is
empty (`entry_stack`). -/
structure Within (s : Setting X R) (U : List Ty) : Prop where
  /-- From a frame over `U`, the rule of an instruction of the method gives frames over `U`. -/
  rule : ∀ pc i f fl, pc ∈ s.given.code.starts → s.given.decoded pc = some i → Over U f →
    s.rule pc i f = .ok fl → EachFrame (Over U) fl
  /-- The types with which the exception mechanism enters a filter or a handler are in `U`. -/
  entered : ∀ e ∈ s.given.table, ∀ st, Flow.EntryStack s.given s.program e st → ∀ t ∈ st, t ∈ U
  /-- `U` has the direct base class of each of its types. Rule 3 of the merge can give any type of the
  chain of base classes. -/
  base : ∀ t ∈ U, ∀ b, directBase s.program t = some b → b ∈ U

/-- The depth of the stack with which a filter or a handler is entered. -/
def entryDepth : Entered → Nat
  | .catchHandler | .filter | .filteredHandler => 1
  | .finallyHandler | .faultHandler => 0

/-- What is asked of the open component. `fits n x` says that `x` can stand beside a stack of `n` items;
where the component has nothing to do with the stack it can hold always. `κ` is a rank of components,
bounded by `M` beside every stack of at most `depth` items. -/
structure CarryRises (c : Carry X) (fits : Nat → X → Prop) (κ : X → Nat) (depth M : Nat) : Prop where
  /-- The component at the entry of the method fits the empty stack. -/
  entry : fits 0 c.atEntry
  /-- That at the entry of a filter or a handler fits the stack there. -/
  handler : ∀ what n x, fits n x → fits (entryDepth what) (c.intoHandler what x)
  /-- Two that fit a depth combine to one that does. -/
  meets : ∀ n a b r, fits n a → fits n b → c.combine a b = some r → fits n r
  /-- The rank is bounded. -/
  bounded : ∀ n x, n ≤ depth → fits n x → κ x ≤ M
  /-- An arrival that changes the component kept raises its rank. -/
  rises : ∀ n a b r, fits n a → fits n b → c.combine a b = some r → r = a ∨ κ a < κ r

/-- The component fits the stack. -/
def Fitting (fits : Nat → X → Prop) (f : Frame Ty X) : Prop := fits f.state.stack.length f.more

/-- From a frame whose component fits its stack, the rule of an instruction of the method gives such
frames. -/
def RuleFits (s : Setting X R) (fits : Nat → X → Prop) : Prop :=
  ∀ pc i f fl, pc ∈ s.given.code.starts → s.given.decoded pc = some i → Fitting fits f →
    s.rule pc i f = .ok fl → EachFrame (Fitting fits) fl

/-- The conditions together. -/
structure Ending (s : Setting X R) (U : List Ty) (fits : Nat → X → Prop) (κ : X → Nat) (M : Nat) :
    Prop where
  test : TestRight s
  noManagedBase : NoManagedBase s.program
  within : Within s U
  carry : CarryRises s.carry fits κ s.given.maxStack M
  rule : RuleFits s fits

/-! ## What following keeps -/

/-- The frames that following meets under the conditions. -/
def Good (U : List Ty) (fits : Nat → X → Prop) (f : Frame Ty X) : Prop := Over U f ∧ Fitting fits f

/-- The rank of a frame: that of its stack and that of its component. -/
noncomputable def rankFrame (s : Setting X R) (U : List Ty) (κ : X → Nat) (f : Frame Ty X) : Nat :=
  rankStack s.height U f.state.stack + κ f.more

/-- **The highest rank.** For each slot of the maximum stack, the highest rank of a type, which is
`U.length * (tallest + 1) + tallest`; and the bound of the component. -/
def highest (s : Setting X R) (U : List Ty) (M : Nat) : Nat :=
  s.given.maxStack * topRank s.height U + M

/-- What a tree gives is what it accepts with. -/
theorem accepts_of_ofResult {sh : Shape Flow.Clause} {α : Type} {t : Rule Flow.Clause α sh} {a : α}
    (h : (ofResult t.run : Except (Refusal R) α) = .ok a) : t.Accepts a := by
  refine (Rule.run_ok_iff _ _).2 ?_
  cases e : t.run with
  | ok b => rw [e] at h; cases h; rfl
  | fail cs => rw [e] at h; cases h

/-- The entry gives one arrival, at address 0, with an empty stack and the component at the entry. -/
theorem entry_stack {s : Setting X R} {as : List (Nat × Frame Ty X)} (h : (steps s).entry = .ok as) :
    as = [(0, ⟨⟨[]⟩, s.carry.atEntry⟩)] := by
  have a := accepts_of_ofResult (R := R) (t := Flow.method s.given s.carry) h
  simp only [Flow.method, Rule.Accepts] at a
  exact a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The stack with which an entry of the table is entered has the depth that `entryDepth` says. -/
theorem entryStack_length {g : Given Ty} {p : Program} {e : Exceptions.Entry Nat} {st : List Ty}
    (h : Flow.EntryStack g p e st) : st.length = entryDepth (Flow.entryEntered e) := by
  unfold Flow.EntryStack at h
  unfold Flow.entryEntered
  cases he : e.handler <;> rw [he] at h <;> dsimp only at h
  · obtain ⟨_, _, _, _, rfl⟩ := h
    rfl
  all_goals subst h; rfl

section Conditions

variable {s : Setting X R} {U : List Ty} {fits : Nat → X → Prop} {κ : X → Nat} {M : Nat}

/-- An instruction where none begins is refused, whatever the frame. -/
theorem refused_outside (good : Frame Ty X → Prop) {pc : Nat} (h : pc ∉ s.given.code.starts) :
    Refuses (steps s) good pc :=
  fun _ _ => ⟨.noInstruction pc, by simp [steps, h]⟩

/-- Every arrival of an instruction at a good frame is good. -/
theorem after_good (h : Ending s U fits κ M) {pc : Nat} {f : Frame Ty X}
    {as : List (Nat × Frame Ty X)} (hf : Good U fits f) (ha : (steps s).after pc f = .ok as) :
    ∀ a ∈ as, Good U fits a.2 := by
  unfold steps at ha
  dsimp only at ha
  split at ha
  · rename_i hpc
    split at ha
    · cases ha
    · rename_i i hi
      split at ha
      · cases ha
      · rename_i fl hr
        have hU := h.within.rule pc i f fl hpc hi hf.1 hr
        have hF := h.rule pc i f fl hpc hi hf.2 hr
        have ac := accepts_of_ofResult ha
        simp only [Flow.instruction, Rule.Accepts] at ac
        intro a hm
        rw [ac.2.2.2] at hm
        rcases (Flow.mem_arrivalsFrom ..).1 hm with ⟨g, hg, rfl⟩ | hj | ⟨_, e, he, _, st, hs, rfl⟩ |
          ⟨_, e, he, hh, _, rfl⟩ | ⟨_, j, hj, e, he, _, _, _, rfl⟩
        · exact ⟨hU.1 g hg, hF.1 g hg⟩
        · exact ⟨hU.2 a hj, hF.2 a hj⟩
        · refine ⟨h.within.entered e he st hs, ?_⟩
          show fits st.length _
          rw [entryStack_length hs]
          exact h.carry.handler _ _ _ hf.2
        · refine ⟨h.within.entered e he _ ?_, h.carry.handler .filteredHandler _ _ hf.2⟩
          unfold Exceptions.Entry.hasFilter at hh
          unfold Flow.EntryStack
          cases x : e.handler <;> rw [x] at hh <;> first | rfl | cases hh
        · exact ⟨fun _ x => (nomatch x), h.carry.handler .finallyHandler _ _ (hF.2 j hj)⟩
  · cases ha

/-- What an arrival leaves kept is good, and its rank is within the bound. -/
theorem arrive_good (h : Ending s U fits κ M) {t : Nat} {f r : Frame Ty X} {o : Option (Frame Ty X)}
    (hf : Good U fits f) (ho : ∀ k, o = some k → Good U fits k)
    (ha : (steps s).arrive t f o = .ok r) :
    Good U fits r ∧ rankFrame s U κ r ≤ highest s U M := by
  obtain ⟨h1, _, h3, _, h5, h6⟩ := (arrive_ok_iff h.test ..).1 ha
  have key : Good U fits r ∧ r.state.stack.length = f.state.stack.length := by
    cases o with
    | none =>
      have e : r.state.stack = f.state.stack := h5
      have m : f.more = r.more := Option.some.inj h6
      refine ⟨⟨?_, ?_⟩, by rw [e]⟩
      · unfold Over
        rw [e]
        exact hf.1
      · unfold Fitting
        rw [e, ← m]
        exact hf.2
    | some k =>
      have m : StackMerge s.program k.state.stack f.state.stack r.state.stack := h5
      have c : s.carry.combine k.more f.more = some r.more := h6
      have hk := ho k rfl
      have l := stackMerge_length m
      refine ⟨⟨stackMerge_in h.within.base m hk.1 hf.1, ?_⟩, l.2.symm⟩
      have k1 : fits r.state.stack.length k.more := l.1 ▸ hk.2
      have k2 : fits r.state.stack.length f.more := l.2 ▸ hf.2
      exact h.carry.meets _ _ _ _ k1 k2 c
  obtain ⟨hg, hl⟩ := key
  refine ⟨hg, ?_⟩
  have hd : r.state.stack.length ≤ s.given.maxStack := hl ▸ h1
  have a := rankStack_le s.height U r.state.stack
  have b := Nat.mul_le_mul_right (topRank s.height U) hd
  have c := h.carry.bounded _ _ hd hg.2
  unfold rankFrame highest
  omega

/-- An arrival that changes the frame kept raises its rank. -/
theorem arrive_rises (h : Ending s U fits κ M) {t : Nat} {f k r : Frame Ty X}
    (hf : Good U fits f) (hk : Good U fits k) (ha : (steps s).arrive t f (some k) = .ok r) :
    r = k ∨ rankFrame s U κ k < rankFrame s U κ r := by
  obtain ⟨_, _, _, _, h5, h6⟩ := (arrive_ok_iff h.test ..).1 ha
  have m : StackMerge s.program k.state.stack f.state.stack r.state.stack := h5
  have c : s.carry.combine k.more f.more = some r.more := h6
  have l := stackMerge_length m
  have k1 : fits r.state.stack.length k.more := l.1 ▸ hk.2
  have k2 : fits r.state.stack.length f.more := l.2 ▸ hf.2
  unfold rankFrame
  rcases stackMerge_rank h.noManagedBase s.height m hk.1 hf.1 with e | hlt <;>
    rcases h.carry.rises _ _ _ _ k1 k2 c with e' | hlt'
  · refine .inl ?_
    obtain ⟨⟨_⟩, _⟩ := r
    obtain ⟨⟨_⟩, _⟩ := k
    cases e
    cases e'
    rfl
  · exact .inr (by rw [e]; omega)
  · exact .inr (by rw [e']; omega)
  · exact .inr (by omega)

/-- **The steps of a method meet the conditions of `Codicil/Method/Follow/Ends.lean`,** with the
instruction starts as the addresses, and the highest rank as an explicit number. An arrival at an
address where no instruction starts is not excluded: a visit there is refused. -/
theorem ends (h : Ending s U fits κ M) :
    Rises (steps s) (Good U fits) (rankFrame s U κ) (highest s U M) s.given.code.starts where
  entry as ha a hm := by
    rw [entry_stack ha] at hm
    cases List.mem_singleton.1 hm
    exact ⟨(Decidable.em _).imp_right (refused_outside _), fun _ x => (nomatch x), h.carry.entry⟩
  after pc f as hf ha a hm :=
    ⟨(Decidable.em _).imp_right (refused_outside _), after_good h hf ha a hm⟩
  kept _ _ _ _ hf hg ha := arrive_good h hf hg ha
  rises _ _ _ _ hf hk ha := arrive_rises h hf hk ha

end Conditions

/-! ## Every order of the arrivals too -/

/-- The conditions do not depend on the order in which an origin gives its arrivals. -/
theorem rises_reordered {Fr E : Type} {S S' : Steps Fr E} (h : Reordered S S') {good : Fr → Prop}
    {ρ : Fr → Nat} {H : Nat} {A : List Nat} (r : Rises S good ρ H A) : Rises S' good ρ H A := by
  have refuses : ∀ t, Refuses S good t → Refuses S' good t := by
    intro t ht f hf
    obtain ⟨e, he⟩ := ht f hf
    exact ⟨e, h.afterRefused _ _ _ he⟩
  refine ⟨fun as' e' a ha => ?_, fun pc f as' hf e' a ha => ?_, ?_, ?_⟩
  · obtain ⟨as, e, p⟩ := h.symm.entry _ e'
    obtain ⟨h1, h2⟩ := r.entry _ e a (p.mem_iff.2 ha)
    exact ⟨h1.imp_right (refuses _), h2⟩
  · obtain ⟨as, e, p⟩ := h.symm.after _ _ _ e'
    obtain ⟨h1, h2⟩ := r.after _ _ _ hf e a (p.mem_iff.2 ha)
    exact ⟨h1.imp_right (refuses _), h2⟩
  · rw [h.arrive]; exact r.kept
  · rw [h.arrive]; exact r.rises

/-! ## What follows for a method -/

section Results

variable [DecidableEq X] {s : Setting X R} {U : List Ty} {fits : Nat → X → Prop} {κ : X → Nat} {M : Nat}

/-- **In every order of the visits and of the arrivals of each origin, following takes at most
`starts.length * (highest + 1)` visits.** -/
theorem visits_within (h : Ending s U fits κ M) {S' : Steps (Frame Ty X) (Refusal R)}
    (hr : Reordered (steps s) S') {n : Nat} {w₀ w : Work (Frame Ty X)} (hs : start S' = .ok w₀)
    (r : ReachesIn S' anyOrder n w₀ w) :
    n ≤ s.given.code.starts.length * (highest s U M + 1) :=
  visits_bounded (rises_reordered hr (ends h)) anyOrder_proper.waits hs r

/-- Following ends in every such order: with frames kept, or stopped. -/
theorem followed_or_stopped (h : Ending s U fits κ M) {S' : Steps (Frame Ty X) (Refusal R)}
    (hr : Reordered (steps s) S') {pick : Choice} (hp : Proper pick) : ∃ o, RunsBy S' pick o :=
  ends_in_every_order (rises_reordered hr (ends h)) hp

/-- **The solver with more fuel than the bound is never out of fuel.** -/
theorem solve_not_outOfFuel [DecidableEq R] (h : Ending s U fits κ M) {fuel : Nat}
    (hn : s.given.code.starts.length * (highest s U M + 1) < fuel) (w : Work (Frame Ty X)) :
    solve s fuel ≠ .checked (.outOfFuel w) := by
  intro e
  unfold solve at e
  split at e
  · exact solveChecked_ends (ends h) hn w (Solved.checked.inj e)
  · cases e

/-- **Under the conditions, accepted means that every instruction obeys the conditions that read no
frame, and that following is stopped in no order.** `Accepted` asks as well that following ends in some
order with frames kept. That follows: some order ends, and it is not stopped. -/
theorem accepted_iff (h : Ending s U fits κ M) :
    Accepted s ↔ Lexical s.given ∧ ∀ st, ¬ Stopped s st := by
  refine ⟨fun a => ⟨a.1, a.2.2⟩, fun ⟨hl, hn⟩ => ⟨hl, ?_, hn⟩⟩
  obtain ⟨o, ho⟩ := followed_or_stopped h (.refl _) anyOrder_proper
  cases o with
  | kept k => exact ⟨k, ho⟩
  | stopped st => exact absurd ⟨_, .refl _, ho⟩ (hn st)

/-- So, under the conditions, every method is accepted or rejected. It is never both
(`not_accepted_and_rejected`). -/
theorem accepted_or_rejected (h : Ending s U fits κ M) : Accepted s ∨ Rejected s := by
  by_cases hr : Rejected s
  · exact .inr hr
  · refine .inl ((accepted_iff h).2 ⟨?_, fun st hs => hr (.inr ⟨st, hs⟩)⟩)
    exact Classical.byContradiction fun hl => hr (.inl hl)

end Results

end Codicil.Method.Whole
