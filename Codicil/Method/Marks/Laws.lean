import Codicil.Method.Marks
import Codicil.Method.Whole

/-!
# The component as a `Carry`, and what is proved of it

`Codicil/Method/Marks.lean` gives the component at the entry of a method, where two paths meet, and
where a filter or a handler is entered. `carry` puts the three together as the operations that the
judgment on control flow takes (`Carry`). This module proves:

* each tree gives its function at every input, so that `carry` is what the trees say
  (`entry_run`, `instruction_run`, `meeting_run`, `handler_run`);
* the meeting is commutative, associative and idempotent, and so `carry` meets the three conditions
  under which the arrivals of a method settle (`carry_settles`; `Whole.CarrySettles`);
* two components always combine, so the clause `combine` of the judgment on control flow never fails
  with this component (`combineMore_some`, `arrival_combine`), and finding F-326 has no effect;
* where no constructor is owed, no item is marked as an uninitialized `this` (`Tidy`): it holds at
  the entry, and an instruction, a meeting and an entry of a handler keep it. So whether a constructor
  is owed need not be asked of a call that constructs `this` (`afterInstruction_guard`);
* nothing gets easier as paths meet. `Below a b` says that `b` holds what `a` holds, met with something
  more. An instruction and an entry of a handler keep it, for two stacks of one depth; and what the
  component says of an uninitialized `this` stays true above, and what it says of the result of
  `ldarg 0` stays true below.

It is not claimed that following a method ends. No method is followed here; the examples do that.
-/

namespace Codicil.Method.Marks

open Codicil Codicil.Types

/-! ## The trees, and the operations on the component -/

theorem entry_run (d : Declared) : (entry d).run = .ok (atEntry d) := rfl
theorem instruction_run (i : Seen) (t : Tracked) :
    (instruction i t).run = .ok (afterInstruction i t) := rfl
theorem meeting_run (kept arriving : Tracked) :
    (meeting kept arriving).run = .ok (combine kept arriving) := rfl
theorem handler_run (what : Entered) (t : Tracked) :
    (handler what t).run = .ok (intoHandler what t) := rfl

/-- The operations on the open component of a frame, for a method declared as `d`. -/
def carry (d : Declared) : Carry Tracked where
  atEntry := atEntry d
  combine kept arriving := some (combine kept arriving)
  intoHandler := intoHandler

/-! ## The meeting -/

theorem Mark.meet_comm (a b : Mark) : Mark.meet a b = Mark.meet b a := by
  simp [Mark.meet, Bool.and_comm, Bool.or_comm]

theorem Mark.meet_assoc (a b c : Mark) :
    Mark.meet (Mark.meet a b) c = Mark.meet a (Mark.meet b c) := by
  simp [Mark.meet, Bool.and_assoc, Bool.or_assoc]

theorem Mark.meet_self (a : Mark) : Mark.meet a a = a := by simp [Mark.meet]

private theorem cons_eq {a b : Mark} {xs ys : List Mark} (h : a = b) (h' : xs = ys) :
    a :: xs = b :: ys := by rw [h, h']

theorem meetStacks_comm (xs ys : List Mark) : meetStacks xs ys = meetStacks ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => exact cons_eq (Mark.meet_comm x y) (ih ys)

theorem meetStacks_assoc (xs ys zs : List Mark) :
    meetStacks (meetStacks xs ys) zs = meetStacks xs (meetStacks ys zs) := by
  induction xs generalizing ys zs with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      cases zs with
      | nil => rfl
      | cons z zs => exact cons_eq (Mark.meet_assoc x y z) (ih ys zs)

theorem meetStacks_self (xs : List Mark) : meetStacks xs xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact cons_eq (Mark.meet_self x) ih

/-- It does not matter which of the two is kept and which arrives. -/
theorem combine_comm (a b : Tracked) : combine a b = combine b a := by
  simp [combine, Bool.or_comm, meetStacks_comm a.stack]

/-- Nor in which order three arrive. -/
theorem combine_assoc (a b c : Tracked) : combine (combine a b) c = combine a (combine b c) := by
  simp [combine, Bool.or_assoc, meetStacks_assoc]

/-- A component that arrives where it is kept changes nothing. -/
theorem combine_self (a : Tracked) : combine a a = a := by
  simp [combine, meetStacks_self]

/-- **The component settles**, in the sense of `Codicil/Method/Whole.lean`: with this carry the arrivals
of a method settle, under the conditions of `Whole.steps_settle` on the program and the test. -/
theorem carry_settles (d : Declared) : Whole.CarrySettles (carry d) := by
  refine ⟨fun a => ?_, fun a b c h => ?_, fun r f g r' h h' => ?_⟩
  · exact congrArg some (combine_self a)
  · cases Option.some.inj h
    show some _ = some _
    rw [combine_assoc, combine_self]
  · have h : combine r f = r := Option.some.inj h
    cases Option.some.inj h'
    show some _ = some _
    rw [combine_assoc, combine_comm g f, ← combine_assoc, h]

/-! ## Two components always combine -/

/-- The combination that the tree `arrival` of the judgment on control flow asks for is always there. -/
theorem combineMore_some (d : Declared) (kept : Option (Frame Ty Tracked))
    (arriving : Frame Ty Tracked) :
    ∃ t, Flow.combineMore (carry d) kept arriving = some t := by
  cases kept with
  | none => exact ⟨_, rfl⟩
  | some f => exact ⟨_, rfl⟩

/-- So its clause `combine` never fails. -/
theorem arrival_combine {p : Program} (d : Declared) (g : Given Ty) (h : Height p)
    (test : Ty → Ty → Bool) (target : Nat) (arriving : Frame Ty Tracked)
    (kept : Option (Frame Ty Tracked)) :
    ¬ (Flow.arrival g (carry d) h test target arriving kept).Fails .combine := by
  obtain ⟨t, ht⟩ := combineMore_some d kept arriving
  simp [Flow.arrival, Rule.Fails, ht]

/-! ## Where no constructor is owed, no value is an uninitialized `this` -/

/-- Where no constructor is owed on any path, no item is marked as an uninitialized `this`. -/
def Tidy (t : Tracked) : Prop := t.owed = false → ∀ m ∈ t.stack, m.raw = false

theorem atEntry_tidy (d : Declared) : Tidy (atEntry d) := fun _ _ h => nomatch h

theorem intoHandler_tidy (what : Entered) (t : Tracked) : Tidy (intoHandler what t) := by
  intro _ m h
  cases what <;> simp [intoHandler, entryMarks] at h <;> rw [h] <;> rfl

theorem combine_tidy {a b : Tracked} (ha : Tidy a) (hb : Tidy b) : Tidy (combine a b) := by
  intro h m hm
  simp only [combine, Bool.or_eq_false_iff] at h
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hm
  simp only [combine, meetStacks, List.getElem_zipWith, Mark.meet, Bool.or_eq_false_iff]
  exact ⟨ha h.1 _ (List.getElem_mem _), hb h.2 _ (List.getElem_mem _)⟩

/-- The mark that is read at any place of a tidy component. -/
theorem Tidy.markAt {t : Tracked} (ht : Tidy t) (h : t.owed = false) (n : Nat) :
    (markAt t n).raw = false := by
  unfold Marks.markAt
  rw [List.getD_eq_getElem?_getD]
  cases e : t.stack[n]? with
  | none => rfl
  | some m => exact ht h m (List.mem_of_getElem? e)

theorem putMark_raw {t : Tracked} (ht : Tidy t) (h : t.owed = false) (i : Seen) :
    (putMark i t).raw = false := by
  unfold putMark
  split
  · exact h
  · split
    · exact ht.markAt h 0
    · rfl

/-- The call that constructs `this` puts neutral marks: it is neither `ldarg` nor `dup`. -/
theorem putMark_of_constructs {i : Seen} {t : Tracked} (h : constructs i t = true) :
    putMark i t = .neutral := by
  have hn : i.decoded.name = .call := ((constructs_iff i t).1 h).1.1
  simp [putMark, loadsArgument0, hn]

theorem afterInstruction_tidy {t : Tracked} (ht : Tidy t) (i : Seen) :
    Tidy (afterInstruction i t) := by
  intro h m hm
  simp only [afterInstruction, leftMarks, List.mem_append, List.mem_replicate] at h hm
  cases hc : constructs i t with
  | true =>
    simp only [hc, ite_true, List.mem_map] at hm
    rcases hm with ⟨_, rfl⟩ | ⟨x, _, rfl⟩
    · rw [putMark_of_constructs hc]; rfl
    · rfl
  | false =>
    simp only [hc, Bool.not_false, Bool.and_true] at h
    simp only [hc, Bool.false_eq_true, ite_false] at hm
    rcases hm with ⟨_, rfl⟩ | hm
    · exact putMark_raw ht h i
    · exact ht h m (List.mem_of_mem_drop hm)

/-- In a tidy component where no constructor is owed, a call that constructs `this` does what any other
instruction does that puts items with neither mark. So `Constructs` need not ask that a constructor is
owed. -/
theorem afterInstruction_guard {t : Tracked} (ht : Tidy t) (h : t.owed = false) (i : Seen) :
    afterInstruction i t =
      { owed := false, stack := List.replicate i.put (putMark i t) ++ t.stack.drop i.taken } := by
  have e : leftMarks i t = t.stack.drop i.taken := by
    unfold leftMarks
    split
    · refine (List.map_congr_left fun m hm => ?_).trans (List.map_id _)
      have := ht h m (List.mem_of_mem_drop hm)
      cases m
      simp_all [Mark.cleared]
    · rfl
  simp [afterInstruction, h, e]

/-- After an instruction a constructor is owed exactly if one was before, unless the instruction is a
call of a constructor of the base class, or of a different one of the own class. A constructor of
System.Object has no constructor of a base class to call. So, under finding F-212's working choice, it
can return only after a call of a different constructor of its own. -/
theorem owed_after {i : Seen} (h : ¬ CallsConstructor i) (t : Tracked) :
    (afterInstruction i t).owed = t.owed := by
  have : constructs i t = false := by
    cases e : constructs i t with
    | false => rfl
    | true => exact absurd ((constructs_iff i t).1 e).1 h
  simp [afterInstruction, this]

/-! ## Nothing gets easier as paths meet -/

/-- `Below a b`: meeting `a` with `b` gives `b`. So `b` is what is kept where `a` has met others. -/
def Below (a b : Tracked) : Prop := combine a b = b

theorem Below.refl (a : Tracked) : Below a a := combine_self a

theorem Below.trans {a b c : Tracked} (h : Below a b) (h' : Below b c) : Below a c := by
  unfold Below at *
  rw [← h', ← combine_assoc, h]

/-- What is kept where two components meet is above both, -/
theorem below_combine (a b : Tracked) : Below a (combine a b) ∧ Below b (combine a b) := by
  unfold Below
  constructor
  · rw [← combine_assoc, combine_self]
  · rw [combine_comm a b, ← combine_assoc, combine_self]

/-- and below whatever is above both. -/
theorem combine_below {a b c : Tracked} (h : Below a c) (h' : Below b c) : Below (combine a b) c := by
  unfold Below at *
  rw [combine_assoc, h', h]

/-- A mark that has met the other. -/
def Mark.Below (a b : Mark) : Prop := Mark.meet a b = b

theorem Mark.below_iff (a b : Mark) :
    Mark.Below a b ↔ (a.raw = true → b.raw = true) ∧ (b.direct = true → a.direct = true) := by
  obtain ⟨d, r⟩ := a
  obtain ⟨d', r'⟩ := b
  cases d <;> cases r <;> cases d' <;> cases r' <;> simp [Mark.Below, Mark.meet]

theorem below_owed {a b : Tracked} (h : Below a b) (ho : a.owed = true) : b.owed = true := by
  have : (a.owed || b.owed) = b.owed := congrArg Tracked.owed h
  simpa [ho] using this.symm

theorem below_stack {a b : Tracked} (h : Below a b) : meetStacks a.stack b.stack = b.stack :=
  congrArg Tracked.stack h

/-- The marks at each place stand so, for two stacks of one depth. -/
theorem below_markAt {a b : Tracked} (h : Below a b) (l : a.stack.length = b.stack.length) (n : Nat) :
    Mark.Below (markAt a n) (markAt b n) := by
  have hs := below_stack h
  unfold markAt Mark.Below
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hn : n < b.stack.length
  · have e : (meetStacks a.stack b.stack)[n]? = b.stack[n]? := by rw [hs]
    have hn' : n < a.stack.length := l ▸ hn
    simp only [meetStacks, List.getElem?_zipWith, List.getElem?_eq_getElem hn,
      List.getElem?_eq_getElem hn'] at e
    simpa [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn'] using e
  · have hn' : ¬ n < a.stack.length := l ▸ hn
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hn), List.getElem?_eq_none (Nat.le_of_not_lt hn')]
    rfl

/-- What is guaranteed above is guaranteed below, whatever the depths. -/
theorem below_direct {a b : Tracked} (h : Below a b) {n : Nat} (hd : (markAt b n).direct = true) :
    (markAt a n).direct = true := by
  have hs := below_stack h
  unfold markAt at *
  rw [List.getD_eq_getElem?_getD] at *
  rw [← hs, meetStacks, List.getElem?_zipWith] at hd
  cases ea : a.stack[n]? with
  | none => simp [ea, Mark.neutral] at hd
  | some x =>
    cases eb : b.stack[n]? with
    | none => simp [ea, eb, Mark.neutral] at hd
    | some y =>
      simp only [ea, eb, Option.getD_some, Mark.meet, Bool.and_eq_true] at hd
      exact hd.1

/-- An instruction that constructs `this` above does so below. -/
theorem constructs_below {a b : Tracked} (h : Below a b) {i : Seen} (hc : constructs i b = true) :
    constructs i a = true := by
  obtain ⟨h1, h2, h3⟩ := (constructs_iff i b).1 hc
  exact (constructs_iff i a).2 ⟨h1, h2, below_direct h h3⟩

theorem putMark_below {a b : Tracked} (h : Below a b) (l : a.stack.length = b.stack.length)
    (i : Seen) : Mark.Below (putMark i a) (putMark i b) := by
  unfold putMark
  split
  · exact (Mark.below_iff _ _).2 ⟨below_owed h, fun _ => rfl⟩
  · split
    · exact below_markAt h l 0
    · rfl

theorem meetStacks_length (xs ys : List Mark) (l : xs.length = ys.length) :
    (meetStacks xs ys).length = ys.length := by
  simp [meetStacks, l]

theorem leftMarks_length (i : Seen) (t : Tracked) :
    (leftMarks i t).length = t.stack.length - i.taken := by
  unfold leftMarks
  split <;> simp

/-- The two stacks after the instruction have one depth again. -/
theorem afterInstruction_length {a b : Tracked} (l : a.stack.length = b.stack.length) (i : Seen) :
    (afterInstruction i a).stack.length = (afterInstruction i b).stack.length := by
  simp [afterInstruction, leftMarks_length, l]

theorem meetStacks_cleared {xs ys : List Mark} (h : meetStacks xs ys = ys) :
    meetStacks (xs.map .cleared) (ys.map .cleared) = ys.map .cleared ∧
      meetStacks (xs.map .cleared) ys = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [meetStacks]
  | cons x xs ih =>
    cases ys with
    | nil => simp [meetStacks]
    | cons y ys =>
      simp only [meetStacks, List.zipWith_cons_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨i1, i2⟩ := ih h2
      obtain ⟨d, r⟩ := x
      obtain ⟨d', r'⟩ := y
      simp only [meetStacks, List.map_cons, List.zipWith_cons_cons, List.cons.injEq] at i1 i2 ⊢
      refine ⟨⟨?_, i1⟩, ?_, i2⟩ <;>
        simp_all [Mark.meet, Mark.cleared]

theorem leftMarks_below {a b : Tracked} (h : Below a b) (i : Seen) :
    meetStacks (leftMarks i a) (leftMarks i b) = leftMarks i b := by
  have hd : meetStacks (a.stack.drop i.taken) (b.stack.drop i.taken) = b.stack.drop i.taken := by
    rw [meetStacks, ← List.drop_zipWith]
    exact congrArg (List.drop i.taken) (below_stack h)
  unfold leftMarks
  cases hb : constructs i b with
  | true => simpa [constructs_below h hb] using (meetStacks_cleared hd).1
  | false =>
    cases constructs i a with
    | true => simpa using (meetStacks_cleared hd).2
    | false => simpa using hd

/-- **An instruction is monotone**: from two components that stand so, with stacks of one depth, it
gives two that do. -/
theorem afterInstruction_below {a b : Tracked} (h : Below a b)
    (l : a.stack.length = b.stack.length) (i : Seen) :
    Below (afterInstruction i a) (afterInstruction i b) := by
  have ho : ((a.owed && !constructs i a) || (b.owed && !constructs i b)) =
      (b.owed && !constructs i b) := by
    have h1 : a.owed = true → b.owed = true := below_owed h
    have h2 : constructs i b = true → constructs i a = true := constructs_below h
    revert h1 h2
    cases a.owed <;> cases b.owed <;> cases constructs i a <;> cases constructs i b <;> simp
  have hp : meetStacks (List.replicate i.put (putMark i a)) (List.replicate i.put (putMark i b)) =
      List.replicate i.put (putMark i b) := by
    simp only [meetStacks, List.zipWith_replicate, Nat.min_self]
    rw [show Mark.meet (putMark i a) (putMark i b) = _ from putMark_below h l i]
  have hs : meetStacks (List.replicate i.put (putMark i a) ++ leftMarks i a)
      (List.replicate i.put (putMark i b) ++ leftMarks i b) =
      List.replicate i.put (putMark i b) ++ leftMarks i b := by
    rw [meetStacks, List.zipWith_append (by simp)]
    exact congr (congrArg List.append hp) (leftMarks_below h i)
  unfold Below combine afterInstruction
  simp only [ho, hs]

/-- **So is the entry of a filter or a handler**, whatever the depths. -/
theorem intoHandler_below {a b : Tracked} (h : Below a b) (what : Entered) :
    Below (intoHandler what a) (intoHandler what b) := by
  have ho : (a.owed || b.owed) = b.owed := congrArg Tracked.owed h
  simp [Below, combine, intoHandler, ho, meetStacks_self]

/-! ### What the component says -/

theorem argument0IsUninitThis_below {a b : Tracked} (h : Below a b)
    (ha : argument0IsUninitThis a = true) : argument0IsUninitThis b = true := below_owed h ha

theorem constructorPending_below {a b : Tracked} (h : Below a b)
    (ha : constructorPending a = true) : constructorPending b = true := below_owed h ha

theorem itemIsUninitThis_below {a b : Tracked} (h : Below a b)
    (l : a.stack.length = b.stack.length) (n : Nat) (ha : itemIsUninitThis a n = true) :
    itemIsUninitThis b n = true :=
  ((Mark.below_iff _ _).1 (below_markAt h l n)).1 ha

theorem receiverIsUninitThis_below {a b : Tracked} (h : Below a b)
    (l : a.stack.length = b.stack.length) (i : Seen) (ha : receiverIsUninitThis i a = true) :
    receiverIsUninitThis i b = true := by
  obtain ⟨hc, hr⟩ := (receiverIsUninitThis_iff i a).1 ha
  exact (receiverIsUninitThis_iff i b).2 ⟨hc, itemIsUninitThis_below h l _ hr⟩

theorem argumentIsUninitThis_below {a b : Tracked} (h : Below a b)
    (l : a.stack.length = b.stack.length) (i : Seen) (ha : argumentIsUninitThis i a = true) :
    argumentIsUninitThis i b = true := by
  obtain ⟨n, hn, hr⟩ := (argumentIsUninitThis_iff i a).1 ha
  exact (argumentIsUninitThis_iff i b).2 ⟨n, hn, itemIsUninitThis_below h l _ hr⟩

/-- The other way round: what is the result of `ldarg 0` on more paths is so on fewer. -/
theorem receiverIsArgument0_below {a b : Tracked} (h : Below a b) (i : Seen)
    (hb : receiverIsArgument0 i b = true) : receiverIsArgument0 i a = true := by
  obtain ⟨hc, hd⟩ := (receiverIsArgument0_iff i b).1 hb
  exact (receiverIsArgument0_iff i a).2 ⟨hc, below_direct h hd⟩

/-- That the two stacks have one depth is needed. An item with no mark is read as neutral, and so a `dup`
where only one of the two has a mark gives two components that do not stand so. No method reaches this:
stacks of different depths do not meet. -/
theorem depth_needed :
    ¬ ∀ (a b : Tracked) (i : Seen), Below a b → Below (afterInstruction i a) (afterInstruction i b) := by
  intro h
  exact absurd (h ⟨true, [⟨true, true⟩]⟩ ⟨true, []⟩ ⟨⟨[], .dup, [], 1⟩, .other, 0, 1⟩ rfl) (by
    unfold Below; decide)

end Codicil.Method.Marks
