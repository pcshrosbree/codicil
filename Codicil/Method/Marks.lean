import Codicil.Method.Tracked
import Codicil.Method.Marks.Findings

/-!
# What is kept of `this` along the paths of a method

`Codicil/Method/Frame.lean` leaves one component of a frame open. This judgment says what it holds.
Two passages of the standard make verification keep, along a path, something that the type of a
value does not show: in a constructor, whether another constructor has yet to be called on `this`,
and which values are that uninitialized `this` (§III.1.8.1.4); and which values are the result of
`ldarg 0` (§III.3.19). The judgment is reconciled from the drafts of two authors, neither of whom saw
the other's. It is stated in four trees over one type of clauses:

* `entry`, checked once: the component at the first instruction;
* `instruction`, checked at an instruction: the component after it, for the next instruction and
  for each target of its operand;
* `meeting`, checked where control arrives at an instruction for which a component is kept: the
  component to keep;
* `handler`, checked where control enters a filter or a handler: the component on entry.

**The judgment states no condition.** None of its trees can fail. The conditions that read the
component are those of the rules of the instructions, each stated there with its sources: that a
constructor does not return while one is owed (`ret`), what may be done with an uninitialized `this`
(`stloc`, `dup`, `call` and others), and what the `this` pointer of a call is (`call`). A rule takes
what it asks as a given fact. The section "What the component says" has those facts, as functions of
the component. The two drafts stated some of the conditions again; here each has one home.

**What is not kept.** Where a managed pointer came from (F-340). Which local variables have been
assigned: a method sets `localsinit`, by the clause `localsInit` of `Codicil/Method/Flow.lean`
(F-309). Nothing of statics: "the verification algorithm does not test for definite assignment to
statics" (§III.1.8.1.4, paragraph 1). Nothing of arguments: the rules of `starg` and `ldarga` let
nothing change argument 0 while it holds an uninitialized `this` (F-108, F-104).

**What the trees are given.** `instruction` is given the instruction (`Seen`) with the number of items
that it takes and puts. Those two numbers come from the rule of the instruction, and describe the
stack that the rule gives to a next instruction or to a target. A `throw`, a `rethrow`, an
`endfinally` and a `ret` give a stack to neither: for them the numbers mean nothing, and the result
of the tree goes nowhere.

The findings are in `Codicil/Method/Marks/Findings.lean`. That the four trees make a `Carry` whose
arrivals settle, and that nothing here gets easier as paths meet, is proved in
`Codicil/Method/Marks/Laws.lean`. The examples are in `Codicil/Method/Marks/Examples.lean`.
-/

namespace Codicil.Method.Marks

open Codicil
open Codicil.Method.Flow (std)

/-! ## The component -/

/-- What is kept of one item of the stack. -/
structure Mark where
  /-- On every path the item is the result of `ldarg 0`, copied at most by `dup`. §III.3.19 asks it of
  the `this` pointer of some calls, and it makes sure that a constructor is called on `this`. -/
  direct : Bool
  /-- On some path the item is `this`, loaded while a constructor was owed, and none has been called
  on `this` since. §III.1.8.1.4 restricts what may be done with such a value. -/
  raw : Bool
  deriving DecidableEq, Repr

/-- The mark of a value of which nothing is known: it is not the result of `ldarg 0`, and not an
uninitialized `this`. -/
def Mark.neutral : Mark := ⟨false, false⟩

/-- The open component of a frame. -/
structure Tracked where
  /-- A constructor is *owed*: the method is a constructor, and on some path to the instruction no
  call has counted as a call of a constructor on `this`. Which calls count is in F-332 and F-333: a
  call of the method itself does not, nor a call on a value that is not the result of `ldarg 0` on
  every path to it. So one can be owed although each path, taken alone, has called a constructor on
  `this`: what holds on each path is not kept apart (F-335). §III.1.8.1.4 asks that a constructor be
  called before the method returns. -/
  owed : Bool
  /-- One mark for each item of the stack, the top first. -/
  stack : List Mark
  deriving DecidableEq, Repr

/-- The mark of the item `n` places below the top. An item with no mark is read as neutral. A
lookup. -/
def markAt (t : Tracked) (n : Nat) : Mark := t.stack.getD n .neutral

/-! ## The entry of the method -/

/-- A constructor is owed at the start: the method is "an object constructor" (§III.1.8.1.4), an
instance constructor of a type that is not a value type (F-329). System.Object is not told apart
(F-212). -/
def OwesAtStart (d : Declared) : Prop :=
  d.instanceConstructor = true ∧ d.declaredByValueType = false

/-- `OwesAtStart`, computed. -/
def owesAtStart (d : Declared) : Bool := d.instanceConstructor && !d.declaredByValueType

theorem owesAtStart_iff (d : Declared) : owesAtStart d = true ↔ OwesAtStart d := by
  simp [owesAtStart, OwesAtStart]

/-- `AtEntry d r`: `r` is the component at the first instruction. It has no marks: "The initial stack
state is empty" (§III.1.8.1.1). -/
def AtEntry (d : Declared) (r : Tracked) : Prop :=
  (r.owed = true ↔ OwesAtStart d) ∧ r.stack = []

/-- `AtEntry`, computed. -/
def atEntry (d : Declared) : Tracked := { owed := owesAtStart d, stack := [] }

theorem atEntry_iff (d : Declared) (r : Tracked) : AtEntry d r ↔ r = atEntry d := by
  cases r
  simp only [AtEntry, atEntry, ← owesAtStart_iff, Tracked.mk.injEq, ← Bool.eq_iff_iff]

/-! ## After an instruction -/

/-- The instruction is `ldarg 0`, in any of its forms and in any method (F-330). -/
def LoadsArgument0 (i : Seen) : Prop := i.decoded.name = .ldarg ∧ i.operand = .argument 0

/-- `LoadsArgument0`, computed. -/
def loadsArgument0 (i : Seen) : Bool := i.decoded.name == .ldarg && i.operand == .argument 0

theorem loadsArgument0_iff (i : Seen) : loadsArgument0 i = true ↔ LoadsArgument0 i := by
  simp [loadsArgument0, LoadsArgument0]

/-- The instruction calls a constructor whose call can count: it is `call`, and the method that it
names is a constructor of the base class, or a constructor of the own class other than the method
itself (F-332, F-279). -/
def CallsConstructor (i : Seen) : Prop :=
  i.decoded.name = .call ∧ ∃ m, i.operand = .method m ∧
    (m.standing = .constructorOfBase ∨ m.standing = .constructorOfOwn false)

/-- `CallsConstructor`, computed. -/
def callsConstructor (i : Seen) : Bool :=
  i.decoded.name == .call &&
    match i.operand with
    | .method m =>
      match m.standing with
      | .constructorOfBase => true
      | .constructorOfOwn itself => !itself
      | .other => false
    | _ => false

theorem callsConstructor_iff (i : Seen) : callsConstructor i = true ↔ CallsConstructor i := by
  unfold callsConstructor CallsConstructor
  cases i.operand with
  | method m => cases h : m.standing <;> simp [h]
  | _ => simp

/-- The instruction constructs `this`: it calls a constructor whose call can count "on the newly
constructed object" (§III.1.8.1.4). The `this` pointer of the call, the lowest of the items that it
takes, is the result of `ldarg 0` on every path (F-333). That a constructor is owed is not asked:
where none is, no mark is `raw`, so that there is nothing to end (`afterInstruction_guard` in
`Codicil/Method/Marks/Laws.lean`). -/
def Constructs (i : Seen) (t : Tracked) : Prop :=
  CallsConstructor i ∧ 1 ≤ i.taken ∧ (markAt t (i.taken - 1)).direct = true

/-- `Constructs`, computed. -/
def constructs (i : Seen) (t : Tracked) : Bool :=
  callsConstructor i && decide (1 ≤ i.taken) && (markAt t (i.taken - 1)).direct

theorem constructs_iff (i : Seen) (t : Tracked) : constructs i t = true ↔ Constructs i t := by
  simp [constructs, Constructs, callsConstructor_iff, and_assoc]

/-- `PutMark i t m`: `m` is the mark of each item that the instruction puts. What `ldarg 0` pushes is
its result, and is an uninitialized `this` if a constructor is owed. What `dup` leaves has the marks of
the item that was on top (F-331). Any other result is neither. -/
def PutMark (i : Seen) (t : Tracked) (m : Mark) : Prop :=
  (LoadsArgument0 i → m.direct = true ∧ (m.raw = true ↔ t.owed = true)) ∧
  (i.decoded.name = .dup → m = markAt t 0) ∧
  (¬ LoadsArgument0 i → i.decoded.name ≠ .dup → m.direct = false ∧ m.raw = false)

/-- `PutMark`, computed. -/
def putMark (i : Seen) (t : Tracked) : Mark :=
  if loadsArgument0 i then { direct := true, raw := t.owed }
  else if i.decoded.name = .dup then markAt t 0
  else .neutral

theorem putMark_iff (i : Seen) (t : Tracked) (m : Mark) : PutMark i t m ↔ m = putMark i t := by
  obtain ⟨d, r⟩ := m
  unfold PutMark putMark
  rw [← loadsArgument0_iff]
  by_cases hl : loadsArgument0 i = true
  · have hd : i.decoded.name ≠ .dup := by
      intro h
      simp [loadsArgument0, h] at hl
    simp [hl, hd]
  · by_cases hd : i.decoded.name = .dup
    · simp [hl, hd]
    · simp [hl, hd, Mark.neutral]

/-- The mark once `this` is constructed: the item is no uninitialized `this` any more, and is the
result of `ldarg 0` if it was. -/
def Mark.cleared (m : Mark) : Mark := { m with raw := false }

/-- `LeftMarks i t l`: `l` are the marks of the items that the instruction leaves where they were.
They stay as they are; where the instruction constructs `this`, none of the items is an uninitialized
`this` after it. -/
def LeftMarks (i : Seen) (t : Tracked) (l : List Mark) : Prop :=
  (¬ Constructs i t → l = t.stack.drop i.taken) ∧
  (Constructs i t →
    l.map (·.direct) = (t.stack.drop i.taken).map (·.direct) ∧ ∀ m ∈ l, m.raw = false)

/-- `LeftMarks`, computed. -/
def leftMarks (i : Seen) (t : Tracked) : List Mark :=
  if constructs i t then (t.stack.drop i.taken).map Mark.cleared else t.stack.drop i.taken

theorem map_cleared_iff (xs l : List Mark) :
    (l.map (·.direct) = xs.map (·.direct) ∧ ∀ m ∈ l, m.raw = false) ↔ l = xs.map Mark.cleared := by
  induction xs generalizing l with
  | nil => cases l <;> simp
  | cons x xs ih =>
    cases l with
    | nil => simp
    | cons y l =>
      obtain ⟨d, r⟩ := y
      have := ih l
      simp only [List.map_cons, List.cons.injEq, List.forall_mem_cons, Mark.cleared,
        Mark.mk.injEq] at this ⊢
      rw [← this]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨h1, h3⟩, h2, h4⟩
      · rintro ⟨⟨h1, h3⟩, h2, h4⟩
        exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem leftMarks_iff (i : Seen) (t : Tracked) (l : List Mark) :
    LeftMarks i t l ↔ l = leftMarks i t := by
  unfold LeftMarks leftMarks
  rw [map_cleared_iff, ← constructs_iff]
  cases constructs i t <;> simp

/-- `AfterInstruction i t r`: `r` is the component after the instruction, where `t` is the one before
it. A constructor is owed after it if one was before and the instruction does not construct `this`.
The marks of the items that it takes are gone, those of the items that it puts are on top, and
beneath them are those of the items that it leaves. -/
def AfterInstruction (i : Seen) (t r : Tracked) : Prop :=
  (r.owed = true ↔ t.owed = true ∧ ¬ Constructs i t) ∧
  ∃ pushed left, r.stack = pushed ++ left ∧ pushed.length = i.put ∧
    (∀ m ∈ pushed, PutMark i t m) ∧ LeftMarks i t left

/-- `AfterInstruction`, computed. -/
def afterInstruction (i : Seen) (t : Tracked) : Tracked :=
  { owed := t.owed && !constructs i t
    stack := List.replicate i.put (putMark i t) ++ leftMarks i t }

theorem afterInstruction_iff (i : Seen) (t r : Tracked) :
    AfterInstruction i t r ↔ r = afterInstruction i t := by
  obtain ⟨o, s⟩ := r
  simp only [AfterInstruction, afterInstruction, Tracked.mk.injEq, putMark_iff, leftMarks_iff,
    ← constructs_iff]
  refine and_congr ?_ ?_
  · cases o <;> cases t.owed <;> cases constructs i t <;> simp
  · constructor
    · rintro ⟨pushed, left, rfl, hn, hp, rfl⟩
      rw [← List.eq_replicate_iff.2 ⟨hn, hp⟩]
    · rintro rfl
      exact ⟨_, _, rfl, List.length_replicate, fun m h => List.eq_of_mem_replicate h, rfl⟩

/-! ## Where two paths meet -/

/-- `Mark.Meets a b m`: `m` is the mark of a slot that has the mark `a` on one path and `b` on the
other. What is guaranteed is kept if it holds on both, and what can go wrong if it holds on either
(F-335), each for the slot itself (F-336). -/
def Mark.Meets (a b m : Mark) : Prop :=
  (m.direct = true ↔ a.direct = true ∧ b.direct = true) ∧
  (m.raw = true ↔ a.raw = true ∨ b.raw = true)

/-- `Mark.Meets`, computed. -/
def Mark.meet (a b : Mark) : Mark := { direct := a.direct && b.direct, raw := a.raw || b.raw }

theorem Mark.meet_iff (a b m : Mark) : Mark.Meets a b m ↔ m = Mark.meet a b := by
  obtain ⟨d, r⟩ := m
  simp only [Mark.Meets, Mark.meet, Mark.mk.injEq, ← Bool.and_eq_true, ← Bool.or_eq_true,
    ← Bool.eq_iff_iff]

/-- `StacksMeet xs ys zs`: `zs` are the marks of two stacks that meet, slot by slot from the top. Two
stacks that meet have the same depth, by the clause `sameDepth` of `Codicil/Method/Flow.lean`, which
stands above the combination of the components. So that the longer list is cut to the shorter decides
nothing. -/
inductive StacksMeet : List Mark → List Mark → List Mark → Prop where
  | slot {a b m : Mark} {xs ys zs : List Mark} :
      Mark.Meets a b m → StacksMeet xs ys zs → StacksMeet (a :: xs) (b :: ys) (m :: zs)
  | keptEnds {ys : List Mark} : StacksMeet [] ys []
  | arrivingEnds {xs : List Mark} : StacksMeet xs [] []

/-- `StacksMeet`, computed. -/
def meetStacks (xs ys : List Mark) : List Mark := List.zipWith Mark.meet xs ys

theorem meetStacks_iff (xs ys zs : List Mark) : StacksMeet xs ys zs ↔ zs = meetStacks xs ys := by
  constructor
  · intro h
    induction h with
    | slot m _ ih => rw [ih, (Mark.meet_iff _ _ _).1 m]; rfl
    | keptEnds => rfl
    | arrivingEnds => simp [meetStacks]
  · rintro rfl
    induction xs generalizing ys with
    | nil => exact .keptEnds
    | cons x xs ih =>
      cases ys with
      | nil => exact .arrivingEnds
      | cons y ys => exact .slot ((Mark.meet_iff _ _ _).2 rfl) (ih ys)

/-- `Combined kept arriving r`: `r` is the component to keep. A constructor is owed if it is owed on
either path. -/
def Combined (kept arriving r : Tracked) : Prop :=
  (r.owed = true ↔ kept.owed = true ∨ arriving.owed = true) ∧
  StacksMeet kept.stack arriving.stack r.stack

/-- `Combined`, computed. It never fails. -/
def combine (kept arriving : Tracked) : Tracked :=
  { owed := kept.owed || arriving.owed, stack := meetStacks kept.stack arriving.stack }

theorem combine_iff (kept arriving r : Tracked) :
    Combined kept arriving r ↔ r = combine kept arriving := by
  obtain ⟨o, s⟩ := r
  simp only [Combined, combine, Tracked.mk.injEq, meetStacks_iff, ← Bool.or_eq_true,
    ← Bool.eq_iff_iff]

/-! ## Where a filter or a handler is entered -/

/-- `EntryMarks what l`: `l` are the marks of the stack with which `what` is entered. The stack is that
of the judgment on control flow: one item, the exception object, for a catch handler, a filter and a
filtered handler (F-315), and none for a finally and a fault handler (F-316). The exception object is
neither the result of `ldarg 0` nor an uninitialized `this`. -/
def EntryMarks (what : Entered) (l : List Mark) : Prop :=
  (what = .catchHandler ∨ what = .filter ∨ what = .filteredHandler → l = [.neutral]) ∧
  (what = .finallyHandler ∨ what = .faultHandler → l = [])

/-- `EntryMarks`, computed. -/
def entryMarks : Entered → List Mark
  | .catchHandler | .filter | .filteredHandler => [.neutral]
  | .finallyHandler | .faultHandler => []

theorem entryMarks_iff (what : Entered) (l : List Mark) :
    EntryMarks what l ↔ l = entryMarks what := by
  cases what <;> simp [EntryMarks, entryMarks]

/-- `IntoHandler what t r`: `r` is the component with which `what` is entered from a frame whose
component is `t`. A constructor is owed exactly if it is owed there (F-337, F-338). -/
def IntoHandler (what : Entered) (t r : Tracked) : Prop :=
  (r.owed = true ↔ t.owed = true) ∧ EntryMarks what r.stack

/-- `IntoHandler`, computed. -/
def intoHandler (what : Entered) (entering : Tracked) : Tracked :=
  { owed := entering.owed, stack := entryMarks what }

theorem intoHandler_iff (what : Entered) (t r : Tracked) :
    IntoHandler what t r ↔ r = intoHandler what t := by
  obtain ⟨o, s⟩ := r
  simp only [IntoHandler, intoHandler, Tracked.mk.injEq, entryMarks_iff, ← Bool.eq_iff_iff]

/-! ## What the component says

What the rules of the instructions take as given about `this`, as functions of the component `t`
before the instruction and of the instruction `i`. Each names the field of `Facts`, or of `Method`, in
`Codicil/Instr.lean` that it is for. The two records are not built here. -/

/-- For the field `argument0IsUninitThis`: argument 0 is an uninitialized `this`. While a constructor is
owed on a path, argument 0 holds `this` there (F-108, F-104). A lookup. -/
def argument0IsUninitThis (t : Tracked) : Bool := t.owed

/-- For the fields `topIsUninitThis`, `belowIsUninitThis` and `thirdIsUninitThis`, with `n` 0, 1 and 2:
the item `n` places below the top is an uninitialized `this` on some path. A lookup. -/
def itemIsUninitThis (t : Tracked) (n : Nat) : Bool := (markAt t n).raw

/-- For the field `constructorPending`: the method is an object constructor, and a constructor is owed
(`Tracked.owed`). The field is worded of the paths one by one. This is true wherever that is, and also
where each path alone has called a constructor and the call counts on none of them once they have met
(F-333, F-335). A lookup. -/
def constructorPending (t : Tracked) : Bool := t.owed

/-- The instruction is `call` or `callvirt`, the method that it names is called on an instance, and it
takes at least one item. The `this` pointer is then the lowest of the items that it takes: it is pushed
first (§III.3.19, Description, special case 1). -/
def CallsOnInstance (i : Seen) : Prop :=
  (i.decoded.name = .call ∨ i.decoded.name = .callvirt) ∧
    (∃ m, i.operand = .method m ∧ m.hasThis = true) ∧ 1 ≤ i.taken

/-- `CallsOnInstance`, computed. -/
def callsOnInstance (i : Seen) : Bool :=
  (i.decoded.name == .call || i.decoded.name == .callvirt) &&
    (match i.operand with
      | .method m => m.hasThis
      | _ => false) &&
    decide (1 ≤ i.taken)

theorem callsOnInstance_iff (i : Seen) : callsOnInstance i = true ↔ CallsOnInstance i := by
  unfold callsOnInstance CallsOnInstance
  cases i.operand <;> simp [and_assoc]

/-- The `this` pointer of the call is an uninitialized `this` on some path. -/
def ReceiverIsUninitThis (i : Seen) (t : Tracked) : Prop :=
  CallsOnInstance i ∧ (markAt t (i.taken - 1)).raw = true

/-- `ReceiverIsUninitThis`, computed: for the field `receiverIsUninitThis`. -/
def receiverIsUninitThis (i : Seen) (t : Tracked) : Bool :=
  callsOnInstance i && (markAt t (i.taken - 1)).raw

theorem receiverIsUninitThis_iff (i : Seen) (t : Tracked) :
    receiverIsUninitThis i t = true ↔ ReceiverIsUninitThis i t := by
  simp [receiverIsUninitThis, ReceiverIsUninitThis, callsOnInstance_iff]

/-- The `this` pointer of the call "is the result of ldarg.s 0, ldarg 0 or ldarg.0" (§III.3.19), on every
path. -/
def ReceiverIsArgument0 (i : Seen) (t : Tracked) : Prop :=
  CallsOnInstance i ∧ (markAt t (i.taken - 1)).direct = true

/-- `ReceiverIsArgument0`, computed: for the field `receiverIsArgument0`. -/
def receiverIsArgument0 (i : Seen) (t : Tracked) : Bool :=
  callsOnInstance i && (markAt t (i.taken - 1)).direct

theorem receiverIsArgument0_iff (i : Seen) (t : Tracked) :
    receiverIsArgument0 i t = true ↔ ReceiverIsArgument0 i t := by
  simp [receiverIsArgument0, ReceiverIsArgument0, callsOnInstance_iff]

/-- The item `n` places below the top is an explicit argument of the call or the `newobj`. For a call on
an instance these are the items above the `this` pointer; for a call of another method, and for
`newobj`, which makes its own `this`, they are all the items that it takes. -/
def IsArgument (i : Seen) (n : Nat) : Prop :=
  (i.decoded.name = .newobj ∧ n < i.taken) ∨
    ((i.decoded.name = .call ∨ i.decoded.name = .callvirt) ∧ ∃ m, i.operand = .method m ∧
      ((m.hasThis = true ∧ n + 1 < i.taken) ∨ (m.hasThis = false ∧ n < i.taken)))

/-- How many explicit arguments there are: `IsArgument`, computed. -/
def argumentCount (i : Seen) : Nat :=
  if i.decoded.name = .newobj then i.taken
  else if i.decoded.name = .call ∨ i.decoded.name = .callvirt then
    match i.operand with
    | .method m => if m.hasThis then i.taken - 1 else i.taken
    | _ => 0
  else 0

theorem argumentCount_iff (i : Seen) (n : Nat) : n < argumentCount i ↔ IsArgument i n := by
  unfold argumentCount IsArgument
  by_cases h1 : i.decoded.name = .newobj
  · simp [h1]
  · by_cases h2 : i.decoded.name = .call ∨ i.decoded.name = .callvirt
    · simp only [h1, h2, ite_true, ite_false, false_and, false_or, true_and]
      cases i.operand with
      | method m =>
        cases h : m.hasThis <;> simp [h] <;> omega
      | _ => simp
    · simp [h1, h2]

/-- Some explicit argument of the call or the `newobj` is an uninitialized `this` on some path. -/
def ArgumentIsUninitThis (i : Seen) (t : Tracked) : Prop :=
  ∃ n, IsArgument i n ∧ (markAt t n).raw = true

/-- `ArgumentIsUninitThis`, computed: for the field `argumentIsUninitThis`. -/
def argumentIsUninitThis (i : Seen) (t : Tracked) : Bool :=
  (List.range (argumentCount i)).any fun n => (markAt t n).raw

theorem argumentIsUninitThis_iff (i : Seen) (t : Tracked) :
    argumentIsUninitThis i t = true ↔ ArgumentIsUninitThis i t := by
  simp [argumentIsUninitThis, ArgumentIsUninitThis, ← argumentCount_iff]

/-- The instruction is `starg 0` or `ldarga 0`, in any of their forms. -/
def ChangesArgument0 (i : Seen) : Prop :=
  (i.decoded.name = .starg ∨ i.decoded.name = .ldarga) ∧ i.operand = .argument 0

/-- `ChangesArgument0`, computed. -/
def changesArgument0 (i : Seen) : Bool :=
  (i.decoded.name == .starg || i.decoded.name == .ldarga) && i.operand == .argument 0

theorem changesArgument0_iff (i : Seen) : changesArgument0 i = true ↔ ChangesArgument0 i := by
  simp [changesArgument0, ChangesArgument0]

/-- The body contains "starg.s 0, starg 0 or ldarga.s 0, ldarga 0" (§III.3.19): some instruction of the
method is one of them, whether or not a path reaches it (F-339). -/
def WritesArgument0 {Ty : Type} (b : Body Ty) : Prop :=
  ∃ pc ∈ b.given.code.starts, ∃ i, b.seen pc = some i ∧ ChangesArgument0 i

/-- `WritesArgument0`, computed: for the field `writesArgument0` of `Method`. -/
def writesArgument0 {Ty : Type} (b : Body Ty) : Bool :=
  b.given.code.starts.any fun pc => (b.seen pc).any changesArgument0

theorem writesArgument0_iff {Ty : Type} (b : Body Ty) :
    writesArgument0 b = true ↔ WritesArgument0 b := by
  simp [writesArgument0, WritesArgument0, Option.any_eq_true, changesArgument0_iff]

/-! ## Clauses -/

inductive Clause where
  -- the entry of the method
  | owedAtStart | atEntry
  -- an instruction
  | loadsArgument0 | copies | constructs | afterInstruction
  -- two paths that meet
  | owedAfterMeeting | marksAfterMeeting | keep
  -- the entry of a filter or a handler
  | owedInHandler | marksInHandler | intoHandler
  deriving DecidableEq, Repr

/-- That verification simulates each instruction, and that an instruction may have several next ones. -/
private def simulates : Source Cited :=
  .text (std .III [1, 8, 1, 1] "the paragraph beginning “Verification simulates” (“the operation of \
    each CIL instruction to compute the new stack state”; “for conditional branches or instructions \
    within a try block there might be more than one such address”)")

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  -- the entry of the method
  | .owedAtStart =>
    { kind := defines
      text := "at the start of an instance constructor of a type that is not a value type, a \
        constructor is owed: one has still to be called on this; at the start of any other method \
        none is"
      sources :=
        [ .text mayReturn, .text treatedAs
        , .text (std .III [4, 21] "Description (“From the constructor’s point of view, the \
            uninitialized object is argument 0”)")
        , own .valueTypeConstructor, onBranches .objectConstructor ]
      leftOut := some "The constructor of System.Object, whose class has no base class, is not exempt. \
        The drafts of both authors of this judgment exempt it. Finding F-212 has the question, with \
        the working choice that there is no exemption, and the judgment follows it until it is ruled \
        on." }
  | .atEntry =>
    { kind := defines
      text := "the component at the first instruction says whether a constructor is owed, and has no \
        marks, since the stack is empty"
      sources :=
        [ .text (std .III [1, 8, 1, 1] "paragraph 1, sentence 3 (“The initial stack state is empty \
            (there are no items on the stack).”)")
        , .text (std .I [12, 4, 1] "the list, item 3 (“The evaluation stack is empty.”)") ] }
  -- an instruction
  | .loadsArgument0 =>
    { kind := defines
      text := "what ldarg 0 pushes, in any method, is marked as the result of ldarg 0, and as an \
        uninitialized this if a constructor is owed"
      sources :=
        [ .text resultOfLdarg0, .text sameThis, .text treatedAs
        , .text (std .III [3, 38] "Description, sentence 1 (“pushes onto the evaluation stack, the \
            num’th incoming argument, where arguments are numbered 0 onwards”)")
        , own .staticCaller, onLoads .overwriteUninitThis, onLoads .addressUninitThis ]
      leftOut := some "That argument 0 still holds this on a path that owes a constructor is not \
        checked here. It rests on the rules of starg and ldarga, which refuse an uninitialized this \
        in argument 0 (findings F-108 and F-104)." }
  | .copies =>
    { kind := defines
      text := "what dup puts has both marks of the value that it duplicates"
      sources := [ .text duplicates, .text resultOfLdarg0, own .copies ]
      leftOut := some "The rule of dup refuses an uninitialized this. So a copy is marked as one only \
        under the other readings of finding F-117." }
  | .constructs =>
    { kind := defines
      text := "a call, by the call instruction, of a constructor of the base class or of a different \
        constructor of the own class, on a this pointer that is the result of ldarg 0 on every path, \
        constructs this: no constructor is owed after it, and no value left on the stack is an \
        uninitialized this"
      sources :=
        [ .text mayReturn, .text treatedAs, .text specialCases
        , .text (std .III [3, 19] "Description, special case 1 (“shall push that instance reference \
            (the this pointer) first”)")
        , own .whatConstructs, own .certainlyThis, own .laterCall, onCalls .uninitThis ]
      leftOut := some "Which calls are allowed is a condition of the rule of call, and is not stated \
        here. A call of the method itself, a call on another object, and a call where no constructor \
        is owed are not refused here, and earn nothing." }
  | .afterInstruction =>
    { kind := defines
      text := "after an instruction the marks of the items that it takes are gone; the items that it \
        puts are marked as the lines above say, and as neither where the instruction is not one of \
        those; and everything else is as it was"
      sources :=
        [ simulates
        , .text (std .III [1, 8, 1, 1] "the paragraph beginning “With the exception of the \
            unconditional branch instructions” (“There is also a control flow path from each branch \
            instruction (conditional or unconditional) to the branch target (or targets, in the case \
            of the switch instruction).”)")
        , own .copies, onLoads .storeUninitThis, .finding (.objects .uninitThis) ]
      leftOut := some "That no other instruction gives back an uninitialized this rests on the rules: \
        each instruction that could pass one on refuses it as an operand. So stloc and starg refuse \
        to store it, and no load gives it back (finding F-110); and box and isinst, which can give \
        back the reference that they take, refuse it too (finding F-140)." }
  -- two paths that meet
  | .owedAfterMeeting =>
    { kind := defines
      text := "where two paths meet, a constructor is owed if it is owed on either"
      sources := [ .text merged, .text mayReturn, .text treatedAs, own .pathsDiffer ] }
  | .marksAfterMeeting =>
    { kind := defines
      text := "where two paths meet, a slot is the result of ldarg 0 if it is on both, and an \
        uninitialized this if it is on either"
      sources :=
        [ .text merged, .text slotBySlot, .text resultOfLdarg0, .text noOperations
        , own .pathsDiffer, own .onePath ] }
  | .keep =>
    { kind := defines
      text := "the component to keep has both of these; the meeting never fails"
      sources := [ .text merged, own .pathsDiffer ]
      leftOut := some "Two stacks of different depths do not meet: that is the clause sameDepth of the \
        judgment on control flow, which is checked before the components are combined." }
  -- the entry of a filter or a handler
  | .owedInHandler =>
    { kind := defines
      text := "where control enters a filter or a handler, a constructor is owed exactly if it is owed \
        in the frame from which control enters"
      sources :=
        [ .text catchNote, .text treatedAs, own .handlerEntry, own .whichConstructor ]
      leftOut := some "From which frame control enters is stated by the judgment on control flow \
        (findings F-313, F-317 and F-318). For an exception it is the frame before the instruction, so \
        that a call of a constructor that ends with an exception does not count." }
  | .marksInHandler =>
    { kind := defines
      text := "a catch handler, a filter and a filtered handler are entered with one item, the \
        exception object, which has neither mark; a finally handler and a fault handler with none"
      sources :=
        [ .text Flow.objectPushed
        , .text (std .II [19, 4] "the example, informative (“pop exception object” in the filter, “pop \
            the exception object” in the handler)")
        , onFlow .filterStack, onFlow .cleanupStack ] }
  | .intoHandler =>
    { kind := defines
      text := "the component with which the filter or the handler is entered has both of these"
      sources := [ simulates, .text catchNote ] }

/-- The clauses of each tree. -/
def entryClauses : List Clause := [.owedAtStart, .atEntry]
def instructionClauses : List Clause := [.loadsArgument0, .copies, .constructs, .afterInstruction]
def meetingClauses : List Clause := [.owedAfterMeeting, .marksAfterMeeting, .keep]
def handlerClauses : List Clause := [.owedInHandler, .marksInHandler, .intoHandler]

instance : Clauses Clause Cited where
  info := Clause.info
  all := entryClauses ++ instructionClauses ++ meetingClauses ++ handlerClauses

/-! ## The four shapes -/

def entryShape : Shape Clause :=
  .note .owedAtStart <|
  .done .atEntry

def instructionShape : Shape Clause :=
  .note .loadsArgument0 <|
  .note .copies <|
  .note .constructs <|
  .done .afterInstruction

def meetingShape : Shape Clause :=
  .note .owedAfterMeeting <|
  .note .marksAfterMeeting <|
  .done .keep

def handlerShape : Shape Clause :=
  .note .owedInHandler <|
  .note .marksInHandler <|
  .done .intoHandler

/-! ## The four trees -/

/-- The method, checked once. `d`: its declaration. The result is the component at the first
instruction. -/
def entry (d : Declared) : Rule Clause Tracked entryShape :=
  .note Clause.owedAtStart <|
  .done Clause.atEntry (atEntry d)

/-- An instruction. `i`: the instruction, with the number of items that it takes and puts; `before`: the
component before it. The result is the component after it, for the next instruction and for each target
of its operand. For a `throw`, a `rethrow`, an `endfinally` and a `ret` there is neither, `taken` and
`put` have no meaning, and the result goes nowhere. -/
def instruction (i : Seen) (before : Tracked) : Rule Clause Tracked instructionShape :=
  .note Clause.loadsArgument0 <|
  .note Clause.copies <|
  .note Clause.constructs <|
  .done Clause.afterInstruction (afterInstruction i before)

/-- Control arriving at an instruction for which a component is kept. `kept`: that component; `arriving`:
the one that arrives. The result is the component to keep. -/
def meeting (kept arriving : Tracked) : Rule Clause Tracked meetingShape :=
  .note Clause.owedAfterMeeting <|
  .note Clause.marksAfterMeeting <|
  .done Clause.keep (combine kept arriving)

/-- Control entering a filter or a handler. `what`: what it enters; `entering`: the component of the frame
from which it enters. The result is the component on entry. -/
def handler (what : Entered) (entering : Tracked) : Rule Clause Tracked handlerShape :=
  .note Clause.owedInHandler <|
  .note Clause.marksInHandler <|
  .done Clause.intoHandler (intoHandler what entering)

/-! ## The judgment, and the checks on its form -/

def judgment : Judgment Clause where
  name := "method-marks"
  parts :=
    [ { site := "entry"
        about := "the method, once: the component at its first instruction"
        shape := entryShape }
    , { site := "instruction"
        about := "an instruction, with the component before it: the component after it, for the next \
          instruction and for each target of its operand"
        shape := instructionShape }
    , { site := "meeting"
        about := "control arriving at an instruction for which a component is kept: the component to \
          keep"
        shape := meetingShape }
    , { site := "handler"
        about := "control entering a filter or a handler: the component on entry"
        shape := handlerShape } ]
  authorship := .blind

theorem eachClauseOnce : judgment.eachClauseOnce = true := by decide
theorem noStrayClause : judgment.noStrayClause = true := by decide
theorem sourced : judgment.sourced = true := by decide
theorem wellKinded : judgment.wellKinded = true := by decide

/-- No clause is a condition: each defines a part of a result. The conditions are those of the rules of
the instructions. -/
theorem noCondition :
    ((Clauses.all (C := Clause)).all fun c => (Clauses.info c).kind == .defines) = true := by decide

/-- Every finding of `Codicil/Method/Marks/Findings.lean` is cited by a clause or says why none cites it,
and every finding of another module that a clause depends on is cited: F-104, F-108 and F-110 of the
loads and stores, F-140 of the instructions on objects, F-212 of the branches, F-279 of the calls, and
F-315 and F-316 of the judgment on control flow. -/
theorem findingsCited :
    judgment.findingsCited
      (FindingId.all.map .own
        ++ [ .flow (.branches (.shared (.own .addressUninitThis)))
           , .flow (.branches (.shared (.own .overwriteUninitThis)))
           , .flow (.branches (.shared (.own .storeUninitThis)))
           , .objects .uninitThis
           , .flow (.branches (.own .objectConstructor))
           , .flow (.calls .uninitThis)
           , .flow (.own .filterStack), .flow (.own .cleanupStack) ]) = true := by decide

/-- A clause that cites a finding of this module does not cite a finding that says no clause does. -/
theorem pendingNotCited :
    ((Clauses.all (C := Clause)).all fun c => (Clauses.findingsOf c).all fun f =>
      match f with
      | .own x => (Findings.info x).pending.isNone
      | _ => true) = true := by decide

/-- No clause cites a finding with a reading whose effect is not established. -/
theorem citedEffectsEstablished :
    ((Clauses.all (C := Clause)).all fun c => (Clauses.findingsOf c).all fun f =>
      (Findings.info f).effectsEstablished) = true := by decide

/-- No validity clause needs a verifiability clause: no tree has a `test` or a `bind` line. -/
theorem crossVerdict : judgment.crossVerdict = [] := by decide

/-! ## What the named definitions rest on -/

/-- The places and the findings that each named definition rests on. The findings of other modules are
given by number. -/
def marksStated : List (Stated FindingId) :=
  [ { declarations :=
        [ "Codicil.Method.Marks.Tracked", "Codicil.Method.Marks.Mark"
        , "Codicil.Method.Marks.Mark.neutral", "Codicil.Method.Marks.markAt" ]
      defines := "what is kept along the paths of a method: whether a constructor is owed, and of each \
        item of the stack whether it is the result of ldarg 0 and whether it is an uninitialized this"
      cites := [ mayReturn, treatedAs, noOperations, resultOfLdarg0 ]
      findings := [ .pointerOrigins, .onePath ]
      elsewhere := [104, 108, 110, 210, 309]
      leftOut := some "Where a managed pointer came from is not kept (F-340), and so nothing is kept of \
        where a pointer that is returned points (F-210)." }
  , { declarations :=
        [ "Codicil.Method.Marks.AtEntry", "Codicil.Method.Marks.atEntry"
        , "Codicil.Method.Marks.atEntry_iff", "Codicil.Method.Marks.OwesAtStart"
        , "Codicil.Method.Marks.owesAtStart", "Codicil.Method.Marks.owesAtStart_iff" ]
      defines := "the component at the first instruction of a method"
      cites :=
        [ mayReturn, treatedAs
        , std .III [1, 8, 1, 1] "paragraph 1, sentence 3" ]
      findings := [ .valueTypeConstructor ]
      elsewhere := [212] }
  , { declarations :=
        [ "Codicil.Method.Marks.Constructs", "Codicil.Method.Marks.constructs"
        , "Codicil.Method.Marks.constructs_iff", "Codicil.Method.Marks.CallsConstructor"
        , "Codicil.Method.Marks.callsConstructor", "Codicil.Method.Marks.callsConstructor_iff" ]
      defines := "whether an instruction is a call of a constructor on this that counts"
      cites := [ mayReturn, treatedAs, specialCases, std .III [3, 19] "Description, special case 1" ]
      findings := [ .whatConstructs, .certainlyThis, .laterCall ]
      elsewhere := [279, 290] }
  , { declarations :=
        [ "Codicil.Method.Marks.AfterInstruction", "Codicil.Method.Marks.afterInstruction"
        , "Codicil.Method.Marks.afterInstruction_iff", "Codicil.Method.Marks.LoadsArgument0"
        , "Codicil.Method.Marks.loadsArgument0", "Codicil.Method.Marks.loadsArgument0_iff"
        , "Codicil.Method.Marks.PutMark", "Codicil.Method.Marks.putMark"
        , "Codicil.Method.Marks.putMark_iff", "Codicil.Method.Marks.LeftMarks"
        , "Codicil.Method.Marks.leftMarks", "Codicil.Method.Marks.leftMarks_iff"
        , "Codicil.Method.Marks.map_cleared_iff", "Codicil.Method.Marks.Mark.cleared" ]
      defines := "the component after an instruction"
      cites :=
        [ resultOfLdarg0, duplicates, treatedAs
        , std .III [3, 38] "Description, sentence 1"
        , std .III [1, 8, 1, 1] "the paragraph beginning “Verification simulates”" ]
      findings := [ .staticCaller, .copies ]
      elsewhere := [104, 108, 110, 117, 140, 269] }
  , { declarations :=
        [ "Codicil.Method.Marks.Combined", "Codicil.Method.Marks.combine"
        , "Codicil.Method.Marks.combine_iff", "Codicil.Method.Marks.StacksMeet"
        , "Codicil.Method.Marks.meetStacks", "Codicil.Method.Marks.meetStacks_iff"
        , "Codicil.Method.Marks.Mark.Meets", "Codicil.Method.Marks.Mark.meet"
        , "Codicil.Method.Marks.Mark.meet_iff" ]
      defines := "the component to keep where two paths meet"
      cites := [ merged, slotBySlot, treatedAs, noOperations, resultOfLdarg0 ]
      findings := [ .pathsDiffer, .onePath ] }
  , { declarations :=
        [ "Codicil.Method.Marks.IntoHandler", "Codicil.Method.Marks.intoHandler"
        , "Codicil.Method.Marks.intoHandler_iff", "Codicil.Method.Marks.EntryMarks"
        , "Codicil.Method.Marks.entryMarks", "Codicil.Method.Marks.entryMarks_iff" ]
      defines := "the component with which a filter or a handler is entered"
      cites := [ catchNote, treatedAs, Flow.objectPushed ]
      findings := [ .handlerEntry, .whichConstructor ]
      elsewhere := [313, 315, 316, 317, 318] }
  , { declarations :=
        [ "Codicil.Method.Marks.ReceiverIsArgument0", "Codicil.Method.Marks.receiverIsArgument0"
        , "Codicil.Method.Marks.receiverIsArgument0_iff", "Codicil.Method.Marks.CallsOnInstance"
        , "Codicil.Method.Marks.callsOnInstance", "Codicil.Method.Marks.callsOnInstance_iff" ]
      defines := "whether the this pointer of a call is the result of ldarg 0"
      cites := [ resultOfLdarg0, std .III [3, 19] "Description, special case 1" ]
      findings := [ .staticCaller, .copies, .pathsDiffer ]
      elsewhere := [269]
      leftOut := some "Which calls need it is a condition of the rule of call (F-269)." }
  , { declarations :=
        [ "Codicil.Method.Marks.ArgumentIsUninitThis", "Codicil.Method.Marks.argumentIsUninitThis"
        , "Codicil.Method.Marks.argumentIsUninitThis_iff", "Codicil.Method.Marks.IsArgument"
        , "Codicil.Method.Marks.argumentCount", "Codicil.Method.Marks.argumentCount_iff"
        , "Codicil.Method.Marks.ReceiverIsUninitThis", "Codicil.Method.Marks.receiverIsUninitThis"
        , "Codicil.Method.Marks.receiverIsUninitThis_iff"
        , "Codicil.Method.Marks.itemIsUninitThis", "Codicil.Method.Marks.argument0IsUninitThis"
        , "Codicil.Method.Marks.constructorPending" ]
      defines := "which operands of an instruction are an uninitialized this, whether argument 0 is one, \
        and whether a constructor is owed"
      cites :=
        [ mayReturn, treatedAs, noOperations
        , std .III [3, 19] "Description, special case 1, and the paragraph beginning “call pops the this \
            pointer, if any”"
        , std .III [4, 21] "Description (“It then calls the constructor with the given arguments along \
            with the newly created instance.”)" ]
      findings := [ .whatConstructs, .onePath ]
      elsewhere := [104, 108]
      leftOut := some "What may be done with an uninitialized this is a condition of the rule of each \
        instruction." }
  , { declarations :=
        [ "Codicil.Method.Marks.WritesArgument0", "Codicil.Method.Marks.writesArgument0"
        , "Codicil.Method.Marks.writesArgument0_iff", "Codicil.Method.Marks.ChangesArgument0"
        , "Codicil.Method.Marks.changesArgument0", "Codicil.Method.Marks.changesArgument0_iff" ]
      defines := "whether the body of a method contains a store to argument 0 or takes its address"
      cites := [ resultOfLdarg0 ]
      findings := [ .bodyScan ]
      elsewhere := [269] } ]

/-- Every record names a declaration and cites at least one place. -/
theorem marksStated_sourced : Stated.allSourced marksStated = true := by decide

end Codicil.Method.Marks
