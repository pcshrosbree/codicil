import Codicil.Method.Joined.Ends
import Codicil.Method.Joined.Examples
import Codicil.Method.Whole.Ends.Examples

/-!
# Following a method of real instructions ends: examples

Methods for `Codicil/Method/Joined/Ends.lean`, with the instructions, the rules and the program of
`Codicil/Method/Joined/Examples.lean`. Lean's kernel checks each example. No passage of the standard is
read.

* `usual`, a constructor: the list of its types and the bound, evaluated, and a number of visits that is
  enough for its solver. The same for a method with a protected block. For one with `ldind.ref`: the list,
  and that its solver ends well inside the bound.
* The same constructor with a right test in place of the list that the examples use: then every theorem of
  `Joined/Ends.lean` applies to it.
* `unsettled`, with a right test: it is neither accepted nor rejected, so that the third case of
  `accepted_or_rejected` is real.
* `ring`: with a test that is not right, **following a method of real instructions with the rules of the
  library never ends**. So `TestRight` is needed.
* `chain`: a program in which each of an endless row of classes extends a pointer to the next. No finite
  list does what `Whole.Within` asks, although `NoManagedBase` holds. So `within` needs a condition such as
  `NoPointerBase`. The solver ends on this method all the same: the example shows that the proof does not
  go through, and not that following can go on for ever.

**The right test of these examples cannot be run.** `rightTest` answers by classical logic whether the relation
holds. No test in the library that can be run is proved to be right for every two types. The
command-line driver uses the procedure that decides the relations, which is proved sound where it answers,
and does not always answer. So the theorems of `Joined/Ends.lean` are about a right test, and nothing here
claims them of a method with a computed one. What is evaluated here with a computed test is `types`,
`bound` and single runs of the solver; the first two do not read the test.
-/

namespace Codicil.Method.Joined.Ends.Examples

open Codicil Codicil.Types
open Codicil.Method.Marks (Tracked)
open Codicil.Method.Joined.Examples
open Codicil.Method.Whole.Ends.Examples (rightTest rightTest_right)
open Codicil.Method.Follow.Ends.Examples (SameFrames solve_never round_never sameFrames_below)

/-! ## The list and the bound of some methods -/

/-- The types of `ldarg.0; call B::.ctor; ret` in a constructor of `C`: `C`, which `ldarg.0` puts on the
stack, and its base classes. -/
theorem usual_types : types usual = [C, B, root] := by decide +kernel

/-- The bound: 3 instructions, a maximum stack of 8, 3 types, and 2 as the largest height. -/
theorem usual_bound : bound usual = 3 * (8 * (3 * (2 + 1) + 2) + (1 + 2 * 8) + 1) ∧
    bound usual = 318 := by decide +kernel

/-- Three visits are enough for the solver, far below the bound. -/
example : keeps usual 3 = true ∧ 3 < bound usual := by decide +kernel

/-- A method with a protected block and a handler for the class `C`: the bound is 848, and the solver ends
within 16 visits. -/
example : types constructsAgain = [C, B, root] ∧ bound constructsAgain = 848 ∧
    keeps constructsAgain 16 = true := by decide +kernel

/-- `ldarga.1; ldind.ref; pop; ret`: the operation of 0 names a managed pointer to `C`. The type that
`ldind.ref` gives from it, `C`, is named by no operation, and is in the list with its base classes. -/
def through : Input := staticMethod [.ldarga 1, .ldind .ref, .pop, .ret]

example : named through = [.byref C] ∧ types through = [.byref C, C, B, root] ∧
    keeps through 4 = true ∧ 4 < bound through := by decide +kernel

/-- `add` and `sub` pass no managed pointer on: with one as either operand, beside an operand of any kind,
their table gives no type that a rule may put on the stack. -/
example : ∀ op ∈ [Numeric.BinaryOp.add, .sub],
    ∀ k ∈ [Numeric.Kind.int32, .int64, .nativeInt, .float, .managed, .object],
      (Numeric.binaryFor op .managed k).bind Numeric.white = none ∧
        (Numeric.binaryFor op k .managed).bind Numeric.white = none := by decide

/-! ## With a right test -/

/-- The input with a test that is right for every two types. It cannot be run. -/
noncomputable def rightly (x : Input) : Input := { x with test := rightTest x.method.program }

theorem rightly_testRight (x : Input) : Whole.TestRight (setting (rightly x)) :=
  rightTest_right x.method.program

/-- Neither the list nor the bound reads the test. -/
example (x : Input) : types (rightly x) = types x ∧ bound (rightly x) = bound x := ⟨rfl, rfl⟩

/-- No class of the program extends a pointer. -/
theorem noPointerBase : NoPointerBase Examples.program := by
  intro n a u e
  simp only [Examples.program] at e
  split at e <;> cases e <;> rfl

/-- **The conditions can be met by a method of real instructions.** -/
theorem usual_ending : Whole.Ending (setting (rightly usual)) [C, B, root]
    (fun n t => t.stack.length = n) Marks.rank 17 := by
  have h := ending (rightly_testRight usual) noPointerBase
  rwa [show types (rightly usual) = [C, B, root] from usual_types] at h

/-- So in every order following it takes at most 318 visits, -/
example {n : Nat} {w₀ w : Work (Frame Ty Tracked)}
    (hs : start (Whole.steps (setting (rightly usual))) = .ok w₀)
    (r : ReachesIn (Whole.steps (setting (rightly usual))) anyOrder n w₀ w) : n ≤ 318 :=
  usual_bound.2 ▸ visits_within (rightly_testRight usual) noPointerBase (.refl _) hs r

/-- and the solver with more fuel is never out of fuel. -/
example (w : Work (Frame Ty Tracked)) : solve (rightly usual) 319 ≠ .ok (.checked (.outOfFuel w)) :=
  solve_not_outOfFuel (rightly_testRight usual) noPointerBase
    (usual_bound.2 ▸ Nat.lt_succ_self 318 : bound usual < 319) w

/-! ## Neither accepted nor rejected -/

/-- The method of `unsettledStore`, with a right test. No paths meet in it, so the test is never
asked. -/
noncomputable def unsettled : Input := rightly unsettledStore

/-- It is stopped, and only for a judgment on types that the procedure does not settle. So the third case
of `accepted_or_rejected` is needed. -/
theorem unsettled_neither : ¬ Accepted unsettled ∧ ¬ Rejected unsettled := by
  refine (neither_iff (x := unsettled) (rightly_testRight unsettledStore) noPointerBase).2
    ⟨?_, ?_, ⟨unsettledStop, ?_⟩, ?_⟩
  · exact (by decide +kernel : belowZero unsettledStore = [])
  · exact (Whole.lexical_iff_faults (given unsettledStore)).2 (by decide +kernel)
  · exact ⟨_, .refl _, runs_of_inOrder
      ((solve_iff_runs _ (.stopped unsettledStop)).1 ⟨4, by decide +kernel⟩)⟩
  · rintro st ⟨S', hr, r⟩
    have m := stops_within (ws := searched unsettledStore 3) (sts := [unsettledStop]) hr
      (by decide +kernel) r
    rw [List.mem_singleton.1 m]
    rfl

/-! ## Without a right test: a ring of real instructions -/

/-- Three classes that extend System.Object, by the program of the examples. -/
def class' (n : Nat) : Ty := .named .classType (10 + n) .nil

/-- A test that is not right: it says of the three classes that each is below the next, in a circle. -/
def turn (x y : Ty) : Bool :=
  x == y || (x == class' 0 && y == class' 1) || (x == class' 1 && y == class' 2) ||
    (x == class' 2 && y == class' 0)

/-- The method, static, whose arguments 1, 2 and 3 are of the three classes:

```
 0  ldc.i4.0
 1  switch (4, 6, 8, 10, 12)
 2  ldarg.1        3  br 14
 4  ldarg.2        5  br 15
 6  ldarg.3        7  br 16
 8  ldarg.1        9  br 17
10  ldarg.2       11  br 18
12  ldarg.3       13  br 19
14  br 19
15  br 14
16  br 15
17  br 16
18  br 17
19  br 18
```

Six paths come to the six branches at the end with the three classes, and each of those branches passes its
stack to the one before it. It is the ring of `Codicil/Method/Whole/Ends/Examples.lean`, in real
instructions. -/
def ring : Input :=
  let x := staticMethod [.ldcI4 0, .switch [2, 4, 6, 8, 10],
    .ldarg 1, br 3 14, .ldarg 2, br 5 15, .ldarg 3, br 7 16,
    .ldarg 1, br 9 17, .ldarg 2, br 11 18, .ldarg 3, br 13 19,
    br 14 19, br 15 14, br 16 15, br 17 16, br 18 17, br 19 18]
  { x with
    method := { x.method with args := [C, class' 0, class' 1, class' 2] }
    test := turn }

/-- What some visits of the solver leave, where they do not end. -/
def workAfter (n : Nat) : Work (Frame Ty Tracked) :=
  match Method.solve (Whole.steps (setting ring)) n with
  | .outOfFuel w => w
  | _ => ⟨[], []⟩

/-- After 25 visits, 14, 15 and 16 wait. -/
theorem ring_begins :
    Method.solve (Whole.steps (setting ring)) 25 = .outOfFuel (workAfter 25) ∧
      (workAfter 25).todo = [14, 15, 16] := by decide +kernel

/-- 18 visits later the same three wait, and every address has the frame that it had. -/
theorem ring_again :
    iterate (Whole.steps (setting ring)) 18 (workAfter 25) = .outOfFuel (workAfter 43) ∧
      (workAfter 43).todo = [14, 15, 16] := by decide +kernel

theorem ring_same : SameFrames (workAfter 25).kept (workAfter 43).kept := by
  refine sameFrames_below (b := 20) ?_ ?_ ?_ <;> decide +kernel

/-- **The solver is out of fuel whatever the fuel,** with the rules of the library. -/
theorem ring_never_ends (n : Nat) : ∃ w, solve ring n = .ok (.checked (.outOfFuel w)) := by
  have key : ∀ n, ∃ w, Method.solve (Whole.steps (setting ring)) n = .outOfFuel w := by
    refine solve_never ring_begins.1 fun n => ?_
    have h := ring_again.1
    have e : workAfter 25 = ⟨(workAfter 25).kept, [14, 15, 16]⟩ := by rw [← ring_begins.2]
    have e' : workAfter 43 = ⟨(workAfter 43).kept, [14, 15, 16]⟩ := by rw [← ring_again.2]
    rw [e, e'] at h
    rw [e]
    exact round_never (by decide) h ring_same n
  obtain ⟨w, hw⟩ := Whole.Ends.Examples.never_of_steps (s := setting ring) (by decide +kernel) key n
  exact ⟨w, by
    unfold solve
    rw [ite_eq_left (by decide +kernel : belowZero ring = []), hw]⟩

/-- Its program is that of the other examples, so `TestRight` is the only condition of `ending` that it
breaks. -/
theorem ring_meets : ¬ Whole.TestRight (setting ring) ∧ NoPointerBase ring.method.program := by
  refine ⟨fun h => ?_, noPointerBase⟩
  obtain ⟨w, hw⟩ := ring_never_ends (bound ring + 1)
  exact solve_not_outOfFuel h noPointerBase (Nat.lt_succ_self _) w hw

/-! ## A program whose classes extend pointers -/

/-- Each class from 10 on is declared to extend a controlled-mutability pointer to the next. `Program`
holds what is declared without checking it, and does not exclude this. -/
def pointers : Program :=
  { Examples.program with
    extendsAt := fun n _ => if 10 ≤ n then some (.controlled (class' (n - 10 + 1))) else none }

/-- A measure that decreases along the base classes, of which no chain has more than one step. -/
def pointersHeight : Height pointers where
  depth t :=
    match t with
    | .named .classType n _ | .named .delegate n _ => if 10 ≤ n then 1 else 0
    | .named .iface _ _ | .array .. | .boxed _ => 1
    | _ => 0
  decreases := by
    intro t b h
    cases t with
    | named k n a =>
      cases k <;> simp [directBase, pointers, Examples.program] at h
      · obtain ⟨hn, rfl⟩ := h; simp [hn]
      · obtain ⟨hn, rfl⟩ := h; simp [hn]
      · subst h; simp
    | boxed v =>
      cases v <;> simp [directBase, pointers, Examples.program] at h <;>
        first | (subst h; simp) | (obtain ⟨_, rfl⟩ := h; simp)
    | array s e => simp [directBase, pointers, Examples.program] at h; subst h; simp
    | _ => simp [directBase] at h

/-- `ldarg.0; pop; ret`, and after it `ldind.ref; pop; ret`, which no path reaches. Argument 0 is of the
first of the classes. -/
noncomputable def chain : Input :=
  let x := staticMethod [.ldarg 0, .pop, .ret, .ldind .ref, .pop, .ret]
  { x with
    method := { x.method with program := pointers, args := [class' 0] }
    height := pointersHeight
    test := rightTest pointers }

/-- No base class is an ordinary managed pointer, so `NoManagedBase` holds; `NoPointerBase` does not. -/
theorem chain_bases : NoManagedBase chain.method.program ∧ ¬ NoPointerBase chain.method.program := by
  constructor
  · intro n a u e
    have e : (if 10 ≤ n then some (Ty.controlled (class' (n - 10 + 1))) else none) = some u := e
    split at e <;> cases e
    rfl
  · intro h
    cases h 10 .nil _ rfl

/-- The names of the classes of a list are below some number. -/
theorem names_bounded (U : List Ty) : ∃ m, ∀ n, class' n ∈ U → n < m := by
  induction U with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons t U ih =>
    obtain ⟨m, hm⟩ := ih
    by_cases e : ∃ k, t = class' k
    · obtain ⟨k, rfl⟩ := e
      refine ⟨max m (k + 1), fun n h => ?_⟩
      rcases List.mem_cons.1 h with h | h
      · have : 10 + n = 10 + k := by simpa [class'] using h
        omega
      · have := hm n h
        omega
    · refine ⟨m, fun n h => ?_⟩
      rcases List.mem_cons.1 h with h | h
      · exact absurd ⟨n, h.symm⟩ e
      · exact hm n h

/-- **No finite list does what `Within` asks of this method,** though its test is right. From the class
`n` the list must have its base class, a pointer to the class `n + 1`; and then what `ldind.ref` gives from
that pointer, the class `n + 1`. -/
theorem chain_no_list : Whole.TestRight (setting chain) ∧ ∀ U, ¬ Whole.Within (setting chain) U := by
  refine ⟨rightTest_right pointers, fun U h => ?_⟩
  have all : ∀ n, class' n ∈ U := by
    intro n
    induction n with
    | zero =>
      exact (h.rule 0 _ ⟨⟨[]⟩, ⟨false, []⟩⟩ _ (by decide) rfl (fun _ x => nomatch x) rfl).1 _ rfl _
        List.mem_cons_self
    | succ n ih =>
      have hb : Ty.controlled (class' (n + 1)) ∈ U := by
        refine h.base _ ih _ ?_
        show (if 10 ≤ 10 + n then some (Ty.controlled (class' (10 + n - 10 + 1))) else none) = _
        rw [ite_eq_left (Nat.le_add_right 10 n), Nat.add_sub_cancel_left]
      exact (h.rule 3 _ ⟨⟨[.controlled (class' (n + 1))]⟩, ⟨false, []⟩⟩ _ (by decide) rfl
        (fun _ x => List.mem_singleton.1 x ▸ hb) rfl).1 _ rfl _ List.mem_cons_self
  obtain ⟨m, hm⟩ := names_bounded U
  exact Nat.lt_irrefl _ (hm m (all m))

/-- All the same the solver of the scheme ends on it, with frames kept, in three visits. -/
example : (match Method.solve (Whole.steps (setting chain)) 3 with
    | .kept _ => true
    | _ => false) = true := by decide +kernel

end Codicil.Method.Joined.Ends.Examples
