import Codicil.Method.Whole.Ends
import Codicil.Method.Whole.Examples
import Codicil.Method.Follow.Ends.Examples

/-!
# When following a CIL method ends: examples

Methods for `Codicil/Method/Whole/Ends.lean` that are never finished, each without one of the conditions
of `Ending` and with all the others. Lean's kernel checks each example. No passage of the standard is
read.

**The rule of every setting here is made up,** as in `Codicil/Method/Whole/Examples.lean`: it is written
to give the flow that the example needs, and is not the rule of any instruction. So none of these
methods is an example of a method of real instructions that is never finished.

* `ring`: the test for verifier-assignable-to is not right. It says of three classes that each is below
  the next, in a circle. Six instructions pass their types round for ever.
* `merging`: a rule that gives an endless chain of interfaces, each requiring the next, to a loop. The
  test is right. There is no finite list of types that following stays in (`merging_no_list`). With a
  list that has every type but those of the chain, only the field `rule` of `Within` fails; with a list
  that lacks a base class, only the field `base`.
* `caught`: the same chain, begun by the type that a handler catches. With the empty list only the field
  `entered` of `Within` fails.
* `growing`: the component grows each time round a loop. There is no bounded rank for it, whatever the
  list of types (`growing_no_rank`). It shows what the header of `Codicil/Method/Whole.lean` says of
  such a loop.
* `growing` again with other choices of what fits, `pushed`, `flipping` and `handled`: each other field
  of `CarryRises`, and `RuleFits`.

**One condition has no such example:** `NoManagedBase`. The proof uses it, and whether following could
go on for ever without it, with the other conditions met, is not known here.
-/

namespace Codicil.Method.Whole.Ends.Examples

open Codicil Codicil.Types Codicil.Method.Flow
open Codicil.Method.Flow.Examples (fr goes ins meth nothing fn)
open Codicil.Method.Follow.Ends.Examples (solve_never turns_never round_never sameFrames_below)
open Siblings (left right root)

/-! ## The conditions, one by one -/

section Parts

variable {X R : Type}

/-- The three fields of `Within`. -/
def RulePart (s : Setting X R) (U : List Ty) : Prop :=
  ∀ pc i f fl, pc ∈ s.given.code.starts → s.given.decoded pc = some i → Over U f →
    s.rule pc i f = .ok fl → EachFrame (Over U) fl
def EnteredPart (s : Setting X R) (U : List Ty) : Prop :=
  ∀ e ∈ s.given.table, ∀ st, Flow.EntryStack s.given s.program e st → ∀ t ∈ st, t ∈ U
def BasePart (s : Setting X R) (U : List Ty) : Prop :=
  ∀ t ∈ U, ∀ b, directBase s.program t = some b → b ∈ U

theorem within_iff (s : Setting X R) (U : List Ty) :
    Within s U ↔ RulePart s U ∧ EnteredPart s U ∧ BasePart s U :=
  ⟨fun h => ⟨h.rule, h.entered, h.base⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- The five fields of `CarryRises`. -/
def EntryPart (c : Carry X) (fits : Nat → X → Prop) : Prop := fits 0 c.atEntry
def HandlerPart (c : Carry X) (fits : Nat → X → Prop) : Prop :=
  ∀ what n x, fits n x → fits (entryDepth what) (c.intoHandler what x)
def MeetsPart (c : Carry X) (fits : Nat → X → Prop) : Prop :=
  ∀ n a b r, fits n a → fits n b → c.combine a b = some r → fits n r
def BoundedPart (fits : Nat → X → Prop) (κ : X → Nat) (depth M : Nat) : Prop :=
  ∀ n x, n ≤ depth → fits n x → κ x ≤ M
def RisesPart (c : Carry X) (fits : Nat → X → Prop) (κ : X → Nat) : Prop :=
  ∀ n a b r, fits n a → fits n b → c.combine a b = some r → r = a ∨ κ a < κ r

theorem carryRises_iff (c : Carry X) (fits : Nat → X → Prop) (κ : X → Nat) (depth M : Nat) :
    CarryRises c fits κ depth M ↔ EntryPart c fits ∧ HandlerPart c fits ∧ MeetsPart c fits ∧
      BoundedPart fits κ depth M ∧ RisesPart c fits κ :=
  ⟨fun h => ⟨h.entry, h.handler, h.meets, h.bounded, h.rises⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- Nothing in the component is no hindrance: it meets `CarryRises`, with the bound 0, -/
theorem nothing_rises (depth : Nat) : CarryRises nothing (fun _ _ => True) (fun _ => 0) depth 0 :=
  ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ => Nat.le_refl 0,
    fun _ _ _ _ _ _ _ => .inl rfl⟩

/-- and every rule keeps to what always holds. -/
theorem always_fits (s : Setting X R) : RuleFits s fun _ _ => True :=
  fun _ _ _ _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- `solve` is out of fuel for ever where the solver of the scheme is, for a method without a lexical
fault. -/
theorem never_of_steps [DecidableEq X] [DecidableEq R] {s : Setting X R}
    (hl : lexicalFaults s.given = [])
    (h : ∀ n, ∃ w, Method.solve (steps s) n = .outOfFuel w) (n : Nat) :
    ∃ w, solve s n = .checked (.outOfFuel w) := by
  obtain ⟨w, h⟩ := h n
  exact ⟨w, by simp [solve, hl, solveChecked, h]⟩

/-- Where it is, no list of types, no rank and no bound meet the conditions. -/
theorem not_ending [DecidableEq X] [DecidableEq R] {s : Setting X R}
    (h : ∀ n, ∃ w, solve s n = .checked (.outOfFuel w)) (U : List Ty) (fits : Nat → X → Prop)
    (κ : X → Nat) (M : Nat) : ¬ Ending s U fits κ M := by
  intro e
  obtain ⟨w, hw⟩ := h (s.given.code.starts.length * (highest s U M + 1) + 1)
  exact solve_not_outOfFuel e (Nat.lt_succ_self _) w hw

end Parts

theorem siblings_noManagedBase : NoManagedBase Siblings.program := by
  intro n a u e
  simp only [Siblings.program] at e
  split at e <;> cases e <;> rfl

/-- A method that is followed to an end, and meets the conditions with the right test in place of its
list: `diamond` of `Codicil/Method/Whole/Examples.lean`. -/
noncomputable def diamond : Setting Unit String :=
  open Classical in { Whole.Examples.diamond with test := fun a b => decide (Verifier Siblings.program a b) }

/-- Its types. -/
def diamondTypes : List Ty := [left, right, root]

theorem diamond_ending : Ending diamond diamondTypes (fun _ _ => True) (fun _ => 0) 0 where
  test := fun a b => by simp only [diamond, decide_eq_true_iff]; exact Iff.rfl
  noManagedBase := siblings_noManagedBase
  within := by
    refine ⟨fun pc i f fl _ _ hf h => ?_, fun _ h => (nomatch h), ?_⟩
    · match pc with
      | 0 => cases h; exact ⟨fun g e => by cases e; simp [Over, fr, diamondTypes],
          fun j e => by cases List.mem_singleton.1 e; simp [Over, fr, diamondTypes]⟩
      | 1 => cases h; exact ⟨fun g e => by cases e; exact hf, fun _ e => (nomatch e)⟩
      | 2 => cases h; exact ⟨fun g e => by cases e; exact fun _ x => (nomatch x), fun _ e => (nomatch e)⟩
      | 3 => cases h; exact ⟨fun g e => (nomatch e), fun _ e => (nomatch e)⟩
      | _ + 4 => cases h
    · have : ∀ t ∈ diamondTypes, (directBase Siblings.program t).all (· ∈ diamondTypes) = true := by
        decide
      intro t ht b e
      have := this t ht
      rw [show directBase Siblings.program t = some b from e] at this
      simpa using this
  carry := nothing_rises _
  rule := always_fits _

/-- The highest rank and the bound: 4 instructions, a maximum stack of 8, 3 types, and 1 as the largest
height. Four visits are enough (`Whole.Examples.diamond_solve`), so the bound is far from tight. -/
example : highest diamond diamondTypes 0 = 8 * (3 * (1 + 1) + 1) ∧
    diamond.given.code.starts.length * (highest diamond diamondTypes 0 + 1) = 228 := ⟨rfl, rfl⟩

/-- So it is accepted exactly when it obeys the conditions that read no frame and no order stops it. -/
example : Accepted diamond ↔ Lexical diamond.given ∧ ∀ st, ¬ Stopped diamond st :=
  accepted_iff diamond_ending

/-! ## Without a right test: a ring -/

/-- `Left`, `Right` and `Other`, three classes that extend `System.Object` and of which none is
verifier-assignable-to another. -/
def turn (x y : Ty) : Bool :=
  (x == left && y == right) || (x == right && y == Orders.other) || (x == Orders.other && y == left)

/-- The method:

```
0  switch (1, 2, 3, 4, 5, 6)
1  br 6
2  br 1
3  br 2
4  br 3
5  br 4
6  br 5
```

The rule of 0 gives its six targets the types `Left`, `Right`, `Other`, `Left`, `Right`, `Other`, and
each of the others passes the stack that it is given to its target. The test says that a type is below
itself and below the next in the circle, and nothing else. -/
def ring : Setting Unit String where
  given := meth [ins .switch 1 [1, 2, 3, 4, 5, 6], ins .br 2 [6], ins .br 3 [1], ins .br 4 [2],
    ins .br 5 [3], ins .br 6 [4], ins .br 7 [5]]
  carry := nothing
  program := Siblings.program
  height := Flow.Examples.height
  test x y := x == y || turn x y
  rule pc _ f :=
    if pc = 0 then .ok ⟨none, [(1, fr [left]), (2, fr [right]), (3, fr [Orders.other]),
      (4, fr [left]), (5, fr [right]), (6, fr [Orders.other])]⟩
    else .ok ⟨none, [(if pc = 1 then 6 else pc - 1, f)]⟩

/-- The types of the ring, and their base class. -/
def ringTypes : List Ty := [left, right, Orders.other, root]

/-- **It meets every condition but `TestRight`.** -/
theorem ring_meets : ¬ TestRight ring ∧ ObjectBases ring.program ∧ Within ring ringTypes ∧
    CarryRises ring.carry (fun _ _ => True) (fun _ => 0) ring.given.maxStack 0 ∧
    RuleFits ring fun _ _ => True := by
  refine ⟨fun h => Siblings.incomparable.1 ((h left right).1 (by decide)), ?_,
    ⟨fun pc i f fl _ _ hf h => ?_, fun _ h => (nomatch h), ?_⟩, nothing_rises _, always_fits _⟩
  · intro n a u e
    simp only [ring, Siblings.program] at e
    split at e <;> cases e <;> rfl
  · simp only [ring] at h
    split at h
    · cases h
      refine ⟨fun _ e => (nomatch e), fun j hj => ?_⟩
      have : ∀ j ∈ [(1, fr [left]), (2, fr [right]), (3, fr [Orders.other]), (4, fr [left]),
          (5, fr [right]), (6, fr [Orders.other])], ∀ t ∈ j.2.state.stack, t ∈ ringTypes := by decide
      exact this j hj
    · cases h
      refine ⟨fun _ e => (nomatch e), fun j hj => ?_⟩
      cases List.mem_singleton.1 hj
      exact hf
  · have : ∀ t ∈ ringTypes, (directBase Siblings.program t).all (· ∈ ringTypes) = true := by decide
    intro t ht b e
    have := this t ht
    rw [show directBase Siblings.program t = some b from e] at this
    simpa using this

/-- What some visits of the solver leave, where they do not end. -/
def workAfter (n : Nat) : Work (Frame Ty Unit) :=
  match Method.solve (steps ring) n with
  | .outOfFuel w => w
  | _ => ⟨[], []⟩

/-- After 12 visits, 1, 2 and 3 wait. -/
theorem ring_begins : Method.solve (steps ring) 12 = .outOfFuel (workAfter 12) ∧
    (workAfter 12).todo = [1, 2, 3] := by decide +kernel

/-- 18 visits later the same three wait, -/
theorem ring_again : iterate (steps ring) 18 (workAfter 12) = .outOfFuel (workAfter 30) ∧
    (workAfter 30).todo = [1, 2, 3] := by decide +kernel

/-- and every address has the frame that it had. The list of what is kept has grown, so it is the frames
that are compared. -/
theorem ring_same :
    Follow.Ends.Examples.SameFrames (workAfter 12).kept (workAfter 30).kept ∧
      (workAfter 12).kept ≠ (workAfter 30).kept := by
  refine ⟨sameFrames_below (b := 7) ?_ ?_ ?_, ?_⟩ <;> decide +kernel

/-- **The solver is out of fuel whatever the fuel.** -/
theorem ring_never_ends : ∀ n, ∃ w, solve ring n = .checked (.outOfFuel w) := by
  refine never_of_steps (by decide) (solve_never ring_begins.1 fun n => ?_)
  have h := ring_again.1
  have e : workAfter 12 = ⟨(workAfter 12).kept, [1, 2, 3]⟩ := by rw [← ring_begins.2]
  have e' : workAfter 30 = ⟨(workAfter 30).kept, [1, 2, 3]⟩ := by rw [← ring_again.2]
  rw [e, e'] at h
  rw [e]
  exact round_never (by decide) h ring_same.1 n

/-! ## Without a finite list of types: an endless chain of interfaces -/

/-- As `Siblings.program`, but for the interfaces: each requires the one with the next number. -/
def ladder : Program :=
  { Siblings.program with
    implementsAt := fun t => match t with
      | .named .iface n _ => [.named .iface (n + 1) .nil]
      | _ => [] }

/-- The interfaces of the chain. -/
def step (n : Nat) : Ty := .named .iface (10 + n) .nil

theorem ladder_noManagedBase : NoManagedBase ladder := siblings_noManagedBase

/-- Each is verifier-assignable-to the next, -/
theorem step_up (n : Nat) : Verifier ladder (step n) (step (n + 1)) :=
  .assignment (.compatible (.ordinary rfl rfl (.implements rfl (List.mem_singleton.2 rfl))))

/-- and not the other way round. -/
theorem step_not_down (n : Nat) : ¬ Verifier ladder (step (n + 1)) (step n) := by
  intro h
  have key := region_closed ladder (fun t => t = root ∨ ∃ m, n < m ∧ t = step m)
    (by rintro t (rfl | ⟨m, _, rfl⟩) <;> exact ⟨_, _, _, rfl⟩)
    (by
      rintro t u _ e (rfl | ⟨m, _, rfl⟩)
      · cases e
      · cases e; exact .inl rfl)
    (by
      rintro t u _ e (rfl | ⟨m, hm, rfl⟩)
      · cases e
      · cases List.mem_singleton.1 e
        exact .inr ⟨m + 1, Nat.lt_succ_of_lt hm, rfl⟩)
    (by
      rintro k m a b hk (e | ⟨j, hj, e⟩) ha
      · cases e; rcases hk with hk | hk <;> cases hk
      · cases e
        have hv : ladder.variance (10 + j) = [] := by
          show (if 10 + j = 4 then [Variance.invariant] else []) = []
          simp only [show ¬ 10 + j = 4 by omega, ite_false]
        rw [hv] at ha
        rw [args_nil ha]
        exact .inr ⟨j, hj, rfl⟩)
    h (.inr ⟨n + 1, Nat.lt_succ_self n, rfl⟩)
  rcases key with e | ⟨m, hm, e⟩
  · cases e
  · have e : 10 + n = 10 + m := by injection e
    omega

section Climbing

variable {s : Setting Unit String} {t : Nat}

/-- An instruction that raises the interface by one, and goes back to itself, is visited for ever. -/
theorem climbs (hp : s.program = ladder) (ht : TestRight s) (hd : 1 ≤ s.given.maxStack)
    (he : ∀ m, Flow.emptyAfterTransfer s.given t [step m] = true) (hc : s.carry = nothing)
    (hafter : ∀ m, (steps s).after t (fr [step m]) = .ok [(t, fr [step (m + 1)])]) (n : Nat)
    {k : Kept (Frame Ty Unit)} (hk : k.frame t = some (fr [step 0])) :
    ∃ w, iterate (steps s) n ⟨k, [t]⟩ = .outOfFuel w := by
  refine turns_never (F := fun m => fr [step m]) (a := fun m => fr [step (m + 1)]) hafter
    (fun m => ?_) (fun m e => ?_) n 0 k hk
  · refine (arrive_ok_iff ht ..).2 ⟨hd, he _, ?_⟩
    simp only [Option.mem_def, Option.some.injEq, forall_eq', Option.map_some]
    refine ⟨rfl, rfl, ?_, by rw [hc]; rfl⟩
    show StackMerge s.program [step m] [step (m + 1)] [step (m + 1)]
    rw [hp]
    exact .slot (.inr (.inl ⟨step_not_down m, step_up m, rfl⟩)) .empty
  · have e : step m = step (m + 1) := by injection congrArg (·.state.stack) e
    have e : 10 + m = 10 + (m + 1) := by injection e
    omega

end Climbing

/-- The test that is right for a program. It is not computed. -/
noncomputable def rightTest (p : Program) (a b : Ty) : Bool :=
  open Classical in decide (Verifier p a b)

theorem rightTest_right (p : Program) (a b : Ty) : rightTest p a b = true ↔ Verifier p a b := by
  simp [rightTest]

/-- The rule at the loop: the next interface. -/
def climb (at_ : Nat) (f : Frame Ty Unit) : Except String (Flow Ty Unit) :=
  match f.state.stack with
  | [.named .iface n .nil] => .ok (goes at_ [.named .iface (n + 1) .nil])
  | _ => .error "not an interface"

/-- The method:

```
0  switch (1, 1)
1  br 2
2  br 2
```

`Left` and `Right` come to 1 and merge to `System.Object`. The rule at 1 takes `System.Object` only, and
gives the first interface of the chain to 2, whose rule gives the next to itself. -/
noncomputable def merging : Setting Unit String where
  given := meth [ins .switch 1 [1, 1], ins .br 2 [2], ins .br 3 [2]]
  carry := nothing
  program := ladder
  height := ⟨Flow.Examples.height.depth, Flow.Examples.height.decreases⟩
  test := rightTest ladder
  rule pc _ f :=
    match pc with
    | 0 => .ok ⟨none, [(1, fr [left]), (1, fr [right])]⟩
    | 1 => if f.state.stack = [root] then .ok (goes 2 [step 0]) else .error "not System.Object"
    | _ => climb 2 f

theorem merging_testRight : TestRight merging := rightTest_right ladder

theorem merging_merges : (steps merging).arrive 1 (fr [right]) (some (fr [left])) = .ok (fr [root]) := by
  have hl : ∀ {r}, Verifier ladder left r → r ∈ [left, root] := fun h =>
    region_list ladder [left, root] (by decide) (by decide) (by decide) (by decide) h (by decide)
  have hr : ∀ {r}, Verifier ladder right r → r ∈ [right, root] := fun h =>
    region_list ladder [right, root] (by decide) (by decide) (by decide) (by decide) h (by decide)
  refine (arrive_ok_iff merging_testRight ..).2 ⟨by decide, by decide, ?_⟩
  simp only [Option.mem_def, Option.some.injEq, forall_eq', Option.map_some]
  refine ⟨rfl, by decide, ?_, rfl⟩
  exact .slot (.inr (.inr ⟨fun h => absurd (hr h) (by decide), fun h => absurd (hl h) (by decide),
    .inl rfl, .inl rfl, [left, root], [right, root], .step rfl (.root rfl), .step rfl (.root rfl),
    .skip (by decide) (.hit (by decide))⟩)) .empty

/-- **Following it never ends,** though the test is right. -/
theorem merging_never_ends : ∀ n, ∃ w, solve merging n = .checked (.outOfFuel w) := by
  have v0 : visit (steps merging) ⟨[(0, fr [])], [0]⟩ 0 =
      .ok ⟨[(1, fr [root]), (1, fr [left]), (0, fr [])], [1]⟩ := by
    have ha : (steps merging).after 0 (fr []) = .ok [(1, fr [left]), (1, fr [right])] := rfl
    have h1 : land (steps merging) (.instruction 0) ⟨[(0, fr [])], []⟩ (1, fr [left]) =
        .ok ⟨[(1, fr [left]), (0, fr [])], [1]⟩ := rfl
    have h2 : land (steps merging) (.instruction 0) ⟨[(1, fr [left]), (0, fr [])], [1]⟩
        (1, fr [right]) = .ok ⟨[(1, fr [root]), (1, fr [left]), (0, fr [])], [1]⟩ := by
      unfold land
      dsimp only
      rw [show Kept.frame [(1, fr [left]), (0, fr [])] 1 = some (fr [left]) from rfl, merging_merges]
      rfl
    unfold visit
    dsimp only
    rw [show Kept.frame [(0, fr [])] 0 = some (fr []) from rfl]
    dsimp only
    rw [ha]
    show landAll (steps merging) (.instruction 0) ⟨[(0, fr [])], []⟩ _ = _
    simp only [landAll, h1, h2]
  have v1 : visit (steps merging) ⟨[(1, fr [root]), (1, fr [left]), (0, fr [])], [1]⟩ 1 =
      .ok ⟨[(2, fr [step 0]), (1, fr [root]), (1, fr [left]), (0, fr [])], [2]⟩ := rfl
  have h : Method.solve (steps merging) 2 =
      .outOfFuel ⟨[(2, fr [step 0]), (1, fr [root]), (1, fr [left]), (0, fr [])], [2]⟩ := by
    have hs : start (steps merging) = .ok ⟨[(0, fr [])], [0]⟩ := rfl
    simp only [Method.solve, hs, iterate, v0, v1]
  exact never_of_steps (by decide) (solve_never h fun n =>
    climbs rfl merging_testRight (by decide) (fun _ => rfl) rfl (fun _ => rfl) n rfl)

/-- **No finite list of types meets the conditions,** with any rank of the component. -/
theorem merging_no_list (U : List Ty) (fits : Nat → Unit → Prop) (κ : Unit → Nat) (M : Nat) :
    ¬ Ending merging U fits κ M := not_ending merging_never_ends U fits κ M

/-- What `merging` meets with every list of types. -/
theorem merging_meets (U : List Ty) : TestRight merging ∧ NoManagedBase merging.program ∧
    EnteredPart merging U ∧
    CarryRises merging.carry (fun _ _ => True) (fun _ => 0) merging.given.maxStack 0 ∧
    RuleFits merging fun _ _ => True :=
  ⟨merging_testRight, ladder_noManagedBase, fun _ h => (nomatch h), nothing_rises _, always_fits _⟩

/-- With the two classes and their base class, only the field `rule` of `Within` fails: the chain is not
in the list. -/
theorem merging_rule_fails : ¬ RulePart merging [left, right, root] ∧
    BasePart merging [left, right, root] := by
  constructor
  · intro h
    have over : Over [left, right, root] (fr [root]) := by
      intro t ht
      cases List.mem_singleton.1 ht
      decide
    have := (h 1 _ (fr [root]) _ (by decide) rfl over rfl).2 (2, fr [step 0])
      (List.mem_singleton.2 rfl) (step 0) (List.mem_singleton.2 rfl)
    exact absurd this (by decide)
  · have : ∀ t ∈ [left, right, root],
        (directBase Siblings.program t).all (· ∈ [left, right, root]) = true := by decide
    intro t ht b e
    have := this t ht
    rw [show directBase Siblings.program t = some b from e] at this
    simpa using this

/-- With the two classes alone, only the field `base` fails: the merge gives a type that is not in the
list. From a frame over the list the rule gives frames over it, since it refuses at 1 and at 2. -/
theorem merging_base_fails : RulePart merging [left, right] ∧ ¬ BasePart merging [left, right] := by
  constructor
  · intro pc i f fl hp _ hf h
    obtain ⟨⟨st⟩, u⟩ := f
    match pc with
    | 0 =>
      cases h
      refine ⟨fun _ e => (nomatch e), fun j hj => ?_⟩
      have : ∀ j ∈ [(1, fr [left]), (1, fr [right])], ∀ t ∈ j.2.state.stack, t ∈ [left, right] := by
        decide
      exact this j hj
    | 1 =>
      by_cases e : st = [root]
      · subst e
        exact absurd (hf root (List.mem_singleton.2 rfl)) (by decide)
      · simp only [merging, e, ite_false] at h
        cases h
    | n + 2 =>
      have h : climb 2 ⟨⟨st⟩, u⟩ = .ok fl := h
      unfold climb at h
      split at h
      · rename_i m e
        have := hf (.named .iface m .nil) (by rw [e]; exact List.mem_singleton.2 rfl)
        simp [left, right] at this
      · cases h
  · intro h
    exact absurd (h left (by decide) root rfl) (by decide)

/-- The method:

```
0  leave 3        // try [0,1)
1  br 2           // catch handler [1,3)
2  br 2
3  ret
```

The handler catches `Left`. The rule at 1 takes `Left` only, and gives the first interface of the chain
to 2. -/
noncomputable def caught : Setting Unit String where
  given := meth [ins .leave 1 [3], ins .br 2 [2], ins .br 3 [2], ins .ret 4] [⟨0, 1, 1, 2, .catch 7⟩]
  carry := nothing
  program := ladder
  height := ⟨Flow.Examples.height.depth, Flow.Examples.height.decreases⟩
  test := rightTest ladder
  rule pc _ f :=
    match pc with
    | 0 => .ok (goes 3 [])
    | 1 => if f.state.stack = [left] then .ok (goes 2 [step 0]) else .error "not what is caught"
    | 2 => climb 2 f
    | _ => .ok Flow.Examples.ends

theorem caught_testRight : TestRight caught := rightTest_right ladder

/-- **Following it never ends.** -/
theorem caught_never_ends : ∀ n, ∃ w, solve caught n = .checked (.outOfFuel w) := by
  have h : Method.solve (steps caught) 3 =
      .outOfFuel ⟨[(2, fr [step 0]), (1, fr [left]), (3, fr []), (0, fr [])], [2]⟩ := rfl
  exact never_of_steps (by decide) (solve_never h fun n =>
    climbs rfl caught_testRight (by decide) (fun _ => rfl) rfl (fun _ => rfl) n rfl)

/-- With the empty list, it meets every condition but the field `entered` of `Within`. -/
theorem caught_entered_fails : TestRight caught ∧ NoManagedBase caught.program ∧
    RulePart caught [] ∧ ¬ EnteredPart caught [] ∧ BasePart caught [] ∧
    CarryRises caught.carry (fun _ _ => True) (fun _ => 0) caught.given.maxStack 0 ∧
    RuleFits caught fun _ _ => True := by
  refine ⟨caught_testRight, ladder_noManagedBase, fun pc i f fl _ _ hf h => ?_, fun h => ?_,
    fun _ h => (nomatch h), nothing_rises _, always_fits _⟩
  · obtain ⟨⟨st⟩, u⟩ := f
    have e : st = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht => nomatch hf t ht
    subst e
    match pc with
    | 0 =>
      cases h
      exact ⟨fun _ e => (nomatch e), fun j hj => by
        cases List.mem_singleton.1 hj; exact fun _ x => (nomatch x)⟩
    | 1 => cases h
    | 2 => cases h
    | _ + 3 => cases h; exact ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
  · have := h _ (List.mem_singleton.2 rfl) [left] ⟨left, left, rfl, (caughtAs_iff _ _).2 rfl, rfl⟩
      left (List.mem_singleton.2 rfl)
    cases this

/-! ## Without a bounded rank of the component -/

/-- One instruction, a `br` to itself, with an empty stack. The component starts as 0. The rule makes
`next x` of it, and two combine as `meet` says. -/
noncomputable def spinning (next : Nat → Nat) (meet : Nat → Nat → Nat) : Setting Nat String where
  given := meth [ins .br 1 [0]]
  carry := ⟨0, fun a b => some (meet a b), fun _ x => x⟩
  program := Siblings.program
  height := Flow.Examples.height
  test := rightTest Siblings.program
  rule _ _ f := .ok ⟨none, [(0, ⟨f.state, next f.more⟩)]⟩

/-- Where the component `c m` is changed to `c (m + 1)` by what comes back, following never ends. -/
theorem spinning_never_ends {next : Nat → Nat} {meet : Nat → Nat → Nat} (c : Nat → Nat) (h0 : c 0 = 0)
    (hc : ∀ m, meet (c m) (next (c m)) = c (m + 1)) (hne : ∀ m, c m ≠ c (m + 1)) :
    ∀ n, ∃ w, solve (spinning next meet) n = .checked (.outOfFuel w) := by
  have h : Method.solve (steps (spinning next meet)) 0 = .outOfFuel ⟨[(0, fn [] 0)], [0]⟩ := rfl
  refine never_of_steps (by show lexicalFaults (meth [ins .br 1 [0]]) = []; decide)
    (solve_never h fun n => ?_)
  refine turns_never (F := fun m => fn [] (c m)) (a := fun m => fn [] (next (c m))) (fun m => rfl)
    (fun m => (arrive_empty ..).2 (congrArg some (hc m))) (fun m e => hne m (congrArg (·.more) e)) n 0
    _ ?_
  show some (fn [] 0) = some (fn [] (c 0))
  rw [h0]

/-- What each of these methods meets, with the empty list of types. -/
theorem spinning_meets (next : Nat → Nat) (meet : Nat → Nat → Nat) :
    TestRight (spinning next meet) ∧ ObjectBases (spinning next meet).program ∧
      Within (spinning next meet) [] := by
  refine ⟨rightTest_right _, ring_meets.2.1, fun _ _ f fl _ _ hf h => ?_, fun _ h => (nomatch h),
    fun _ h => (nomatch h)⟩
  cases h
  refine ⟨fun _ e => (nomatch e), fun j hj => ?_⟩
  cases List.mem_singleton.1 hj
  exact hf

/-- The component grows by one each time round, and the larger is kept. -/
noncomputable def growing : Setting Nat String := spinning (· + 1) max

/-- **Following it never ends;** -/
theorem growing_never_ends : ∀ n, ∃ w, solve growing n = .checked (.outOfFuel w) :=
  spinning_never_ends id rfl (fun m => by simp only [id]; omega) fun m => by simp only [id]; omega

/-- and no rank of the component, with any bound, meets the conditions. -/
theorem growing_no_rank (U : List Ty) (fits : Nat → Nat → Prop) (κ : Nat → Nat) (M : Nat) :
    ¬ Ending growing U fits κ M := not_ending growing_never_ends U fits κ M

/-- With the number itself as the rank, and whatever the bound, only the field `bounded` fails. By
`growing_no_rank`, no other choice of what fits, of the rank or of the bound meets them all. -/
theorem growing_bounded_fails (M : Nat) :
    EntryPart growing.carry (fun _ _ => True) ∧ HandlerPart growing.carry (fun _ _ => True) ∧
      MeetsPart growing.carry (fun _ _ => True) ∧
      ¬ BoundedPart (fun _ _ => True) id growing.given.maxStack M ∧
      RisesPart growing.carry (fun _ _ => True) id ∧ RuleFits growing fun _ _ => True := by
  refine ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun h => ?_, ?_,
    always_fits _⟩
  · have := h 0 (M + 1) (Nat.zero_le _) trivial
    simp only [id] at this
    omega
  · intro _ a b r _ _ h
    have h : max a b = r := Option.some.inj h
    simp only [id]
    omega

/-- With nothing that fits, only the field `entry` fails. -/
theorem growing_entry_fails :
    ¬ EntryPart growing.carry (fun _ _ => False) ∧ HandlerPart growing.carry (fun _ _ => False) ∧
      MeetsPart growing.carry (fun _ _ => False) ∧
      BoundedPart (fun _ _ => False) id growing.given.maxStack 0 ∧
      RisesPart growing.carry (fun _ _ => False) id ∧ RuleFits growing fun _ _ => False :=
  ⟨fun h => h, fun _ _ _ h => h, fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim,
    fun _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩

/-- With 0 as the only component that fits, only `RuleFits` fails: the rule makes 1 of it. -/
theorem growing_ruleFits_fails :
    CarryRises growing.carry (fun _ x => x = 0) id growing.given.maxStack 0 ∧
      ¬ RuleFits growing fun _ x => x = 0 := by
  refine ⟨⟨rfl, fun _ _ _ h => h, ?_, fun _ _ _ h => Nat.le_of_eq h, ?_⟩, fun h => ?_⟩
  · intro _ a b r ha hb h
    have h : max a b = r := Option.some.inj h
    omega
  · intro _ a b r ha hb h
    have h : max a b = r := Option.some.inj h
    exact .inl (by omega)
  · have := (h 0 _ (fn [] 0) _ (by decide) rfl rfl rfl).2 (0, fn [] 1) (List.mem_singleton.2 rfl)
    cases this

/-- The rule always gives 0, and each arrival adds one to the component kept. -/
noncomputable def pushed : Setting Nat String := spinning (fun _ => 0) fun a _ => a + 1

/-- Following it never ends, and with 0 as the only component that fits only the field `meets` fails. -/
theorem pushed_meets_fails : (∀ n, ∃ w, solve pushed n = .checked (.outOfFuel w)) ∧
    EntryPart pushed.carry (fun _ x => x = 0) ∧ HandlerPart pushed.carry (fun _ x => x = 0) ∧
      ¬ MeetsPart pushed.carry (fun _ x => x = 0) ∧
      BoundedPart (fun _ x => x = 0) id pushed.given.maxStack 0 ∧
      RisesPart pushed.carry (fun _ x => x = 0) id ∧ RuleFits pushed fun _ x => x = 0 := by
  refine ⟨spinning_never_ends id rfl (fun _ => rfl) fun m => by simp only [id]; omega, rfl,
    fun _ _ _ h => h, fun h => ?_, fun _ _ _ h => Nat.le_of_eq h, ?_, ?_⟩
  · cases h 0 0 0 1 rfl rfl rfl
  · intro _ a b r _ _ h
    have h : a + 1 = r := Option.some.inj h
    exact .inr (by simp only [id]; omega)
  · intro _ _ f fl _ _ _ h
    cases h
    refine ⟨fun _ e => (nomatch e), fun j hj => ?_⟩
    cases List.mem_singleton.1 hj
    rfl

/-- 0 and 1 take turns, and what comes last is kept. -/
noncomputable def flipping : Setting Nat String := spinning (1 - ·) fun _ b => b

/-- Following it never ends, and with the rank 0 for every component only the field `rises` fails. -/
theorem flipping_rises_fails : (∀ n, ∃ w, solve flipping n = .checked (.outOfFuel w)) ∧
    EntryPart flipping.carry (fun _ _ => True) ∧ HandlerPart flipping.carry (fun _ _ => True) ∧
      MeetsPart flipping.carry (fun _ _ => True) ∧
      BoundedPart (fun _ (_ : Nat) => True) (fun _ => 0) flipping.given.maxStack 0 ∧
      ¬ RisesPart flipping.carry (fun _ _ => True) (fun _ => 0) ∧
      RuleFits flipping fun _ _ => True := by
  refine ⟨spinning_never_ends (· % 2) rfl (fun m => by omega) fun m => by omega, trivial,
    fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ => Nat.le_refl 0, fun h => ?_,
    always_fits _⟩
  rcases h 0 0 1 1 trivial trivial rfl with e | e <;> exact absurd e (by decide)

/-- The method:

```
0  leave 2        // try [0,1)
1  br 1           // fault handler [1,2)
2  ret
```

The component is 0, and 1 on entry to the handler. The rule leaves 0 as it is, and makes any other number
one larger. The larger of two is kept. -/
noncomputable def handled : Setting Nat String where
  given := meth [ins .leave 1 [2], ins .br 2 [1], ins .ret 3] [⟨0, 1, 1, 1, .fault⟩]
  carry := ⟨0, fun a b => some (max a b), fun _ _ => 1⟩
  program := Siblings.program
  height := Flow.Examples.height
  test := rightTest Siblings.program
  rule pc _ f :=
    match pc with
    | 0 => .ok ⟨none, [(2, f)]⟩
    | 1 => .ok ⟨none, [(1, ⟨f.state, if f.more = 0 then 0 else f.more + 1⟩)]⟩
    | _ => .ok ⟨none, []⟩

/-- Following it never ends. With 0 as the only component that fits and the empty list of types, only the
field `handler` fails. -/
theorem handled_handler_fails : (∀ n, ∃ w, solve handled n = .checked (.outOfFuel w)) ∧
    TestRight handled ∧ NoManagedBase handled.program ∧ Within handled [] ∧
    EntryPart handled.carry (fun _ x => x = 0) ∧ ¬ HandlerPart handled.carry (fun _ x => x = 0) ∧
      MeetsPart handled.carry (fun _ x => x = 0) ∧
      BoundedPart (fun _ x => x = 0) id handled.given.maxStack 0 ∧
      RisesPart handled.carry (fun _ x => x = 0) id ∧ RuleFits handled fun _ x => x = 0 := by
  refine ⟨?_, rightTest_right _, siblings_noManagedBase, ⟨?_, ?_, fun _ h => (nomatch h)⟩, rfl,
    fun h => ?_, ?_, fun _ _ _ h => Nat.le_of_eq h, ?_, ?_⟩
  · have h : Method.solve (steps handled) 2 =
        .outOfFuel ⟨[(1, fn [] 1), (2, fn [] 0), (0, fn [] 0)], [1]⟩ := rfl
    refine never_of_steps (by decide) (solve_never h fun n => ?_)
    refine turns_never (F := fun m => fn [] (m + 1)) (a := fun m => fn [] (m + 2)) (fun m => rfl)
      (fun m => (arrive_empty ..).2 ?_) (fun m e => ?_) n 0 _ rfl
    · show some (max (m + 1) (m + 2)) = some (m + 1 + 1)
      exact congrArg some (by omega)
    · have e : m + 1 = m + 2 := congrArg (·.more) e
      omega
  · intro pc _ f fl _ _ hf h
    match pc with
    | 0 =>
      cases h
      exact ⟨fun _ e => (nomatch e), fun j hj => by cases List.mem_singleton.1 hj; exact hf⟩
    | 1 =>
      cases h
      exact ⟨fun _ e => (nomatch e), fun j hj => by cases List.mem_singleton.1 hj; exact hf⟩
    | _ + 2 => cases h; exact ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
  · intro e he st hs
    cases List.mem_singleton.1 he
    cases hs
    exact fun _ x => (nomatch x)
  · cases h .faultHandler 0 0 rfl
  · intro _ a b r ha hb h
    have h : max a b = r := Option.some.inj h
    omega
  · intro _ a b r ha hb h
    have h : max a b = r := Option.some.inj h
    exact .inl (by omega)
  · intro pc _ f fl _ _ hf h
    have hf : f.more = 0 := hf
    match pc with
    | 0 =>
      cases h
      exact ⟨fun _ e => (nomatch e), fun j hj => by cases List.mem_singleton.1 hj; exact hf⟩
    | 1 =>
      cases h
      refine ⟨fun _ e => (nomatch e), fun j hj => ?_⟩
      cases List.mem_singleton.1 hj
      show (if f.more = 0 then 0 else f.more + 1) = 0
      simp [hf]
    | _ + 2 => cases h; exact ⟨fun _ e => (nomatch e), fun _ e => (nomatch e)⟩

end Codicil.Method.Whole.Ends.Examples
