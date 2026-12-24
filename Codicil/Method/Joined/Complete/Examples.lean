import Codicil.Method.Joined.Complete
import Codicil.Method.Joined.Ends.Examples

/-!
# The solver is complete with enough fuel: examples

Methods for `Codicil/Method/Joined/Complete.lean`, with the instructions, the rules and the program of
`Codicil/Method/Joined/Examples.lean`. Lean's kernel checks each example. No passage of the standard is
read.

* `usual`, a constructor, with a right test: it is accepted, so `accepted_solved` applies to it.
* `threePaths`, with a right test: the solver keeps frames, with more fuel than the bound, and the method is
  not accepted, since another order is stopped. So the converse of `solve_accepts` fails. This is shown for
  a method of real instructions, with the rules of the library, that meets both conditions.

`thrice` of `Codicil/Method/Whole/Examples.lean` shows the same dependence on the order, with a rule that is
made up and a test that is a list. It does not serve here, since it is no method of real instructions and
its test is not claimed right for every two types.

The right tests of these examples cannot be run in general: for the types that they do not list they answer
by classical logic.
-/

namespace Codicil.Method.Joined.Complete.Examples

open Codicil Codicil.Types
open Codicil.Method.Marks (Tracked)
open Codicil.Method.Marks.Examples (neither)
open Codicil.Method.Joined.Examples
open Codicil.Method.Joined.Ends.Examples (rightly rightly_testRight usual_bound)
open Codicil.Method.Whole.Examples (testBy)
open Codicil.Method.Whole.Ends.Examples (rightTest rightTest_right)

/-- Every type that the program of the examples declares a class to extend is a class. -/
theorem objectBases : Whole.ObjectBases Examples.program := by
  intro n a u e
  simp only [Examples.program] at e
  split at e <;> cases e <;> rfl

/-! ## An accepted method -/

/-- `usual` is accepted with a right test too. No paths meet in it, so the test is never asked. -/
theorem usual_rightly_accepted : Accepted (rightly usual) :=
  accepted_of_check (rounds := 4) (fuel := 4) (by decide +kernel)

/-- **The completeness applies to it:** with more fuel than its bound, 318, the solver ends with a
certificate. -/
example {fuel : Nat} (hn : 318 < fuel) :
    ∃ k, solve (rightly usual) fuel = .ok (.checked (.kept k)) ∧ Certified (rightly usual) k :=
  accepted_solved (rightly_testRight usual) objectBases usual_rightly_accepted
    (usual_bound.2 ▸ hn : bound usual < fuel)

/-! ## The converse fails -/

/-- The types above three types of the program: a class, System.Object and an interface that the class does
not implement. -/
def aboveThree : List (Ty × List Ty) := [(C, [B, root]), (root, []), (I, [root])]

/-- A right test that the kernel can evaluate for those three types: it reads the list for them, and for
every other type it is the classical test. -/
noncomputable def threeTest (a b : Ty) : Bool :=
  if a ∈ aboveThree.map (·.1) then testBy aboveThree a b else rightTest Examples.program a b

theorem threeTest_right (a b : Ty) : threeTest a b = true ↔ Verifier Examples.program a b := by
  unfold threeTest
  split
  · rename_i h
    have key : ∀ {t : Ty} {us : List Ty}, aboveThree.lookup t = some us →
        (∀ u ∈ us, Verifier Examples.program t u) →
        (Verifier Examples.program t b → b ∈ t :: us) →
        (testBy aboveThree t b = true ↔ Verifier Examples.program t b) := by
      intro t us e up only
      simp only [testBy, e, Option.any_some, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
      constructor
      · rintro (rfl | h)
        · exact .equal
        · exact up b h
      · intro h
        rcases List.mem_cons.1 (only h) with rfl | h
        · exact .inl rfl
        · exact .inr h
    have h : a = C ∨ a = root ∨ a = I := by simpa [aboveThree] using h
    rcases h with rfl | rfl | rfl
    · refine key rfl ?_ fun h => region_list Examples.program [C, B, root] (by decide) (by decide)
        (by decide) (by decide) h (by decide)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl))),
        .assignment (.compatible (.ordinary rfl rfl
          (.through (.parent rfl rfl) (.parent rfl rfl))))⟩
    · exact key rfl (fun _ h => nomatch h) fun h => region_list Examples.program [root] (by decide)
        (by decide) (by decide) (by decide) h (by decide)
    · refine key rfl ?_ fun h => region_list Examples.program [I, root] (by decide) (by decide)
        (by decide) (by decide) h (by decide)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact .assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl)))
  · exact rightTest_right _ a b

/-- The method, static, whose arguments 1, 2 and 3 are of the class `C`, of System.Object and of the
interface `I`:

```
0  ldc.i4.0
1  switch (4, 6)
2  ldarg.1        3  br 8
4  ldarg.2        5  br 8
6  ldarg.3        7  br 8
8  pop
9  ret
```

Three paths meet at 8. In the solver's order the class and System.Object meet first, and merge to
System.Object; the interface is below that. Where the class and the interface meet first, neither is below
the other, and the merge is refused. -/
noncomputable def threePaths : Input :=
  let x := staticMethod [.ldcI4 0, .switch [2, 4], .ldarg 1, br 3 8, .ldarg 2, br 5 8, .ldarg 3, br 7 8,
    .pop, .ret]
  { x with
    method := { x.method with args := [C, C, root, I] }
    test := threeTest }

theorem threePaths_testRight : Whole.TestRight (setting threePaths) := threeTest_right

/-- The steps of the method, with the last two of three arrivals exchanged: those of the two targets of the
`switch`. -/
noncomputable def exchanged : Steps (Frame Ty Tracked) (Whole.Refusal Why) :=
  { Whole.steps (setting threePaths) with after := fun pc f =>
      match (Whole.steps (setting threePaths)).after pc f with
      | .ok [a, b, c] => .ok [a, c, b]
      | r => r }

/-- That is a reordering. -/
theorem exchanged_reordered : Whole.Reordered (Whole.steps (setting threePaths)) exchanged := by
  refine ⟨fun as h => ⟨as, h, .refl as⟩, fun _ h => h, fun pc f as h => ?_, fun pc f e h => ?_, rfl⟩
  · simp only [exchanged, h]
    split
    · rename_i a b c e
      cases e
      exact ⟨_, rfl, .cons a (.swap b c [])⟩
    · exact ⟨as, rfl, .refl as⟩
  · simp only [exchanged, h]

/-- In that order the interface arrives at 8 where the class is kept, and following is stopped. -/
theorem threePaths_rejected : Rejected threePaths :=
  .inr (.inr ⟨.arrivalRefused (.instruction 7) 8 ⟨⟨[I]⟩, ⟨false, [neither]⟩⟩
      (some ⟨⟨[C]⟩, ⟨false, [neither]⟩⟩) (.clauses [.merge]),
    ⟨_, exchanged_reordered,
      runs_of_inOrder ((solve_iff_runs _ (.stopped _)).1 ⟨12, by decide +kernel⟩)⟩, rfl⟩)

/-- Following in the solver's own order ends with frames kept, within 12 visits. -/
theorem threePaths_followed :
    ∃ k, RunsBy (Whole.steps (setting threePaths)) inOrder (.kept k) := by
  have h : (match Method.solve (Whole.steps (setting threePaths)) 12 with
      | .kept _ => true
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i k e
    exact ⟨k, (solve_iff_runs _ (.kept k)).1 ⟨12, e⟩⟩
  · cases h

/-- **The converse of `solve_accepts` fails,** with both conditions met: with any fuel above the bound the
solver keeps frames, and the method is not accepted. -/
theorem kept_not_accepted :
    Whole.TestRight (setting threePaths) ∧ Whole.ObjectBases threePaths.method.program ∧
      (∀ fuel, bound threePaths < fuel →
        ∃ k, solve threePaths fuel = .ok (.checked (.kept k))) ∧
      ¬ Accepted threePaths := by
  refine ⟨threePaths_testRight, objectBases, fun fuel hn => ?_, fun h =>
    not_accepted_and_rejected _ ⟨h, threePaths_rejected⟩⟩
  obtain ⟨k, r⟩ := threePaths_followed
  exact ⟨k, (solve_kept_iff threePaths_testRight objectBases hn k).2
    ⟨by decide +kernel, (Whole.lexical_iff_faults _).2 (by decide +kernel), r⟩⟩

end Codicil.Method.Joined.Complete.Examples
