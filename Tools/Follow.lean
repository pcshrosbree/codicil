import Codicil

/-!
# Following a whole method for the command-line driver

The library follows a method with `Codicil.Method.Joined.solve`. It takes a test for
verifier-assignable-to, for the merge where paths meet, and a test answers yes or no. The procedure
that decides the relation has a third answer, that it does not know, and a test made of it says no
there. The driver must not make a verdict of that. So it runs the same solver on the same steps with
one thing before an arrival: `guarded` asks the procedure about each pair of types that the merge
would ask the test about, and stops at the first that is not settled.

Nothing here judges a method. Where the guard never answers, the solver should give what
`Joined.solve` gives. That is not proved: `agrees` compares the two, and the driver does so in every
run.

This file is part of the tools, not part of the specification.
-/

namespace Codicil.Tools

open Codicil.Types
open Codicil.Method Codicil.Method.Joined
open Codicil.Method.Marks (Tracked)

/-- The test for verifier-assignable-to that the merge is given: the procedure of the library for
`Types.Verifier`, which compares the verification types of the two, under the working choices. That
is what `Whole.TestRight` asks the test to be right for. -/
def workingTest (p : Program) (fuel : Nat) (a b : Ty) : Bool :=
  Types.Decide.verifier p fuel a b == .holds

/-- The judgment that the test asks about, on the verification types. -/
def asked (a b : Ty) : Fact := .ver (verificationIn .working a) (verificationIn .working b)

example (p : Program) (fuel : Nat) (a b : Ty) :
    Types.Decide.verifier p fuel a b = Types.Decide.decide p .working fuel (asked a b) := rfl

/-- The first comparison that the merge of the type `s`, which is kept, and the type `t`, which
arrives, asks for and the procedure does not settle. As in `Types.merge`, the first is whether `t` is
assignable to `s`, and only where it is not is the other asked for. The procedure is that of the test
(`workingTest`). -/
def unsettledSlot (x : Input) (s t : Ty) : Option Fact :=
  let ask (a b : Ty) := Types.Decide.verifier x.method.program x.fuel a b
  match ask t s with
  | .undecided => some (asked t s)
  | .holds => none
  | .doesNotHold => if ask s t = .undecided then some (asked s t) else none

/-- The same for the merge of two stacks. As in `Types.stackMerge`, the slots come from the top, and
where one does not merge nothing more is asked for. -/
def unsettledPair (x : Input) : (kept arriving : List Ty) → Option Fact
  | s :: ss, t :: ts =>
    match unsettledSlot x s t with
    | some j => some j
    | none => if (Types.merge x.height x.test s t).isSome then unsettledPair x ss ts else none
  | _, _ => none

/-- The steps of the library, but for an arrival at an address where a frame is kept: that is stopped
where the merge would need a comparison that is not settled. -/
def guarded (x : Input) : Steps (Frame Ty Tracked) (Whole.Refusal Why) :=
  let steps := Whole.steps (setting x)
  { steps with
    arrive := fun target arriving kept =>
      match kept.bind fun k => unsettledPair x k.state.stack arriving.state.stack with
      | some j => .error (.rule (.undecided j))
      | none => steps.arrive target arriving kept }

/-- `Joined.solve`, on the guarded steps. Both passes of `solveChecked`, the one that follows the
method and the check of what was kept, take the same steps, so that both are guarded. -/
def follow (x : Input) (visits : Nat) : Except (List Nat) (Whole.Solved Tracked Why) :=
  match belowZero x with
  | [] =>
    match Whole.lexicalFaults (given x) with
    | [] => .ok (.checked (solveChecked (guarded x) visits))
    | faults => .ok (.lexical faults)
  | addresses => .error addresses

/-- The guard answered somewhere: in following the method, or in the check of what was kept. The
library refuses an arrival with clauses only, so an arrival refused by `rule` is the guard's. -/
def guardAnswered : Except (List Nat) (Whole.Solved Tracked Why) → Bool
  | .ok (.checked (.stopped (.arrivalRefused _ _ _ _ (.rule _)))) => true
  | .ok (.checked (.unsettled _ faults)) => faults.any fun
    | .arrivalRefused _ _ _ _ (.rule _) => true
    | _ => false
  | _ => false

/-- The answer is that of the library's own solver, or the guard answered. -/
def agrees (x : Input) (visits : Nat) (answer : Except (List Nat) (Whole.Solved Tracked Why)) :
    Bool :=
  guardAnswered answer ||
    match answer, Joined.solve x visits with
    | .ok a, .ok b => decide (a = b)
    | .error a, .error b => a == b
    | _, _ => false

/-- How many visits the solver makes, of those it may make. -/
def visited (S : Steps (Frame Ty Tracked) (Whole.Refusal Why)) (visits : Nat) : Nat :=
  match start S with
  | .error _ => 0
  | .ok w => go visits w
where
  go : Nat → Work (Frame Ty Tracked) → Nat
    | 0, _ => 0
    | n + 1, w =>
      match w.todo with
      | [] => 0
      | pc :: _ =>
        match visit S w pc with
        | .error _ => 0
        | .ok w' => go n w' + 1

/-! ## The check of what was kept is guarded too

These are evaluated when the file is compiled. No case is known in which only that check meets a
comparison that is not settled, so the map here is made up: an int64 is kept at 1, where `ldc.i4`
brings an int32. -/

section Check

open Codicil.Method.Joined.Examples

private def example' : Input :=
  { instanceMethod [.ldcI4 0, .pop, .ret] with test := workingTest program 40 }
private def frame (stack : List Ty) : Frame Ty Tracked := ⟨⟨stack⟩, ⟨false, stack.map fun _ => ⟨false, false⟩⟩⟩
private def wrong : Kept (Frame Ty Tracked) :=
  [(0, frame []), (1, frame [Numeric.int64]), (2, frame [])]
private def fault (why : Whole.Refusal Why) : Fault (Frame Ty Tracked) (Whole.Refusal Why) :=
  .arrivalRefused (.instruction 0) 1 (frame [Numeric.int32]) (frame [Numeric.int64]) why

#guard check (guarded example') wrong
  = [fault (.rule (.undecided (.ver Numeric.int32 Numeric.int64)))]
-- Without the guard the check takes the comparison as a "no".
#guard check (Whole.steps (setting example')) wrong = [fault (.clauses [.sameKinds, .merge])]
-- The driver sees that the guard answered.
#guard guardAnswered (.ok (.checked (.unsettled wrong (check (guarded example') wrong))))
#guard !guardAnswered (.ok (.checked (.unsettled wrong (check (Whole.steps (setting example')) wrong))))

-- `solveChecked` is the solver and then the checker, on the same steps.
example (S : Steps (Frame Ty Tracked) (Whole.Refusal Why)) (n : Nat) (k : Kept (Frame Ty Tracked))
    (h : solve S n = .kept k) : solveChecked S n =
      match check S k with
      | [] => .kept k
      | x :: xs => .unsettled k (x :: xs) := by
  unfold solveChecked
  rw [h]
  dsimp only
  cases check S k <;> rfl

-- The test compares verification types: `boxed_param_unmanaged_constraint` in
-- `Codicil/Types/Laws.lean`. A boxed generic parameter with the constraint int32* is not
-- verifier-assignable-to int32*, whose verification type is native int, although the comparison of the
-- two types as they stand holds. No case shows this of the test alone: the guard asks the same
-- question first, and stops at this pair.
private def constrained : Program := { Joined.Examples.program with constraints := fun _ => [.unmanaged Numeric.int32] }
#guard !workingTest constrained 40 (.boxed (.param 1)) (.unmanaged Numeric.int32)
#guard Types.Decide.decide constrained .working 40 (.ver (.boxed (.param 1)) (.unmanaged Numeric.int32))
  = .holds

end Check

end Codicil.Tools
