import Codicil.Instr.Examples.Method

/-!
# Examples of the rule for an instruction: the prefixes

The lines on the list of prefixes in front of the rules of several families. They run in the method of
`Codicil/Instr/Examples/Method.lean`. A passing example shows only that the checker agrees with what its
author expected.
-/

namespace Codicil.Instr.Examples

open Types.Siblings (left program)
open Codicil.Numeric (int32)
open Codicil.Numeric.Examples (value)
open Codicil.Objects.Examples (pair settled noFirst)

/-- The shape of the rule for an instruction. It does not depend on which prefixes are there. -/
def shapeOf (op : Op) : Shape Clause := Instr.shape ⟨[], op⟩

/-! ### Prefixes that the rule for the operation does not read -/

-- With no prefix the lines ask nothing.
example : run [] (.ldloc 0) [] = leaves [int32] := by decide
example (op : Op) (s : State Types.Ty) (d : OpDecisions M F {} s op) :
    step M F 0 ⟨[], op⟩ s d = (opRule M F {} s 0 op d).run := step_no_prefix M F 0 op s d

-- volatile. and constrained. before an instruction they may not precede.
example : (run [.volatile] (.ldloc 0) []).failed = [.prefixes (.permitted .volatile)] := by decide
example : (run [.volatile] (.ldloc 0) []).restsOn (shapeOf (.ldloc 0))
    = [.prefixes .shallOrShould] := by decide
example : (run [.constrained 1] (.ldloc 0) []).failed = [.prefixes (.permitted .constrained)] := by
  decide
example : (run [.volatile] (.leave .short 8) []).failed = [.prefixes (.permitted .volatile)] := by
  decide

-- A clause of the list and one of the operation are both reported.
example : (run [.tail] (.ldloc 4) []).failed = [.prefixes (.permitted .tail), .ldloc .index] := by
  decide

/-! ### ldind and stfld -/

/-- ldind.i4 with the prefixes, on an int32&. -/
def ldind (ps : List Slice.Prefix) : Result Clause (Succ Types.Ty) :=
  run ps (.ldind .i4) [.byref int32] (d := pair)

-- volatile. and unaligned. change nothing about the stack: each alone, and both in both orders.
example : ldind [.volatile] = leaves [int32] := by decide
example : ldind [.unaligned 1] = leaves [int32] := by decide
example : ldind [.unaligned 1, .volatile] = leaves [int32] := by decide
example : ldind [.volatile, .unaligned 1] = leaves [int32] := by decide

-- That acceptance rests on the findings whose other readings reject something the working choice
-- accepts: those of the lines on the prefixes, and those of ldind, among them the one about its
-- "consistent with the type of the pointer", and the one about unmanaged pointers.
example : (ldind [.volatile]).restsOn (shapeOf (.ldind .i4))
    = [ .prefixes .diagram, .prefixes .alignmentDuty, .prefixes .unmanagedGloss
      , .numeric .unmanagedKind, .ldind .consistentUse, .ldind .unmanagedPointer
      , .types .reducedItself, .objects .pastEnd ] := by decide
example : (ldind [.volatile]).basis (shapeOf (.ldind .i4)) = .workingChoice := by decide

-- A repeated prefix: invalid, by a working choice under the finding on repetition.
example : (ldind [.volatile, .volatile]).failed = [.prefixes (.once .volatile)] := by decide
example : (ldind [.volatile, .volatile]).verdict? = some .invalid := by decide
example : (ldind [.volatile, .volatile]).restsOn (shapeOf (.ldind .i4)) = [.prefixes .repeated] := by
  decide

/-- stfld of an int32 to an instance field of `left`, with the prefixes. -/
def stfld (ps : List Slice.Prefix) : Result Clause (Succ Types.Ty) :=
  run ps (.stfld 4) [int32, left] (d := ⟨pair, pair, pair⟩)

-- no. nullcheck before stfld: correct, and unverifiable. no. rangecheck is invalid there.
example : stfld [] = leaves [] := by decide
-- unaligned. before stfld to a field of an object: accepted. Each other reading of F-266 rejects it.
example : stfld [.unaligned 1] = leaves [] := by decide
example : (stfld [.no 4]).failed = [.prefixes .noVerifiable] := by decide
example : (stfld [.no 4]).verdict? = some .unverifiable := by decide
example : (stfld [.no 2]).failed = [.prefixes (.permitted .no), .prefixes .noVerifiable] := by decide
example : (stfld [.no 2]).verdict? = some .invalid := by decide

/-! ### callvirt and call: the rule reads the record of the prefixes -/

/-- callvirt with the prefixes, of a virtual method of System.Object that takes an int32, on an int32
above a managed pointer to the value type. -/
def callvirt (ps : List Slice.Prefix)
    (t : (Prefixes.record typeOf ps).constrained = none →
      Objects.Decides program .working (Objects.verifies .working)
        ((Calls.receiver Callvirt.Examples.ofObject [int32, .byref value]).map Calls.seen)
        (Calls.thisSig Callvirt.Examples.ofObject) := by exact fun h => absurd h (by decide))
    (b : ∀ (t : {t // t ∈ (Prefixes.record typeOf ps).thisType})
        (u : {u // u ∈ Callvirt.comparedWith Callvirt.Examples.ofObject}), Objects.boxable t.val = true →
        Decidable (Types.VerifierIn program .working
          (Callvirt.compared Objects.Examples.nullable Callvirt.Examples.ofObject.owner t.val)
          u.val) := by
      first
        | exact Callvirt.Examples.forTwo fun _ => settled (by decide)
        | exact fun t => nomatch t.property) : Result Clause (Succ Types.Ty) :=
  run ps (.callvirt 6) [int32, .byref value] beforeRet (d := Callvirt.Examples.forCallee
    ⟨⟨fun _ => settled (by decide), t, Newobj.Examples.settledEach _ _ (by decide)⟩, b⟩)

-- constrained. callvirt, on a stack that callvirt alone rejects.
example : callvirt [.constrained 1] = leaves [] := by decide
example : (callvirt [] (t := fun _ => Call.Examples.thisApart (Newobj.Examples.byref_not_root _))).failed
    = [.callvirt (.calls .thisCorrect), .callvirt (.calls .thisVerifiable)] := by decide

-- constrained. twice; an operand that names no type. What callvirt asks of obj without the prefix is not
-- asked in either case.
example : (callvirt [.constrained 1, .constrained 1]).failed = [.prefixes (.once .constrained)] := by
  decide
example : (callvirt [.constrained 3]).failed = [.prefixes .thisType] := by decide
example : (callvirt [.constrained 3]).verdict? = some .invalid := by decide

-- Two different prefixes that the standard does not say can be combined: volatile., which may not
-- precede callvirt, with constrained.; and tail. with constrained., each of which may.
example : (callvirt [.volatile, .constrained 1]).failed
    = [.prefixes (.permitted .volatile), .prefixes .together] := by decide
example : (callvirt [.tail, .constrained 1]).failed
    = [.prefixes .together, .callvirt (.calls .tailPointers)] := by decide

-- Reversing these two prefixes gives the same result.
example : callvirt [.constrained 1, .volatile] = callvirt [.volatile, .constrained 1] := by decide

/-- call with the prefixes, of a static method that takes nothing and returns nothing. -/
def call (ps : List Slice.Prefix) (facts : Facts) : Result Clause (Succ Types.Ty) :=
  run ps (.call 7) [] facts
    (d := Call.Examples.forMethod ⟨fun _ => settled (by decide), fun _ => noFirst, ()⟩)

-- tail. before call: accepted with a ret after it, and invalid without.
example : call [.tail] beforeRet = leaves [] := by decide
example : (call [.tail] F).failed = [.call (.calls .tailRet)] := by decide
example : (call [.tail] F).verdict? = some .invalid := by decide
example : call [] F = leaves [] := by decide

-- constrained. before call of a static method that is not virtual, with an operand that names a type and with
-- one that names none. The method is unsuitable whatever the operand names, and is reported in both cases.
-- That the type does not implement the interface is reported only where there is a type.
example : (call [.constrained 2] F).failed = [.call .staticTarget, .call .implementor] := by decide
example : (call [.constrained 3] F).failed = [.prefixes .thisType, .call .staticTarget] := by decide
example : (call [.constrained 3] F).verdict? = some .invalid := by decide

end Codicil.Instr.Examples
