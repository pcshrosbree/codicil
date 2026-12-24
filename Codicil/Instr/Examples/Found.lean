import Codicil.Instr.Decide
import Codicil.Instr.Examples.Method

/-!
# Examples of the rule for an instruction, with the decisions found by the procedure

These run `stepWith` of `Codicil/Instr/Decide.lean`, in the method of `Codicil/Instr/Examples/Method.lean`.
A passing example shows only that the checker agrees with what its author expected.
-/

namespace Codicil.Instr.Examples

open Types.Siblings (left right)
open Codicil.Numeric (int32 int64)
open Codicil.Numeric.Examples (value)
open Codicil.LoadsStores.Examples (no)

/-- The checker with the decisions found at the fuel given. -/
def find (fuel : Nat) (ps : List Slice.Prefix) (op : Op) (stack : List Types.Ty) (facts : Facts := F) :
    Attempt (Result Clause (Succ Types.Ty)) :=
  stepWith fuel M facts 0 ⟨ps, op⟩ ⟨stack⟩

-- An operation that needs nothing decided needs no fuel.
example : find 0 [] .add [int32, int32] = .found (leaves [int32]) := by decide
-- The same answers as where the decisions are given, for stloc, stfld, constrained. callvirt, tail. call and newobj.
example : find 40 [] (.stloc 1) [left] = .found (leaves []) := by decide
example : find 40 [.no 4] (.stfld 4) [int32, left] = .found (.fail [.prefixes .noVerifiable]) := by
  decide
example : find 40 [.constrained 1] (.callvirt 6) [int32, .byref value] beforeRet
    = .found (leaves []) := by decide
example : find 40 [.tail] (.call 7) [] = .found (.fail [.call (.calls .tailRet)]) := by decide
example : find 40 [] (.newobj 5) [] = .found (leaves [right]) := by decide

-- What `stepWith` finds is what `step` gives at any value of the decisions.
example (d : Decisions M F ⟨[], .stloc 1⟩ ⟨[left]⟩) : step M F 0 ⟨[], .stloc 1⟩ ⟨[left]⟩ d = leaves [] :=
  stepWith_found (fuel := 40) (by decide) d

-- The procedure shows that an int32 is not verifier-assignable-to int64, and the store is rejected. `step`
-- rejects it too, where it is given the proof.
example : find 40 [] (.stloc 2) [int32] = .found (.fail [.stloc .verifiable]) := by decide
example : (run [] (.stloc 2) [int32] (d := no Objects.Examples.int32_not_int64)).failed
    = [.stloc .verifiable] := by decide

/-- An instance of an interface with one parameter, which is covariant in `withVariance`. -/
def producer (t : Types.Ty) : Types.Ty := .named .iface 40 (.cons t .nil)

/-- The method with that interface in its program, and one local variable, of type `producer int64`. -/
def withVariance : Method :=
  { M with
    program := { M.program with variance := fun n => if n = 40 then [.covariant] else M.program.variance n }
    locals := [producer int64] }

-- `undecided` is not a refusal, and not an acceptance. The procedure does not settle whether one instance of
-- that interface is verifier-assignable-to another.
example : stepWith 40 withVariance F 0 ⟨[], .stloc 0⟩ ⟨[producer int32]⟩
    = .undecided (.ver (producer int32) (producer int64)) := by decide
-- The store of the same type is accepted.
example : stepWith 40 withVariance F 0 ⟨[], .stloc 0⟩ ⟨[producer int64]⟩ = .found (leaves []) := by decide

/-- A static method that takes nothing and returns an int64. -/
def returnsInt64 : Newobj.Function :=
  { Newobj.Examples.static with signature := { Newobj.Examples.plain with result := int64 } }

/-- ldftn of that method comes before the instruction. -/
def afterInt64 : Facts := { F with sequence := .ldftn returnsInt64 false false }

-- newobj of a constructor that is not a delegate's, after ldftn. The rule does not compare the signatures, and the
-- result is the same at any value of the decisions. The search asks for the comparison all the same, and without
-- fuel it does not settle it.
example (d : Decisions M afterInt64 ⟨[], .newobj 5⟩ ⟨[]⟩) :
    step M afterInt64 0 ⟨[], .newobj 5⟩ ⟨[]⟩ d = leaves [right] :=
  stepWith_found (fuel := 40) (by decide) d
example : find 0 [] (.newobj 5) [] afterInt64 = .undecided (.assign .void int64) := by decide

end Codicil.Instr.Examples
