import Codicil.Proposal.Rules

/-!
# Format proposal: the checker run on small cases

These examples run the executable checker on a toy type system. Each `example`
is checked by Lean's kernel, by evaluation.

**What they show.** That the checker computes, and what its answers look like.
**What they do not show.** That the rules are a correct reading of the standard.
The toy type system below is not a reading of anything: it exists so that the
checker has something to run on. A passing example shows only that the checker
agrees with what this file's author expected of it.
-/

namespace Codicil.Proposal.Examples

open Codicil Codicil.Proposal

/-- A toy universe of types. -/
inductive Toy where
  | int32 | int64 | nativeInt | float | object | string | value
  | byref (pointee : Toy)
  deriving DecidableEq, Repr

/-- A toy assignability: a type to itself, and `string` to `object`. -/
def toyAssignable (t u : Toy) : Bool :=
  t == u || (t == .string && u == .object)

/-- The toy type system. Its two relations are the same toy relation. -/
def T : Types Toy where
  intermediate := id
  verification := id
  ofNum
    | .int32 => .int32
    | .int64 => .int64
    | .nativeInt => .nativeInt
    | .F => .float
  kind
    | .int32 => some (.num .int32)
    | .int64 => some (.num .int64)
    | .nativeInt => some (.num .nativeInt)
    | .float => some (.num .F)
    | .object | .string => some .obj
    | .byref _ => some .byref
    | .value => none
  ofInd
    | .i8 => .int64
    | .i => .nativeInt
    | .r4 | .r8 => .float
    | .ref => .object
    | _ => .int32
  pointee
    | .byref t => some t
    | _ => none
  isReference t := t == .object || t == .string
  isGenericParam _ := false
  AssignableTo t u := toyAssignable t u = true
  assignableTo := toyAssignable
  assignableTo_iff _ _ := Iff.rfl
  VerifierAssignableTo t u := toyAssignable t u = true
  verifierAssignableTo := toyAssignable
  verifierAssignableTo_iff _ _ := Iff.rfl

/-- A method with two locals, `int32` and `object`; one callee, token 1, a
static method taking `(int32, object)` and returning `int32`; instructions at
every address below 20; and one exception entry, a try block over addresses
4–8 with a finally handler over 8–12. -/
def M : Method Toy where
  locals := [.int32, .object]
  localsInit := true
  callee
    | 1 => some
        { this := none, params := [.int32, .object], ret := some .int32
          accessible := true, abstract := false }
    | _ => none
  isInstr a := a < 20
  blocks :=
    [ { entry := 0, kind := .tryBlock, start := 4, stop := 8 }
    , { entry := 0, kind := .finallyHandler, start := 8, stop := 12 } ]

/-- A method with two catch handlers on one try block: two exception entries
that share the protected block at addresses 4–8, with handlers at 8–12 and
12–16 ("they mutually protect", §I.12.4.2.7). -/
def MTwoCatches : Method Toy :=
  { M with
    blocks :=
      [ { entry := 0, kind := .tryBlock, start := 4, stop := 8 }
      , { entry := 0, kind := .catchHandler, start := 8, stop := 12 }
      , { entry := 1, kind := .tryBlock, start := 4, stop := 8 }
      , { entry := 1, kind := .catchHandler, start := 12, stop := 16 } ] }

/-- The same method without `localsinit`. -/
def MNoInit : Method Toy := { M with localsInit := false }

/-- The stack an accepted instruction falls through with. -/
def stackAfter (r : Result (Succ Toy)) : Option (List Toy) :=
  match r with
  | .ok σ => σ.next.map (·.stack)
  | .fail _ => none

/-- The branch targets of an accepted instruction, with the stack at each. -/
def jumpsOf (r : Result (Succ Toy)) : List (Nat × List Toy) :=
  match r with
  | .ok σ => σ.jumps.map fun (a, s) => (a, s.stack)
  | .fail _ => []

/-! ## ldloc -/

example : stackAfter (step T M 0 ⟨[], .ldloc 1⟩ ⟨[]⟩) = some [.object] := by decide

-- An index past the last local is invalid.
example : (step T M 0 ⟨[], .ldloc 2⟩ ⟨[]⟩).failed = [.ldloc_index] := by decide
example : (step T M 0 ⟨[], .ldloc 2⟩ ⟨[]⟩).verdict? = some .invalid := by decide

-- An index above 65534 is out of range as well as past the last local.
example :
    (step T M 0 ⟨[], .ldloc 70000⟩ ⟨[]⟩).failed = [.ldloc_range, .ldloc_index] := by decide

-- Without localsinit the load is unverifiable, not invalid.
example : (step T MNoInit 0 ⟨[], .ldloc 0⟩ ⟨[]⟩).failed = [.ldloc_init] := by decide
example : (step T MNoInit 0 ⟨[], .ldloc 0⟩ ⟨[]⟩).verdict? = some .unverifiable := by decide

-- Both at once: every failed clause is reported, and invalid wins.
example :
    (step T MNoInit 0 ⟨[], .ldloc 2⟩ ⟨[]⟩).failed = [.ldloc_init, .ldloc_index] := by decide
example : (step T MNoInit 0 ⟨[], .ldloc 2⟩ ⟨[]⟩).verdict? = some .invalid := by decide

/-! ## stloc -/

example : stackAfter (step T M 0 ⟨[], .stloc 1⟩ ⟨[.string, .int32]⟩) = some [.int32] := by
  decide

example : (step T M 0 ⟨[], .stloc 0⟩ ⟨[.string]⟩).failed = [.stloc_assignable] := by decide
example : (step T M 0 ⟨[], .stloc 0⟩ ⟨[.string]⟩).verdict? = some .unverifiable := by decide

example : (step T M 0 ⟨[], .stloc 0⟩ ⟨[]⟩).failed = [.stloc_stack] := by decide

/-! ## add -/

example : stackAfter (step T M 0 ⟨[], .add⟩ ⟨[.nativeInt, .int32]⟩) = some [.nativeInt] := by
  decide

-- int32 + int64 is a cell marked ✗: not valid, and so not verifiable either.
example :
    (step T M 0 ⟨[], .add⟩ ⟨[.int64, .int32]⟩).failed = [.add_valid, .add_verifiable] := by
  decide
example : (step T M 0 ⟨[], .add⟩ ⟨[.int64, .int32]⟩).verdict? = some .invalid := by decide

-- A managed pointer plus an int32 is a shaded cell: valid, not verifiable.
example :
    (step T M 0 ⟨[], .add⟩ ⟨[.int32, .byref .int32]⟩).verdict? = some .unverifiable := by
  decide

-- A value type has no row in Table III.2 (the convention recorded on `add_tracked`).
example : (step T M 0 ⟨[], .add⟩ ⟨[.value, .int32]⟩).failed = [.add_tracked] := by decide

/-! ## call -/

-- The arguments are on the stack in the order pushed: the top is the last.
example :
    stackAfter (step T M 0 ⟨[], .call 1⟩ ⟨[.string, .int32, .float]⟩)
      = some [.int32, .float] := by decide

example : (step T M 0 ⟨[], .call 1⟩ ⟨[.int32, .string]⟩).failed = [.call_args] := by decide
example : (step T M 0 ⟨[], .call 1⟩ ⟨[.string]⟩).failed = [.call_stack] := by decide
example : (step T M 0 ⟨[], .call 7⟩ ⟨[]⟩).failed = [.call_token] := by decide

/-! ## leave -/

-- From inside the try block to an address outside every block.
example : jumpsOf (step T M 5 ⟨[], .leave 14⟩ ⟨[.int32]⟩) = [(14, [])] := by decide
example : stackAfter (step T M 5 ⟨[], .leave 14⟩ ⟨[.int32]⟩) = none := by decide

-- Out of the finally handler: not valid.
example : (step T M 9 ⟨[], .leave 14⟩ ⟨[]⟩).failed = [.leave_src_handler] := by decide

-- Into the middle of the try block from outside: not valid.
example : (step T M 14 ⟨[], .leave 6⟩ ⟨[]⟩).failed = [.leave_tgt_protected] := by decide

-- To the first instruction of the try block from outside: allowed.
example : jumpsOf (step T M 14 ⟨[], .leave 4⟩ ⟨[]⟩) = [(4, [])] := by decide

-- From either catch handler back into the middle of the try block they share.
example : jumpsOf (step T MTwoCatches 9 ⟨[], .leave 6⟩ ⟨[]⟩) = [(6, [])] := by decide
example : jumpsOf (step T MTwoCatches 13 ⟨[], .leave 6⟩ ⟨[]⟩) = [(6, [])] := by decide

-- But not from outside both handlers.
example :
    (step T MTwoCatches 17 ⟨[], .leave 6⟩ ⟨[]⟩).failed = [.leave_tgt_protected] := by decide

-- To an address that is not an instruction.
example : (step T M 14 ⟨[], .leave 40⟩ ⟨[]⟩).failed = [.leave_target] := by decide

/-! ## ldind, with and without volatile. -/

example :
    stackAfter (step T M 0 ⟨[], .ldind .i4⟩ ⟨[.byref .int32]⟩) = some [.int32] := by decide

example :
    stackAfter (step T M 0 ⟨[.volatile], .ldind .i4⟩ ⟨[.byref .int32]⟩) = some [.int32] := by
  decide

-- A native int address is correct CIL but not verifiable.
example : (step T M 0 ⟨[], .ldind .i4⟩ ⟨[.nativeInt]⟩).failed = [.ldind_managed] := by decide

-- An object reference is not an address at all, and so not a managed pointer either.
example :
    (step T M 0 ⟨[], .ldind .i4⟩ ⟨[.object]⟩).failed = [.ldind_address, .ldind_managed] := by
  decide
example : (step T M 0 ⟨[], .ldind .i4⟩ ⟨[.object]⟩).verdict? = some .invalid := by decide

-- volatile. before an instruction it may not precede.
example : (step T M 0 ⟨[.volatile], .add⟩ ⟨[.int32, .int32]⟩).failed = [.volatile_follows] := by
  decide

-- The prefix's own failure and the instruction's failure are both reported.
example :
    (step T M 0 ⟨[.volatile], .add⟩ ⟨[.int32]⟩).failed = [.volatile_follows, .add_stack] := by
  decide

/-! ## The conventions an accepted instruction rests on -/

example : (⟨[], .ldloc 0⟩ : Instr).restsOn = [.ldloc_init] := by decide
example : (⟨[], .add⟩ : Instr).restsOn = [.add_tracked] := by decide
example : (⟨[], .call 1⟩ : Instr).restsOn = [.call_token] := by decide
example : (⟨[], .stloc 0⟩ : Instr).restsOn = [] := by decide
example : (⟨[.volatile], .ldind .i4⟩ : Instr).restsOn = [.volatile_repeat] := by decide

end Codicil.Proposal.Examples
