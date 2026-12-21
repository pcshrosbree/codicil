import Codicil.Proposal.Findings

/-!
# Format proposal: the checker run on small cases

These examples run the executable checker on a toy type system. Each `example`
is checked by Lean's kernel, by evaluation.

**What they show.** That the checker computes, and what its answers look like.
**What they do not show.** That the rules are a correct reading of the standard.
The toy type system below is not a reading of anything: it exists so that the
checker has something to run on. A passing example shows only that the checker
agrees with what this file's author expected of it.

The exception-handling examples cover each arrangement of exception entries the
standard defines (§I.12.4.2.7): nested, disjoint and mutually protecting. Each
numeric limit is tested on both sides.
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

/-- The toy type system. Its two relations are the same toy relation, and the
boxed form of the one value type is `object`. -/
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
  boxed
    | .value => .object
    | t => t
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

/-- A method with two locals, `int32` and `object`. Token 1 is a static method
taking `(int32, object)` and returning `int32`; token 2 is an instance method on
`object` taking `(int32)` and returning nothing. Type token 10 is the value
type and 11 is `string`. Every address below 40 is an instruction. One exception
entry: a try block over addresses 4–8 with a finally handler over 8–12. -/
def M : Method Toy where
  locals := [.int32, .object]
  localsInit := true
  typeOf
    | 10 => some .value
    | 11 => some .string
    | _ => none
  callee
    | 1 => some
        { owner := .object, this := none, params := [.int32, .object], ret := some .int32
          accessible := true, abstract := false }
    | 2 => some
        { owner := .object, this := some .object, params := [.int32], ret := none
          accessible := true, abstract := false }
    | _ => none
  isInstr a := a < 40
  blocks :=
    [ { entry := 0, kind := .tryBlock, start := 4, stop := 8 }
    , { entry := 0, kind := .finallyHandler, start := 8, stop := 12 } ]

/-- The same method without `localsinit`. -/
def MNoInit : Method Toy := { M with localsInit := false }

/-- The same method, with token 3 added: an instance method on `string` taking
`(int32)` and returning nothing. -/
def MString : Method Toy :=
  { M with
    callee := fun
      | 3 => some
          { owner := .string, this := some .string, params := [.int32], ret := none
            accessible := true, abstract := false }
      | t => M.callee t }

/-- The same method, with token 4 added: an abstract instance method on `object`
taking no argument, and token 5: the same method, not accessible. -/
def MAbstract : Method Toy :=
  { M with
    callee := fun
      | 4 => some
          { owner := .object, this := some .object, params := [], ret := none
            accessible := true, abstract := true }
      | 5 => some
          { owner := .object, this := some .object, params := [], ret := none
            accessible := false, abstract := true }
      | t => M.callee t }

/-- **Mutually protecting:** two catch handlers on one try block. Two entries
share the protected block 4–8, with handlers at 8–12 and 12–16. -/
def MMutual : Method Toy :=
  { M with
    blocks :=
      [ { entry := 0, kind := .tryBlock, start := 4, stop := 8 }
      , { entry := 0, kind := .catchHandler, start := 8, stop := 12 }
      , { entry := 1, kind := .tryBlock, start := 4, stop := 8 }
      , { entry := 1, kind := .catchHandler, start := 12, stop := 16 } ] }

/-- **Nested:** an inner try 4–8 with a finally 8–12, inside an outer try 2–20
with a catch handler 20–24. The inner entry comes first (§I.12.4.2.5). -/
def MNested : Method Toy :=
  { M with
    blocks :=
      [ { entry := 0, kind := .tryBlock, start := 4, stop := 8 }
      , { entry := 0, kind := .finallyHandler, start := 8, stop := 12 }
      , { entry := 1, kind := .tryBlock, start := 2, stop := 20 }
      , { entry := 1, kind := .catchHandler, start := 20, stop := 24 } ] }

/-- **Disjoint:** try 2–6 with a catch 6–10, and try 12–16 with a catch 16–20. -/
def MDisjoint : Method Toy :=
  { M with
    blocks :=
      [ { entry := 0, kind := .tryBlock, start := 2, stop := 6 }
      , { entry := 0, kind := .catchHandler, start := 6, stop := 10 }
      , { entry := 1, kind := .tryBlock, start := 12, stop := 16 }
      , { entry := 1, kind := .catchHandler, start := 16, stop := 20 } ] }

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

/-- Check `leave target` at address `pc` of method `m`, on an empty stack. -/
def leave (m : Method Toy) (pc target : Nat) : Result (Succ Toy) :=
  step T m pc ⟨[], .leave target⟩ ⟨[]⟩

/-! ## ldloc -/

example : stackAfter (step T M 0 ⟨[], .ldloc 1⟩ ⟨[]⟩) = some [.object] := by decide

-- An index past the last local is invalid.
example : (step T M 0 ⟨[], .ldloc 2⟩ ⟨[]⟩).failed = [.ldloc_index] := by decide
example : (step T M 0 ⟨[], .ldloc 2⟩ ⟨[]⟩).verdict? = some .invalid := by decide

-- The limit on the index, on both sides: 65534 is in range, 65535 and 65536 are not.
example : (step T M 0 ⟨[], .ldloc 65534⟩ ⟨[]⟩).failed = [.ldloc_index] := by decide
example :
    (step T M 0 ⟨[], .ldloc 65535⟩ ⟨[]⟩).failed = [.ldloc_range, .ldloc_index] := by decide
example :
    (step T M 0 ⟨[], .ldloc 65536⟩ ⟨[]⟩).failed = [.ldloc_range, .ldloc_index] := by decide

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

-- The limit on the index, on both sides.
example : (step T M 0 ⟨[], .stloc 65534⟩ ⟨[.int32]⟩).failed = [.stloc_index] := by decide
example :
    (step T M 0 ⟨[], .stloc 65535⟩ ⟨[.int32]⟩).failed = [.stloc_range, .stloc_index] := by
  decide
example :
    (step T M 0 ⟨[], .stloc 65536⟩ ⟨[.int32]⟩).failed = [.stloc_range, .stloc_index] := by
  decide

/-! ## add -/

example : stackAfter (step T M 0 ⟨[], .add⟩ ⟨[.nativeInt, .int32]⟩) = some [.nativeInt] := by
  decide

-- int32 + int64 is a cell marked ✗: not valid. Whether the cell is shaded is asked only
-- of a cell that admits the instruction, so `add_verifiable` is not reported.
example :
    (step T M 0 ⟨[], .add⟩ ⟨[.int64, .int32]⟩).failed = [.add_valid] := by
  decide
example : (step T M 0 ⟨[], .add⟩ ⟨[.int64, .int32]⟩).verdict? = some .invalid := by decide

-- A managed pointer plus an int32 is a shaded cell: valid, not verifiable.
example :
    (step T M 0 ⟨[], .add⟩ ⟨[.int32, .byref .int32]⟩).failed = [.add_verifiable] := by
  decide
example :
    (step T M 0 ⟨[], .add⟩ ⟨[.int32, .byref .int32]⟩).verdict? = some .unverifiable := by
  decide

-- A value type has no row in Table III.2 (the convention recorded on `add_tracked`).
example : (step T M 0 ⟨[], .add⟩ ⟨[.value, .int32]⟩).failed = [.add_tracked] := by decide

-- Stack depth, on both sides: one item is too few, two are enough.
example : (step T M 0 ⟨[], .add⟩ ⟨[.int32]⟩).failed = [.add_stack] := by decide
example : stackAfter (step T M 0 ⟨[], .add⟩ ⟨[.int32, .int32]⟩) = some [.int32] := by decide

/-! ## call -/

-- The arguments are on the stack in the order pushed: the top is the last.
example :
    stackAfter (step T M 0 ⟨[], .call 1⟩ ⟨[.string, .int32, .float]⟩)
      = some [.int32, .float] := by decide

example : (step T M 0 ⟨[], .call 1⟩ ⟨[.int32, .string]⟩).failed = [.call_args] := by decide
example : (step T M 0 ⟨[], .call 7⟩ ⟨[]⟩).failed = [.call_token] := by decide

-- Stack depth, on both sides: the method takes two arguments.
example : (step T M 0 ⟨[], .call 1⟩ ⟨[.string]⟩).failed = [.call_stack] := by decide
example : stackAfter (step T M 0 ⟨[], .call 1⟩ ⟨[.string, .int32]⟩) = some [.int32] := by
  decide

-- A call to an abstract method is invalid (finding F-017); a call to a method that is
-- only inaccessible is unverifiable. Both together: both clauses, and invalid wins.
example :
    (step T MAbstract 0 ⟨[], .call 4⟩ ⟨[.object]⟩).failed = [.call_not_abstract] := by decide
example :
    (step T MAbstract 0 ⟨[], .call 4⟩ ⟨[.object]⟩).verdict? = some .invalid := by decide
example :
    (step T MAbstract 0 ⟨[], .call 5⟩ ⟨[.object]⟩).failed
      = [.call_accessible, .call_not_abstract] := by decide
example :
    (step T MAbstract 0 ⟨[], .call 5⟩ ⟨[.object]⟩).verdict? = some .invalid := by decide

/-! ## leave: one protected block with a finally handler -/

-- From inside the try block to an address outside every block.
example : jumpsOf (leave M 5 14) = [(14, [])] := by decide
example : stackAfter (step T M 5 ⟨[], .leave 14⟩ ⟨[.int32]⟩) = none := by decide
example : jumpsOf (step T M 5 ⟨[], .leave 14⟩ ⟨[.int32]⟩) = [(14, [])] := by decide

-- The ends of a block, on both sides. The try block is 4–8: address 7 is its last,
-- and address 8 is the first of the finally handler, which leave cannot exit.
example : jumpsOf (leave M 7 14) = [(14, [])] := by decide
example : (leave M 8 14).failed = [.leave_src_handler] := by decide
example : (leave M 11 14).failed = [.leave_src_handler] := by decide
example : jumpsOf (leave M 12 14) = [(14, [])] := by decide

-- Into the try block from outside: its first instruction only.
example : jumpsOf (leave M 14 4) = [(4, [])] := by decide
example : (leave M 14 5).failed = [.leave_tgt_protected] := by decide
example : (leave M 14 7).failed = [.leave_tgt_protected] := by decide

-- Into the handler from outside: never, not even its first instruction.
example : (leave M 14 8).failed = [.leave_tgt_handler] := by decide

-- An address that is an instruction, and one that is not: 39 and 40.
example : jumpsOf (leave M 14 39) = [(39, [])] := by decide
example : (leave M 14 40).failed = [.leave_target] := by decide

/-! ## leave: mutually protecting entries -/

-- From either catch handler back into the middle of the try block they share.
example : jumpsOf (leave MMutual 9 6) = [(6, [])] := by decide
example : jumpsOf (leave MMutual 13 6) = [(6, [])] := by decide

-- But not from outside both handlers.
example : (leave MMutual 17 6).failed = [.leave_tgt_protected] := by decide

-- From one catch handler into the other: not allowed.
example : (leave MMutual 9 13).failed = [.leave_tgt_handler] := by decide

/-! ## leave: nested entries -/

-- From the inner try block to the outer one that encloses it.
example : jumpsOf (leave MNested 5 14) = [(14, [])] := by decide

-- From the inner try block out of both.
example : jumpsOf (leave MNested 5 30) = [(30, [])] := by decide

-- From the outer try block into the inner one: its first instruction only.
example : jumpsOf (leave MNested 14 4) = [(4, [])] := by decide
example : (leave MNested 14 6).failed = [.leave_tgt_protected] := by decide

-- Out of the inner finally handler, even to within the outer try block.
example : (leave MNested 9 14).failed = [.leave_src_handler] := by decide

-- From the outer catch handler back into its own try block.
example : jumpsOf (leave MNested 21 14) = [(14, [])] := by decide

-- From the outer catch handler into the middle of the inner try block, which is
-- not the block that handler is associated with.
example : (leave MNested 21 6).failed = [.leave_tgt_protected] := by decide

/-! ## leave: disjoint entries -/

-- From one try block to the first instruction of the other.
example : jumpsOf (leave MDisjoint 3 12) = [(12, [])] := by decide

-- From one try block into the middle of the other.
example :
    (leave MDisjoint 3 13).failed = [.leave_src_protected, .leave_tgt_protected] := by decide

-- From one try block to outside both.
example : jumpsOf (leave MDisjoint 3 22) = [(22, [])] := by decide

-- From the first catch handler to the first instruction of the other try block.
example : jumpsOf (leave MDisjoint 7 12) = [(12, [])] := by decide

-- From the first catch handler into the other catch handler.
example : (leave MDisjoint 7 17).failed = [.leave_tgt_handler] := by decide

/-! ## ldind, with and without volatile. -/

example :
    stackAfter (step T M 0 ⟨[], .ldind .i4⟩ ⟨[.byref .int32]⟩) = some [.int32] := by decide

example :
    stackAfter (step T M 0 ⟨[.volatile], .ldind .i4⟩ ⟨[.byref .int32]⟩) = some [.int32] := by
  decide

-- A repeated volatile. prefix is invalid, by convention C-2. Twice and three times.
example :
    (step T M 0 ⟨[.volatile, .volatile], .ldind .i4⟩ ⟨[.byref .int32]⟩).failed
      = [.volatile_repeat] := by decide
example :
    (step T M 0 ⟨[.volatile, .volatile], .ldind .i4⟩ ⟨[.byref .int32]⟩).verdict?
      = some .invalid := by decide
example :
    (step T M 0 ⟨[.volatile, .volatile, .volatile], .ldind .i4⟩ ⟨[.byref .int32]⟩).failed
      = [.volatile_repeat] := by decide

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

/-! ## callvirt, with and without constrained.

The same stack and the same method, with and without the prefix. -/

-- Unprefixed: obj must be verifier-assignable-to the method's this type, `object`.
example : stackAfter (step T M 0 ⟨[], .callvirt 2⟩ ⟨[.int32, .string, .float]⟩) = some [.float] := by
  decide

-- A managed pointer to the value type is not: unprefixed, the call is unverifiable.
example :
    (step T M 0 ⟨[], .callvirt 2⟩ ⟨[.int32, .byref .value]⟩).failed = [.callvirt_this] := by
  decide

-- Prefixed with constrained. on the value type, the same call is accepted.
example :
    stackAfter (step T M 0 ⟨[.constrained 10], .callvirt 2⟩ ⟨[.int32, .byref .value, .float]⟩)
      = some [.float] := by decide

-- And on a reference type, through a managed pointer to it.
example :
    stackAfter (step T M 0 ⟨[.constrained 11], .callvirt 2⟩ ⟨[.int32, .byref .string]⟩)
      = some [] := by decide

-- ptr must be a managed pointer: an object reference makes the call invalid.
example :
    (step T M 0 ⟨[.constrained 11], .callvirt 2⟩ ⟨[.int32, .string]⟩).failed
      = [.constrained_ptr_byref] := by decide

-- ptr must point to thisType: a pointer to another type is unverifiable.
example :
    (step T M 0 ⟨[.constrained 10], .callvirt 2⟩ ⟨[.int32, .byref .int32]⟩).failed
      = [.constrained_ptr_type] := by decide

-- A condition that does not read ptr is reported whatever ptr is. Here ptr is
-- not a managed pointer and the argument has the wrong type: both are reported.
example :
    (step T M 0 ⟨[.constrained 11], .callvirt 2⟩ ⟨[.float, .string]⟩).failed
      = [.constrained_args, .constrained_ptr_byref] := by decide
example :
    (step T M 0 ⟨[.constrained 11], .callvirt 2⟩ ⟨[.float, .string]⟩).verdict?
      = some .invalid := by decide

-- The condition on boxed thisType reads neither the stack nor ptr. The boxed
-- value type is `object`, which is not verifier-assignable-to `string`.
example :
    stackAfter (step T MString 0 ⟨[.constrained 11], .callvirt 3⟩ ⟨[.int32, .byref .string]⟩)
      = some [] := by decide
example :
    (step T MString 0 ⟨[.constrained 10], .callvirt 3⟩ ⟨[.int32, .byref .value]⟩).failed
      = [.constrained_this] := by decide
example :
    (step T MString 0 ⟨[.constrained 10], .callvirt 3⟩ ⟨[]⟩).failed
      = [.constrained_this, .constrained_stack] := by decide
example :
    (step T MString 0 ⟨[.constrained 10], .callvirt 3⟩ ⟨[.int32, .object]⟩).failed
      = [.constrained_this, .constrained_ptr_byref] := by decide

-- The type token must name a type.
example :
    (step T M 0 ⟨[.constrained 99], .callvirt 2⟩ ⟨[.int32, .byref .value]⟩).failed
      = [.constrained_type_token] := by decide

-- The prefix must come immediately before a callvirt.
example :
    (step T M 0 ⟨[.constrained 10], .add⟩ ⟨[.int32, .int32]⟩).failed = [.constrained_follows] := by
  decide
example :
    (step T M 0 ⟨[.constrained 10, .constrained 10], .callvirt 2⟩ ⟨[.int32, .byref .value]⟩).failed
      = [.constrained_follows] := by decide

-- Stack depth, on both sides: ptr and one argument are needed.
example :
    (step T M 0 ⟨[.constrained 10], .callvirt 2⟩ ⟨[.int32]⟩).failed = [.constrained_stack] := by
  decide

-- With volatile. in front: constrained. still comes immediately before the callvirt,
-- but volatile. may not precede a callvirt.
example :
    (step T M 0 ⟨[.volatile, .constrained 10], .callvirt 2⟩ ⟨[.int32, .byref .value]⟩).failed
      = [.volatile_follows] := by decide

-- With volatile. between: neither prefix is where it must be.
example :
    (step T M 0 ⟨[.constrained 10, .volatile], .callvirt 2⟩ ⟨[.int32, .byref .value]⟩).failed
      = [.volatile_follows, .constrained_follows] := by decide

/-! ## The open choices an accepted instruction rests on -/

example : (⟨[], .ldloc 0⟩ : Instr).restsOn = [.ldloc_init] := by decide
example : (⟨[], .ldloc 0⟩ : Instr).openFindings = ["F-006"] := by decide
example : (⟨[], .stloc 0⟩ : Instr).restsOn = [.stloc_assignable] := by decide
example : (⟨[], .stloc 0⟩ : Instr).openFindings = ["F-001"] := by decide
example : (⟨[], .add⟩ : Instr).openFindings = ["F-001", "F-007"] := by decide
example : (⟨[], .call 1⟩ : Instr).openFindings = ["F-001", "F-009", "F-017"] := by decide
example :
    (⟨[], .callvirt 2⟩ : Instr).openFindings = ["F-001", "F-018", "F-019"] := by decide
example :
    (⟨[], .leave 0⟩ : Instr).openFindings = ["F-004", "F-005", "F-010", "F-020"] := by decide
example : (⟨[], .ldind .i4⟩ : Instr).openFindings = ["F-001", "F-011"] := by decide
example :
    (⟨[.constrained 10], .callvirt 2⟩ : Instr).openFindings
      = ["F-001", "F-013", "F-019"] := by decide

-- These lists are computed from the clauses of the instruction's rule. So a single
-- volatile. prefix lists F-003, the finding about a repeated prefix, although no
-- reading of F-003 would reject it. This is to change: what an outcome rests on
-- will be computed from the outcome.
example :
    (⟨[.volatile], .ldind .i4⟩ : Instr).openFindings
      = ["F-001", "F-002", "F-003", "F-011", "F-012"] := by decide
example :
    (⟨[.volatile, .volatile], .ldind .i4⟩ : Instr).openFindings
      = ["F-001", "F-002", "F-003", "F-011", "F-012"] := by decide

/-! ## The findings recorded -/

-- The verdict of a bad method token on `call` is a convention, and says so.
example : ClauseId.call_token.isConvention = true := by decide

example :
    findings.map (·.id)
      = [ "F-001", "F-002", "F-003", "F-004", "F-005", "F-006", "F-007", "F-008", "F-009"
        , "F-010", "F-011", "F-012", "F-013", "F-014", "F-015", "F-016", "F-017", "F-018"
        , "F-019", "F-020" ] := by decide

end Codicil.Proposal.Examples
