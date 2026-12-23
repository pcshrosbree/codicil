import Codicil.Instr
import Codicil.Instr.Decide

/-!
# Examples of the rule for an instruction with its prefixes

These run the checker (`step`) on instructions with and without prefixes. Lean's kernel checks each by
evaluation. A passing example shows only that the checker agrees with what its author expected.

They run in one method, `M`, of the program `Siblings.program` of `Codicil/Types/Laws.lean`, in which two
classes, `left` and `right`, extend System.Object, here `root`. Where a rule takes decisions of relations,
they are given as the examples of its family give them. The last section runs `stepWith` of
`Codicil/Instr/Decide.lean`, which finds them. A stack is written top first.
-/

namespace Codicil.Instr.Examples

open Types.Siblings (left right root program)
open Codicil.Numeric (int32 int64)
open Codicil.Numeric.Examples (value)
open Codicil.LoadsStores.Examples (yes no)
open Codicil.Objects.Examples (pair settled noFirst)

/-! ## The method and the facts -/

/-- What the tokens of `M` name. Token 1 is the value type of the program, 2 the class `left`, 4 an
instance field of `left` of type int32, 5 a constructor of `right` that takes nothing, 6 a virtual method
of System.Object that takes an int32, 7 a static method that takes nothing, and 8 a static virtual method
of an interface that takes nothing. Token 3 is of a kind that
names a type, and names nothing. -/
def kindOf : Nat → Objects.TokenKind
  | 1 | 2 | 3 => .typeDef
  | 4 => .fieldRef
  | 5 => .methodDef
  | 6 | 7 | 8 => .methodRef
  | _ => .other

def typeOf : Nat → Option Types.Ty
  | 1 => some value
  | 2 => some left
  | _ => none

/-- A method with one argument, `left`, and local variables of types int32, `left` and int64. It returns
nothing, has no exception table, and its instructions begin at the addresses 0 to 7. -/
def M : Method where
  program := program
  reading := .working
  nullable := Objects.Examples.nullable
  byrefLike _ := false
  stringName := 10
  handles := ⟨.named .value 11 .nil, .named .value 12 .nil, .named .value 13 .nil⟩
  args := [left]
  locals := [int32, left, int64]
  localsInit := true
  returns := .void
  returnsByrefLike := false
  writesArgument0 := false
  code := ⟨List.range 8, 8⟩
  table := []
  interior := []
  nextOf pc := pc + 1
  kindOf := kindOf
  typeOf := typeOf
  fieldOf | 4 => some Stfld.Examples.plain | _ => none
  ctorOf | 5 => some (Newobj.Examples.ctor []) | _ => none
  invokeOf _ := Newobj.Examples.plain
  calleeOf
    | 6 => some Callvirt.Examples.ofObject
    | 7 => some (Call.Examples.static [])
    | 8 => some { Call.Examples.static [] with owner := some Call.Examples.iface, isVirtual := true }
    | _ => none
  stringLiteral _ := false
  names token := token = 1 ∨ token = 2

/-- Nothing against any instruction: no value is an uninitialized `this`, and none of the other facts
holds. -/
def F : Facts where
  argument0IsUninitThis := false
  topIsUninitThis := false
  belowIsUninitThis := false
  thirdIsUninitThis := false
  argumentIsUninitThis := false
  receiverIsUninitThis := false
  receiverIsArgument0 := false
  implementsInterface := false
  nextIsRet := false
  constructorPending := false
  inTypeInitializer := false
  inInstanceConstructor := false
  sequence := .other

/-- The same, with a `ret` after the instruction. -/
def beforeRet : Facts := { F with nextIsRet := true }

/-- The checker on an instruction at the address 0. The decisions are left out where the operation needs
none. -/
def run (prefixes : List Slice.Prefix) (op : Op) (stack : List Types.Ty) (facts : Facts := F)
    (d : Decisions M facts ⟨prefixes, op⟩ ⟨stack⟩ := by exact ()) : Result Clause (Succ Types.Ty) :=
  step M facts 0 ⟨prefixes, op⟩ ⟨stack⟩ d

def shapeOf (op : Op) : Shape Clause := Instr.shape ⟨[], op⟩

/-- Accepted, and control falls through with this stack. -/
def leaves (stack : List Types.Ty) : Result Clause (Succ Types.Ty) := .ok (.fallThrough ⟨stack⟩)

/-! ## The prefixes -/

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
example : (run [.volatile] (.leave .short 5) []).failed = [.prefixes (.permitted .volatile)] := by
  decide

-- A clause of the list and one of the operation are both reported.
example : (run [.tail] (.ldloc 3) []).failed = [.prefixes (.permitted .tail), .ldloc .index] := by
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

-- The order in which the prefixes stand is not read.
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

/-- constrained. call of the static virtual method of the interface. -/
def callStatic (facts : Facts) : Result Clause (Succ Types.Ty) :=
  run [.constrained 2] (.call 8) [] facts
    (d := Call.Examples.forMethod ⟨fun h => absurd h (by decide), fun _ => noFirst, ()⟩)

-- That the type implements the interface is a fact that the rule is given.
example : callStatic { F with implementsInterface := true } = leaves [] := by decide
example : (callStatic F).failed = [.call .implementor] := by decide

/-! ## One accepted and one rejected instruction from each group of families

The calls are above. -/

/-! ### Loads and stores -/

-- stloc of an object to a local variable of its class, and of an int32 to the same.
example : run [] (.stloc 1) [left] (d := yes .equal) = leaves [] := by decide
example : (run [] (.stloc 1) [int32] (d := no Newobj.Examples.int32_not_left)).failed
    = [.stloc .verifiable] := by decide

/-! ### Numeric -/

-- add of two int32, and of an object and an int32.
example : run [] .add [int32, int32] = leaves [int32] := by decide
example : (run [] .add [left, int32]).failed = [.add .table] := by decide
-- A mark of the record of facts reaches the rule.
example : (run [] .add [int32, int32] { F with topIsUninitThis := true }).failed
    = [.add .initialized] := by decide

/-! ### Branches -/

-- leave reads the instructions of the method: from the address 0 to 6, and to 8, where none begins.
example : run [] (.leave .short 5) [int32] = .ok (.branchTo 6 ⟨[]⟩) := by decide
example : (run [] (.leave .short 7) [int32]).failed = [.leave .target] := by decide
-- So does brtrue, which has two successors. An offset that the short form cannot hold is reported with it.
example : run [] (.brtrue .long 5) [int32] = .ok (.fallThroughOr 6 ⟨[]⟩) := by decide
example : (run [] (.brtrue .short 500) [int32]).failed = [.brtrue .offset, .brtrue .target] := by decide
-- A switch goes to any of its targets.
example : run [] (.switch [1, 3]) [int32]
    = .ok ⟨some ⟨[]⟩, [(2, ⟨[]⟩), (4, ⟨[]⟩)]⟩ := by decide

/-! ### Objects -/

-- box of the value type, and with a token that names nothing.
example : run [] (.box 1) [value] (d := pair) = leaves [.boxed value] := by decide
example : (run [] (.box 3) [value] (d := Objects.Examples.noSecond)).failed = [.box .type] := by decide
-- newobj of a constructor.
example : run [] (.newobj 5) []
    (d := Newobj.Examples.forCtor ⟨(), noFirst, Newobj.Examples.noFunction⟩) = leaves [right] := by
  decide

/-! ## With the decisions found by the procedure -/

/-- The checker with the decisions found at the fuel given. -/
def find (fuel : Nat) (ps : List Slice.Prefix) (op : Op) (stack : List Types.Ty) (facts : Facts := F) :
    Attempt (Result Clause (Succ Types.Ty)) :=
  stepWith fuel M facts 0 ⟨ps, op⟩ ⟨stack⟩

-- An operation that needs nothing decided needs no fuel.
example : find 0 [] .add [int32, int32] = .found (leaves [int32]) := by decide
-- The same answers as above, for stloc, stfld, constrained. callvirt, tail. call and newobj.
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

-- `undecided` is not a refusal, and not an acceptance. The procedure does not settle whether an int32 is
-- verifier-assignable-to int64. It is not, and `step` rejects the store where it is given the proof.
example : find 40 [] (.stloc 2) [int32] = .undecided (.ver int32 int64) := by decide
example : (run [] (.stloc 2) [int32] (d := no Objects.Examples.int32_not_int64)).failed
    = [.stloc .verifiable] := by decide

end Codicil.Instr.Examples
