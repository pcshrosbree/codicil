import Codicil.Instr.Decide
import Codicil.Method.Whole
import Codicil.Method.Marks.Laws

/-!
# A method of real instructions, followed with the rules of the library

`Codicil/Method/Whole.lean` follows a method with the judgment on control flow. It takes what the
rule of each instruction gives as something supplied (`Setting.rule`), and the open component of
a frame as any type with three operations. This module supplies both from the library itself:

* the rule is the rule for an instruction of `Codicil/Instr.lean`, with the decisions on types
  found by the procedure of `Codicil/Instr/Decide.lean`;
* the component is what the judgment `method-marks` keeps (`Codicil/Method/Marks.lean`), and the
  facts about `this` that the rule takes as given are the functions of that judgment, at the
  component of the frame.

**This module reads no passage of the standard.** Every condition here is one of the two
judgments or of a rule, with its sources there. What the module adds is the joining, and each
choice in it is listed here.

**What is given** (`Input`). The method as the rules take it (`Codicil.Method`); the instruction at
each address, with its prefixes and operand (`Instr`); what `method-marks` is given of the
declaration (`Declared`); the maximum stack; for a method token, how the method stands to the one
that is checked (`Standing`); the three facts about an instruction that neither judgment gives;
and, for the search and the merge, a fuel, a height of the program and a test for
verifier-assignable-to.

**What this module chooses.**

1. *Two fields of the method are not taken as given.* `writesArgument0` is computed from the
   instructions (`Marks.writesArgument0`), and `interior` is empty: the sequences that create a
   delegate begin with `ldftn` or `ldvirtftn`, which are not in the first slice. For the same
   reason the fact `sequence` of every `newobj` is that there is none.
2. *The counts of an instruction are a table* (`counts`), by family and operand. They are not read
   off the stacks before and after: two stacks can be equal where an instruction has taken an
   item and put one, as `isinst` does with its own class. `counts_right` proves that the table
   says what each rule does to the stack.
3. *`leave` takes the whole stack*, since its rule gives its target the empty stack. So the
   counts of an instruction depend on the state.
4. *An operand that names an address below 0* names no instruction, and `Decoded.targets` holds
   natural numbers. Such an instruction breaks the condition `targetsBegin` of the judgment on
   control flow, whose tree cannot be given it. It is reported apart (`belowZero`), and a method
   with one is not followed.
5. *A judgment on types that the procedure does not settle* stops the following of the method
   with `Why.undecided`. That is not a refusal by a rule. `Whole.Rejected` counts every stop, so
   this module has judgments of its own: a method stopped only so is not `Rejected` here, and it is
   not `Accepted` either.
6. *The instruction after an instruction is `ret`* where the family of the instruction decoded at
   the next address is `ret`, as the clause `tailThenRet` of the judgment on control flow reads
   it.

That following a method ends is not proved here either.
-/

namespace Codicil.Method.Joined

open Codicil Codicil.Types
open Codicil.Method.Marks (Tracked)

/-! ## What is given -/

/-- What following a method of real instructions takes as given.

The parts are given apart, and nothing here checks that they agree. They are expected to: the
`standing` of a token says that the method is a constructor of the own class or of its base class
exactly where the rules are given so (`Calls.Callee.isChainConstructor`, and `ctorOf` for
`newobj`); and `declared` says of the method what `method.args` and `inInstanceConstructor` say
(whether it has a `this`, and whether it is an instance constructor). -/
structure Input where
  /-- The method, as the rules of the instructions take it. Its fields `writesArgument0` and
  `interior` are not read (`methodOf`). -/
  method : Codicil.Method
  /-- The instruction that begins at an address, with its prefixes and its operand. -/
  instrs : Nat → Option Instr
  /-- What the judgment `method-marks` is given about the declaration of the method. -/
  declared : Declared
  /-- The maximum depth of the stack that the header declares. -/
  maxStack : Nat
  /-- How the method that a token names stands to the method that is checked. -/
  standing : Nat → Standing
  /-- For the instruction at an address: the type that `constrained.` names is constrained to
  implement the interface that the method called belongs to. -/
  implementsInterface : Nat → Bool
  /-- For the instruction at an address: it stands in the type initializer of the type that
  declares the field of `stfld`. -/
  inTypeInitializer : Nat → Bool
  /-- For the instruction at an address: it stands in an instance constructor of that type. -/
  inInstanceConstructor : Nat → Bool
  /-- The fuel of the procedure that decides the relations on types. -/
  fuel : Nat
  /-- A bound on the chains of base classes of the program, for the merge. -/
  height : Height method.program
  /-- A test for verifier-assignable-to, for the merge. -/
  test : Ty → Ty → Bool

/-! ## The method as each judgment takes it -/

/-- The offsets that the operand of an operation gives, each counted from the address after the
instruction. -/
def offsets : Op → List Int
  | .br _ o | .brfalse _ o | .brtrue _ o | .beq _ o | .bge _ o | .bgeUn _ o | .bgt _ o
  | .bgtUn _ o | .ble _ o | .bleUn _ o | .blt _ o | .bltUn _ o | .bneUn _ o | .leave _ o => [o]
  | .switch os => os
  | _ => []

/-- The address that an offset names, counted from `next`; none below 0. -/
def targetOf (next : Nat) (offset : Int) : Option Nat :=
  if 0 ≤ (next : Int) + offset then some ((next : Int) + offset).toNat else none

/-- The instruction at an address, as the judgment on control flow takes it. An offset that names
an address below 0 gives no target here (`belowZero`). -/
def decoded (x : Input) (pc : Nat) : Option Decoded :=
  (x.instrs pc).map fun i =>
    { prefixes := i.prefixes
      name := i.op.follower
      targets := (offsets i.op).filterMap (targetOf (x.method.nextOf pc))
      next := x.method.nextOf pc }

/-- The method, as the judgment on control flow takes it. -/
def given (x : Input) : Given Ty where
  code := x.method.code
  table := x.method.table
  maxStack := x.maxStack
  localsInit := x.method.localsInit
  decoded := decoded x
  typeOf := x.method.typeOf

/-- The addresses of the instructions with an operand that names an address below 0. -/
def belowZero (x : Input) : List Nat :=
  x.method.code.starts.filter fun pc =>
    (x.instrs pc).any fun i =>
      (offsets i.op).any fun o => (targetOf (x.method.nextOf pc) o).isNone

/-- What the judgment `method-marks` is given of the operand of an operation. -/
def operand (x : Input) : Op → Operand
  | .ldarg n | .ldarga n | .starg n => .argument n
  | .ldloc n | .ldloca n | .stloc n => .localVariable n
  | .call tok | .callvirt tok =>
    match x.method.calleeOf tok with
    | some m => .method ⟨m.takesThis, m.isVirtual, m.isFinal, x.standing tok⟩
    | none => .other
  | .newobj tok =>
    match x.method.ctorOf tok with
    | some _ => .method ⟨true, false, false, x.standing tok⟩
    | none => .other
  | _ => .other

/-- How many items an operation takes from the stack `stack`, and how many it puts: the stack that
its rule gives to a next instruction or to a target is `stack` without its top `taken` items, with
`put` items on top (`counts_right`). For `ret`, `throw`, `rethrow`, `endfilter` and `endfinally`,
whose rules give a stack to neither, the two numbers mean nothing. The constructor of a delegate
type takes the two arguments that the rule of `newobj` fixes for it, whatever parameters it is
given with. -/
def counts (x : Input) (stack : List Ty) : Op → Nat × Nat
  | .ldarg _ | .ldarga _ | .ldloc _ | .ldloca _ | .ldcI4 _ | .ldcI8 _ | .ldnull | .ldstr _
  | .ldsfld _ | .ldtoken _ => (0, 1)
  | .starg _ | .stloc _ | .pop | .brfalse _ _ | .brtrue _ _ | .switch _ | .initobj _ => (1, 0)
  | .dup => (1, 2)
  | .nop | .br _ _ => (0, 0)
  | .add | .sub | .mul | .bitAnd | .bitOr | .bitXor | .shl | .ceq => (2, 1)
  | .conv _ | .box _ | .isinst _ | .ldflda _ | .ldobj _ | .ldind _ | .newarr _ => (1, 1)
  | .beq _ _ | .bge _ _ | .bgeUn _ _ | .bgt _ _ | .bgtUn _ _ | .ble _ _ | .bleUn _ _
  | .blt _ _ | .bltUn _ _ | .bneUn _ _ | .stfld _ | .stind _ => (2, 0)
  | .stelem => (3, 0)
  | .leave _ _ => (stack.length, 0)
  | .ret | .throw | .rethrow | .endfilter | .endfinally => (0, 0)
  | .newobj tok =>
    match x.method.ctorOf tok with
    | some c => (if Newobj.delegateType c.owner then 2 else c.params.length, 1)
    | none => (0, 0)
  | .call tok | .callvirt tok =>
    match x.method.calleeOf tok with
    | some m =>
      (m.params.length + (if m.takesThis then 1 else 0), if m.ret = .void then 0 else 1)
    | none => (0, 0)

/-- The instruction at an address, as the judgment `method-marks` takes it, at a stack. -/
def seen (x : Input) (pc : Nat) (i : Instr) (stack : List Ty) : Seen where
  decoded :=
    { prefixes := i.prefixes
      name := i.op.follower
      targets := (offsets i.op).filterMap (targetOf (x.method.nextOf pc))
      next := x.method.nextOf pc }
  operand := operand x i.op
  taken := (counts x stack i.op).1
  put := (counts x stack i.op).2

/-- The method, as the judgment `method-marks` takes it. The counts are those at the empty stack:
of the body that judgment reads only which instructions store to argument 0 or take its address,
which no count enters. -/
def body (x : Input) : Body Ty where
  given := given x
  declared := x.declared
  seen := fun pc => (x.instrs pc).map fun i => seen x pc i []

/-- The method, as the rules of the instructions take it: whether its body stores to argument 0 or
takes its address is computed, and no address is within a sequence that creates a delegate. -/
def methodOf (x : Input) : Codicil.Method :=
  { x.method with writesArgument0 := Marks.writesArgument0 (body x), interior := [] }

/-- What the rule of the instruction at `pc` takes as given, at a frame. The facts about `this` are
those of `Codicil/Method/Marks.lean`, at the component of the frame. -/
def facts (x : Input) (pc : Nat) (i : Instr) (f : Frame Ty Tracked) : Facts where
  argument0IsUninitThis := Marks.argument0IsUninitThis f.more
  topIsUninitThis := Marks.itemIsUninitThis f.more 0
  belowIsUninitThis := Marks.itemIsUninitThis f.more 1
  thirdIsUninitThis := Marks.itemIsUninitThis f.more 2
  argumentIsUninitThis := Marks.argumentIsUninitThis (seen x pc i f.state.stack) f.more
  receiverIsUninitThis := Marks.receiverIsUninitThis (seen x pc i f.state.stack) f.more
  receiverIsArgument0 := Marks.receiverIsArgument0 (seen x pc i f.state.stack) f.more
  implementsInterface := x.implementsInterface pc
  nextIsRet := (x.instrs (x.method.nextOf pc)).any fun j => j.op.follower == .ret
  constructorPending := Marks.constructorPending f.more
  inTypeInitializer := x.inTypeInitializer pc
  inInstanceConstructor := x.inInstanceConstructor pc
  sequence := .other

/-! ## The rule of an instruction, as following a method takes it -/

/-- Why the instruction at an address gives no flow. -/
inductive Why where
  /-- Its rule refuses, with these clauses. -/
  | failed (clauses : List Clause)
  /-- The procedure did not settle this judgment on types. It is not a refusal. -/
  | undecided (judgment : Fact)
  /-- No instruction is given at the address. -/
  | notGiven
  deriving DecidableEq

/-- The flow that the rule of an instruction gives, with the component after the instruction. -/
def flowOf (σ : Succ Ty) (more : Tracked) : Flow Ty Tracked where
  next := σ.next.map fun s => { state := s, more := more }
  jumps := σ.jumps.map fun p => (p.1, { state := p.2, more := more })

/-- What the rule of the instruction at `pc` gives at a frame. -/
def rule (x : Input) (pc : Nat) (_ : Decoded) (f : Frame Ty Tracked) :
    Except Why (Flow Ty Tracked) :=
  match x.instrs pc with
  | none => .error .notGiven
  | some i =>
    match stepWith x.fuel (methodOf x) (facts x pc i f) pc i f.state with
    | .undecided j => .error (.undecided j)
    | .found (.fail cs) => .error (.failed cs)
    | .found (.ok σ) =>
      .ok (flowOf σ (Marks.afterInstruction (seen x pc i f.state.stack) f.more))

/-- The setting of `Codicil/Method/Whole.lean` for a method of real instructions. -/
def setting (x : Input) : Whole.Setting Tracked Why where
  given := given x
  carry := Marks.carry x.declared
  program := x.method.program
  height := x.height
  test := x.test
  rule := rule x

/-! ## The judgments on a method of real instructions -/

/-- Following was stopped at an instruction for a judgment on types that the procedure did not
settle. Such a stop is no refusal. -/
def unsettled : Stop (Frame Ty Tracked) (Whole.Refusal Why) → Bool
  | .refused _ (.rule (.undecided _)) => true
  | _ => false

/-- A certificate: no operand names an address below 0, and the map is a certificate of the
setting (`Whole.Certified`). The first part is needed: an offset that names an address below 0
gives no target to the judgment on control flow, which would pass such an instruction. -/
def Certified (x : Input) (k : Kept (Frame Ty Tracked)) : Prop :=
  belowZero x = [] ∧ Whole.Certified (setting x) k

/-- Accepted: no operand names an address below 0, and the method is accepted in every order
(`Whole.Accepted`, the working choice of finding F-328) with the rules of the library and what
`method-marks` keeps. Following is then stopped in no order, not even for a judgment that is not
settled. -/
def Accepted (x : Input) : Prop := belowZero x = [] ∧ Whole.Accepted (setting x)

/-- Rejected: an operand names an address below 0; or an instruction breaks a condition that reads
no frame; or following is stopped, in some order, by a refusal of a rule or of a tree. A stop for a
judgment that is not settled does not make a method rejected. -/
def Rejected (x : Input) : Prop :=
  belowZero x ≠ [] ∨ ¬ Whole.Lexical (given x) ∨
    ∃ st, Whole.Stopped (setting x) st ∧ unsettled st = false

/-- The solver: the addresses of the operands that name an address below 0, if there are any, and
else the answer of `Whole.solve`. It follows the method in one order, and its answer says what
happens in that order. -/
def solve (x : Input) (fuel : Nat) : Except (List Nat) (Whole.Solved Tracked Why) :=
  if belowZero x = [] then .ok (Whole.solve (setting x) fuel) else .error (belowZero x)

end Codicil.Method.Joined
