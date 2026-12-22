import Codicil.Augments
import Codicil.Unowned
import Codicil.Exceptions.Findings
import Codicil.Types.Findings
import Codicil.Groups.Prefixes
import Codicil.Families.Ldloc
import Codicil.Families.Ldloca
import Codicil.Families.Stloc
import Codicil.Families.Ldarg
import Codicil.Families.Ldarga
import Codicil.Families.Starg
import Codicil.Families.LdcI4
import Codicil.Families.LdcI8
import Codicil.Families.Ldnull
import Codicil.Families.Ldstr
import Codicil.Families.Dup
import Codicil.Families.Pop
import Codicil.Families.Nop
import Codicil.Families.Add
import Codicil.Families.Sub
import Codicil.Families.Mul
import Codicil.Families.BitAnd
import Codicil.Families.BitOr
import Codicil.Families.BitXor
import Codicil.Families.Shl
import Codicil.Families.Ceq
import Codicil.Families.Conv
import Codicil.Families.Call
import Codicil.Families.Callvirt
import Codicil.Families.Leave
import Codicil.Families.Ldind
import Codicil.Families.Constrained

/-!
# An instruction with its prefixes

Each family's module gives the rule for one family, with clauses named for that
family alone. This module puts them together: one type of clause and one type of
finding for every instruction, the rule for an instruction with its prefixes,
and the checker. Nothing about any instruction is stated here; every line of
every rule comes from a family or from a shared group.

The clauses and findings are those of every family. The rule for an instruction with its
prefixes covers the worked families only so far: `ldloc`, `call`, `callvirt`,
`leave`, `ldind` and `constrained. callvirt`. Those rules are stated over any type of
types, and so is the rule for an instruction. The rules for the loads and stores
(`Codicil/Families/LoadsStores.lean`) and for the numeric instructions
(`Codicil/Families/Numeric.lean`) are stated over the types of `Codicil/Types/`, and are
not among the operations here: their clauses are listed, and each rule is run in its own
module.

Agreement between the checker and the rules is an instance of the theorems of
`Codicil.Tree`, which hold for every rule.
-/

namespace Codicil

/-! ## Instructions -/

/-- A prefix. `constrained.` carries its type token. -/
inductive Prefix where
  | volatile
  | constrained (thisType : Nat)
  deriving DecidableEq, Repr

/-- The decoded instructions written so far. Short and long encodings decode to
the same value: `ldloc.0`, `ldloc.s 0` and `ldloc 0` are all `ldloc 0`. -/
inductive Op where
  | ldloc (index : Nat)
  | call (token : Nat)
  | callvirt (token : Nat)
  | leave (target : Nat)
  | ldind (type : Ldind.IndType)
  deriving DecidableEq, Repr

/-- An instruction with its prefixes. "An instruction having one or more prefixes
introduces only one instruction that begins at the first byte of the first
instruction prefix" (§III.1.7.1). -/
structure Instr where
  prefixes : List Prefix
  op : Op
  deriving DecidableEq, Repr

/-! ## What the rules read

All of it is input. The fields about types are questions the shared definitions
answer; nothing here says what the answers are. -/

structure Env (Ty : Type) where
  intermediate : Ty → Ty
  verification : Ty → Ty
  boxed : Ty → Ty
  ofInd : Ldind.IndType → Ty
  pointee : Ty → Option Ty
  isNativeInt : Ty → Bool
  isReference : Ty → Bool
  isGenericParam : Ty → Bool
  AssignableTo : Ty → Ty → Prop
  decAssignable : DecidableRel AssignableTo
  VerifierAssignableTo : Ty → Ty → Prop
  decVerifierAssignable : DecidableRel VerifierAssignableTo
  /-- The types of the method's local variables, from the locals signature. -/
  locals : List Ty
  /-- The `localsinit` flag of the method header. -/
  localsInit : Bool
  /-- What a metadata token refers to, when it refers to a type. -/
  typeOf : Nat → Option Ty
  /-- What a metadata token refers to, when it refers to a method. -/
  callee : Nat → Option (Calls.Callee Ty)
  /-- Is the address the first byte of an instruction of this method? -/
  isInstr : Nat → Bool
  /-- The method's exception table. -/
  entries : List Leave.Entry

attribute [instance] Env.decAssignable Env.decVerifierAssignable

/-- What `ldind` reads. -/
def Env.ldind {Ty : Type} (E : Env Ty) : Ldind.Reads Ty where
  pointee := E.pointee
  isNativeInt := E.isNativeInt
  isGenericParam := E.isGenericParam
  isReference := E.isReference
  ofInd := E.ofInd
  intermediate := E.intermediate
  verification := E.verification
  AssignableTo := E.AssignableTo
  decAssignable := E.decAssignable

/-! ## One type of finding and one type of clause -/

/-- Every finding, each under the group or family that states it. A finding of a
shared group has one identifier here, whichever family's clause cites it. -/
inductive FindingId where
  | prefixes (f : Prefixes.FindingId)
  | calls (f : Calls.FindingId)
  | ldloc (f : Ldloc.FindingId)
  | loadsStores (f : LoadsStores.FindingId)
  | numeric (f : Numeric.FindingId)
  | call (f : Call.FindingId)
  | callvirt (f : Callvirt.FindingId)
  | leave (f : Leave.FindingId)
  | ldind (f : Ldind.FindingId)
  | constrained (f : Constrained.FindingId)
  | augments (f : Augments.FindingId)
  | unowned (f : Unowned.FindingId)
  | exceptions (f : Exceptions.FindingId)
  | types (f : Types.FindingId)
  deriving DecidableEq, Repr

/-- A finding that a clause of `ldarg`, `ldarga`, `starg`, `ldloca` or `stloc` cites, under
the group, the family or the shared definitions that state it. -/
def FindingId.ofCited : LoadsStores.Cited → FindingId
  | .own f => .loadsStores f
  | .types f => .types f
  | .ldind f => .ldind f
  | .ldloc f => .ldloc f

/-- A finding that a clause of `add` or `sub` cites, under the module that states it. -/
def FindingId.ofNumericCited : Numeric.Cited → FindingId
  | .own f => .numeric f
  | .ldind f => .ldind f

/-- The findings of the library, in parts: those of each group of shared clauses,
of each family, of the augments document, those no module owns yet, and those of
the shared definitions of exception handling and of the types. The
checks across the library are proved part by part, so that none of them
evaluates one list of every clause. One check does read one list about every
finding: that no two findings share a number. -/
def findingParts : List (List FindingId) :=
  [ (Findings.all (F := Prefixes.FindingId)).map .prefixes
  , (Findings.all (F := Calls.FindingId)).map .calls
  , (Findings.all (F := Ldloc.FindingId)).map .ldloc
  , (Findings.all (F := LoadsStores.FindingId)).map .loadsStores
  , (Findings.all (F := Numeric.FindingId)).map .numeric
  , (Findings.all (F := Call.FindingId)).map .call
  , (Findings.all (F := Callvirt.FindingId)).map .callvirt
  , (Findings.all (F := Leave.FindingId)).map .leave
  , (Findings.all (F := Ldind.FindingId)).map .ldind
  , (Findings.all (F := Constrained.FindingId)).map .constrained
  , (Findings.all (F := Augments.FindingId)).map .augments
  , (Findings.all (F := Unowned.FindingId)).map .unowned
  , (Findings.all (F := Exceptions.FindingId)).map .exceptions
  , (Findings.all (F := Types.FindingId)).map .types ]

instance : Findings FindingId where
  info
    | .prefixes f => Findings.info f
    | .calls f => Findings.info f
    | .ldloc f => Findings.info f
    | .loadsStores f => Findings.info f
    | .numeric f => Findings.info f
    | .call f => Findings.info f
    | .callvirt f => Findings.info f
    | .leave f => Findings.info f
    | .ldind f => Findings.info f
    | .constrained f => Findings.info f
    | .augments f => Findings.info f
    | .unowned f => Findings.info f
    | .exceptions f => Findings.info f
    | .types f => Findings.info f
  all := findingParts.flatten

inductive Clause where
  | prefixes (c : Prefixes.Clause)
  | ldloc (c : Ldloc.Clause)
  | ldloca (c : Ldloca.Clause)
  | stloc (c : Stloc.Clause)
  | ldarg (c : Ldarg.Clause)
  | ldarga (c : Ldarga.Clause)
  | starg (c : Starg.Clause)
  | ldcI4 (c : LdcI4.Clause)
  | ldcI8 (c : LdcI8.Clause)
  | ldnull (c : Ldnull.Clause)
  | ldstr (c : Ldstr.Clause)
  | dup (c : Dup.Clause)
  | pop (c : Pop.Clause)
  | nop (c : Nop.Clause)
  | add (c : Add.Clause)
  | sub (c : Sub.Clause)
  | mul (c : Mul.Clause)
  | bitAnd (c : BitAnd.Clause)
  | bitOr (c : BitOr.Clause)
  | bitXor (c : BitXor.Clause)
  | shl (c : Shl.Clause)
  | ceq (c : Ceq.Clause)
  | conv (c : Conv.Clause)
  | call (c : Call.Clause)
  | callvirt (c : Callvirt.Clause)
  | leave (c : Leave.Clause)
  | ldind (c : Ldind.Clause)
  | constrained (c : Constrained.Clause)
  deriving DecidableEq, Repr

/-- The clauses on the lines that the list of prefixes adds to a rule. -/
def prefixClauses : List Clause := (Clauses.all (C := Prefixes.Clause)).map .prefixes

/-- The clauses of one family, named as clauses of an instruction. -/
def Clause.of {C F : Type} [Clauses C F] (emb : C → Clause) : List Clause :=
  (Clauses.all (C := C)).map emb

/-- The clauses of the library, in parts: those of the prefix lines, and those of
each family. -/
def clauseParts : List (List Clause) :=
  [ prefixClauses
  , Clause.of .ldloc
  , Clause.of .ldloca
  , Clause.of .stloc
  , Clause.of .ldarg
  , Clause.of .ldarga
  , Clause.of .starg
  , Clause.of .ldcI4
  , Clause.of .ldcI8
  , Clause.of .ldnull
  , Clause.of .ldstr
  , Clause.of .dup
  , Clause.of .pop
  , Clause.of .nop
  , Clause.of .add
  , Clause.of .sub
  , Clause.of .mul
  , Clause.of .bitAnd
  , Clause.of .bitOr
  , Clause.of .bitXor
  , Clause.of .shl
  , Clause.of .ceq
  , Clause.of .conv
  , Clause.of .call
  , Clause.of .callvirt
  , Clause.of .leave
  , Clause.of .ldind
  , Clause.of .constrained ]

instance : Clauses Clause FindingId where
  info
    | .prefixes c => (Clauses.info c).map .prefixes
    | .ldloc c => (Clauses.info c).map .ldloc
    | .ldloca c => (Clauses.info c).map .ofCited
    | .stloc c => (Clauses.info c).map .ofCited
    | .ldarg c => (Clauses.info c).map .ofCited
    | .ldarga c => (Clauses.info c).map .ofCited
    | .starg c => (Clauses.info c).map .ofCited
    | .ldcI4 c => (Clauses.info c).map .loadsStores
    | .ldcI8 c => (Clauses.info c).map .loadsStores
    | .ldnull c => (Clauses.info c).map .loadsStores
    | .ldstr c => (Clauses.info c).map .loadsStores
    | .dup c => (Clauses.info c).map .loadsStores
    | .pop c => (Clauses.info c).map .loadsStores
    | .nop c => (Clauses.info c).map .loadsStores
    | .add c => (Clauses.info c).map .ofNumericCited
    | .sub c => (Clauses.info c).map .ofNumericCited
    | .mul c => (Clauses.info c).map .numeric
    | .bitAnd c => (Clauses.info c).map .numeric
    | .bitOr c => (Clauses.info c).map .numeric
    | .bitXor c => (Clauses.info c).map .numeric
    | .shl c => (Clauses.info c).map .numeric
    | .ceq c => (Clauses.info c).map .numeric
    | .conv c => (Clauses.info c).map .numeric
    | .call c => (Clauses.info c).map (WithGroup.elim FindingId.calls FindingId.call)
    | .callvirt c => (Clauses.info c).map (WithGroup.elim FindingId.calls FindingId.callvirt)
    | .leave c => (Clauses.info c).map .leave
    | .ldind c => (Clauses.info c).map .ldind
    | .constrained c =>
      (Clauses.info c).map (WithGroup.elim FindingId.calls FindingId.constrained)
  all := clauseParts.flatten

/-! ## The rule for an instruction without its prefix lines -/

/-- What the prefix lines stand in front of: the operation's own rule, or, for a
`callvirt` with a `constrained.` prefix, the rule for `constrained. callvirt`
with the prefix's type token and the method token. -/
inductive Base where
  | plain (op : Op)
  | constrainedCallvirt (thisType method : Nat)
  deriving DecidableEq, Repr

/-- The type token of the last `constrained.` prefix, if there is one. -/
def constrainedToken : List Prefix → Option Nat
  | [] => none
  | .constrained t :: rest => (constrainedToken rest).or (some t)
  | .volatile :: rest => constrainedToken rest

def Instr.base (i : Instr) : Base :=
  match i.op, constrainedToken i.prefixes with
  | .callvirt method, some thisType => .constrainedCallvirt thisType method
  | op, _ => .plain op

def Op.shape : Op → Shape Clause
  | .ldloc _ => Ldloc.shape.map .ldloc
  | .call _ => Call.shape.map .call
  | .callvirt _ => Callvirt.shape.map .callvirt
  | .leave _ => Leave.shape.map .leave
  | .ldind _ => Ldind.shape.map .ldind

def Base.shape : Base → Shape Clause
  | .plain op => op.shape
  | .constrainedCallvirt _ _ => Constrained.shape.map .constrained

section
variable {Ty : Type} [DecidableEq Ty] (E : Env Ty)

/-- The rule for an operation without prefixes, at address `pc`, in state `s`. -/
def opRule (pc : Nat) (s : State Ty) : (op : Op) → Rule Clause (Succ Ty) op.shape
  | .ldloc n => (Ldloc.rule E.intermediate E.locals E.localsInit n s).map Clause.ldloc
  | .call token =>
    (Call.rule E.pointee E.VerifierAssignableTo E.intermediate (E.callee token) s).map Clause.call
  | .callvirt token =>
    (Callvirt.rule E.pointee E.VerifierAssignableTo E.intermediate (E.callee token) s).map
      Clause.callvirt
  | .leave target => (Leave.rule E.isInstr E.entries pc target s).map Clause.leave
  | .ldind type => (Ldind.rule E.ldind type s).map Clause.ldind

def baseRule (pc : Nat) (s : State Ty) : (b : Base) → Rule Clause (Succ Ty) b.shape
  | .plain op => opRule E pc s op
  | .constrainedCallvirt thisType method =>
    (Constrained.rule E.pointee E.VerifierAssignableTo E.intermediate E.boxed (E.typeOf thisType)
      (E.callee method) s).map Clause.constrained

end

/-! ## The prefix lines -/

/-- May `volatile.` precede the operation (§III.2.6)? Of the operations written
so far, only `ldind`. -/
def Op.volatileMayPrecede : Op → Bool
  | .ldind _ => true
  | _ => false

/-- May `constrained.` precede the operation? Only `callvirt`, of the forms
written so far. -/
def Op.constrainedMayPrecede : Op → Bool
  | .callvirt _ => true
  | _ => false

def Prefix.isConstrained : Prefix → Bool
  | .constrained _ => true
  | .volatile => false

def Instr.volatiles (i : Instr) : Nat := i.prefixes.count .volatile

def Instr.constraineds (i : Instr) : Nat := i.prefixes.countP Prefix.isConstrained

def Instr.hasVolatile (i : Instr) : Bool := decide (0 < i.volatiles)

def Instr.hasConstrained (i : Instr) : Bool := decide (0 < i.constraineds)

/-- The prefix lines, for an instruction that has `volatile.` (`v`), or
`constrained.` (`c`), or both. -/
def prefixShape : (v c : Bool) → Shape Clause → Shape Clause
  | false, false, sh => sh
  | true, false, sh =>
    Prefixes.kindShape .prefixes .volatile <|
    .note (.prefixes .transparent) sh
  | false, true, sh =>
    Prefixes.kindShape .prefixes .constrained sh
  | true, true, sh =>
    Prefixes.kindShape .prefixes .volatile <|
    Prefixes.kindShape .prefixes .constrained <|
    .test (.prefixes .together) <|
    .note (.prefixes .transparent) sh

def prefixRule {σ : Type} (i : Instr) :
    (v c : Bool) → {sh : Shape Clause} → Rule Clause σ sh → Rule Clause σ (prefixShape v c sh)
  | false, false, _, r => r
  | true, false, _, r =>
    Prefixes.kindLines Clause.prefixes .volatile i.op.volatileMayPrecede i.volatiles <|
    Prefixes.transparentLine Clause.prefixes r
  | false, true, _, r =>
    Prefixes.kindLines Clause.prefixes .constrained i.op.constrainedMayPrecede i.constraineds r
  | true, true, _, r =>
    Prefixes.kindLines Clause.prefixes .volatile i.op.volatileMayPrecede i.volatiles <|
    Prefixes.kindLines Clause.prefixes .constrained i.op.constrainedMayPrecede i.constraineds <|
    -- The standard says of no pair of the prefixes written so far that they can be combined.
    Prefixes.togetherLine Clause.prefixes false <|
    Prefixes.transparentLine Clause.prefixes r

/-! ## The rule for an instruction, and the checker -/

/-- The shape of the rule for an instruction with its prefixes. -/
def Instr.shape (i : Instr) : Shape Clause :=
  prefixShape i.hasVolatile i.hasConstrained i.base.shape

section
variable {Ty : Type} [DecidableEq Ty] (E : Env Ty)

/-- The rule for an instruction with its prefixes, at address `pc`, in state `s`. -/
def rule (pc : Nat) (i : Instr) (s : State Ty) : Rule Clause (Succ Ty) i.shape :=
  prefixRule i i.hasVolatile i.hasConstrained (baseRule E pc s i.base)

/-- `Accepted E pc i s σ`: instruction `i` at address `pc`, in state `s`, is
accepted, with successors `σ`. -/
def Accepted (pc : Nat) (i : Instr) (s : State Ty) (σ : Succ Ty) : Prop :=
  (rule E pc i s).Accepts σ

/-- `Failed E pc i s c`: clause `c` fails for instruction `i`. -/
def Failed (pc : Nat) (i : Instr) (s : State Ty) (c : Clause) : Prop :=
  (rule E pc i s).Fails c

/-- `Rejected E pc i s v`: instruction `i` is rejected, with verdict `v`. -/
def Rejected (pc : Nat) (i : Instr) (s : State Ty) (v : Verdict) : Prop :=
  (rule E pc i s).Rejects v

/-- The checker: the successors, or every clause that failed. -/
def step (pc : Nat) (i : Instr) (s : State Ty) : Result Clause (Succ Ty) :=
  (rule E pc i s).run

end

/-! ## Agreement

Each is an instance of a theorem proved once in `Codicil.Tree`. -/

section
variable {Ty : Type} [DecidableEq Ty] {E : Env Ty} {pc : Nat} {i : Instr} {s : State Ty}

/-- **Agreement on acceptance.** -/
theorem step_ok_iff {σ : Succ Ty} : Accepted E pc i s σ ↔ step E pc i s = .ok σ :=
  Rule.run_ok_iff _ _

/-- **Agreement on failed clauses.** -/
theorem step_fail_iff {c : Clause} : Failed E pc i s c ↔ c ∈ (step E pc i s).failed :=
  Rule.run_fail_iff _ _

/-- **Agreement on the verdict.** -/
theorem rejected_iff {v : Verdict} : Rejected E pc i s v ↔ (step E pc i s).verdict? = some v :=
  Rule.run_verdict_iff _ _

/-- **The rules are total.** -/
theorem step_total : (∃ σ, Accepted E pc i s σ) ∨ (∃ c, Failed E pc i s c) :=
  Rule.total _

/-- **Acceptance is deterministic.** -/
theorem accepted_unique {σ σ' : Succ Ty}
    (h : Accepted E pc i s σ) (h' : Accepted E pc i s σ') : σ = σ' :=
  Rule.accepts_unique _ h h'

/-- **Acceptance and failure exclude each other.** -/
theorem accepted_not_failed {σ : Succ Ty} {c : Clause}
    (h : Accepted E pc i s σ) : ¬ Failed E pc i s c :=
  Rule.accepts_not_fails _ h

end

/-! ## Examples

These run the checker on instructions with prefixes, over a toy type system, and
Lean's kernel checks each by evaluation. A passing example shows only that the
checker agrees with what its author expected. -/

namespace Instr.Examples

inductive Toy where
  | int32 | int64 | nativeInt | float | object | string | value | param
  | byref (pointee : Toy)
  deriving DecidableEq, Repr

/-- A toy relation: a type to itself, and `string` to `object`. -/
def ToyAssignable (t u : Toy) : Prop := t = u ∨ (t = .string ∧ u = .object)

instance : DecidableRel ToyAssignable := fun t u => by unfold ToyAssignable; infer_instance

/-- An instance method on `object` that takes `(int32)`. -/
def onObject : Calls.Callee Toy :=
  { owner := .object, this := some .object, params := [.int32], ret := none
    accessible := true, abstract := false }

/-- Token 1 names the value type, and token 2 the method on `object`. -/
def E : Env Toy where
  intermediate := id
  verification := id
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
  isNativeInt t := t == .nativeInt
  isReference t := t == .object || t == .string
  isGenericParam t := t == .param
  AssignableTo := ToyAssignable
  decAssignable := inferInstance
  VerifierAssignableTo := ToyAssignable
  decVerifierAssignable := inferInstance
  locals := [.int32]
  localsInit := true
  typeOf
    | 1 => some .value
    | _ => none
  callee
    | 2 => some onObject
    | _ => none
  isInstr _ := true
  entries := []

/-- The checker on an instruction with the given prefixes; the stack is written
top first. -/
def run (prefixes : List Prefix) (op : Op) (stack : List Toy) : Result Clause (Succ Toy) :=
  step E 0 ⟨prefixes, op⟩ ⟨stack⟩

def shapeOf (prefixes : List Prefix) (op : Op) : Shape Clause := Instr.shape ⟨prefixes, op⟩

-- volatile. ldind.i4: the prefix changes nothing about the stack.
example : run [.volatile] (.ldind .i4) [.byref .int32] = .ok (.fallThrough ⟨[.int32]⟩) := by
  decide

-- That acceptance rests on two findings whose other readings reject something the
-- working choice accepts: the one about unmanaged pointers, cited by ldind's clause
-- on the kind of address, and the one about ldind's "consistent with the type of the
-- pointer". The other findings its clauses cite have readings that would accept more,
-- or change only a verdict.
example :
    (run [.volatile] (.ldind .i4) [.byref .int32]).restsOn (shapeOf [.volatile] (.ldind .i4))
      = [.ldind .unmanagedPointer, .ldind .consistentUse] := by decide
example :
    (run [.volatile] (.ldind .i4) [.byref .int32]).basis (shapeOf [.volatile] (.ldind .i4))
      = .workingChoice := by decide

-- A repeated prefix: invalid, by a working choice under the finding on repetition.
example :
    (run [.volatile, .volatile] (.ldind .i4) [.byref .int32]).failed
      = [.prefixes (.once .volatile)] := by decide
example :
    (run [.volatile, .volatile] (.ldind .i4) [.byref .int32]).verdict? = some .invalid := by
  decide
example :
    (run [.volatile, .volatile] (.ldind .i4) [.byref .int32]).restsOn
        (shapeOf [.volatile, .volatile] (.ldind .i4))
      = [.prefixes .repeated] := by decide

-- volatile. before an instruction it may not precede.
example :
    (run [.volatile] (.ldloc 0) []).failed = [.prefixes (.permitted .volatile)] := by
  decide
example :
    (run [.volatile] (.ldloc 0) []).restsOn (shapeOf [.volatile] (.ldloc 0))
      = [.prefixes .shallOrShould] := by decide

-- constrained. callvirt, on a stack that callvirt alone rejects.
example :
    run [.constrained 1] (.callvirt 2) [.int32, .byref .value] = .ok (.fallThrough ⟨[]⟩) := by
  decide
example : (run [] (.callvirt 2) [.int32, .byref .value]).failed ≠ [] := by decide

-- constrained. before an instruction it may not precede, and constrained. twice.
example :
    (run [.constrained 1] (.ldloc 0) []).failed
      = [.prefixes (.permitted .constrained)] := by decide
example :
    (run [.constrained 1, .constrained 1] (.callvirt 2) [.int32, .byref .value]).failed
      = [.prefixes (.once .constrained)] := by decide

-- Two different prefixes. volatile. may not precede callvirt, and the standard
-- says of no two of the prefixes written that they can be combined.
example :
    (run [.volatile, .constrained 1] (.callvirt 2) [.int32, .byref .value]).failed
      = [.prefixes (.permitted .volatile), .prefixes .together] := by decide

-- The order in which the prefixes stand is not read.
example :
    run [.constrained 1, .volatile] (.callvirt 2) [.int32, .byref .value]
      = run [.volatile, .constrained 1] (.callvirt 2) [.int32, .byref .value] := by decide

end Instr.Examples

end Codicil
