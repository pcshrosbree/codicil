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
import Codicil.Families.Box
import Codicil.Families.Initobj
import Codicil.Families.Isinst
import Codicil.Families.Ldflda
import Codicil.Families.Ldsfld
import Codicil.Families.Stfld
import Codicil.Families.Ldobj
import Codicil.Families.Stind
import Codicil.Families.Newarr
import Codicil.Families.Newobj
import Codicil.Families.Stelem
import Codicil.Families.Ldtoken
import Codicil.Families.Br
import Codicil.Families.Brfalse
import Codicil.Families.Brtrue
import Codicil.Families.Beq
import Codicil.Families.Bge
import Codicil.Families.BgeUn
import Codicil.Families.Bgt
import Codicil.Families.BgtUn
import Codicil.Families.Ble
import Codicil.Families.BleUn
import Codicil.Families.Blt
import Codicil.Families.BltUn
import Codicil.Families.BneUn
import Codicil.Families.Switch
import Codicil.Families.Ret
import Codicil.Families.Throw
import Codicil.Families.Rethrow
import Codicil.Families.Endfilter
import Codicil.Families.Endfinally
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
`leave` and `constrained. callvirt`. Those rules are stated over any type of
types, and so is the rule for an instruction. The rules for the loads and stores
(`Codicil/Families/LoadsStores.lean`), for the numeric instructions
(`Codicil/Families/Numeric.lean`), for the instructions on objects and addresses
(`Codicil/Families/Objects.lean`), `ldind` among them, and for the branches and the other
transfers of control (`Codicil/Families/Branches.lean`), but for `leave`, are stated over the types of
`Codicil/Types/`, and are not among the operations here: their clauses are listed, and each
rule is run in its own module.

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
the same value: `ldloc.0`, `ldloc.s 0` and `ldloc 0` are all `ldloc 0`. The exception is
`leave`, which keeps its form, since the form limits the offset. -/
inductive Op where
  | ldloc (index : Nat)
  | call (token : Nat)
  | callvirt (token : Nat)
  | leave (form : Branches.OffsetForm) (offset : Int)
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
  boxed : Ty → Ty
  pointee : Ty → Option Ty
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
  /-- The addresses at which the instructions of this method begin. -/
  code : Exceptions.Code
  /-- The method's exception table. -/
  table : Exceptions.Table Nat
  /-- The addresses within the sequences that create a delegate, other than the first of
  each. -/
  interior : List Nat
  /-- The address of the instruction after the one at an address. -/
  nextOf : Nat → Nat

attribute [instance] Env.decVerifierAssignable

/-- What `leave` reads, at address `pc`. -/
def Env.site {Ty : Type} (E : Env Ty) (pc : Nat) : Branches.Site Nat where
  code := E.code
  table := E.table
  interior := E.interior
  address := pc
  next := E.nextOf pc

/-! ## One type of finding and one type of clause -/

/-- Every finding, each under the group or family that states it. A finding of a
shared group has one identifier here, whichever family's clause cites it. -/
inductive FindingId where
  | prefixes (f : Prefixes.FindingId)
  | calls (f : Calls.FindingId)
  | ldloc (f : Ldloc.FindingId)
  | loadsStores (f : LoadsStores.FindingId)
  | numeric (f : Numeric.FindingId)
  | objects (f : Objects.FindingId)
  | branches (f : Branches.FindingId)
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

/-- A finding that a clause of the instructions on objects and addresses cites, under the module
that states it. -/
def FindingId.ofObjectsCited : Objects.Cited → FindingId
  | .own f => .objects f
  | .types f => .types f
  | .ldind f => .ldind f
  | .loads f => .loadsStores f
  | .numeric f => .numeric f

/-- A finding that a clause of one of the branches and other transfers of control cites, under
the module that states it. -/
def FindingId.ofBranchesCited : Branches.Cited → FindingId
  | .own f => .branches f
  | .numeric f => .numeric f
  | .shared f => .ofCited f
  | .exceptions f => .exceptions f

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
  , (Findings.all (F := Objects.FindingId)).map .objects
  , (Findings.all (F := Branches.FindingId)).map .branches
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
    | .objects f => Findings.info f
    | .branches f => Findings.info f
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
  | box (c : Box.Clause)
  | initobj (c : Initobj.Clause)
  | isinst (c : Isinst.Clause)
  | ldflda (c : Ldflda.Clause)
  | ldsfld (c : Ldsfld.Clause)
  | stfld (c : Stfld.Clause)
  | ldobj (c : Ldobj.Clause)
  | stind (c : Stind.Clause)
  | newarr (c : Newarr.Clause)
  | newobj (c : Newobj.Clause)
  | stelem (c : Stelem.Clause)
  | ldtoken (c : Ldtoken.Clause)
  | br (c : Br.Clause)
  | brfalse (c : Brfalse.Clause)
  | brtrue (c : Brtrue.Clause)
  | beq (c : Beq.Clause)
  | bge (c : Bge.Clause)
  | bgeUn (c : BgeUn.Clause)
  | bgt (c : Bgt.Clause)
  | bgtUn (c : BgtUn.Clause)
  | ble (c : Ble.Clause)
  | bleUn (c : BleUn.Clause)
  | blt (c : Blt.Clause)
  | bltUn (c : BltUn.Clause)
  | bneUn (c : BneUn.Clause)
  | switch (c : Switch.Clause)
  | ret (c : Ret.Clause)
  | throw (c : Throw.Clause)
  | rethrow (c : Rethrow.Clause)
  | endfilter (c : Endfilter.Clause)
  | endfinally (c : Endfinally.Clause)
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
  , Clause.of .box
  , Clause.of .initobj
  , Clause.of .isinst
  , Clause.of .ldflda
  , Clause.of .ldsfld
  , Clause.of .stfld
  , Clause.of .ldobj
  , Clause.of .stind
  , Clause.of .newarr
  , Clause.of .newobj
  , Clause.of .stelem
  , Clause.of .ldtoken
  , Clause.of .br
  , Clause.of .brfalse
  , Clause.of .brtrue
  , Clause.of .beq
  , Clause.of .bge
  , Clause.of .bgeUn
  , Clause.of .bgt
  , Clause.of .bgtUn
  , Clause.of .ble
  , Clause.of .bleUn
  , Clause.of .blt
  , Clause.of .bltUn
  , Clause.of .bneUn
  , Clause.of .switch
  , Clause.of .ret
  , Clause.of .throw
  , Clause.of .rethrow
  , Clause.of .endfilter
  , Clause.of .endfinally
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
    | .box c => (Clauses.info c).map .ofObjectsCited
    | .initobj c => (Clauses.info c).map .ofObjectsCited
    | .isinst c => (Clauses.info c).map .ofObjectsCited
    | .ldflda c => (Clauses.info c).map .ofObjectsCited
    | .ldsfld c => (Clauses.info c).map .ofObjectsCited
    | .stfld c => (Clauses.info c).map .ofObjectsCited
    | .ldobj c => (Clauses.info c).map .ofObjectsCited
    | .stind c => (Clauses.info c).map .ofObjectsCited
    | .newarr c => (Clauses.info c).map .ofObjectsCited
    | .newobj c => (Clauses.info c).map .ofObjectsCited
    | .stelem c => (Clauses.info c).map .ofObjectsCited
    | .ldtoken c => (Clauses.info c).map .ofObjectsCited
    | .br c => (Clauses.info c).map .ofBranchesCited
    | .brfalse c => (Clauses.info c).map .ofBranchesCited
    | .brtrue c => (Clauses.info c).map .ofBranchesCited
    | .beq c => (Clauses.info c).map .ofBranchesCited
    | .bge c => (Clauses.info c).map .ofBranchesCited
    | .bgeUn c => (Clauses.info c).map .ofBranchesCited
    | .bgt c => (Clauses.info c).map .ofBranchesCited
    | .bgtUn c => (Clauses.info c).map .ofBranchesCited
    | .ble c => (Clauses.info c).map .ofBranchesCited
    | .bleUn c => (Clauses.info c).map .ofBranchesCited
    | .blt c => (Clauses.info c).map .ofBranchesCited
    | .bltUn c => (Clauses.info c).map .ofBranchesCited
    | .bneUn c => (Clauses.info c).map .ofBranchesCited
    | .switch c => (Clauses.info c).map .ofBranchesCited
    | .ret c => (Clauses.info c).map .ofBranchesCited
    | .throw c => (Clauses.info c).map .ofBranchesCited
    | .rethrow c => (Clauses.info c).map .ofBranchesCited
    | .endfilter c => (Clauses.info c).map .ofBranchesCited
    | .endfinally c => (Clauses.info c).map .ofBranchesCited
    | .call c => (Clauses.info c).map (WithGroup.elim FindingId.calls FindingId.call)
    | .callvirt c => (Clauses.info c).map (WithGroup.elim FindingId.calls FindingId.callvirt)
    | .leave c =>
      (Clauses.info c).map (WithGroup.elim FindingId.ofBranchesCited FindingId.leave)
    | .ldind c => (Clauses.info c).map .ofObjectsCited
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
  | .leave _ _ => Leave.shape.map .leave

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
  | .leave form offset => (Leave.rule form offset (E.site pc) s).map Clause.leave

def baseRule (pc : Nat) (s : State Ty) : (b : Base) → Rule Clause (Succ Ty) b.shape
  | .plain op => opRule E pc s op
  | .constrainedCallvirt thisType method =>
    (Constrained.rule E.pointee E.VerifierAssignableTo E.intermediate E.boxed (E.typeOf thisType)
      (E.callee method) s).map Clause.constrained

end

/-! ## The prefix lines -/

/-- May `volatile.` precede the operation (§III.2.6)? None of the operations here is on the list
of that section. Of the instructions with a rule, `ldind`, `stind`, `ldobj`, `stfld` and `ldsfld`
are, and their rules are stated over the types of `Codicil/Types/`. -/
def Op.volatileMayPrecede : Op → Bool
  | .ldloc _ | .call _ | .callvirt _ | .leave _ _ => false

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
  | int32 | object | string | value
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
  boxed
    | .value => .object
    | t => t
  pointee
    | .byref t => some t
    | _ => none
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
  code := ⟨List.range 8, 8⟩
  table := []
  interior := []
  nextOf pc := pc + 1

/-- The checker on an instruction with the given prefixes; the stack is written
top first. -/
def run (prefixes : List Prefix) (op : Op) (stack : List Toy) : Result Clause (Succ Toy) :=
  step E 0 ⟨prefixes, op⟩ ⟨stack⟩

def shapeOf (prefixes : List Prefix) (op : Op) : Shape Clause := Instr.shape ⟨prefixes, op⟩

/-- The rule for `ldind.i4` with `volatile.` in front `n` times, on the stack given. The rule for
`ldind` is stated over the types of `Codicil/Types/`, so it is not an operation of `Op`; the prefix
lines are those of `prefixRule`. -/
def volatileLdind (n : Nat) (addr : Types.Ty)
    (d : Objects.Decides Types.Siblings.program .working .assign ((some addr).bind Objects.points)
      (some Numeric.int32) := by exact Objects.Examples.pair) :
    Rule Clause (Succ Types.Ty) (prefixShape true false (Ldind.shape.map .ldind)) :=
  Prefixes.kindLines Clause.prefixes .volatile true n <|
  Prefixes.transparentLine Clause.prefixes
    ((@Ldind.rule Types.Siblings.program .working .i4 ⟨[addr]⟩ d).map Clause.ldind)

/-- int32&. -/
def int32Ref : Types.Ty := .byref Numeric.int32

-- volatile. ldind.i4: the prefix changes nothing about the stack.
example : (volatileLdind 1 int32Ref).run = .ok (.fallThrough ⟨[Numeric.int32]⟩) := by decide

-- That acceptance rests on the findings whose other readings reject something the working choice
-- accepts: among them the one about ldind's "consistent with the type of the pointer", and the one
-- about unmanaged pointers. The other findings its clauses cite have readings that would accept
-- more, or change only a verdict.
example : (volatileLdind 1 int32Ref).run.restsOn (prefixShape true false (Ldind.shape.map .ldind))
    = [ .numeric .unmanagedKind, .ldind .consistentUse, .ldind .unmanagedPointer
      , .types .reducedItself, .objects .pastEnd ] := by decide
example : (volatileLdind 1 int32Ref).run.basis (prefixShape true false (Ldind.shape.map .ldind))
    = .workingChoice := by decide

-- A repeated prefix: invalid, by a working choice under the finding on repetition.
example : (volatileLdind 2 int32Ref).run.failed = [.prefixes (.once .volatile)] := by decide
example : (volatileLdind 2 int32Ref).run.verdict? = some .invalid := by decide
example : (volatileLdind 2 int32Ref).run.restsOn (prefixShape true false (Ldind.shape.map .ldind))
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

-- leave reads the instructions of the method through the rule for an instruction: from the address 0
-- to 6, and to 8, where none begins.
example : run [] (.leave .short 5) [.int32] = .ok (.branchTo 6 ⟨[]⟩) := by decide
example : (run [] (.leave .short 7) [.int32]).failed = [.leave .target] := by decide

-- The order in which the prefixes stand is not read.
example :
    run [.constrained 1, .volatile] (.callvirt 2) [.int32, .byref .value]
      = run [.volatile, .constrained 1] (.callvirt 2) [.int32, .byref .value] := by decide

end Instr.Examples

end Codicil
