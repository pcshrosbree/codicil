import Codicil.Augments
import Codicil.Unowned
import Codicil.Exceptions.Findings
import Codicil.Types.Findings
import Codicil.Method.Flow.Findings
import Codicil.Method.Marks.Findings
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

/-!
# An instruction with its prefixes

Each family's module gives the rule for one family, with clauses named for that
family alone. This module puts the 57 families of the first slice together: one type of
instruction, one type of clause and one type of finding, the rule for an instruction with
its prefixes, and the checker. Nothing about any instruction is stated here; every line of
every rule comes from a family or from a shared group.

The rule for an instruction with its prefixes is the lines on the list of prefixes
(`Prefixes.lines` of `Codicil/Groups/Prefixes.lean`) in front of the rule for the operation.
Those lines are the same for every instruction. The rules for `call` and `callvirt` are also
given the record of the prefixes that the list gives.

Each family's rule has parameters of its own. Here they come from six places:

* the operation (`Op`), for the operands;
* one record for the method (`Method`), for what is fixed for it and for what a metadata token
  names;
* one record for the instruction (`Facts`), for what a rule takes as given about it, such as
  that a value is an uninitialized `this`. The rule computes none of these facts;
* the address of the instruction;
* the state before it;
* the decisions of the relations on types that the rule tests (`Decisions`). A caller gives
  them. `Codicil/Instr/Decide.lean` has a function that tries to find them.

The types are those of `Codicil/Types/`. The rule for `leave` is stated over any type of types,
and is used here at that one.

Agreement between the checker and the rules is an instance of the theorems of
`Codicil.Tree`, which hold for every rule. Examples are in `Codicil/Instr/Examples.lean`.
-/

namespace Codicil

/-! ## Instructions -/

/-- The decoded instructions of the first slice, one constructor for each family, in the order of
`Slice.Follower`. Short and long encodings decode to the same value: `ldloc.0`, `ldloc.s 0` and
`ldloc 0` are all `ldloc 0`. The exceptions are `leave` and the branches, which keep their form, since the
form limits the offset. A metadata token is a natural number. An operand that no rule reads, such as the
constant of `ldc.i4`, is kept too, since it is part of the instruction. -/
inductive Op where
  -- loads and stores
  | ldarg (num : Nat)
  | ldarga (argNum : Nat)
  | starg (num : Nat)
  | ldloc (indx : Nat)
  | ldloca (indx : Nat)
  | stloc (indx : Nat)
  | ldcI4 (num : Int)
  | ldcI8 (num : Int)
  | ldnull
  | ldstr (string : Nat)
  | dup
  | pop
  | nop
  -- numeric
  | add
  | sub
  | mul
  | bitAnd
  | bitOr
  | bitXor
  | shl
  | ceq
  | conv (form : Conv.Form)
  -- branches
  | br (form : Branches.OffsetForm) (offset : Int)
  | brfalse (form : Branches.OffsetForm) (offset : Int)
  | brtrue (form : Branches.OffsetForm) (offset : Int)
  | beq (form : Branches.OffsetForm) (offset : Int)
  | bge (form : Branches.OffsetForm) (offset : Int)
  | bgeUn (form : Branches.OffsetForm) (offset : Int)
  | bgt (form : Branches.OffsetForm) (offset : Int)
  | bgtUn (form : Branches.OffsetForm) (offset : Int)
  | ble (form : Branches.OffsetForm) (offset : Int)
  | bleUn (form : Branches.OffsetForm) (offset : Int)
  | blt (form : Branches.OffsetForm) (offset : Int)
  | bltUn (form : Branches.OffsetForm) (offset : Int)
  | bneUn (form : Branches.OffsetForm) (offset : Int)
  | switch (offsets : List Int)
  | ret
  | leave (form : Branches.OffsetForm) (offset : Int)
  | throw
  | rethrow
  | endfilter
  | endfinally
  -- objects
  | box (typeTok : Nat)
  | initobj (typeTok : Nat)
  | isinst (typeTok : Nat)
  | ldflda (field : Nat)
  | ldsfld (field : Nat)
  | stfld (field : Nat)
  | ldobj (typeTok : Nat)
  | ldind (form : Ldind.Form)
  | stind (form : Stind.Form)
  | newarr (etype : Nat)
  | newobj (ctor : Nat)
  | stelem
  | ldtoken (token : Nat)
  -- calls
  | call (method : Nat)
  | callvirt (method : Nat)
  deriving DecidableEq, Repr

/-- An instruction with its prefixes. "An instruction having one or more prefixes
introduces only one instruction that begins at the first byte of the first
instruction prefix" (§III.1.7.1). The prefixes are listed in the order they stand. -/
structure Instr where
  prefixes : List Slice.Prefix
  op : Op
  deriving DecidableEq, Repr

/-- The family of an operation, by the name that the rule on the list of prefixes has for it. -/
def Op.follower : Op → Slice.Follower
  | .ldarg _ => .ldarg
  | .ldarga _ => .ldarga
  | .starg _ => .starg
  | .ldloc _ => .ldloc
  | .ldloca _ => .ldloca
  | .stloc _ => .stloc
  | .ldcI4 _ => .ldcI4
  | .ldcI8 _ => .ldcI8
  | .ldnull => .ldnull
  | .ldstr _ => .ldstr
  | .dup => .dup
  | .pop => .pop
  | .nop => .nop
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .bitAnd => .bitAnd
  | .bitOr => .bitOr
  | .bitXor => .bitXor
  | .shl => .shl
  | .ceq => .ceq
  | .conv _ => .conv
  | .br _ _ => .br
  | .brfalse _ _ => .brfalse
  | .brtrue _ _ => .brtrue
  | .beq _ _ => .beq
  | .bge _ _ => .bge
  | .bgeUn _ _ => .bgeUn
  | .bgt _ _ => .bgt
  | .bgtUn _ _ => .bgtUn
  | .ble _ _ => .ble
  | .bleUn _ _ => .bleUn
  | .blt _ _ => .blt
  | .bltUn _ _ => .bltUn
  | .bneUn _ _ => .bneUn
  | .switch _ => .switch
  | .ret => .ret
  | .leave _ _ => .leave
  | .throw => .throw
  | .rethrow => .rethrow
  | .endfilter => .endfilter
  | .endfinally => .endfinally
  | .box _ => .box
  | .initobj _ => .initobj
  | .isinst _ => .isinst
  | .ldflda _ => .ldflda
  | .ldsfld _ => .ldsfld
  | .stfld _ => .stfld
  | .ldobj _ => .ldobj
  | .ldind _ => .ldind
  | .stind _ => .stind
  | .newarr _ => .newarr
  | .newobj _ => .newobj
  | .stelem => .stelem
  | .ldtoken _ => .ldtoken
  | .call _ => .call
  | .callvirt _ => .callvirt

/-! ## What the rules read

All of it is input, in two records. `Method` holds what is fixed for the method that the instruction
stands in, and what each metadata token names there. `Facts` holds what a rule takes as given about one
instruction. Nothing here computes a fact, or checks that one is true. -/

/-- What is fixed for the method that holds the instruction. The fields that take a token say what the
token names, as the method that holds the instruction sees it: whether a field or a method is accessible
is part of what is looked up. -/
structure Method where
  /-- The declarations that the type relations read. -/
  program : Types.Program
  /-- The reading of the shared definitions in force. -/
  reading : Types.Reading
  /-- `some a` for the type `System.Nullable<a>` (§I.8.2.4), and `none` for any other. -/
  nullable : Types.Ty → Option Types.Ty
  /-- The type is byref-like, or a generic parameter that allows byref-like types. -/
  byrefLike : Types.Ty → Bool
  /-- The name that the program gives System.String. -/
  stringName : Nat
  /-- The three types that `ldtoken` pushes. -/
  handles : Ldtoken.Handles
  /-- The types of the method's arguments, `this` first for an instance method, the fixed arguments
  only. -/
  args : List Types.Ty
  /-- The types of the method's local variables, from the locals signature. -/
  locals : List Types.Ty
  /-- The `localsinit` flag of the method header. -/
  localsInit : Bool
  /-- The declared return type of the method; `void` for none. -/
  returns : Types.Ty
  /-- The return type is a byref-like type other than the typed reference, or a generic parameter that
  allows byref-like types. -/
  returnsByrefLike : Bool
  /-- The body contains `starg.s 0`, `starg 0`, `ldarga.s 0` or `ldarga 0`. -/
  writesArgument0 : Bool
  /-- The addresses at which the instructions of the method begin. -/
  code : Exceptions.Code
  /-- The method's exception table. -/
  table : Exceptions.Table Nat
  /-- The addresses within the sequences that create a delegate, other than the first of each. -/
  interior : List Nat
  /-- The address of the instruction after the one at an address. For a `switch` it is the address after
  its table of offsets. -/
  nextOf : Nat → Nat
  /-- The kind of a metadata token. -/
  kindOf : Nat → Objects.TokenKind
  /-- The type that a token names, if it names one. `constrained.` and the instructions that take a type
  token read the same lookup. -/
  typeOf : Nat → Option Types.Ty
  /-- The field that a token names, if it names one. -/
  fieldOf : Nat → Option Objects.Field
  /-- What `newobj` reads of the method that a token names, if it names one. -/
  ctorOf : Nat → Option Objects.Ctor
  /-- For a token that names the constructor of a delegate type, the signature of the `Invoke` method of
  that type. The rule for `newobj` reads it for such a constructor only. But the type of the decisions names
  a comparison with it for every function that the instructions before `newobj` load, whatever the
  constructor. So the search in `Codicil/Instr/Decide.lean` asks about it for any constructor that follows
  `ldftn` or `ldvirtftn`. -/
  invokeOf : Nat → Newobj.Signature
  /-- What `call` and `callvirt` read of the method that a token names, if it names one. -/
  calleeOf : Nat → Option Calls.Callee
  /-- The token is a valid string literal token of the module. -/
  stringLiteral : Nat → Bool
  /-- The token names something. `ldtoken` reads this. -/
  names : Nat → Bool

/-- What a rule takes as given about one instruction. The state has no mark for an uninitialized `this`,
and does not say where a value came from, so these are inputs. Each rule reads those that bear on its
instruction and no others. -/
structure Facts where
  /-- Argument 0 is an uninitialized `this` here. Read by `ldarga` and `starg`. -/
  argument0IsUninitThis : Bool
  /-- The value on top of the stack is an uninitialized `this`. -/
  topIsUninitThis : Bool
  /-- The value below the top of the stack is one. -/
  belowIsUninitThis : Bool
  /-- The third value of the stack is one. It is the array of `stelem`. -/
  thirdIsUninitThis : Bool
  /-- Some argument of the call or the `newobj` is an uninitialized `this`. -/
  argumentIsUninitThis : Bool
  /-- The `this` pointer of the call is one. -/
  receiverIsUninitThis : Bool
  /-- The `this` pointer of the call is the result of `ldarg.s 0`, `ldarg 0` or `ldarg.0`. -/
  receiverIsArgument0 : Bool
  /-- The type that `constrained.` names is constrained to implement the interface that the method called
  belongs to. -/
  implementsInterface : Bool
  /-- The instruction that follows is `ret`. -/
  nextIsRet : Bool
  /-- The method is an object constructor, and on some path to the instruction no constructor of the
  base class, and no other constructor of the class, has been called on `this`. Read by `ret`. -/
  constructorPending : Bool
  /-- The instruction stands in the type initializer of the type that declares the field of `stfld`. -/
  inTypeInitializer : Bool
  /-- The instruction stands in an instance constructor of the type that declares the field of
  `stfld`. -/
  inInstanceConstructor : Bool
  /-- The instructions before `newobj`, with what they name, and whether a branch has its target inside
  the sequence. -/
  sequence : Newobj.Sequence

/-- What a branch reads, at address `pc`. -/
def Method.site (M : Method) (pc : Nat) : Branches.Site Nat where
  code := M.code
  table := M.table
  interior := M.interior
  address := pc
  next := M.nextOf pc

/-- What a call at address `pc` reads of the method that holds it and of the instructions around it. -/
def Method.caller (M : Method) (F : Facts) (pc : Nat) : Calls.Caller Nat where
  table := M.table
  address := pc
  returns := M.returns
  nextIsRet := F.nextIsRet
  thisIsArgument0 := F.receiverIsArgument0
  writesArgument0 := M.writesArgument0

/-! ## One type of finding and one type of clause -/

/-- Every finding, each under the group, the family or the judgment that states it. A finding of a
shared group has one identifier here, whichever family's clause cites it. No rule of an instruction
cites a finding of a judgment on a whole method. They are here so that there is one type of findings
of the library. Of the two judgments this module imports the findings alone, and not their trees. -/
inductive FindingId where
  | prefixes (f : Prefixes.FindingId)
  | calls (f : Calls.FindingId)
  | ldloc (f : Ldloc.FindingId)
  | loadsStores (f : LoadsStores.FindingId)
  | numeric (f : Numeric.FindingId)
  | objects (f : Objects.FindingId)
  | branches (f : Branches.FindingId)
  | leave (f : Leave.FindingId)
  | ldind (f : Ldind.FindingId)
  | augments (f : Augments.FindingId)
  | unowned (f : Unowned.FindingId)
  | exceptions (f : Exceptions.FindingId)
  | types (f : Types.FindingId)
  | methodFlow (f : Method.Flow.FindingId)
  | methodMarks (f : Method.Marks.FindingId)
  deriving DecidableEq, Repr

/-- A finding that a clause of `ldarg`, `ldarga`, `starg`, `ldloc`, `ldloca` or `stloc` cites, under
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

/-- A finding that a clause of `call` or `callvirt` cites, under the module that states it. -/
def FindingId.ofCallsCited : Calls.Cited → FindingId
  | .own f => .calls f
  | .objects f => .ofObjectsCited f

/-- A finding that a clause of the judgment on control flow in a whole method cites, under the
module that states it. -/
def FindingId.ofMethodFlowCited : Method.Flow.Cited → FindingId
  | .own f => .methodFlow f
  | .branches f => .ofBranchesCited f
  | .calls f => .calls f
  | .unowned f => .unowned f
  | .augments f => .augments f

/-- A finding that a clause of the judgment on what is kept of `this` cites, under the module that
states it. -/
def FindingId.ofMethodMarksCited : Method.Marks.Cited → FindingId
  | .own f => .methodMarks f
  | .flow f => .ofMethodFlowCited f
  | .objects f => .objects f

/-- The findings of the library, in parts: those of each group of shared clauses,
of each family, of the augments document, those no module owns yet, those of
the shared definitions of exception handling and of the types, and those of the two judgments on a
whole method, on control flow and on what is kept of `this`. The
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
  , (Findings.all (F := Leave.FindingId)).map .leave
  , (Findings.all (F := Ldind.FindingId)).map .ldind
  , (Findings.all (F := Augments.FindingId)).map .augments
  , (Findings.all (F := Unowned.FindingId)).map .unowned
  , (Findings.all (F := Exceptions.FindingId)).map .exceptions
  , (Findings.all (F := Types.FindingId)).map .types
  , (Findings.all (F := Method.Flow.FindingId)).map .methodFlow
  , (Findings.all (F := Method.Marks.FindingId)).map .methodMarks ]

instance : Findings FindingId where
  info
    | .prefixes f => Findings.info f
    | .calls f => Findings.info f
    | .ldloc f => Findings.info f
    | .loadsStores f => Findings.info f
    | .numeric f => Findings.info f
    | .objects f => Findings.info f
    | .branches f => Findings.info f
    | .leave f => Findings.info f
    | .ldind f => Findings.info f
    | .augments f => Findings.info f
    | .unowned f => Findings.info f
    | .exceptions f => Findings.info f
    | .types f => Findings.info f
    | .methodFlow f => Findings.info f
    | .methodMarks f => Findings.info f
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
  deriving DecidableEq, Repr

/-- The clauses of the rule on the list of prefixes. All but the last, `record`, stand on the lines
that the list adds to the rule for an instruction. -/
def prefixClauses : List Clause := (Clauses.all (C := Prefixes.Clause)).map .prefixes

/-- The clauses of one family, named as clauses of an instruction. -/
def Clause.of {C F : Type} [Clauses C F] (emb : C → Clause) : List Clause :=
  (Clauses.all (C := C)).map emb

/-- The clauses of the rules for the instructions, in parts: those of the rule on
the list of prefixes, and those of each family. -/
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
  , Clause.of .ldind ]

instance : Clauses Clause FindingId where
  info
    | .prefixes c => (Clauses.info c).map .prefixes
    | .ldloc c => (Clauses.info c).map .ofCited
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
    | .call c => (Clauses.info c).map .ofCallsCited
    | .callvirt c => (Clauses.info c).map .ofCallsCited
    | .leave c =>
      (Clauses.info c).map (WithGroup.elim FindingId.ofBranchesCited FindingId.leave)
    | .ldind c => (Clauses.info c).map .ofObjectsCited
  all := clauseParts.flatten

/-! ## The rule for an instruction without its prefix lines -/

/-- The shape of the rule for an operation: that of its family, with the clauses renamed. -/
def Op.shape : Op → Shape Clause
  | .ldarg _ => Ldarg.shape.map .ldarg
  | .ldarga _ => Ldarga.shape.map .ldarga
  | .starg _ => Starg.shape.map .starg
  | .ldloc _ => Ldloc.shape.map .ldloc
  | .ldloca _ => Ldloca.shape.map .ldloca
  | .stloc _ => Stloc.shape.map .stloc
  | .ldcI4 _ => LdcI4.shape.map .ldcI4
  | .ldcI8 _ => LdcI8.shape.map .ldcI8
  | .ldnull => Ldnull.shape.map .ldnull
  | .ldstr _ => Ldstr.shape.map .ldstr
  | .dup => Dup.shape.map .dup
  | .pop => Pop.shape.map .pop
  | .nop => Nop.shape.map .nop
  | .add => Add.shape.map .add
  | .sub => Sub.shape.map .sub
  | .mul => Mul.shape.map .mul
  | .bitAnd => BitAnd.shape.map .bitAnd
  | .bitOr => BitOr.shape.map .bitOr
  | .bitXor => BitXor.shape.map .bitXor
  | .shl => Shl.shape.map .shl
  | .ceq => Ceq.shape.map .ceq
  | .conv _ => Conv.shape.map .conv
  | .br _ _ => Br.shape.map .br
  | .brfalse _ _ => Brfalse.shape.map .brfalse
  | .brtrue _ _ => Brtrue.shape.map .brtrue
  | .beq _ _ => Beq.shape.map .beq
  | .bge _ _ => Bge.shape.map .bge
  | .bgeUn _ _ => BgeUn.shape.map .bgeUn
  | .bgt _ _ => Bgt.shape.map .bgt
  | .bgtUn _ _ => BgtUn.shape.map .bgtUn
  | .ble _ _ => Ble.shape.map .ble
  | .bleUn _ _ => BleUn.shape.map .bleUn
  | .blt _ _ => Blt.shape.map .blt
  | .bltUn _ _ => BltUn.shape.map .bltUn
  | .bneUn _ _ => BneUn.shape.map .bneUn
  | .switch _ => Switch.shape.map .switch
  | .ret => Ret.shape.map .ret
  | .leave _ _ => Leave.shape.map .leave
  | .throw => Throw.shape.map .throw
  | .rethrow => Rethrow.shape.map .rethrow
  | .endfilter => Endfilter.shape.map .endfilter
  | .endfinally => Endfinally.shape.map .endfinally
  | .box _ => Box.shape.map .box
  | .initobj _ => Initobj.shape.map .initobj
  | .isinst _ => Isinst.shape.map .isinst
  | .ldflda _ => Ldflda.shape.map .ldflda
  | .ldsfld _ => Ldsfld.shape.map .ldsfld
  | .stfld _ => Stfld.shape.map .stfld
  | .ldobj _ => Ldobj.shape.map .ldobj
  | .ldind _ => Ldind.shape.map .ldind
  | .stind _ => Stind.shape.map .stind
  | .newarr _ => Newarr.shape.map .newarr
  | .newobj _ => Newobj.shape.map .newobj
  | .stelem => Stelem.shape.map .stelem
  | .ldtoken _ => Ldtoken.shape.map .ldtoken
  | .call _ => Call.shape.map .call
  | .callvirt _ => Callvirt.shape.map .callvirt

/-! ### The decisions that the rules take

Fourteen of the families test a relation on types, and the rule of each takes a decision of every
judgment it tests. `OpDecisions` is the type of what one operation needs, and `Unit` for the operations
that need nothing. It is built from `Decidable` propositions, so it has at most one value
(`opDecisions_one`). How to find the value is not said here: `Codicil/Instr/Decide.lean` has a function
that tries. -/

section
variable (M : Method) (F : Facts) (pre : Prefixes.Prefixed) (s : State Types.Ty)

/-- What the rule for an operation needs decided, where the prefixes on it give the record `pre`. -/
def OpDecisions : Op → Type
  | .starg num => LoadsStores.Decision M.program M.reading s.stack.head? M.args[num]?
  | .stloc indx => LoadsStores.Decision M.program M.reading s.stack.head? M.locals[indx]?
  | .ret =>
    LoadsStores.Decision M.program M.reading (Ret.valueReturned M.returns s.stack) (some M.returns)
  | .box tok =>
    Objects.Decides M.program M.reading (Objects.verifies M.reading) s.stack.head? (M.typeOf tok)
  | .initobj tok =>
    Objects.Decides M.program M.reading .assign (M.typeOf tok) (s.stack.head?.bind Objects.points)
  | .ldflda tok =>
    Objects.Decides M.program M.reading .sig (s.stack.head?.map Objects.holder)
        ((M.fieldOf tok).map Objects.Field.owner) ×
      Objects.Decides M.program M.reading (Objects.verifies M.reading) (s.stack.head?.map Objects.holder)
        ((M.fieldOf tok).map Objects.Field.owner)
  | .stfld tok =>
    Objects.Decides M.program M.reading .sig (s.stack[1]?.map Objects.holder)
        ((M.fieldOf tok).map Objects.Field.owner) ×
      Objects.Decides M.program M.reading (Objects.verifies M.reading) (s.stack[1]?.map Objects.holder)
        ((M.fieldOf tok).map Objects.Field.owner) ×
      Objects.Decides M.program M.reading (Objects.verifies M.reading) s.stack[0]?
        ((M.fieldOf tok).map Objects.Field.type)
  | .ldobj tok =>
    Objects.Decides M.program M.reading .assign (s.stack.head?.bind Objects.points) (M.typeOf tok)
  | .ldind form =>
    Objects.Decides M.program M.reading .assign (s.stack.head?.bind Objects.points) form.type
  | .stind form =>
    Objects.Decides M.program M.reading (Objects.verifies M.reading) s.stack[0]?
        (s.stack[1]?.bind Objects.points) ×
      Objects.Decides M.program M.reading .assign (some form.type) (s.stack[1]?.bind Objects.points)
  | .newobj tok => ∀ c : {c // c ∈ M.ctorOf tok},
    Newobj.Decisions M.program M.reading c.val F.sequence (M.invokeOf tok) s.stack
  | .stelem =>
    Objects.Decides M.program M.reading .elem s.stack[0]? (s.stack[2]?.bind Stelem.vectorElement)
  | .call tok => ∀ m : {m // m ∈ M.calleeOf tok},
    Calls.Decisions M.program M.reading pre m.val M.returns s.stack
  | .callvirt tok => ∀ m : {m // m ∈ M.calleeOf tok},
    Callvirt.Decided M.program M.reading M.nullable pre m.val M.returns s.stack
  | _ => Unit

/-- The rule for an operation at address `pc`, in state `s`. `pre`: the record of the prefixes that stand
on it, which `call` and `callvirt` read; `d`: the decisions that the rule needs. -/
def opRule (pc : Nat) : (op : Op) → OpDecisions M F pre s op → Rule Clause (Succ Types.Ty) op.shape
  | .ldarg num, _ => (Ldarg.rule M.reading M.args num s).map Clause.ldarg
  | .ldarga argNum, _ => (Ldarga.rule M.reading M.args F.argument0IsUninitThis argNum
      s).map Clause.ldarga
  | .starg num, d => (Starg.rule M.program M.reading M.args F.argument0IsUninitThis num
      F.topIsUninitThis s (d := d)).map Clause.starg
  | .ldloc indx, _ => (Ldloc.rule M.reading M.locals M.localsInit indx s).map Clause.ldloc
  | .ldloca indx, _ => (Ldloca.rule M.reading M.locals M.localsInit indx s).map Clause.ldloca
  | .stloc indx, d => (Stloc.rule M.program M.reading M.locals indx F.topIsUninitThis s
      (d := d)).map Clause.stloc
  | .ldcI4 _, _ => (LdcI4.rule s).map Clause.ldcI4
  | .ldcI8 _, _ => (LdcI8.rule s).map Clause.ldcI8
  | .ldnull, _ => (Ldnull.rule s).map Clause.ldnull
  | .ldstr string, _ => (Ldstr.rule M.stringLiteral M.stringName string s).map Clause.ldstr
  | .dup, _ => (Dup.rule F.topIsUninitThis s).map Clause.dup
  | .pop, _ => (Pop.rule F.topIsUninitThis s).map Clause.pop
  | .nop, _ => (Nop.rule s).map Clause.nop
  | .add, _ => (Add.rule F.topIsUninitThis F.belowIsUninitThis s).map Clause.add
  | .sub, _ => (Sub.rule F.topIsUninitThis F.belowIsUninitThis s).map Clause.sub
  | .mul, _ => (Mul.rule F.topIsUninitThis F.belowIsUninitThis s).map Clause.mul
  | .bitAnd, _ => (BitAnd.rule F.topIsUninitThis F.belowIsUninitThis s).map Clause.bitAnd
  | .bitOr, _ => (BitOr.rule F.topIsUninitThis F.belowIsUninitThis s).map Clause.bitOr
  | .bitXor, _ => (BitXor.rule F.topIsUninitThis F.belowIsUninitThis s).map Clause.bitXor
  | .shl, _ => (Shl.rule F.topIsUninitThis F.belowIsUninitThis s).map Clause.shl
  | .ceq, _ => (Ceq.rule F.topIsUninitThis F.belowIsUninitThis s).map Clause.ceq
  | .conv form, _ => (Conv.rule M.reading form F.topIsUninitThis s).map Clause.conv
  | .br form offset, _ => (Br.rule form offset (M.site pc) s).map Clause.br
  | .brfalse form offset, _ => (Brfalse.rule form offset (M.site pc) F.topIsUninitThis
      s).map Clause.brfalse
  | .brtrue form offset, _ => (Brtrue.rule form offset (M.site pc) F.topIsUninitThis
      s).map Clause.brtrue
  | .beq form offset, _ => (Beq.rule form offset (M.site pc) F.topIsUninitThis F.belowIsUninitThis
      s).map Clause.beq
  | .bge form offset, _ => (Bge.rule form offset (M.site pc) s).map Clause.bge
  | .bgeUn form offset, _ => (BgeUn.rule form offset (M.site pc) s).map Clause.bgeUn
  | .bgt form offset, _ => (Bgt.rule form offset (M.site pc) s).map Clause.bgt
  | .bgtUn form offset, _ => (BgtUn.rule form offset (M.site pc) s).map Clause.bgtUn
  | .ble form offset, _ => (Ble.rule form offset (M.site pc) s).map Clause.ble
  | .bleUn form offset, _ => (BleUn.rule form offset (M.site pc) s).map Clause.bleUn
  | .blt form offset, _ => (Blt.rule form offset (M.site pc) s).map Clause.blt
  | .bltUn form offset, _ => (BltUn.rule form offset (M.site pc) s).map Clause.bltUn
  | .bneUn form offset, _ => (BneUn.rule form offset (M.site pc) F.topIsUninitThis F.belowIsUninitThis
      s).map Clause.bneUn
  | .switch offsets, _ => (Switch.rule offsets (M.site pc) s).map Clause.switch
  | .ret, d => (Ret.rule M.program M.reading M.returns M.returnsByrefLike F.constructorPending
      F.topIsUninitThis M.table pc s (d := d)).map Clause.ret
  | .leave form offset, _ => (Leave.rule form offset (M.site pc) s).map Clause.leave
  | .throw, _ => (Throw.rule F.topIsUninitThis s).map Clause.throw
  | .rethrow, _ => (Rethrow.rule M.table pc).map Clause.rethrow
  | .endfilter, _ => (Endfilter.rule M.table pc (M.nextOf pc) s).map Clause.endfilter
  | .endfinally, _ => (Endfinally.rule M.table pc).map Clause.endfinally
  | .box tok, d => (Box.rule M.program M.reading M.nullable M.byrefLike (M.kindOf tok) (M.typeOf tok)
      F.topIsUninitThis s (d := d)).map Clause.box
  | .initobj tok, d => (Initobj.rule M.program M.reading (M.kindOf tok) (M.typeOf tok) s
      (d := d)).map Clause.initobj
  | .isinst tok, _ => (Isinst.rule M.nullable (M.kindOf tok) (M.typeOf tok) F.topIsUninitThis
      s).map Clause.isinst
  | .ldflda tok, d => (Ldflda.rule M.program M.reading (M.kindOf tok) (M.fieldOf tok) F.topIsUninitThis
      s (c := d.1) (d := d.2)).map Clause.ldflda
  | .ldsfld tok, _ => (Ldsfld.rule M.reading (M.kindOf tok) (M.fieldOf tok) s).map Clause.ldsfld
  | .stfld tok, d => (Stfld.rule M.program M.reading (M.kindOf tok) (M.fieldOf tok) F.inTypeInitializer
      F.inInstanceConstructor F.topIsUninitThis F.belowIsUninitThis s (c := d.1) (d := d.2.1)
      (e := d.2.2)).map Clause.stfld
  | .ldobj tok, d => (Ldobj.rule M.program M.reading (M.kindOf tok) (M.typeOf tok) s
      (d := d)).map Clause.ldobj
  | .ldind form, d => (Ldind.rule M.program M.reading form s (d := d)).map Clause.ldind
  | .stind form, d => (Stind.rule M.program M.reading form F.topIsUninitThis F.belowIsUninitThis s
      (d := d.1) (e := d.2)).map Clause.stind
  | .newarr tok, _ => (Newarr.rule M.byrefLike (M.kindOf tok) (M.typeOf tok) s).map Clause.newarr
  | .newobj tok, d => (Newobj.rule M.program M.reading (M.kindOf tok) (M.ctorOf tok)
      F.argumentIsUninitThis F.sequence (M.invokeOf tok) s d).map Clause.newobj
  | .stelem, d => (Stelem.rule M.program M.reading F.topIsUninitThis F.thirdIsUninitThis s
      (d := d)).map Clause.stelem
  | .ldtoken tok, _ => (Ldtoken.rule M.handles (M.kindOf tok) (M.names tok) s).map Clause.ldtoken
  | .call tok, d => (Call.rule M.program M.reading pre F.implementsInterface (M.calleeOf tok)
      (M.caller F pc) F.argumentIsUninitThis F.receiverIsUninitThis s d).map Clause.call
  | .callvirt tok, d => (Callvirt.rule M.program M.reading M.nullable pre (M.calleeOf tok)
      (M.caller F pc) F.argumentIsUninitThis F.receiverIsUninitThis s d).map Clause.callvirt

end

/-! ## The rule for an instruction, and the checker -/

/-- The shape of the rule for an instruction with its prefixes. -/
def Instr.shape (i : Instr) : Shape Clause :=
  Prefixes.linesShape .prefixes i.op.shape

/-- What the rule for an instruction with its prefixes needs decided. -/
abbrev Decisions (M : Method) (F : Facts) (i : Instr) (s : State Types.Ty) : Type :=
  OpDecisions M F (Prefixes.record M.typeOf i.prefixes) s i.op

section
variable (M : Method) (F : Facts) (pc : Nat) (i : Instr) (s : State Types.Ty) (d : Decisions M F i s)

/-- The rule for an instruction with its prefixes, at address `pc`, in state `s`: the lines on the list
of prefixes, and then the rule for the operation, which is given the record of that list. -/
def rule : Rule Clause (Succ Types.Ty) i.shape :=
  Prefixes.lines Clause.prefixes M.typeOf i.prefixes i.op.follower
    (opRule M F (Prefixes.record M.typeOf i.prefixes) s pc i.op d)

/-- `Accepted M F pc i s d σ`: instruction `i` at address `pc`, in state `s`, is
accepted, with successors `σ`. -/
def Accepted (σ : Succ Types.Ty) : Prop := (rule M F pc i s d).Accepts σ

/-- `Failed M F pc i s d c`: clause `c` fails for instruction `i`. -/
def Failed (c : Clause) : Prop := (rule M F pc i s d).Fails c

/-- `Rejected M F pc i s d v`: instruction `i` is rejected, with verdict `v`. -/
def Rejected (v : Verdict) : Prop := (rule M F pc i s d).Rejects v

/-- The checker: the successors, or every clause that failed. -/
def step : Result Clause (Succ Types.Ty) := (rule M F pc i s d).run

end

/-! ## Agreement

Each is an instance of a theorem proved once in `Codicil.Tree`. Each holds for any value `d` of the
decisions. -/

section
variable {M : Method} {F : Facts} {pc : Nat} {i : Instr} {s : State Types.Ty} {d : Decisions M F i s}

/-- **Agreement on acceptance.** -/
theorem step_ok_iff {σ : Succ Types.Ty} : Accepted M F pc i s d σ ↔ step M F pc i s d = .ok σ :=
  Rule.run_ok_iff _ _

/-- **Agreement on failed clauses.** -/
theorem step_fail_iff {c : Clause} : Failed M F pc i s d c ↔ c ∈ (step M F pc i s d).failed :=
  Rule.run_fail_iff _ _

/-- **Agreement on the verdict.** -/
theorem rejected_iff {v : Verdict} :
    Rejected M F pc i s d v ↔ (step M F pc i s d).verdict? = some v :=
  Rule.run_verdict_iff _ _

/-- **The rules are total.** -/
theorem step_total : (∃ σ, Accepted M F pc i s d σ) ∨ (∃ c, Failed M F pc i s d c) :=
  Rule.total _

/-- **Acceptance is deterministic.** -/
theorem accepted_unique {σ σ' : Succ Types.Ty}
    (h : Accepted M F pc i s d σ) (h' : Accepted M F pc i s d σ') : σ = σ' :=
  Rule.accepts_unique _ h h'

/-- **Acceptance and failure exclude each other.** -/
theorem accepted_not_failed {σ : Succ Types.Ty} {c : Clause}
    (h : Accepted M F pc i s d σ) : ¬ Failed M F pc i s d c :=
  Rule.accepts_not_fails _ h

end

/-! ## The decisions have at most one value -/

/-- There is at most one decision for each two items of two lists. -/
theorem eachDecision_one {R : Types.Ty → Types.Ty → Prop} :
    (xs ys : List Types.Ty) → Subsingleton (Newobj.EachDecision R xs ys)
  | [], _ => ⟨fun _ _ => rfl⟩
  | _ :: _, [] => ⟨fun _ _ => rfl⟩
  | _ :: xs, _ :: ys =>
    have := eachDecision_one (R := R) xs ys
    inferInstanceAs (Subsingleton (Decidable _ × Newobj.EachDecision R xs ys))

/-- There is at most one value of the decisions for a constructor. -/
theorem ctorDecisions_one {p : Types.Program} {rd : Types.Reading} {c : Objects.Ctor}
    {seq : Newobj.Sequence} {invoke : Newobj.Signature} {stack : List Types.Ty} :
    Subsingleton (Newobj.Decisions p rd c seq invoke stack) where
  allEq
    | ⟨a, t, g⟩, ⟨a', t', g'⟩ => by
      have := eachDecision_one (R := Types.VerifierIn p rd)
      have := eachDecision_one (R := fun x y => Types.Holds p rd (.assign x y))
      rw [Subsingleton.elim a a', Subsingleton.elim t t', Subsingleton.elim g g']

/-- There is at most one value of the decisions for a method called. -/
theorem callDecisions_one {p : Types.Program} {rd : Types.Reading} {pre : Prefixes.Prefixed}
    {m : Calls.Callee} {returns : Types.Ty} {stack : List Types.Ty} :
    Subsingleton (Calls.Decisions p rd pre m returns stack) where
  allEq
    | ⟨r, t, a⟩, ⟨r', t', a'⟩ => by
      have := eachDecision_one (R := Types.VerifierIn p rd)
      rw [Subsingleton.elim r r', Subsingleton.elim t t', Subsingleton.elim a a']

/-- There is at most one value of the decisions for a method called by `callvirt`. -/
theorem callvirtDecisions_one {p : Types.Program} {rd : Types.Reading}
    {nullable : Types.Ty → Option Types.Ty} {pre : Prefixes.Prefixed} {m : Calls.Callee}
    {returns : Types.Ty} {stack : List Types.Ty} :
    Subsingleton (Callvirt.Decided p rd nullable pre m returns stack) where
  allEq
    | ⟨a, b⟩, ⟨a', b'⟩ => by
      have := callDecisions_one (p := p) (rd := rd) (pre := pre) (m := m) (returns := returns)
        (stack := stack)
      rw [Subsingleton.elim a a', Subsingleton.elim b b']

/-- **An operation has at most one value of its decisions.** -/
theorem opDecisions_one (M : Method) (F : Facts) (pre : Prefixes.Prefixed) (s : State Types.Ty)
    (op : Op) : Subsingleton (OpDecisions M F pre s op) := by
  have := @ctorDecisions_one
  have := @callDecisions_one
  have := @callvirtDecisions_one
  cases op <;> unfold OpDecisions <;> infer_instance

/-- **The checker does not depend on which value of the decisions it is given.** -/
theorem step_independent {M : Method} {F : Facts} {pc : Nat} {i : Instr} {s : State Types.Ty}
    (d d' : Decisions M F i s) : step M F pc i s d = step M F pc i s d' := by
  have := opDecisions_one M F (Prefixes.record M.typeOf i.prefixes) s i.op
  rw [Subsingleton.elim d d']

/-- With no prefix the lines on the prefixes ask nothing, and the operation is given the empty record. -/
theorem step_no_prefix (M : Method) (F : Facts) (pc : Nat) (op : Op) (s : State Types.Ty)
    (d : OpDecisions M F {} s op) :
    step M F pc ⟨[], op⟩ s d = (opRule M F {} s pc op d).run :=
  Prefixes.lines_nil _ _ _ _

end Codicil
