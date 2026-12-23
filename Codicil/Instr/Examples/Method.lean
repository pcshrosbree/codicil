import Codicil.Instr

/-!
# The method that the examples of the rule for an instruction run in

The examples in this directory run the checker (`step`) on instructions of one made-up method, `M`, of the
program `Siblings.program` of `Codicil/Types/Laws.lean`, in which two classes, `left` and `right`, extend
System.Object, here `root`. Where an example needs another method, it changes one field of `M`, or two. What
the rules take as given about the instruction is `F`, in which no fact holds, or `F` with one fact set.

Together they test that `opRule` gives each family's rule its own arguments. They are chosen so that some
example fails if another argument of the same type stands in the place of one that the rule reads. That is
not possible where a rule reads two marks alike. Section 8 of `docs/rule-format.md` lists the exchanges that
no example can notice. A passing example shows only that the checker agrees with what its author expected.
-/

namespace Codicil.Instr.Examples

open Types.Siblings (left right root program)
open Codicil.Numeric (int32 int64 nativeInt)
open Codicil.Numeric.Examples (value)

/-! ## What the tokens name

| Token | It names |
|---|---|
| 1 | the value type of the program |
| 2 | the class `left` |
| 3 | nothing; its kind is that of a type |
| 4 | an instance field of `left`, of type int32 |
| 5 | a constructor of `right` that takes nothing |
| 6 | a virtual method of System.Object that takes an int32 |
| 7 | a static method that takes nothing |
| 8 | a static virtual method of an interface that takes nothing |
| 9 | `System.Nullable<int32>` |
| 10 | a value type that is byref-like |
| 11 | a static field of `left`, of type int32 |
| 12, 13 | an init-only field of `left`, an instance field and a static one |
| 14 | a static field of `left`, of type int32* |
| 15 | a constructor of `right` that takes a `left` |
| 16 | the constructor of a delegate type |
| 17 | a static method that takes a `left` |
| 18 | a static method that returns a `left` |
| 19 | an instance method of `left`, not virtual |
| 20 | a virtual method of `left`, not final |
| 21 | the constructor of the base class, `root` |
| 22 | a string literal |

Two lookups answer for a token that names a method: `calleeOf`, which `call` and `callvirt` read, and `ctorOf`,
which `newobj` reads. The second is computed from the first, so they agree on the class of the method, its
parameters and whether it is accessible. What only `newobj` reads is given beside it: which tokens name a
constructor, and which class is abstract.

The method is not one coherent program in every respect. The examples of the families, from which its types
come, give the value type of token 1 and the delegate type of token 16 the same name, 9, under different
kinds. To Lean they are different types.
-/

/-- `System.Nullable<int32>`. The program does not declare this type: it gives the name no generic parameter, and
the type has one argument. No rule of the first slice tests that a type that a token names is well formed in this
way (`Types.ArityOk`). So the examples that use the type show only that `M.nullable` and the type that the token
names reach the rule. -/
def nullableInt : Types.Ty := Box.Examples.nullableInt32

/-- A value type that is byref-like. -/
def byrefLikeValue : Types.Ty := .named .value 14 .nil

def kindOf : Nat → Objects.TokenKind
  | 1 | 2 | 3 | 10 => .typeDef
  | 9 => .typeSpec
  | 4 | 12 => .fieldRef
  | 11 | 13 | 14 => .fieldDef
  | 5 | 15 | 16 => .methodDef
  | 6 | 7 | 8 | 17 | 18 | 19 | 20 | 21 => .methodRef
  | _ => .other

def typeOf : Nat → Option Types.Ty
  | 1 => some value
  | 2 => some left
  | 9 => some nullableInt
  | 10 => some byrefLikeValue
  | _ => none

def fieldOf : Nat → Option Objects.Field
  | 4 => some Stfld.Examples.plain
  | 11 => some Ldsfld.Examples.plain
  | 12 => some Stfld.Examples.initOnly
  | 13 => some Stfld.Examples.initOnlyStatic
  | 14 => some { Ldsfld.Examples.plain with type := .unmanaged int32 }
  | _ => none

/-- The method that a token names, as `call` and `callvirt` read it. -/
def calleeOf : Nat → Option Calls.Callee
  | 5 => some (Call.Examples.onInstance right)
  | 6 => some Callvirt.Examples.ofObject
  | 7 => some (Call.Examples.static [])
  | 8 => some { Call.Examples.static [] with owner := some Call.Examples.iface, isVirtual := true }
  | 15 => some (Call.Examples.onInstance right [left])
  | 16 => some (Call.Examples.onInstance Newobj.Examples.del (Newobj.delegateParams program))
  | 17 => some (Call.Examples.static [left])
  | 18 => some (Call.Examples.static [] left)
  | 19 => some (Call.Examples.onInstance left)
  | 20 => some Call.Examples.virtual
  | 21 => some { Call.Examples.onInstance root with isChainConstructor := true }
  | _ => none

/-- The method that a token names is an instance constructor. -/
def isConstructor : Nat → Bool
  | 5 | 15 | 16 | 21 => true
  | _ => false

/-- The method that a token names, as `newobj` reads it: the same method, with its class. Of the classes, only the
interface is taken as abstract. -/
def ctorOf (token : Nat) : Option Objects.Ctor :=
  (calleeOf token).bind fun m => m.owner.map fun owner =>
    { owner, params := m.params, isCtor := isConstructor token
      isAbstract := decide (owner = Call.Examples.iface), accessible := m.accessible }

def stringLiteral (token : Nat) : Bool := token = 22

/-- An exception table in which every catch handler is for the class `left`, which token 2 names. The tables of the
families' examples have the token 0 there, which names nothing here. The blocks stay as they are. -/
def catchingLeft (table : Exceptions.Table Nat) : Exceptions.Table Nat :=
  table.map fun e => { e with handler := match e.handler with
    | .catch _ => .catch 2
    | h => h }

/-! ## The method and the facts -/

/-- A method with two arguments, `left` and int32*, and local variables of types int32, `left`, int64 and
int32*. It returns nothing. It has a protected block over the addresses 3 and 4, with a catch handler over
5 and 6 for the class `left`, and the address 8 is within a sequence that creates a delegate.

Its addresses are made up. There is an instruction at each of the addresses 0 to 11, and every one is
taken to be one address long, a branch, a call and a `switch` included. A decoded method would have the
length of each instruction instead. -/
def M : Method where
  program := program
  reading := .working
  nullable := Objects.Examples.nullable
  byrefLike t := t = byrefLikeValue
  stringName := 30
  handles := Ldtoken.Examples.handles
  args := [left, .unmanaged int32]
  locals := [int32, left, int64, .unmanaged int32]
  localsInit := true
  returns := .void
  returnsByrefLike := false
  writesArgument0 := false
  code := Branches.Examples.code
  table := catchingLeft Branches.Examples.table
  interior := [8]
  nextOf pc := pc + 1
  kindOf := kindOf
  typeOf := typeOf
  fieldOf := fieldOf
  ctorOf := ctorOf
  invokeOf _ := Newobj.Examples.plain
  calleeOf := calleeOf
  stringLiteral := stringLiteral
  names token := (typeOf token).isSome || (fieldOf token).isSome || (calleeOf token).isSome ||
    stringLiteral token

/-- The same, under the reading of finding F-011 in which an unmanaged pointer type is a type of its own on
the stack. -/
def ownPointers : Method := { M with reading := .unmanagedAsOwnType }

/-- No fact holds: no value is an uninitialized `this`, no `ret` follows, and so on. -/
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

/-! Each of these has one mark for an uninitialized `this`, and no other fact. -/

def argument0Mark : Facts := { F with argument0IsUninitThis := true }
def topMark : Facts := { F with topIsUninitThis := true }
def belowMark : Facts := { F with belowIsUninitThis := true }
def thirdMark : Facts := { F with thirdIsUninitThis := true }
def argumentMark : Facts := { F with argumentIsUninitThis := true }
def receiverMark : Facts := { F with receiverIsUninitThis := true }

/-- A `ret` follows the instruction, and no other fact holds. -/
def beforeRet : Facts := { F with nextIsRet := true }

/-! ## Running an instruction -/

/-- The checker on an instruction, at the address 0 of `M` unless another is given. The decisions are left
out where the operation needs none. A stack is written top first. -/
def run (prefixes : List Slice.Prefix) (op : Op) (stack : List Types.Ty) (facts : Facts := F)
    (method : Method := M) (pc : Nat := 0)
    (d : Decisions method facts ⟨prefixes, op⟩ ⟨stack⟩ := by exact ()) : Result Clause (Succ Types.Ty) :=
  step method facts pc ⟨prefixes, op⟩ ⟨stack⟩ d

/-- Accepted, and control falls through with this stack. -/
def leaves (stack : List Types.Ty) : Result Clause (Succ Types.Ty) := .ok (.fallThrough ⟨stack⟩)

/-- Accepted, and control goes to no instruction of the method that the rule can name. -/
def leavesMethod : Result Clause (Succ Types.Ty) := .ok ⟨none, []⟩

/-- Accepted, and control goes to `target` with this stack, or falls through with it. -/
def orTo (target : Nat) (stack : List Types.Ty) : Result Clause (Succ Types.Ty) :=
  .ok (.fallThroughOr target ⟨stack⟩)

-- The lookups agree with the table. Every token from 1 to 22 but 3 names something.
example : (List.range 24).filter M.names = (List.range 23).filter fun t => t ≠ 0 ∧ t ≠ 3 := by decide
-- Both lookups of a method answer for the tokens whose kind is that of a method, and for no other.
example : (List.range 24).filter (fun t => (M.calleeOf t).isSome)
    = (List.range 24).filter fun t => (M.kindOf t).isMethod := by decide
example : (List.range 24).filter (fun t => (M.ctorOf t).isSome)
    = (List.range 24).filter fun t => (M.kindOf t).isMethod := by decide
-- For the constructors `ctorOf` gives what the examples of `newobj` use.
example : [5, 15, 16].map M.ctorOf = [ some (Newobj.Examples.ctor []), some (Newobj.Examples.ctor [left])
    , some Newobj.Examples.ctorDel ] := by decide
-- The tokens that `ctorOf` gives as constructors are those of the table.
example : (List.range 24).filter (fun t => (M.ctorOf t).any (·.isCtor)) = [5, 15, 16, 21] := by decide
-- The catch handler is for a class.
example : M.table = [⟨3, 2, 5, 2, .catch 2⟩] ∧ M.typeOf 2 = some left := by decide
-- `Nullable<int32>` does not have the number of arguments that the program declares for its name.
example : Types.arityOk M.program nullableInt = false := by decide

-- Every name of a family has an operation, and `Op.follower` gives each its own.
example : ([ .ldarg 0, .ldarga 0, .starg 0, .ldloc 0, .ldloca 0, .stloc 0, .ldcI4 0, .ldcI8 0, .ldnull
           , .ldstr 0, .dup, .pop, .nop
           , .add, .sub, .mul, .bitAnd, .bitOr, .bitXor, .shl, .ceq, .conv .i
           , .br .long 0, .brfalse .long 0, .brtrue .long 0, .beq .long 0, .bge .long 0, .bgeUn .long 0
           , .bgt .long 0, .bgtUn .long 0, .ble .long 0, .bleUn .long 0, .blt .long 0, .bltUn .long 0
           , .bneUn .long 0, .switch [], .ret, .leave .long 0, .throw, .rethrow, .endfilter, .endfinally
           , .box 0, .initobj 0, .isinst 0, .ldflda 0, .ldsfld 0, .stfld 0, .ldobj 0, .ldind .i4
           , .stind .i4, .newarr 0, .newobj 0, .stelem, .ldtoken 0
           , .call 0, .callvirt 0 ] : List Op).map Op.follower = Slice.Follower.all := by decide

end Codicil.Instr.Examples
