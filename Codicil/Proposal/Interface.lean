import Codicil.Source

/-!
# Format proposal: what the worked rules assume

The six worked rules of the format proposal need verification types, the type
relations and the exception-handling blocks. Those shared definitions are not
written yet: two blind authors write them, from the standard, after the format is
approved. So that this proposal does not anticipate their reading, the worked
rules take the type definitions as a parameter, `Types`, and use nothing but its
fields. `Types` names things; it does not say what they are.

The exception-handling blocks are different: the exception table is an input,
supplied as data, so `Block` below is only the shape of that data.

Everything in `Codicil.Proposal` is a demonstration of the format. It is replaced
by the reconciled definitions and rules as they are written.
-/

namespace Codicil.Proposal

/-- The numeric types "tracked by the CLI" (§III.1.5, first paragraph). -/
inductive Num where
  | int32 | int64 | nativeInt | F
  deriving DecidableEq, Repr

/-- The six types "tracked by the CLI" (§III.1.5, first paragraph): the row and
column headings of the operand type tables. `byref` is the table's `&` and `obj`
its `O`. -/
inductive Kind where
  | num (n : Num) | byref | obj
  deriving DecidableEq, Repr

/-- The type named by the suffix of an `ldind.<type>` instruction (§III.3.42,
format table). `ldind.u8` is an alias of `ldind.i8` and decodes to `i8`. -/
inductive IndType where
  | i1 | u1 | i2 | u2 | i4 | u4 | i8 | i | r4 | r8 | ref
  deriving DecidableEq, Repr

/-- What the worked rules need from the shared definitions. `Ty` is the type of
types: signature types together with the types that occur only on the stack.

Each relation appears twice, as a proposition and as a function to `Bool`, with
a proof that they agree. That is the shape in which the shared definitions will
deliver them. -/
structure Types (Ty : Type) where
  /-- The intermediate type of a type (§I.8.7). -/
  intermediate : Ty → Ty
  /-- The verification type of a type (§I.8.7). -/
  verification : Ty → Ty
  /-- The stack type for a numeric type tracked by the CLI (§III.1.5). -/
  ofNum : Num → Ty
  /-- The type tracked by the CLI for a stack type, if it is one of the six of
  §III.1.5. A value type on the stack has none. -/
  kind : Ty → Option Kind
  /-- The boxed form of a type, which occurs only on the stack (§III.1.8.1.1). -/
  boxed : Ty → Ty
  /-- The built-in type named by an `ldind` suffix other than `ref`. -/
  ofInd : IndType → Ty
  /-- For a managed pointer type `T&`, ordinary or controlled-mutability, `T`. -/
  pointee : Ty → Option Ty
  /-- Is the type a reference type (§I.8.7, "A type T is a reference type if…")? -/
  isReference : Ty → Bool
  /-- Is the type a generic parameter? -/
  isGenericParam : Ty → Bool
  /-- `AssignableTo t u`: `t` is assignable-to `u` (§I.8.7.3). -/
  AssignableTo : Ty → Ty → Prop
  assignableTo : Ty → Ty → Bool
  assignableTo_iff : ∀ t u, assignableTo t u = true ↔ AssignableTo t u
  /-- `VerifierAssignableTo t u`: `t` is verifier-assignable-to `u`
  (§III.1.8.1.2.3). -/
  VerifierAssignableTo : Ty → Ty → Prop
  verifierAssignableTo : Ty → Ty → Bool
  verifierAssignableTo_iff :
    ∀ t u, verifierAssignableTo t u = true ↔ VerifierAssignableTo t u

/-- The kinds of exception-handling block (§I.12.4.2.7, last paragraph).
`tryBlock` is the protected block: "A protected region (also called a try
block)" (§I.12.4.2.7, first sentence). -/
inductive BlockKind where
  | tryBlock | filter | catchHandler | filteredHandler | finallyHandler | faultHandler
  deriving DecidableEq, Repr

/-- One region of one exception entry (§I.12.4.2.7). `start` is the address of
its first instruction and `stop` the address just past its last. `entry` is the
index of the exception entry the region belongs to, so that a handler and "the
associated protected block" can be matched. -/
structure Block where
  entry : Nat
  kind : BlockKind
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- The address is within the block. "An instruction is considered to be within a
block even if the source of the instruction is at the very start of that block"
(§I.12.4.2.8.2). -/
def Block.has (b : Block) (a : Nat) : Bool := b.start ≤ a && a < b.stop

/-- `q.encloses b`: every address of `b` is an address of `q`. -/
def Block.encloses (q b : Block) : Bool := q.start ≤ b.start && b.stop ≤ q.stop

/-- The two blocks share no address. -/
def Block.disjoint (q b : Block) : Bool := q.stop ≤ b.start || b.stop ≤ q.start

/-- The facts about a called method that the worked `call` rule uses. The worked
rule covers only the "typical use" of §III.3.19; constructors, `tail.` and
non-final virtual methods need further facts and further clauses. -/
structure Callee (Ty : Type) where
  /-- The type the method belongs to. -/
  owner : Ty
  /-- The type of the `this` parameter, if the method requires one. -/
  this : Option Ty
  /-- The parameter types, in order, not counting `this`. -/
  params : List Ty
  /-- The return type; `none` for `void`. -/
  ret : Option Ty
  /-- Is the method accessible from the calling method? -/
  accessible : Bool
  /-- Is the method abstract? -/
  abstract : Bool

/-- The facts about the method being verified that the worked rules use. All of
it is input, supplied as data. -/
structure Method (Ty : Type) where
  /-- The types of the local variables, from the locals signature. -/
  locals : List Ty
  /-- The `localsinit` flag of the method header. -/
  localsInit : Bool
  /-- What a metadata token refers to, when it is a typedef, typeref or typespec
  token that refers to a type. -/
  typeOf : Nat → Option Ty
  /-- What a metadata token refers to, when it refers to a method. -/
  callee : Nat → Option (Callee Ty)
  /-- Is the address the first byte of an instruction of this method (§III.1.7.2)? -/
  isInstr : Nat → Bool
  /-- The regions of the method's exception entries. -/
  blocks : List Block

/-- The verification state at one instruction. The worked rules need only the
stack; the top of the stack is the head of the list. -/
structure State (Ty : Type) where
  stack : List Ty

/-- Where control goes after an instruction, and with what state. -/
structure Succ (Ty : Type) where
  /-- The state on falling through to the next instruction; `none` when the
  instruction cannot fall through (§I.12.4.2.8.1). -/
  next : Option (State Ty)
  /-- The state carried to each branch target. -/
  jumps : List (Nat × State Ty)

/-- A prefix. The worked rules use `volatile.` and `constrained.`; the latter
carries its type token. -/
inductive Prefix where
  | volatile
  | constrained (thisType : Nat)
  deriving DecidableEq, Repr

/-- The decoded instructions of the worked rules. Short and long encodings decode
to the same value: `ldloc.0`, `ldloc.s 0` and `ldloc 0` are all `ldloc 0`. -/
inductive Op where
  | ldloc (index : Nat)
  | stloc (index : Nat)
  | add
  | call (token : Nat)
  | callvirt (token : Nat)
  | leave (target : Nat)
  | ldind (type : IndType)
  deriving DecidableEq, Repr

/-- An instruction with its prefixes. "An instruction having one or more prefixes
introduces only one instruction that begins at the first byte of the first
instruction prefix" (§III.1.7.1). -/
structure Instr where
  prefixes : List Prefix
  op : Op
  deriving DecidableEq, Repr

end Codicil.Proposal
