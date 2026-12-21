# Definitions the rules use

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

Every predicate, function, table and structure that a rule mentions, as it is written in the library, found by following the rules' own references. How a rule is read (when it accepts, which clauses fail, the verdict) is defined once, for every rule, in `Codicil/Proposal/Tree.lean`.

```lean
/-- The numeric types "tracked by the CLI" (§III.1.5, first paragraph). -/
inductive Num where
  | int32 | int64 | nativeInt | F
  deriving DecidableEq, Repr
```

```lean
/-- The six types "tracked by the CLI" (§III.1.5, first paragraph): the row and
column headings of the operand type tables. `byref` is the table's `&` and `obj`
its `O`. -/
inductive Kind where
  | num (n : Num) | byref | obj
  deriving DecidableEq, Repr
```

```lean
/-- The type named by the suffix of an `ldind.<type>` instruction (§III.3.42,
format table). `ldind.u8` is an alias of `ldind.i8` and decodes to `i8`. -/
inductive IndType where
  | i1 | u1 | i2 | u2 | i4 | u4 | i8 | i | r4 | r8 | ref
  deriving DecidableEq, Repr
```

```lean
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
```

```lean
/-- The kinds of exception-handling block (§I.12.4.2.7, last paragraph).
`tryBlock` is the protected block: "A protected region (also called a try
block)" (§I.12.4.2.7, first sentence). -/
inductive BlockKind where
  | tryBlock | filter | catchHandler | filteredHandler | finallyHandler | faultHandler
  deriving DecidableEq, Repr
```

```lean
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
```

```lean
/-- The address is within the block. "An instruction is considered to be within a
block even if the source of the instruction is at the very start of that block"
(§I.12.4.2.8.2). -/
def Block.has (b : Block) (a : Nat) : Bool := b.start ≤ a && a < b.stop
```

```lean
/-- `q.encloses b`: every address of `b` is an address of `q`. -/
def Block.encloses (q b : Block) : Bool := q.start ≤ b.start && b.stop ≤ q.stop
```

```lean
/-- The two blocks share no address. -/
def Block.disjoint (q b : Block) : Bool := q.stop ≤ b.start || b.stop ≤ q.start
```

```lean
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
```

```lean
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
```

```lean
/-- The verification state at one instruction. The worked rules need only the
stack; the top of the stack is the head of the list. -/
structure State (Ty : Type) where
  stack : List Ty
```

```lean
/-- Where control goes after an instruction, and with what state. -/
structure Succ (Ty : Type) where
  /-- The state on falling through to the next instruction; `none` when the
  instruction cannot fall through (§I.12.4.2.8.1). -/
  next : Option (State Ty)
  /-- The state carried to each branch target. -/
  jumps : List (Nat × State Ty)
```

```lean
/-- A prefix. The worked rules use `volatile.` and `constrained.`; the latter
carries its type token. -/
inductive Prefix where
  | volatile
  | constrained (thisType : Nat)
  deriving DecidableEq, Repr
```

```lean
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
```

```lean
/-- An instruction with its prefixes. "an instruction having one or more prefixes
introduces only one instruction that begins at the first byte of the first
instruction prefix" (§III.1.7.1). -/
structure Instr where
  prefixes : List Prefix
  op : Op
  deriving DecidableEq, Repr
```

```lean
/-- The top item of a stack and the rest, if the stack is not empty. -/
def top1 {α : Type} : List α → Option (α × List α)
  | a :: rest => some (a, rest)
  | [] => none
```

```lean
/-- The top two items of a stack and the rest: the top item first. -/
def top2 {α : Type} : List α → Option (α × α × List α)
  | a :: b :: rest => some (a, b, rest)
  | _ => none
```

```lean
/-- The top `n` items of a stack, in the order they were pushed, and the rest. -/
def popN {α : Type} (n : Nat) (stack : List α) : Option (List α × List α) :=
  if n ≤ stack.length then some ((stack.take n).reverse, stack.drop n) else none
```

```lean
/-- For a call through an object: the object, the `n` arguments above it in the
order they were pushed, and the rest of the stack. -/
def popCall {α : Type} (n : Nat) (stack : List α) : Option (α × List α × List α) :=
  match popN (n + 1) stack with
  | some (obj :: args, rest) => some (obj, args, rest)
  | _ => none
```

```lean
/-- A cell of an operand type table (§III.1.5). -/
inductive Cell where
  /-- The cell holds a result type and is not shaded. -/
  | verifiable (result : Num)
  /-- The cell is shaded: "a CIL instruction that is not verifiable". -/
  | unverifiable
  /-- The cell is marked ✗, or lists instructions that do not include this one. -/
  | invalid
  deriving DecidableEq, Repr
```

```lean
/-- What a cell gives an instruction it admits: its result type, or nothing if the
cell is shaded. `none` for a cell that is marked ✗ or does not admit the
instruction. -/
def Cell.valid? : Cell → Option (Option Num)
  | .verifiable r => some (some r)
  | .unverifiable => some none
  | .invalid => none
```

```lean
/-- Table III.2 (Binary Numeric Operations), read for `add`: the cell for
`A add B`, where `A` is the type of value1 and `B` the type of value2.
Transcribed from the PDF, printed page 302. -/
def addCell : Kind → Kind → Cell
  | .num .int32,     .num .int32     => .verifiable .int32
  | .num .int32,     .num .nativeInt => .verifiable .nativeInt
  | .num .int32,     .byref          => .unverifiable
  | .num .int64,     .num .int64     => .verifiable .int64
  | .num .nativeInt, .num .int32     => .verifiable .nativeInt
  | .num .nativeInt, .num .nativeInt => .verifiable .nativeInt
  | .num .nativeInt, .byref          => .unverifiable
  | .num .F,         .num .F         => .verifiable .F
  | .byref,          .num .int32     => .unverifiable
  | .byref,          .num .nativeInt => .unverifiable
  | _,               _               => .invalid
```

```lean
/-- The types tracked by the CLI for two operands, if both have one. -/
def kinds2 {Ty : Type} (T : Types Ty) (v1 v2 : Ty) : Option (Kind × Kind) :=
  match T.kind v1, T.kind v2 with
  | some k1, some k2 => some (k1, k2)
  | _, _ => none
```

```lean
/-- The number of `this` pointers the method takes: one or none. -/
def Callee.thisCount {Ty : Type} (m : Callee Ty) : Nat := m.this.toList.length
```

```lean
/-- The number of items a call pops. -/
def Callee.arity {Ty : Type} (m : Callee Ty) : Nat := m.thisCount + m.params.length
```

```lean
/-- `Forall₂ R as bs`: the two lists have the same length, and `R` holds of each
pair of corresponding items. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)
```

```lean
/-- Do two lists have the same length, with `p` true of each pair? -/
def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false
```

```lean
/-- If the method takes a `this` pointer, the first of the actual arguments is
verifier-assignable-to the method's `this` type. -/
def ThisAssignable (m : Callee Ty) (actuals : List Ty) : Prop :=
  ∀ tt a, m.this = some tt → actuals.head? = some a → T.VerifierAssignableTo a tt
```

```lean
def thisAssignable (m : Callee Ty) (actuals : List Ty) : Bool :=
  match m.this, actuals.head? with
  | some tt, some a => T.verifierAssignableTo a tt
  | _, _ => true
```

```lean
/-- The method does not return a managed pointer. -/
def NoByrefReturn (m : Callee Ty) : Prop :=
  ∀ r, m.ret = some r → T.pointee r = none
```

```lean
def noByrefReturn (m : Callee Ty) : Bool :=
  match m.ret with
  | none => true
  | some r => (T.pointee r).isNone
```

```lean
/-- The type `ldind.<type>` pushes, given the type `t` that addr points to. -/
def ldindResult (type : IndType) (t : Ty) : Ty :=
  match type with
  | .ref => T.verification t
  | ty => T.intermediate (T.ofInd ty)
```

```lean
/-- The instructions `volatile.` may precede (§III.2.6). Of the worked
instructions only `ldind` is one. -/
def Op.volatileAllowed : Op → Bool
  | .ldind _ => true
  | _ => false
```

```lean
def Prefix.isConstrained : Prefix → Bool
  | .constrained _ => true
  | _ => false
```

```lean
/-- If the instruction is `constrained. thisType callvirt method`, with the prefix
immediately before the `callvirt` and no other `constrained.` prefix: the type
token and the method token. -/
def Instr.constrainedCallvirt? (i : Instr) : Option (Nat × Nat) :=
  match i.prefixes.reverse, i.op with
  | .constrained thisType :: before, .callvirt method =>
    if before.any Prefix.isConstrained then none else some (thisType, method)
  | _, _ => none
```

```lean
/-- A filter, fault handler or finally handler: the blocks `leave` cannot exit. -/
def BlockKind.isSealed : BlockKind → Bool
  | .filter | .faultHandler | .finallyHandler => true
  | _ => false
```

```lean
/-- A catch handler or filtered handler. -/
def BlockKind.isCatching : BlockKind → Bool
  | .catchHandler | .filteredHandler => true
  | _ => false
```

```lean
/-- The address is not within any protected block. -/
def InNoProtected (blocks : List Block) (a : Nat) : Prop :=
  ∀ q ∈ blocks, q.kind = .tryBlock → q.has a = false
```

```lean
/-- Source, rule 1. -/
def LeaveSrcHandler (blocks : List Block) (src tgt : Nat) : Prop :=
  ∀ b ∈ blocks, b.kind.isSealed = true → b.has src = true → b.has tgt = true
```

```lean
/-- Source, rule 2. -/
def LeaveSrcProtected (blocks : List Block) (src tgt : Nat) : Prop :=
  ∀ b ∈ blocks, b.kind = .tryBlock → b.has src = true →
      b.has tgt = true
    ∨ (∃ q ∈ blocks, q.kind = .tryBlock ∧ q.encloses b = true ∧ q.has tgt = true)
    ∨ (∃ q ∈ blocks, q.kind = .tryBlock ∧ q.disjoint b = true ∧ q.start = tgt)
    ∨ InNoProtected blocks tgt
```

```lean
/-- Source, rule 3. -/
def LeaveSrcCatch (blocks : List Block) (src tgt : Nat) : Prop :=
  ∀ h ∈ blocks, h.kind.isCatching = true → h.has src = true →
      h.has tgt = true
    ∨ (∃ p ∈ blocks, p.kind = .tryBlock ∧ p.entry = h.entry ∧ p.has tgt = true)
    ∨ (∃ q ∈ blocks, q.kind = .tryBlock ∧ q.encloses h = true ∧ q.has tgt = true)
    ∨ (∃ q ∈ blocks, q.kind = .tryBlock ∧ q.disjoint h = true ∧ q.start = tgt)
    ∨ InNoProtected blocks tgt
```

```lean
/-- Target, rule 1. -/
def LeaveTgtHandler (blocks : List Block) (src tgt : Nat) : Prop :=
  ∀ b ∈ blocks, b.kind ≠ .tryBlock → b.has tgt = true → b.has src = true
```

```lean
/-- `h` is a catch handler or filtered handler associated with the protected
block `b`: it belongs to an exception entry whose protected block has the same
addresses as `b`. Two entries can share one protected block ("they mutually
protect", §I.12.4.2.7); the handlers of both are then associated with it. -/
def AssociatedHandler (blocks : List Block) (b h : Block) : Prop :=
  h.kind.isCatching = true
    ∧ ∃ p ∈ blocks, p.kind = .tryBlock ∧ p.entry = h.entry
        ∧ p.start = b.start ∧ p.stop = b.stop
```

```lean
/-- Target, rule 2. -/
def LeaveTgtProtected (blocks : List Block) (src tgt : Nat) : Prop :=
  ∀ b ∈ blocks, b.kind = .tryBlock → b.has tgt = true → tgt ≠ b.start →
      b.has src = true
    ∨ (∃ h ∈ blocks, AssociatedHandler blocks b h ∧ h.has src = true)
```

```lean
def inNoProtected (blocks : List Block) (a : Nat) : Bool :=
  blocks.all fun q => !(decide (q.kind = .tryBlock) && q.has a)
```

```lean
def leaveSrcHandler (blocks : List Block) (src tgt : Nat) : Bool :=
  blocks.all fun b => !(b.kind.isSealed && b.has src) || b.has tgt
```

```lean
def leaveSrcProtected (blocks : List Block) (src tgt : Nat) : Bool :=
  blocks.all fun b =>
    !(decide (b.kind = .tryBlock) && b.has src)
    || b.has tgt
    || blocks.any (fun q => decide (q.kind = .tryBlock) && q.encloses b && q.has tgt)
    || blocks.any (fun q => decide (q.kind = .tryBlock) && q.disjoint b && decide (q.start = tgt))
    || inNoProtected blocks tgt
```

```lean
def leaveSrcCatch (blocks : List Block) (src tgt : Nat) : Bool :=
  blocks.all fun h =>
    !(h.kind.isCatching && h.has src)
    || h.has tgt
    || blocks.any (fun p => decide (p.kind = .tryBlock) && decide (p.entry = h.entry) && p.has tgt)
    || blocks.any (fun q => decide (q.kind = .tryBlock) && q.encloses h && q.has tgt)
    || blocks.any (fun q => decide (q.kind = .tryBlock) && q.disjoint h && decide (q.start = tgt))
    || inNoProtected blocks tgt
```

```lean
def leaveTgtHandler (blocks : List Block) (src tgt : Nat) : Bool :=
  blocks.all fun b => decide (b.kind = .tryBlock) || !b.has tgt || b.has src
```

```lean
def associatedHandler (blocks : List Block) (b h : Block) : Bool :=
  h.kind.isCatching
    && blocks.any (fun p =>
        decide (p.kind = .tryBlock) && decide (p.entry = h.entry)
          && decide (p.start = b.start) && decide (p.stop = b.stop))
```

```lean
def leaveTgtProtected (blocks : List Block) (src tgt : Nat) : Bool :=
  blocks.all fun b =>
    !(decide (b.kind = .tryBlock) && b.has tgt && decide (tgt ≠ b.start))
    || b.has src
    || blocks.any (fun h => associatedHandler blocks b h && h.has src)
```

## Where a validity clause needs a verifiability clause

If the verifiability clause fails, the validity clause is not checked, and the verdict is *unverifiable* although the instruction might also have been *invalid*. The theorem `crossVerdict_all_justified` proves that this table is complete.

| Validity clause | needs | Why |
|---|---|---|
| [`ldind_ref_not_generic`](rules/ldind.md) | [`ldind_managed`](rules/ldind.md) | The condition is about T, the type addr points to. T exists only when addr is a managed pointer; for a native int address there is no T to test. |
