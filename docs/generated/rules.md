# Rules

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

These are the six worked rules of the format proposal. They show the format; they are not yet the project's reading of these instructions.

A rule is read from the top, one clause to a line. `bind` lines find a value that later lines use; `test` lines state a condition; `note` lines always hold; the `done` line gives the result. A clause *needs* the `bind` clauses above it: if one of those fails, the clause cannot be stated and is not reported.

## ldloc

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `ldloc_range` | test | condition; **invalid** if it fails |  | indx is at most 65534 | §III.3.43, Correctness, sentence 2 |
| `ldloc_init` | test | condition; **unverifiable** if it fails |  | the method's localsinit flag is set | §III.3.43, Verifiability, sentence 1<br>§III.1.8.1.1, paragraph 2 ("verifiable methods shall have the localsinit bit set")<br>Convention, not in the sources. Open question: The standard lets a CLI accept a method without localsinit if it performs definite-assignment analysis, and does not define that analysis. This reading performs none. Should it? |
| `ldloc_index` | bind | condition; **invalid** if it fails |  | indx is the index of a local variable of the method | §III.3.43, Correctness, sentence 1 |
| `ldloc_result` | done | defines the result | `ldloc_index` | the intermediate type of the local variable's type is pushed | §III.3.43, Stack Transition<br>§III.3.43, Verifiability, sentence 2 |

```lean
def ldlocRule (n : Nat) (s : State Ty) : Rule (Succ Ty) ldlocShape :=
  .test .ldloc_range (n ≤ 65534) <|
  .test .ldloc_init (M.localsInit = true) <|
  .bind .ldloc_index M.locals[n]? fun t =>
  .done .ldloc_result ⟨some ⟨T.intermediate t :: s.stack⟩, []⟩
```

An accepted instruction rests on these conventions: `ldloc_init`.

## stloc

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `stloc_range` | test | condition; **invalid** if it fails |  | indx is at most 65534 | §III.3.63, Correctness, sentence 2 |
| `stloc_stack` | bind | condition; **invalid** if it fails |  | the stack holds at least one item, value | §III.3.63, Stack Transition<br>§III.1.8, paragraph 5 ("The verifiability section of each operation description…") |
| `stloc_index` | bind | condition; **invalid** if it fails | `stloc_stack` | indx is the index of a local variable of the method | §III.3.63, Correctness, sentence 1 |
| `stloc_assignable` | test | condition; **unverifiable** if it fails | `stloc_stack`, `stloc_index` | the type of value is verifier-assignable-to the type of the local variable | §III.3.63, Verifiability |
| `stloc_result` | done | defines the result | `stloc_stack`, `stloc_index` | value is popped | §III.3.63, Stack Transition |

```lean
def stlocRule (n : Nat) (s : State Ty) : Rule (Succ Ty) stlocShape :=
  .test .stloc_range (n ≤ 65534) <|
  .bind .stloc_stack (top1 s.stack) fun (v, rest) =>
  .bind .stloc_index M.locals[n]? fun t =>
  .test .stloc_assignable (T.VerifierAssignableTo v t) <|
  .done .stloc_result ⟨some ⟨rest⟩, []⟩
```

An accepted instruction rests on no convention.

## add

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `add_stack` | bind | condition; **invalid** if it fails |  | the stack holds at least two items, value1 and value2 | §III.3.1, Stack Transition<br>§III.1.8, paragraph 5 ("The verifiability section of each operation description…") |
| `add_tracked` | bind | condition; **invalid** if it fails | `add_stack` | each operand has one of the six types tracked by the CLI | §III.1.5, paragraph 1<br>Convention, not in the sources. Open question: Table III.2 has no row or column for a value type or a typed reference on the stack. This reading treats such an operand as invalid, like a cell marked ✗. Is that right? |
| `add_valid` | test | condition; **invalid** if it fails | `add_stack`, `add_tracked` | the cell of Table III.2 for the two operand types is not marked ✗, and is not restricted to instructions other than add | §III.3.1, Correctness and Verifiability<br>§III.1.5, Table III.2: Binary Numeric Operations |
| `add_verifiable` | bind | condition; **unverifiable** if it fails | `add_stack`, `add_tracked` | the cell of Table III.2 for the two operand types is not shaded | §III.3.1, Correctness and Verifiability<br>§III.1.5, Table III.2: Binary Numeric Operations |
| `add_result` | done | defines the result | `add_stack`, `add_tracked`, `add_verifiable` | both operands are popped and the result type given by Table III.2 is pushed | §III.3.1, Stack Transition<br>§III.1.5, Table III.2: Binary Numeric Operations |

```lean
def addRule (s : State Ty) : Rule (Succ Ty) addShape :=
  .bind .add_stack (top2 s.stack) fun (v2, v1, rest) =>
  .bind .add_tracked (kinds2 T v1 v2) fun (k1, k2) =>
  .test .add_valid (addCell k1 k2 ≠ .invalid) <|
  .bind .add_verifiable (addCell k1 k2).result? fun r =>
  .done .add_result ⟨some ⟨T.ofNum r :: rest⟩, []⟩
```

An accepted instruction rests on these conventions: `add_tracked`.

## call

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `call_token` | bind | condition; **invalid** if it fails |  | method is a methodref, methoddef or methodspec token that refers to a method | §III.3.19, Description, paragraph 1<br>§III.3.19, Verifiability, item (a)<br>Convention, not in the sources. Open question: Item (a) is listed among the things verification checks, which read alone would make a bad token unverifiable. This reading makes it invalid, because the Description defines call only for a token that names a method. Which is it? |
| `call_accessible` | test | condition; **unverifiable** if it fails | `call_token` | the method is accessible from the call site | §III.3.19, Verifiability, item (d) |
| `call_not_abstract` | test | condition; **unverifiable** if it fails | `call_token` | the method is not abstract | §III.3.19, Verifiability, item (e) |
| `call_no_byref_return` | test | condition; **unverifiable** if it fails | `call_token` | the method does not return a managed pointer | §III.1.8.1.2.1, paragraph after the table ("A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.") |
| `call_stack` | bind | condition; **invalid** if it fails | `call_token` | the stack holds the this pointer, if the method requires one, and one item for each parameter | §III.3.19, Stack Transition<br>§III.3.19, Correctness, sentence 1 |
| `call_this` | test | condition; **unverifiable** if it fails | `call_token`, `call_stack` | the type of the this pointer on the stack is verifier-assignable-to the this type of the method's signature | §III.3.19, Verifiability, item (b) |
| `call_args` | test | condition; **unverifiable** if it fails | `call_token`, `call_stack` | the type of each argument on the stack is verifier-assignable-to the type of the corresponding parameter | §III.3.19, Verifiability, item (c)<br>§III.1.6, paragraph 2 |
| `call_result` | done | defines the result | `call_token`, `call_stack` | the this pointer and the arguments are popped; if the method returns a value, the intermediate type of its return type is pushed | §III.3.19, Stack Transition<br>§III.3.19, Description, last paragraph<br>§III.3.19, Verifiability, paragraph after item (e) |

```lean
def callRule (token : Nat) (s : State Ty) : Rule (Succ Ty) callShape :=
  .bind .call_token (M.callee token) fun m =>
  .test .call_accessible (m.accessible = true) <|
  .test .call_not_abstract (m.abstract = false) <|
  .test .call_no_byref_return (NoByrefReturn T m) <|
  .bind .call_stack (popN m.arity s.stack) fun (actuals, rest) =>
  .test .call_this (ThisAssignable T m actuals) <|
  .test .call_args (Forall₂ T.VerifierAssignableTo (actuals.drop m.thisCount) m.params) <|
  .done .call_result ⟨some ⟨(m.ret.map T.intermediate).toList ++ rest⟩, []⟩
```

An accepted instruction rests on these conventions: `call_token`.

## leave

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `leave_target` | test | condition; **invalid** if it fails |  | target is the first byte of an instruction of the method | §III.3.46, Correctness<br>§III.1.7.6, whole subclause<br>§III.1.7.2, paragraph 1 |
| `leave_src_handler` | test | condition; **invalid** if it fails |  | if the source is within a filter, fault handler or finally handler, the target is within the same one | §I.12.4.2.8.2.8, source, rule 1 |
| `leave_src_protected` | test | condition; **invalid** if it fails |  | if the source is within a protected block, the target is within the same protected block, within an enclosing protected block, the first instruction of a disjoint protected block, or not within any protected block | §I.12.4.2.8.2.8, source, rule 2 |
| `leave_src_catch` | test | condition; **invalid** if it fails |  | if the source is within a catch handler or filtered handler, the target is within the same handler, within the associated protected block, within a protected block that encloses the handler, the first instruction of a disjoint protected block, or not within any protected block | §I.12.4.2.8.2.8, source, rule 3 |
| `leave_tgt_handler` | test | condition; **invalid** if it fails |  | if the target is within a filter or handler, the source is within the same one | §I.12.4.2.8.2.8, target, rule 1 |
| `leave_tgt_protected` | test | condition; **invalid** if it fails |  | if the target is within a protected block and is not its first instruction, the source is within the same protected block or within its associated catch handler or filtered handler | §I.12.4.2.8.2.8, target, rule 2 |
| `leave_result` | done | defines the result |  | control goes to target with an empty stack; there is no fall-through | §III.3.46, Description, paragraphs 1 and 2<br>§I.12.4.2.8.1, the note beginning "Most instructions can allow control to fall through" |

```lean
def leaveRule (pc target : Nat) : Rule (Succ Ty) leaveShape :=
  .test .leave_target (M.isInstr target = true) <|
  .test .leave_src_handler (LeaveSrcHandler M.blocks pc target) <|
  .test .leave_src_protected (LeaveSrcProtected M.blocks pc target) <|
  .test .leave_src_catch (LeaveSrcCatch M.blocks pc target) <|
  .test .leave_tgt_handler (LeaveTgtHandler M.blocks pc target) <|
  .test .leave_tgt_protected (LeaveTgtProtected M.blocks pc target) <|
  .done .leave_result ⟨none, [(target, ⟨[]⟩)]⟩
```

An accepted instruction rests on no convention.

## ldind

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `ldind_stack` | bind | condition; **invalid** if it fails |  | the stack holds at least one item, addr | §III.3.42, Stack Transition<br>§III.1.8, paragraph 5 ("The verifiability section of each operation description…") |
| `ldind_address` | test | condition; **invalid** if it fails | `ldind_stack` | addr is a managed pointer or a native int | §III.3.42, Description, paragraph 1 |
| `ldind_managed` | bind | condition; **unverifiable** if it fails | `ldind_stack` | addr is a managed pointer, T& | §III.3.42, Verifiability, both paragraphs |
| `ldind_ref_not_generic` | test | condition; **invalid** if it fails | `ldind_stack`, `ldind_managed` | for ldind.ref, T is not a generic parameter | §III.3.42, Correctness, sentence 2 |
| `ldind_ref_reference` | test | condition; **unverifiable** if it fails | `ldind_stack`, `ldind_managed` | for ldind.ref, T is a reference type | §III.3.42, Verifiability, paragraph 1 |
| `ldind_assignable` | test | condition; **unverifiable** if it fails | `ldind_stack`, `ldind_managed` | for the other variants, T is assignable-to the type named by the instruction | §III.3.42, Verifiability, paragraph 2 |
| `ldind_result` | done | defines the result | `ldind_stack`, `ldind_managed` | addr is popped; ldind.ref pushes the verification type of T, and the other variants push the intermediate type of the type named by the instruction | §III.3.42, Stack Transition<br>§III.3.42, Verifiability, both paragraphs |

```lean
def ldindRule (type : IndType) (s : State Ty) : Rule (Succ Ty) ldindShape :=
  .bind .ldind_stack (top1 s.stack) fun (addr, rest) =>
  .test .ldind_address
    ((T.pointee addr).isSome = true ∨ T.kind addr = some (.num .nativeInt)) <|
  .bind .ldind_managed (T.pointee addr) fun t =>
  .test .ldind_ref_not_generic (type = .ref → T.isGenericParam t = false) <|
  .test .ldind_ref_reference (type = .ref → T.isReference t = true) <|
  .test .ldind_assignable (type ≠ .ref → T.AssignableTo t (T.ofInd type)) <|
  .done .ldind_result ⟨some ⟨ldindResult T type t :: rest⟩, []⟩
```

An accepted instruction rests on no convention.

## volatile. (prefix)

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `volatile_follows` | test | condition; **invalid** if it fails |  | the instruction that follows the prefix is one that volatile. may precede | §III.2.6, Description, paragraph 2<br>§III.2.6, Correctness and Verifiability<br>§III.2, paragraph 1 ("It is not valid CIL to have a prefix without immediately following it by one of the instructions it is permitted to precede.") |
| `volatile_repeat` | note | records what is accepted |  | the instruction may already carry a volatile. prefix | Convention, not in the sources. Open question: The standard does not say whether a prefix may appear twice on one instruction. This reading accepts it. Should it be invalid? |
| `volatile_transparent` | note | defines the result |  | the prefixed instruction has the stack transition of the instruction without the prefix | §III.2.6, Stack Transition<br>§III.1.7.1, paragraph 4 (a prefixed instruction is one instruction) |

```lean
def prefixRule {σ : Type} (op : Op) :
    (ps : List Prefix) → {sh : Shape} → Rule σ sh → Rule σ (prefixShape ps sh)
  | [], _, r => r
  | .volatile :: ps, _, r =>
    .test .volatile_follows (op.volatileAllowed = true) <|
    .note .volatile_repeat <|
    .note .volatile_transparent <|
    prefixRule op ps r
```

## Definitions the rules use

Every predicate, function, table and structure that a rule above mentions, as it is written in the library. How a rule is read (when it accepts, which clauses fail, the verdict) is defined once, for every rule, in `Codicil/Proposal/Tree.lean`.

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
  intermediate : Ty → Ty
```

```lean
  verification : Ty → Ty
```

```lean
  ofNum : Num → Ty
```

```lean
  kind : Ty → Option Kind
```

```lean
  ofInd : IndType → Ty
```

```lean
  pointee : Ty → Option Ty
```

```lean
  isReference : Ty → Bool
```

```lean
  isGenericParam : Ty → Bool
```

```lean
  AssignableTo : Ty → Ty → Prop
```

```lean
  assignableTo : Ty → Ty → Bool
```

```lean
  VerifierAssignableTo : Ty → Ty → Prop
```

```lean
  verifierAssignableTo : Ty → Ty → Bool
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
  entry : Nat
```

```lean
  kind : BlockKind
```

```lean
  start : Nat
```

```lean
  stop : Nat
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
  this : Option Ty
```

```lean
  params : List Ty
```

```lean
  ret : Option Ty
```

```lean
  accessible : Bool
```

```lean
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
  /-- What a metadata token refers to, when it refers to a method. -/
  callee : Nat → Option (Callee Ty)
  /-- Is the address the first byte of an instruction of this method (§III.1.7.2)? -/
  isInstr : Nat → Bool
  /-- The regions of the method's exception entries. -/
  blocks : List Block
```

```lean
  locals : List Ty
```

```lean
  localsInit : Bool
```

```lean
  callee : Nat → Option (Callee Ty)
```

```lean
  isInstr : Nat → Bool
```

```lean
  blocks : List Block
```

```lean
/-- The verification state at one instruction. The worked rules need only the
stack; the top of the stack is the head of the list. -/
structure State (Ty : Type) where
  stack : List Ty
```

```lean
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
/-- A prefix. The worked rules use only `volatile.`. -/
inductive Prefix where
  | volatile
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
  | leave (target : Nat)
  | ldind (type : IndType)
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
  deriving DecidableEq, Repr
```

```lean
/-- The result type of a cell that is not shaded and not marked ✗. -/
def Cell.result? : Cell → Option Num
  | .verifiable r => some r
  | _ => none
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
| `ldind_ref_not_generic` | `ldind_managed` | The condition is about T, the type addr points to. T exists only when addr is a managed pointer; for a native int address there is no T to test. |

## Findings

Places where the admitted sources are silent, ambiguous or in conflict. Each is an open question. The working choice is what the rules do meanwhile, and the clauses named are where they do it.

### F-001 (ambiguous)

The standard does not say, in general, when a wrong operand type makes an instruction invalid and when it makes it only unverifiable. §III.1.8 requires the stack to "correspond to the types shown in the stack transition diagram", but most diagrams name items without giving types. stloc says the type of value "shall match" the local's type; call asks for "the correct number and type of arguments"; the table that would settle it for call, Table III.9, is informative.

*Working choice:* A failed verifier-assignable-to condition is unverifiable. A missing stack item, or an operand type that an operand type table marks ✗, is invalid.

*Clauses:* `stloc_assignable`, `call_this`, `call_args`, `ldind_assignable`, `add_valid`

*About:* §III.1.8, paragraph 5; §III.3.63, Description, sentence 2; §III.3.19, Correctness, sentence 1; §III.1.6, Table III.9 (informative)

### F-002 (conflict)

For volatile., the Description says the prefix "shall" immediately precede one of the listed instructions, while the Correctness and Verifiability paragraph says it "should" be followed by one. The same paragraph for unaligned. says "shall".

*Working choice:* Read as "shall": volatile. before any other instruction is invalid, as §III.2 paragraph 1 says of every prefix.

*Clauses:* `volatile_follows`

*About:* §III.2.6, Description, paragraph 2; §III.2.6, Correctness and Verifiability; §III.2.5, Correctness and Verifiability; §III.2, paragraph 1

### F-003 (silent)

The standard does not say whether the same prefix may appear twice on one instruction (volatile. volatile. ldind.i4).

*Working choice:* The worked rule accepts a repeated volatile. prefix.

*Clauses:* `volatile_repeat`

*About:* §III.2.6, Description, paragraph 2; §III.1.7.1, paragraph 4

### F-004 (silent)

The Verifiability paragraph of leave says only "See §III.1.8 for details", and §III.1.8 does not mention leave. The conditions on leave are in §I.12.4.2.8.2.8, which states them as conditions of validity.

*Working choice:* Every condition of §I.12.4.2.8.2.8 is a validity condition; leave has no further verifiability condition.

*Clauses:* `leave_target`, `leave_src_handler`, `leave_src_protected`, `leave_src_catch`, `leave_tgt_handler`, `leave_tgt_protected`

*About:* §III.3.46, Verifiability; §III.1.8, whole clause

### F-005 (ambiguous)

"The first instruction of a disjoint protected block" does not say what the block is disjoint from. In rule 2 it is presumably the source's protected block. In rule 3 the source is in a handler, and the candidates are the handler, its associated protected block, or the whole exception entry. §I.12.4.2.7 defines "disjoint" for pairs of exception entries, not for pairs of blocks.

*Working choice:* Disjoint from the block the rule is being applied to: the source's protected block in rule 2, the source's handler in rule 3. Two blocks are disjoint when they share no address.

*Clauses:* `leave_src_protected`, `leave_src_catch`

*About:* §I.12.4.2.8.2.8, source, rules 2 and 3

### F-006 (ambiguous)

A verifiable method "shall have the localsinit bit set", yet a CLI may accept a method without it by definite-assignment analysis, which the standard does not define. Whether a load from a local in a method without localsinit is verifiable therefore depends on an analysis left to the implementation.

*Working choice:* No definite-assignment analysis: without localsinit, ldloc is unverifiable.

*Clauses:* `ldloc_init`

*About:* §III.3.43, Verifiability, sentence 1; §III.1.8.1.1, paragraph 2 and the rationale after it

### F-007 (silent)

The operand type tables have rows and columns for six types. A value type or a typed reference on the stack has none, and the standard does not say what an arithmetic instruction applied to one is.

*Working choice:* Invalid, like a cell marked ✗.

*Clauses:* `add_tracked`

*About:* §III.1.5, paragraph 1 and Table III.2

### F-008 (conflict)

The merge rules, and the introduction to the verification type system, cite §III.1.8.1.2.2 for the type compatibility rules. That subclause is about controlled-mutability managed pointers; the relation is defined in §III.1.8.1.2.3.

*Working choice:* Read both citations as §III.1.8.1.2.3.

*Clauses:* none yet. The merge of stack states is not written yet. None of the six worked rules uses it.

*About:* §III.1.8.1.3, paragraph 2 ("the compatibility function defined in §III.1.8.1.2.2"); §III.1.8.1.2.3, whole subclause; §III.1.8.1.2, paragraph 1

### F-009 (ambiguous)

call lists "method refers to a valid methodref, methoddef, or methodspec token" among the things verification checks. Read alone, a bad token would make the call unverifiable; but an instruction whose token names no method is not an instruction the Description defines.

*Working choice:* A token that does not refer to a method makes the call invalid.

*Clauses:* `call_token`

*About:* §III.3.19, Verifiability, item (a); §III.3.19, Description, paragraph 1

### F-010 (conflict)

The description of leave says it "can be used to exit a try, filter, or catch block". §I.12.4.2.8.2.8 says that if the source is within a filter the target shall be within the same filter, and its note says control "cannot be transferred out of a filter, fault handler, or finally handler via the leave(.s) instruction".

*Working choice:* Follow §I.12.4.2.8.2.8, which states the rule: leave cannot exit a filter.

*Clauses:* `leave_src_handler`

*About:* §III.3.46, Description, paragraph 2; §I.12.4.2.8.2.8, source, rule 1, and the note after it

## Checks

7 rules, 39 clauses and 10 findings were read. Every finding names clauses that exist or says why it names none, and every convention is recorded by a finding. That every clause belongs to exactly one rule, that each line of a rule carries a clause of the right kind, and that the table of validity clauses needing verifiability clauses is complete, are theorems of the library.
