# Rules

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

These are the six worked rules of the format proposal. They show the format; they are not yet the project's reading of these instructions.

Each rule is printed as its premises, a line, and its conclusion. A premise is tagged with the clause it states; `not:` marks the clause a failure rule violates. The table before the rules gives each clause's kind and sources.

## ldloc

| Clause | Kind | Statement | Sources |
|---|---|---|---|
| `ldloc_index` | condition; **invalid** if it fails | indx is the index of a local variable of the method | §III.3.43, Correctness, sentence 1 |
| `ldloc_range` | condition; **invalid** if it fails | indx is at most 65534 | §III.3.43, Correctness, sentence 2 |
| `ldloc_init` | condition; **unverifiable** if it fails | the method's localsinit flag is set | §III.3.43, Verifiability, sentence 1<br>§III.1.8.1.1, paragraph 2 ("verifiable methods shall have the localsinit bit set")<br>Convention, not in the sources. Open question: The standard lets a CLI accept a method without localsinit if it performs definite-assignment analysis, and does not define that analysis. This reading performs none. Should it? |
| `ldloc_result` | defines the result | the intermediate type of the local variable's type is pushed | §III.3.43, Stack Transition<br>§III.3.43, Verifiability, sentence 2 |

```text
ldloc_ok
  [ldloc_index]   M.locals[n]? = some t
  [ldloc_range]   n ≤ 65534
  [ldloc_init]    M.localsInit = true
  [ldloc_result]  s' = { stack := T.intermediate t :: s.stack }
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.ldloc n) s (Outcome.ok { next := some s', jumps := [] })

ldloc_fail_index
  [ldloc_index]  not: ∃ t, M.locals[n]? = some t
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.ldloc n) s (Outcome.fail ClauseId.ldloc_index)

ldloc_fail_range
  [ldloc_range]  not: n ≤ 65534
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.ldloc n) s (Outcome.fail ClauseId.ldloc_range)

ldloc_fail_init
  [ldloc_init]  not: M.localsInit = true
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.ldloc n) s (Outcome.fail ClauseId.ldloc_init)
```

## stloc

| Clause | Kind | Statement | Sources |
|---|---|---|---|
| `stloc_stack` | condition; **invalid** if it fails | the stack holds at least one item, value | §III.3.63, Stack Transition<br>§III.1.8, paragraph 5 ("The verifiability section of each operation description…") |
| `stloc_index` | condition; **invalid** if it fails | indx is the index of a local variable of the method | §III.3.63, Correctness, sentence 1 |
| `stloc_range` | condition; **invalid** if it fails | indx is at most 65534 | §III.3.63, Correctness, sentence 2 |
| `stloc_assignable` | condition; **unverifiable** if it fails | the type of value is verifier-assignable-to the type of the local variable | §III.3.63, Verifiability |
| `stloc_result` | defines the result | value is popped | §III.3.63, Stack Transition |

```text
stloc_ok
  [stloc_stack]       s.stack = v :: rest
  [stloc_index]       M.locals[n]? = some t
  [stloc_range]       n ≤ 65534
  [stloc_assignable]  T.VerifierAssignableTo v t
  [stloc_result]      s' = { stack := rest }
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.stloc n) s (Outcome.ok { next := some s', jumps := [] })

stloc_fail_stack
  [stloc_stack]  not: ∃ v rest, s.stack = v :: rest
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.stloc n) s (Outcome.fail ClauseId.stloc_stack)

stloc_fail_index
  [stloc_index]  not: ∃ t, M.locals[n]? = some t
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.stloc n) s (Outcome.fail ClauseId.stloc_index)

stloc_fail_range
  [stloc_range]  not: n ≤ 65534
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.stloc n) s (Outcome.fail ClauseId.stloc_range)

stloc_fail_assignable
  [stloc_stack]       s.stack = v :: rest
  [stloc_index]       M.locals[n]? = some t
  [stloc_assignable]  not: T.VerifierAssignableTo v t
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.stloc n) s (Outcome.fail ClauseId.stloc_assignable)
```

## add

| Clause | Kind | Statement | Sources |
|---|---|---|---|
| `add_stack` | condition; **invalid** if it fails | the stack holds at least two items, value1 and value2 | §III.3.1, Stack Transition<br>§III.1.8, paragraph 5 ("The verifiability section of each operation description…") |
| `add_tracked` | condition; **invalid** if it fails | each operand has one of the six types tracked by the CLI | §III.1.5, paragraph 1<br>Convention, not in the sources. Open question: Table III.2 has no row or column for a value type or a typed reference on the stack. This reading treats such an operand as invalid, like a cell marked ✗. Is that right? |
| `add_valid` | condition; **invalid** if it fails | the cell of Table III.2 for the two operand types is not marked ✗, and is not restricted to instructions other than add | §III.3.1, Correctness and Verifiability<br>§III.1.5, Table III.2: Binary Numeric Operations |
| `add_verifiable` | condition; **unverifiable** if it fails | the cell of Table III.2 for the two operand types is not shaded | §III.3.1, Correctness and Verifiability<br>§III.1.5, Table III.2: Binary Numeric Operations |
| `add_result` | defines the result | both operands are popped and the result type given by Table III.2 is pushed | §III.3.1, Stack Transition<br>§III.1.5, Table III.2: Binary Numeric Operations |

```text
add_ok
  [add_stack]       s.stack = v2 :: v1 :: rest
  [add_tracked]     T.kind v1 = some k1 ∧ T.kind v2 = some k2
  [add_valid]       addCell k1 k2 ≠ Cell.invalid
  [add_verifiable]  addCell k1 k2 = Cell.verifiable r
  [add_result]      s' = { stack := T.ofNum r :: rest }
  ────────────────────────────────────────────────────────────
  StepOp T M pc Op.add s (Outcome.ok { next := some s', jumps := [] })

add_fail_stack
  [add_stack]  not: ∃ v2 v1 rest, s.stack = v2 :: v1 :: rest
  ────────────────────────────────────────────────────────────
  StepOp T M pc Op.add s (Outcome.fail ClauseId.add_stack)

add_fail_tracked
  [add_stack]    s.stack = v2 :: v1 :: rest
  [add_tracked]  not: ∃ k1 k2, T.kind v1 = some k1 ∧ T.kind v2 = some k2
  ────────────────────────────────────────────────────────────
  StepOp T M pc Op.add s (Outcome.fail ClauseId.add_tracked)

add_fail_valid
  [add_stack]    s.stack = v2 :: v1 :: rest
  [add_tracked]  T.kind v1 = some k1 ∧ T.kind v2 = some k2
  [add_valid]    not: addCell k1 k2 ≠ Cell.invalid
  ────────────────────────────────────────────────────────────
  StepOp T M pc Op.add s (Outcome.fail ClauseId.add_valid)

add_fail_verifiable
  [add_stack]       s.stack = v2 :: v1 :: rest
  [add_tracked]     T.kind v1 = some k1 ∧ T.kind v2 = some k2
  [add_valid]       addCell k1 k2 ≠ Cell.invalid
  [add_verifiable]  not: ∃ r, addCell k1 k2 = Cell.verifiable r
  ────────────────────────────────────────────────────────────
  StepOp T M pc Op.add s (Outcome.fail ClauseId.add_verifiable)
```

## call

| Clause | Kind | Statement | Sources |
|---|---|---|---|
| `call_token` | condition; **invalid** if it fails | method is a methodref, methoddef or methodspec token that refers to a method | §III.3.19, Description, paragraph 1<br>§III.3.19, Verifiability, item (a)<br>Convention, not in the sources. Open question: Item (a) is listed among the things verification checks, which read alone would make a bad token unverifiable. This reading makes it invalid, because the Description defines call only for a token that names a method. Which is it? |
| `call_stack` | condition; **invalid** if it fails | the stack holds the this pointer, if the method requires one, and one item for each parameter | §III.3.19, Stack Transition<br>§III.3.19, Correctness, sentence 1 |
| `call_this` | condition; **unverifiable** if it fails | the type of the this pointer on the stack is verifier-assignable-to the this type of the method's signature | §III.3.19, Verifiability, item (b) |
| `call_args` | condition; **unverifiable** if it fails | the type of each argument on the stack is verifier-assignable-to the type of the corresponding parameter | §III.3.19, Verifiability, item (c)<br>§III.1.6, paragraph 2 |
| `call_accessible` | condition; **unverifiable** if it fails | the method is accessible from the call site | §III.3.19, Verifiability, item (d) |
| `call_not_abstract` | condition; **unverifiable** if it fails | the method is not abstract | §III.3.19, Verifiability, item (e) |
| `call_no_byref_return` | condition; **unverifiable** if it fails | the method does not return a managed pointer | §III.1.8.1.2.1, paragraph after the table ("A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.") |
| `call_result` | defines the result | the this pointer and the arguments are popped; if the method returns a value, the intermediate type of its return type is pushed | §III.3.19, Stack Transition<br>§III.3.19, Description, last paragraph<br>§III.3.19, Verifiability, paragraph after item (e) |

```text
call_ok
  [call_token]            M.callee tok = some m
  [call_stack]            s.stack = actuals.reverse ++ rest ∧ actuals.length = m.arity
  [call_this]             ∀ (tt a : Ty), m.this = some tt → actuals.head? = some a → T.VerifierAssignableTo a tt
  [call_args]             Forall₂ T.VerifierAssignableTo (List.drop m.thisCount actuals) m.params
  [call_accessible]       m.accessible = true
  [call_not_abstract]     m.abstract = false
  [call_no_byref_return]  ∀ (r : Ty), m.ret = some r → T.pointee r = none
  [call_result]           s' = { stack := (Option.map T.intermediate m.ret).toList ++ rest }
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.call tok) s (Outcome.ok { next := some s', jumps := [] })

call_fail_token
  [call_token]  not: ∃ m, M.callee tok = some m
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.call tok) s (Outcome.fail ClauseId.call_token)

call_fail_stack
  [call_token]  M.callee tok = some m
  [call_stack]  not: ∃ actuals rest, s.stack = actuals.reverse ++ rest ∧ actuals.length = m.arity
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.call tok) s (Outcome.fail ClauseId.call_stack)

call_fail_this
  [call_token]  M.callee tok = some m
  [call_stack]  s.stack = actuals.reverse ++ rest ∧ actuals.length = m.arity
  [call_this]   not: ∀ (tt a : Ty), m.this = some tt → actuals.head? = some a → T.VerifierAssignableTo a tt
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.call tok) s (Outcome.fail ClauseId.call_this)

call_fail_args
  [call_token]  M.callee tok = some m
  [call_stack]  s.stack = actuals.reverse ++ rest ∧ actuals.length = m.arity
  [call_args]   not: Forall₂ T.VerifierAssignableTo (List.drop m.thisCount actuals) m.params
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.call tok) s (Outcome.fail ClauseId.call_args)

call_fail_accessible
  [call_token]       M.callee tok = some m
  [call_accessible]  not: m.accessible = true
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.call tok) s (Outcome.fail ClauseId.call_accessible)

call_fail_abstract
  [call_token]         M.callee tok = some m
  [call_not_abstract]  not: m.abstract = false
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.call tok) s (Outcome.fail ClauseId.call_not_abstract)

call_fail_byref_return
  [call_token]            M.callee tok = some m
  [call_no_byref_return]  not: ∀ (r : Ty), m.ret = some r → T.pointee r = none
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.call tok) s (Outcome.fail ClauseId.call_no_byref_return)
```

## leave

| Clause | Kind | Statement | Sources |
|---|---|---|---|
| `leave_target` | condition; **invalid** if it fails | target is the first byte of an instruction of the method | §III.3.46, Correctness<br>§III.1.7.6, whole subclause<br>§III.1.7.2, paragraph 1 |
| `leave_src_handler` | condition; **invalid** if it fails | if the source is within a filter, fault handler or finally handler, the target is within the same one | §I.12.4.2.8.2.8, source, rule 1 |
| `leave_src_protected` | condition; **invalid** if it fails | if the source is within a protected block, the target is within the same protected block, within an enclosing protected block, the first instruction of a disjoint protected block, or not within any protected block | §I.12.4.2.8.2.8, source, rule 2 |
| `leave_src_catch` | condition; **invalid** if it fails | if the source is within a catch handler or filtered handler, the target is within the same handler, within the associated protected block, within a protected block that encloses the handler, the first instruction of a disjoint protected block, or not within any protected block | §I.12.4.2.8.2.8, source, rule 3 |
| `leave_tgt_handler` | condition; **invalid** if it fails | if the target is within a filter or handler, the source is within the same one | §I.12.4.2.8.2.8, target, rule 1 |
| `leave_tgt_protected` | condition; **invalid** if it fails | if the target is within a protected block and is not its first instruction, the source is within the same protected block or within its associated catch handler or filtered handler | §I.12.4.2.8.2.8, target, rule 2 |
| `leave_result` | defines the result | control goes to target with an empty stack; there is no fall-through | §III.3.46, Description, paragraphs 1 and 2<br>§I.12.4.2.8.1, the note beginning "Most instructions can allow control to fall through" |

```text
leave_ok
  [leave_target]         M.isInstr tgt = true
  [leave_src_handler]    LeaveSrcHandler M.blocks pc tgt
  [leave_src_protected]  LeaveSrcProtected M.blocks pc tgt
  [leave_src_catch]      LeaveSrcCatch M.blocks pc tgt
  [leave_tgt_handler]    LeaveTgtHandler M.blocks pc tgt
  [leave_tgt_protected]  LeaveTgtProtected M.blocks pc tgt
  [leave_result]         σ = { next := none, jumps := [(tgt, { stack := [] })] }
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.leave tgt) s (Outcome.ok σ)

leave_fail_target
  [leave_target]  not: M.isInstr tgt = true
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.leave tgt) s (Outcome.fail ClauseId.leave_target)

leave_fail_src_handler
  [leave_src_handler]  not: LeaveSrcHandler M.blocks pc tgt
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.leave tgt) s (Outcome.fail ClauseId.leave_src_handler)

leave_fail_src_protected
  [leave_src_protected]  not: LeaveSrcProtected M.blocks pc tgt
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.leave tgt) s (Outcome.fail ClauseId.leave_src_protected)

leave_fail_src_catch
  [leave_src_catch]  not: LeaveSrcCatch M.blocks pc tgt
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.leave tgt) s (Outcome.fail ClauseId.leave_src_catch)

leave_fail_tgt_handler
  [leave_tgt_handler]  not: LeaveTgtHandler M.blocks pc tgt
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.leave tgt) s (Outcome.fail ClauseId.leave_tgt_handler)

leave_fail_tgt_protected
  [leave_tgt_protected]  not: LeaveTgtProtected M.blocks pc tgt
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.leave tgt) s (Outcome.fail ClauseId.leave_tgt_protected)
```

## ldind

| Clause | Kind | Statement | Sources |
|---|---|---|---|
| `ldind_stack` | condition; **invalid** if it fails | the stack holds at least one item, addr | §III.3.42, Stack Transition<br>§III.1.8, paragraph 5 ("The verifiability section of each operation description…") |
| `ldind_address` | condition; **invalid** if it fails | addr is a managed pointer or a native int | §III.3.42, Description, paragraph 1 |
| `ldind_managed` | condition; **unverifiable** if it fails | addr is a managed pointer, T& | §III.3.42, Verifiability, both paragraphs |
| `ldind_ref_not_generic` | condition; **invalid** if it fails | for ldind.ref, T is not a generic parameter | §III.3.42, Correctness, sentence 2 |
| `ldind_ref_reference` | condition; **unverifiable** if it fails | for ldind.ref, T is a reference type | §III.3.42, Verifiability, paragraph 1 |
| `ldind_assignable` | condition; **unverifiable** if it fails | for the other variants, T is assignable-to the type named by the instruction | §III.3.42, Verifiability, paragraph 2 |
| `ldind_result` | defines the result | addr is popped; ldind.ref pushes the verification type of T, and the other variants push the intermediate type of the type named by the instruction | §III.3.42, Stack Transition<br>§III.3.42, Verifiability, both paragraphs |

```text
ldind_ok
  [ldind_stack]            s.stack = addr :: rest
  [ldind_address]          (∃ t', T.pointee addr = some t') ∨ T.kind addr = some (Kind.num Num.nativeInt)
  [ldind_managed]          T.pointee addr = some t
  [ldind_ref_not_generic]  type = IndType.ref → T.isGenericParam t = false
  [ldind_ref_reference]    type = IndType.ref → T.isReference t = true
  [ldind_assignable]       type ≠ IndType.ref → T.AssignableTo t (T.ofInd type)
  [ldind_result]           s' = { stack := ldindResult T type t :: rest }
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.ldind type) s (Outcome.ok { next := some s', jumps := [] })

ldind_fail_stack
  [ldind_stack]  not: ∃ addr rest, s.stack = addr :: rest
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.ldind type) s (Outcome.fail ClauseId.ldind_stack)

ldind_fail_address
  [ldind_stack]    s.stack = addr :: rest
  [ldind_address]  not: (∃ t', T.pointee addr = some t') ∨ T.kind addr = some (Kind.num Num.nativeInt)
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.ldind type) s (Outcome.fail ClauseId.ldind_address)

ldind_fail_managed
  [ldind_stack]    s.stack = addr :: rest
  [ldind_address]  (∃ t', T.pointee addr = some t') ∨ T.kind addr = some (Kind.num Num.nativeInt)
  [ldind_managed]  not: ∃ t, T.pointee addr = some t
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.ldind type) s (Outcome.fail ClauseId.ldind_managed)

ldind_fail_ref_not_generic
  [ldind_stack]            s.stack = addr :: rest
  [ldind_managed]          T.pointee addr = some t
  [ldind_ref_not_generic]  not: type = IndType.ref → T.isGenericParam t = false
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.ldind type) s (Outcome.fail ClauseId.ldind_ref_not_generic)

ldind_fail_ref_reference
  [ldind_stack]          s.stack = addr :: rest
  [ldind_managed]        T.pointee addr = some t
  [ldind_ref_reference]  not: type = IndType.ref → T.isReference t = true
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.ldind type) s (Outcome.fail ClauseId.ldind_ref_reference)

ldind_fail_assignable
  [ldind_stack]       s.stack = addr :: rest
  [ldind_managed]     T.pointee addr = some t
  [ldind_assignable]  not: type ≠ IndType.ref → T.AssignableTo t (T.ofInd type)
  ────────────────────────────────────────────────────────────
  StepOp T M pc (Op.ldind type) s (Outcome.fail ClauseId.ldind_assignable)
```

## volatile

| Clause | Kind | Statement | Sources |
|---|---|---|---|
| `volatile_follows` | condition; **invalid** if it fails | the instruction that follows the prefix is one that volatile. may precede | §III.2.6, Description, paragraph 2<br>§III.2.6, Correctness and Verifiability<br>§III.2, paragraph 1 ("It is not valid CIL to have a prefix without immediately following it by one of the instructions it is permitted to precede.") |
| `volatile_transparent` | defines the result | the prefixed instruction has the stack transition of the instruction without the prefix | §III.2.6, Stack Transition<br>§III.1.7.1, paragraph 4 (a prefixed instruction is one instruction) |

```text
volatile_ok
  [volatile_follows]      op.volatileAllowed = true
  [volatile_transparent]  Step T M pc { prefixes := ps, op := op } s (Outcome.ok σ)
  ────────────────────────────────────────────────────────────
  Step T M pc { prefixes := Prefix.volatile :: ps, op := op } s (Outcome.ok σ)

volatile_fail_follows
  [volatile_follows]  not: op.volatileAllowed = true
  ────────────────────────────────────────────────────────────
  Step T M pc { prefixes := Prefix.volatile :: ps, op := op } s (Outcome.fail ClauseId.volatile_follows)

volatile_fail_inner
  [volatile_transparent]  Step T M pc { prefixes := ps, op := op } s (Outcome.fail c)
  ────────────────────────────────────────────────────────────
  Step T M pc { prefixes := Prefix.volatile :: ps, op := op } s (Outcome.fail c)
```

## Findings

Places where the admitted sources are silent, ambiguous or in conflict. Each is an open question; the working choice is what the rules do meanwhile.

### F-001 (ambiguous)

The standard does not say, in general, when a wrong operand type makes an instruction invalid and when it makes it only unverifiable. §III.1.8 requires the stack to "correspond to the types shown in the stack transition diagram", but most diagrams name items without giving types. stloc says the type of value "shall match" the local's type; call asks for "the correct number and type of arguments"; the table that would settle it for call, Table III.9, is informative.

*Working choice:* A failed verifier-assignable-to condition is unverifiable. A missing stack item, or an operand type that an operand type table marks ✗, is invalid.

*About:* §III.1.8, paragraph 5; §III.3.63, Description, sentence 2; §III.3.19, Correctness, sentence 1; §III.1.6, Table III.9 (informative)

### F-002 (conflict)

For volatile., the Description says the prefix "shall" immediately precede one of the listed instructions, while the Correctness and Verifiability paragraph says it "should" be followed by one. The same paragraph for unaligned. says "shall".

*Working choice:* Read as "shall": volatile. before any other instruction is invalid, as §III.2 paragraph 1 says of every prefix.

*About:* §III.2.6, Description, paragraph 2; §III.2.6, Correctness and Verifiability; §III.2.5, Correctness and Verifiability; §III.2, paragraph 1

### F-003 (silent)

The standard does not say whether the same prefix may appear twice on one instruction (volatile. volatile. ldind.i4).

*Working choice:* The worked rule accepts a repeated volatile. prefix.

*About:* §III.2.6, Description, paragraph 2; §III.1.7.1, paragraph 4

### F-004 (silent)

The Verifiability paragraph of leave says only "See §III.1.8 for details", and §III.1.8 does not mention leave. The conditions on leave are in §I.12.4.2.8.2.8, which states them as conditions of validity.

*Working choice:* Every condition of §I.12.4.2.8.2.8 is a validity condition; leave has no further verifiability condition.

*About:* §III.3.46, Verifiability; §III.1.8, whole clause

### F-005 (ambiguous)

"The first instruction of a disjoint protected block" does not say what the block is disjoint from. In rule 2 it is presumably the source's protected block. In rule 3 the source is in a handler, and the candidates are the handler, its associated protected block, or the whole exception entry. §I.12.4.2.7 defines "disjoint" for pairs of exception entries, not for pairs of blocks.

*Working choice:* Disjoint from the block the rule is being applied to: the source's protected block in rule 2, the source's handler in rule 3. Two blocks are disjoint when they share no address.

*About:* §I.12.4.2.8.2.8, source, rules 2 and 3

### F-006 (ambiguous)

A verifiable method "shall have the localsinit bit set", yet a CLI may accept a method without it by definite-assignment analysis, which the standard does not define. Whether a load from a local in a method without localsinit is verifiable therefore depends on an analysis left to the implementation.

*Working choice:* No definite-assignment analysis: without localsinit, ldloc is unverifiable.

*About:* §III.3.43, Verifiability, sentence 1; §III.1.8.1.1, paragraph 2 and the rationale after it

### F-007 (silent)

The operand type tables have rows and columns for six types. A value type or a typed reference on the stack has none, and the standard does not say what an arithmetic instruction applied to one is.

*Working choice:* Invalid, like a cell marked ✗.

*About:* §III.1.5, paragraph 1 and Table III.2

### F-008 (conflict)

The merge rules, and the introduction to the verification type system, cite §III.1.8.1.2.2 for the type compatibility rules. That subclause is about controlled-mutability managed pointers; the relation is defined in §III.1.8.1.2.3.

*Working choice:* Read both citations as §III.1.8.1.2.3.

*About:* §III.1.8.1.3, paragraph 2 ("the compatibility function defined in §III.1.8.1.2.2"); §III.1.8.1.2.3, whole subclause; §III.1.8.1.2, paragraph 1

### F-009 (ambiguous)

call lists "method refers to a valid methodref, methoddef, or methodspec token" among the things verification checks. Read alone, a bad token would make the call unverifiable; but an instruction whose token names no method is not an instruction the Description defines.

*Working choice:* A token that does not refer to a method makes the call invalid.

*About:* §III.3.19, Verifiability, item (a); §III.3.19, Description, paragraph 1

### F-010 (conflict)

The description of leave says it "can be used to exit a try, filter, or catch block". §I.12.4.2.8.2.8 says that if the source is within a filter the target shall be within the same filter, and its note says control "cannot be transferred out of a filter, fault handler, or finally handler via the leave(.s) instruction".

*Working choice:* Follow §I.12.4.2.8.2.8, which states the rule: leave cannot exit a filter.

*About:* §III.3.46, Description, paragraph 2; §I.12.4.2.8.2.8, source, rule 1, and the note after it

## Checks on the form of the rules

40 rules and 38 clauses were read. Every premise is tagged with a clause; every failure rule violates exactly the clause it concludes with; the success rules of each instruction cite all of its clauses; every condition has a failure rule.
