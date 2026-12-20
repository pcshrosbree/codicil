# leave

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule of the format proposal. It shows the format; it is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `leave target`, `leave.s target` |
| Parameterised by | the target address |
| Described in | §III.3.46, whole section |

## Clauses

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `leave_target` | test | condition; **invalid** if it fails |  | target is the first byte of an instruction of the method | §III.3.46, Correctness<br>§III.1.7.6, whole subclause<br>§III.1.7.2, paragraph 1 |
| `leave_src_handler` | test | condition; **invalid** if it fails |  | if the source is within a filter, fault handler or finally handler, the target is within the same one | §I.12.4.2.8.2.8, source, rule 1 |
| `leave_src_protected` | test | condition; **invalid** if it fails |  | if the source is within a protected block, the target is within the same protected block, within an enclosing protected block, the first instruction of a disjoint protected block, or not within any protected block | §I.12.4.2.8.2.8, source, rule 2 |
| `leave_src_catch` | test | condition; **invalid** if it fails |  | if the source is within a catch handler or filtered handler, the target is within the same handler, within the associated protected block, within a protected block that encloses the handler, the first instruction of a disjoint protected block, or not within any protected block | §I.12.4.2.8.2.8, source, rule 3 |
| `leave_tgt_handler` | test | condition; **invalid** if it fails |  | if the target is within a filter or handler, the source is within the same one | §I.12.4.2.8.2.8, target, rule 1 |
| `leave_tgt_protected` | test | condition; **invalid** if it fails |  | if the target is within a protected block and is not its first instruction, the source is within the same protected block or within its associated catch handler or filtered handler | §I.12.4.2.8.2.8, target, rule 2 |
| `leave_result` | done | defines the result |  | control goes to target with an empty stack; there is no fall-through | §III.3.46, Description, paragraphs 1 and 2<br>§I.12.4.2.8.1, the note beginning "Most instructions can allow control to fall through" |

## Rule

Read from the top, one clause to a line. A `bind` line finds a value that later lines use; a `test` line states a condition; a `note` line always holds; the `done` line gives the result. The names it mentions are defined in [the definitions](../definitions.md).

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

## When it is rejected

Derived from the rule; not written separately. A condition is reported as failed when it does not hold although every clause it needs does. The verdict is *invalid* if any reported condition is a validity condition, and *unverifiable* otherwise.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `leave_target` | invalid | always |
| `leave_src_handler` | invalid | always |
| `leave_src_protected` | invalid | always |
| `leave_src_catch` | invalid | always |
| `leave_tgt_handler` | invalid | always |
| `leave_tgt_protected` | invalid | always |

## Open choices

An accepted instruction of this family rests on these findings' working choices:

- [F-004](../by-finding.md#f-004), through `leave_target`, `leave_src_handler`, `leave_src_protected`, `leave_src_catch`, `leave_tgt_handler`, `leave_tgt_protected`
- [F-005](../by-finding.md#f-005), through `leave_src_protected`, `leave_src_catch`
- [F-010](../by-finding.md#f-010), through `leave_src_handler`
