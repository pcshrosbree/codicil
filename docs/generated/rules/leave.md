# leave

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of this instruction.

| | |
|---|---|
| Forms covered | `leave target`, `leave.s target` |
| Parameterised by | the target address |
| Described in | §III.3.46, whole section |
| Written by | One author. It is a third draft: when two authors have each drafted this rule without seeing it, it is to be compared with their drafts. |

## Clauses

Each clause is one named condition or step of the rule. **Line** is how the clause appears in the rule below. A `bind` line finds a value that later lines use. A `test` line states a condition. A `note` line, where a rule has one, states something that always holds. The `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked.

| Clause | Line | Kind | Needs | Statement | Sources |
|---|---|---|---|---|---|
| `leave_target` | test | condition; **invalid** if it fails |  | target is the first byte of an instruction of the method | §III.3.46, Correctness<br>§III.1.7.6, whole section<br>§III.1.7.2, paragraph 1 |
| `leave_src_handler` | test | condition; **invalid** if it fails |  | if the source is within a filter, fault handler or finally handler, the target is within the same one | §I.12.4.2.8.2.8, source, rule 1 |
| `leave_src_protected` | test | condition; **invalid** if it fails |  | if the source is within a protected block, the target is within the same protected block, within an enclosing protected block, the first instruction of a disjoint protected block, or not within any protected block | §I.12.4.2.8.2.8, source, rule 2 |
| `leave_src_catch` | test | condition; **invalid** if it fails |  | if the source is within a catch handler or filtered handler, the target is within the same handler, within the associated protected block, within a protected block that encloses the handler, the first instruction of a disjoint protected block, or not within any protected block | §I.12.4.2.8.2.8, source, rule 3 |
| `leave_tgt_handler` | test | condition; **invalid** if it fails |  | if the target is within a filter or handler, the source is within the same one | §I.12.4.2.8.2.8, target, rule 1 |
| `leave_tgt_protected` | test | condition; **invalid** if it fails |  | if the target is within a protected block and is not its first instruction, the source is within the same protected block or within its associated catch handler or filtered handler | §I.12.4.2.8.2.8, target, rule 2 |
| `leave_result` | done | defines the result |  | control goes to target with an empty stack; there is no fall-through | §III.3.46, Description, paragraphs 1 and 2<br>§I.12.4.2.8.1, the note beginning "Most instructions can allow control to fall through" |

## Rule

Read the rule from the top, one clause to a line. The names the rule uses are defined in [the definitions](../definitions.md).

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

## When the instruction is rejected

This table is derived from the rule, not written separately. A condition is reported as failed when it does not hold and every clause it needs does hold. If any reported condition is marked *invalid* below, the verdict is *invalid*; if every reported condition is marked *unverifiable*, the verdict is *unverifiable*.

| Condition | If it fails | Reported only when these hold |
|---|---|---|
| `leave_target` | invalid | always |
| `leave_src_handler` | invalid | always |
| `leave_src_protected` | invalid | always |
| `leave_src_catch` | invalid | always |
| `leave_tgt_handler` | invalid | always |
| `leave_tgt_protected` | invalid | always |

## Open points

Points raised against this rule that are not settled. The rule is a demonstration of the format and is to be replaced; each point is to be taken up when the rule is drafted again.

- The descriptions of endfilter and endfinally say that it is not valid to execute a leave within a filter, a fault handler or a finally handler. The rule follows §I.12.4.2.8.2.8 alone and accepts such a leave when its target is within the same region. Finding F-020.

## Open choices

A finding is an open question about how to read the sources. Its working choice is the answer the rules use until the question is ruled on. Clauses of this family's rule carry the working choices of the findings below. The list is made from the rule's lines and not from an outcome, so it can name a finding that a given accepted instruction does not depend on; section 14 of [the rule format](../../rule-format.md) lists the change that will mend this. Each entry lists the clauses that carry the choice:

- [F-004](../by-finding.md#f-004), through `leave_target`, `leave_src_handler`, `leave_src_protected`, `leave_src_catch`, `leave_tgt_handler`, `leave_tgt_protected`
- [F-005](../by-finding.md#f-005), through `leave_src_protected`, `leave_src_catch`
- [F-010](../by-finding.md#f-010), through `leave_src_handler`
- [F-020](../by-finding.md#f-020), through `leave_src_handler`
