# dup

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `dup` |
| Parameterised by | none |
| Described in | §III.3.33, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="dup.early"></a>`dup.early` | test | condition; **unverifiable** if it fails |  | the value is not an uninitialized this<br>**Left out.** That the value is an uninitialized this is an input of the rule. The state does not carry it: a stack slot would have to be marked when ldarg loads one. | §III.1.8.1.4, paragraph 2 ("No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.") ([§III.1.8.1.4](../by-section.md#III.1.8.1.4))<br>Finding [F-117](../by-finding.md#f-117) | a working choice under an open finding | `.test Clause.early (s.stack = [] ∨ topIsUninitThis = false) <\|` |
| <a id="dup.stack"></a>`dup.stack` | bind | condition; **invalid** if it fails |  | the stack holds a value | §III.3.33, Stack Transition ([§III.3.33](../by-section.md#III.3.33))<br>§III.1.3, sentence 1 ("The stack transition diagram displays the state of the evaluation stack before and after the instruction is executed.") ([§III.1.3](../by-section.md#III.1.3))<br>§III.1.8, paragraph 5 ("Correct CIL generation always requires guaranteeing that the top items on the stack correspond to the types shown in the stack transition diagram.") ([§III.1.8](../by-section.md#III.1.8)) | the text | `.bind Clause.stack s.stack.head? fun v =>` |
| <a id="dup.notControlled"></a>`dup.notControlled` | test | condition; **invalid** if it fails | `dup.stack` | the value is not a controlled-mutability managed pointer | §III.1.8.1.2.2, paragraph 2, its list, and the sentence after the list ("All other operations (including stobj, stind.*, initobj, and mkrefany) are invalid.") ([§III.1.8.1.2.2](../by-section.md#III.1.8.1.2.2))<br>Finding [F-116](../by-finding.md#f-116) | a working choice under an open finding | `.test Clause.notControlled (controlled v = false) <\|` |
| <a id="dup.result"></a>`dup.result` | done | defines the result | `dup.stack` | the type of the value is pushed again, and control falls through<br>**Left out.** If the state recorded where a value came from (that it is this, loaded from argument 0, or which slot an address points to), the copy would have to carry the same record. | §III.3.33, Stack Transition ([§III.3.33](../by-section.md#III.3.33))<br>§III.3.33, Description ([§III.3.33](../by-section.md#III.3.33))<br>§III.3.33, Correctness and Verifiability ("No additional requirements.") ([§III.3.33](../by-section.md#III.3.33))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1)) | the text | `.done Clause.result (.fallThrough (s.push v))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. The judgment on control flow in a whole method states it, in its clause [`method-flow.maxStack`](../judgments/method-flow.md#method-flow.maxStack).

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `topIsUninitThis`: the value on top of the stack is an uninitialized `this`; `s`: the
state before the instruction. -/
def rule (topIsUninitThis : Bool) (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.early (s.stack = [] ∨ topIsUninitThis = false) <|
  .bind Clause.stack s.stack.head? fun v =>
  .test Clause.notControlled (controlled v = false) <|
  .done Clause.result (.fallThrough (s.push v))
```

## Definitions the rule uses

Found by following the rule's own references: [`LoadsStores.controlled`](../definitions.md#Codicil.LoadsStores.controlled), [`State`](../definitions.md#Codicil.State), [`State.push`](../definitions.md#Codicil.State.push), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- Whether an uninitialized this may be used here is not settled (finding F-117). The working choice follows the words "No operations can be performed" of §III.1.8.1.4. The state carries no mark for such a value: the rule takes the mark as an input. The judgment method-marks states which items of the stack are one, in the function `itemIsUninitThis` of `Codicil/Method/Marks.lean`. Where a whole method is followed, `Codicil/Method/Joined.lean` gives the rule the answer of that function, in the record `Facts` of `Codicil/Instr.lean`.

## Findings

A finding records a question about how to read the sources, with the reading used meanwhile and, where the maintainer has ruled, the ruling. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-117](../by-finding.md#f-117): Neither dup nor pop of an uninitialized this is one of the operations §III.1.8.1.4 allows, and both are unverifiable.
- [F-116](../by-finding.md#f-116): As the text reads, dup, pop, starg and stloc are among the other operations: each of the four instructions is invalid when the value on top of the stack is a controlled-mutability managed pointer.
