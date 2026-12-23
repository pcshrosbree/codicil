# ldc.i4

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `ldc.i4 num`, `ldc.i4.s num`, `ldc.i4.m1`, `ldc.i4.M1`, `ldc.i4.0`, `ldc.i4.1`, `ldc.i4.2`, `ldc.i4.3`, `ldc.i4.4`, `ldc.i4.5`, `ldc.i4.6`, `ldc.i4.7`, `ldc.i4.8` |
| Parameterised by | none: the constant is not read |
| Described in | §III.3.40, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="ldcI4.verifiable"></a>`ldcI4.verifiable` | note | records what is accepted |  | the instruction is always verifiable | §III.3.40, Verifiability ("The ldc instruction is always verifiable.") ([§III.3.40](../by-section.md#III.3.40)) | the text | `.note Clause.verifiable <\|` |
| <a id="ldcI4.result"></a>`ldcI4.result` | done | defines the result |  | int32 is pushed, and control falls through | §III.3.40, the table of forms, the rows of the ldc.i4 forms, printed page 365 ([§III.3.40](../by-section.md#III.3.40))<br>§III.3.40, Stack Transition ([§III.3.40](../by-section.md#III.3.40))<br>§III.3.40, Description, paragraph 1, sentence 3 ("All short encodings push 4-byte integers on the stack.") ([§III.3.40](../by-section.md#III.3.40))<br>§III.1.8.1.1, the paragraph beginning "The verification algorithm shall simulate all possible control flow paths", sentence 2 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1)) | the text | `.done Clause.result (.fallThrough (s.push (.integer .w32 false)))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. The judgment on control flow in a whole method states it, in its clause [`method-flow.maxStack`](../judgments/method-flow.md#method-flow.maxStack).

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `s`: the state before the instruction. -/
def rule (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .note Clause.verifiable <|
  .done Clause.result (.fallThrough (s.push (.integer .w32 false)))
```

## Definitions the rule uses

Found by following the rule's own references: [`State`](../definitions.md#Codicil.State), [`State.push`](../definitions.md#Codicil.State.push), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args).

## Findings

No clause of this rule cites a finding.
