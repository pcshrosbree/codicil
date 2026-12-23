# ldstr

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `ldstr string` |
| Parameterised by | the metadata token |
| Described in | §III.4.16, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="ldstr.token"></a>`ldstr.token` | test | condition; **invalid** if it fails |  | string is a valid string literal token<br>**Left out.** Which tokens are valid is an input. The rule does not check the token's most significant byte, or that its offset is that of a string in the user string heap. | §III.4.16, Correctness ([§III.4.16](../by-section.md#III.4.16))<br>§III.1.9, paragraph 1 ("a value of 0x70 specifies the User String heap") ([§III.1.9](../by-section.md#III.1.9))<br>§II.24.2.4, last paragraph, on the strings in the user string heap ([§II.24.2.4](../by-section.md#II.24.2.4)) | the text | `.test Clause.token (stringLiteral tok = true) <\|` |
| <a id="ldstr.noMore"></a>`ldstr.noMore` | note | records what is accepted |  | verification asks nothing more | §III.4.16, Verifiability ("There are no additional verification requirements.") ([§III.4.16](../by-section.md#III.4.16)) | the text | `.note Clause.noMore <\|` |
| <a id="ldstr.result"></a>`ldstr.result` | done | defines the result |  | the class System.String is pushed, and control falls through<br>**Left out.** String interning (Description, paragraph 2), which decides whether two loads give the same object, is a matter of execution, not of types. | §III.4.16, Stack Transition ([§III.4.16](../by-section.md#III.4.16))<br>§III.4.16, Description, paragraph 1 ([§III.4.16](../by-section.md#III.4.16))<br>§I.8.2.2, Table I.1, row string ([§I.8.2.2](../by-section.md#I.8.2.2))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1))<br>Finding [F-118](../by-finding.md#f-118) | a working choice under an open finding | `.done Clause.result (.fallThrough (s.push (.named .classType stringName .nil)))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. The judgment on control flow in a whole method states it, in its clause [`method-flow.maxStack`](../judgments/method-flow.md#method-flow.maxStack).

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `stringLiteral`: which tokens are valid string literal tokens of the module; `stringName`:
the name the program gives System.String; `tok`: the operand; `s`: the state before the
instruction. -/
def rule (stringLiteral : Nat → Bool) (stringName : Nat) (tok : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (stringLiteral tok = true) <|
  .note Clause.noMore <|
  .done Clause.result (.fallThrough (s.push (.named .classType stringName .nil)))
```

## Definitions the rule uses

Found by following the rule's own references: [`State`](../definitions.md#Codicil.State), [`State.push`](../definitions.md#Codicil.State.push), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- Which tokens are valid string literal tokens is an input. That a token with offset 0 is not one is a choice about that input. Finding F-119.

## Findings

A finding records a question about how to read the sources, with the reading used meanwhile and, where the maintainer has ruled, the ruling. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-118](../by-finding.md#f-118) (an acceptance rests on it): The class System.String.
