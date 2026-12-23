# ldtoken

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `ldtoken token` |
| Parameterised by | the metadata token |
| Described in | §III.4.17, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="ldtoken.valid"></a>`ldtoken.valid` | test | condition; **invalid** if it fails |  | token names something<br>**Left out.** Whether the token names something is input. That its row, its signature and its instantiation are well formed is a matter of the metadata (Partition II). | §III.4.17, Correctness ("a valid metadata token") ([§III.4.17](../by-section.md#III.4.17)) | the text | `.test Clause.valid (valid = true) <\|` |
| <a id="ldtoken.token"></a>`ldtoken.token` | bind | condition; **invalid** if it fails |  | token is a methoddef, methodref, methodspec, typedef, typeref, typespec, fielddef or fieldref | §III.4.17, Description, sentence 2 and the list after it ("The token shall be one of:") ([§III.4.17](../by-section.md#III.4.17))<br>§III.4.17, Correctness ("Correct CIL requires that token describes a valid metadata token of the kinds listed above") ([§III.4.17](../by-section.md#III.4.17))<br>§III.1.9, paragraph 1 ([§III.1.9](../by-section.md#III.1.9)) | the text | `.bind Clause.token (handleFor h kind) fun handle =>` |
| <a id="ldtoken.noMore"></a>`ldtoken.noMore` | note | records what is accepted | `ldtoken.token` | there is no further condition for verification | §III.4.17, Verifiability ("There are no additional verification requirements.") ([§III.4.17](../by-section.md#III.4.17)) | the text | `.note Clause.noMore <\|` |
| <a id="ldtoken.literalField"></a>`ldtoken.literalField` | note | records what is accepted | `ldtoken.token` | a token may name a literal field<br>**Left out.** Whether the field is literal is not an input of the rule. | §III.4.17, Description, the list of tokens, and the sentence after it ("The value pushed on the stack can be used in calls to reflection methods in the system class library") ([§III.4.17](../by-section.md#III.4.17))<br>§I.8.6.1.2, the item on the literal constraint ("but are available using reflection and tools that directly deal with the metadata") ([§I.8.6.1.2](../by-section.md#I.8.6.1.2))<br>Finding [F-175](../by-finding.md#f-175) | a working choice under an open finding | `.note Clause.literalField <\|` |
| <a id="ldtoken.result"></a>`ldtoken.result` | done | defines the result | `ldtoken.token` | the handle type for the kind of the token is pushed, and control falls through<br>**Left out.** Which token the handle stands for is not in the state. | §III.4.17, Stack Transition ([§III.4.17](../by-section.md#III.4.17))<br>§III.4.17, Description, the list of tokens ([§III.4.17](../by-section.md#III.4.17))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1)) | the text | `.done Clause.result (.fallThrough (s.push handle))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. The judgment on control flow in a whole method states it, in its clause [`method-flow.maxStack`](../judgments/method-flow.md#method-flow.maxStack).

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `h`: the three handle types; `kind`: the kind of the token; `valid`: it names something; `s`: the
state before the instruction. -/
def rule (h : Handles) (kind : TokenKind) (valid : Bool) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.valid (valid = true) <|
  .bind Clause.token (handleFor h kind) fun handle =>
  .note Clause.noMore <|
  .note Clause.literalField <|
  .done Clause.result (.fallThrough (s.push handle))
```

## Definitions the rule uses

Found by following the rule's own references: [`Ldtoken.Handles`](../definitions.md#Codicil.Ldtoken.Handles), [`Ldtoken.handleFor`](../definitions.md#Codicil.Ldtoken.handleFor), [`Objects.TokenKind`](../definitions.md#Codicil.Objects.TokenKind), [`State`](../definitions.md#Codicil.State), [`State.push`](../definitions.md#Codicil.State.push), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- Whether a token may name a literal field is not settled (finding F-175). The rule accepts one, and does not read whether the field is literal.

## Findings

A finding records a question about how to read the sources, with the reading used meanwhile and, where the maintainer has ruled, the ruling. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-175](../by-finding.md#f-175) (an acceptance rests on it): Accepted. ldtoken does not access the field: it gives the handle by which reflection reaches it, and §I.8.6.1.2 allows that. ldflda, ldsfld and stfld do access the field, and are invalid for a literal one.
