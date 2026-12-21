# ldloc

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `ldloc indx`, `ldloc.s indx`, `ldloc.0`, `ldloc.1`, `ldloc.2`, `ldloc.3` |
| Parameterised by | the index of the local variable |
| Described in | §III.3.43, whole section |
| Written by | One author, as an example of the format. It is shown to the authors of the other rules, and is not the product of two independent readings. |

This is a worked rule, written to show [the rule format](../../rule-format.md). It is not yet the project's reading of the instruction.

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="ldloc.range"></a>`ldloc.range` | test | condition; **invalid** if it fails |  | indx is at most 65534 | §III.3.43, Correctness, sentence 2 ([§III.3.43](../by-section.md#III.3.43)) | the text | `.test Clause.range (indx ≤ 65534) <\|` |
| <a id="ldloc.init"></a>`ldloc.init` | test | condition; **unverifiable** if it fails |  | the method's localsinit flag is set | §III.3.43, Verifiability, sentence 1 ([§III.3.43](../by-section.md#III.3.43))<br>§III.1.8.1.1, paragraph 2 ("verifiable methods shall have the localsinit bit set") ([§III.1.8.1.1](../by-section.md#III.1.8.1.1))<br>Finding [F-006](../by-finding.md#f-006) | a working choice under an open finding | `.test Clause.init (localsInit = true) <\|` |
| <a id="ldloc.index"></a>`ldloc.index` | bind | condition; **invalid** if it fails |  | indx is the index of a local variable of the method | §III.3.43, Correctness, sentence 1 ([§III.3.43](../by-section.md#III.3.43)) | the text | `.bind Clause.index locals[indx]? fun t =>` |
| <a id="ldloc.result"></a>`ldloc.result` | done | defines the result | `ldloc.index` | the intermediate type of the local variable's type is pushed | §III.3.43, Stack Transition ([§III.3.43](../by-section.md#III.3.43))<br>§III.3.43, Verifiability, sentence 2 ([§III.3.43](../by-section.md#III.3.43)) | the text | `.done Clause.result (.fallThrough (s.push (intermediate t)))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
def rule {Ty : Type} (intermediate : Ty → Ty) (locals : List Ty) (localsInit : Bool)
    (indx : Nat) (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.range (indx ≤ 65534) <|
  .test Clause.init (localsInit = true) <|
  .bind Clause.index locals[indx]? fun t =>
  .done Clause.result (.fallThrough (s.push (intermediate t)))
```

## Definitions the rule uses

Found by following the rule's own references: [`State`](../definitions.md#Codicil.State), [`State.push`](../definitions.md#Codicil.State.push), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough).

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-006](../by-finding.md#f-006): No definite-assignment analysis is made. Without localsinit, ldloc is unverifiable.
