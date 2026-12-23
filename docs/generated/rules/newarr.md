# newarr

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `newarr etype` |
| Parameterised by | the type token etype |
| Described in | §III.4.20, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="newarr.token"></a>`newarr.token` | test | condition; **invalid** if it fails |  | etype is a typeref, typedef or typespec token | §III.4.20, Correctness ("Correct CIL ensures that etype is a valid typeref, typedef or typespec token.") ([§III.4.20](../by-section.md#III.4.20))<br>§III.1.9, paragraph 1 ([§III.1.9](../by-section.md#III.1.9))<br>§II.23.2.14, the grammar of TypeSpecBlob, which has no production for a generic parameter or for a built-in value type; the augments document says that a TypeSpec may name other types than those listed ([§II.23.2.14](../by-section.md#II.23.2.14))<br>Augments, Signatures, “5. TypeSpecs can encode more than specified”, amending §II.23.2.14 ([§II.23.2.14](../by-section.md#II.23.2.14)) | the text | `.test Clause.token (kind.isType = true) <\|` |
| <a id="newarr.type"></a>`newarr.type` | bind | condition; **invalid** if it fails |  | etype names a type<br>**Left out.** What the token names is input. That a token names something at all is tested. That its row, its signature and its instantiation are well formed is a matter of the metadata (Partition II). | §III.4.20, Correctness ([§III.4.20](../by-section.md#III.4.20)) | the text | `.bind Clause.type etype fun t =>` |
| <a id="newarr.element"></a>`newarr.element` | test | condition; **invalid** if it fails | `newarr.type` | the type is not a managed pointer type, a typed reference or void | §I.8.2.1.1, paragraph 1 ("they cannot be used for field signatures (§I.8.6.1.2), as the element type of an array (§I.8.9.1)") ([§I.8.2.1.1](../by-section.md#I.8.2.1.1))<br>Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1 ([§I.8.2.1.1](../by-section.md#I.8.2.1.1))<br>Augments, Ref Fields, “I.8.6.1.1”, amending §I.8.6.1.1 ([§I.8.6.1.1](../by-section.md#I.8.6.1.1))<br>§I.8.7, paragraph 1 ("No location or value shall have type System.Void.") ([§I.8.7](../by-section.md#I.8.7)) | the text | `.test Clause.element (points t = none ∧ t ≠ .typedref ∧ t ≠ .void) <\|` |
| <a id="newarr.notByrefLike"></a>`newarr.notByrefLike` | test | condition; **invalid** if it fails | `newarr.type` | the type is not byref-like, nor a generic parameter that allows byref-like types<br>**Left out.** Which value types are byref-like, and which generic parameters allow such a type, are declarations of the program, and are input. | Augments, Ref Fields, “I.8.2.1.1 Managed pointers and related types”, amending §I.8.2.1.1 ([§I.8.2.1.1](../by-section.md#I.8.2.1.1))<br>§II.10.1.7, the production GenParAttribs and the meaning of each special constraint, none of which is about byref-like types; the augments document adds one ([§II.10.1.7](../by-section.md#II.10.1.7))<br>Augments, ByRefLike types in generics, “II.10.1.7”, amending §II.10.1.7 ([§II.10.1.7](../by-section.md#II.10.1.7))<br>§I.8.2.1.1, last paragraph ([§I.8.2.1.1](../by-section.md#I.8.2.1.1))<br>Finding [F-163](../by-finding.md#f-163) | a working choice under an open finding | `.test Clause.notByrefLike (byrefLike t = false) <\|` |
| <a id="newarr.stack"></a>`newarr.stack` | bind | condition; **invalid** if it fails | `newarr.type` | the stack holds an item, numElems | §III.4.20, Stack Transition ([§III.4.20](../by-section.md#III.4.20))<br>§III.1.3, sentence 1 ("The stack transition diagram displays the state of the evaluation stack before and after the instruction is executed.") ([§III.1.3](../by-section.md#III.1.3))<br>§III.1.8, paragraph 5 ("Correct CIL generation always requires guaranteeing that the top items on the stack correspond to the types shown in the stack transition diagram.") ([§III.1.8](../by-section.md#III.1.8)) | the text | `.bind Clause.stack (top1 s.stack) fun (numElems, rest) =>` |
| <a id="newarr.count"></a>`newarr.count` | test | condition; **invalid** if it fails | `newarr.type`, `newarr.stack` | numElems is an int32 or a native int | §III.4.20, Description, sentence 2 ("numElems (of type native int or int32) specifies the number of elements in the array.") ([§III.4.20](../by-section.md#III.4.20))<br>§III.4.20, Verifiability ("numElems shall be of type native int or int32.") ([§III.4.20](../by-section.md#III.4.20))<br>Finding [F-149](../by-finding.md#f-149)<br>Finding [F-129](../by-finding.md#f-129)<br>§I.12.1.1.1, last paragraph ("these types are translated into type native unsigned int for use by the VES") ([§I.12.1.1.1](../by-section.md#I.12.1.1.1))<br>§III.1.1, the list of basic CLI types ([§III.1.1](../by-section.md#III.1.1))<br>Finding [F-121](../by-finding.md#f-121)<br>Finding [F-122](../by-finding.md#f-122) | a working choice under an open finding | `.test Clause.count (count numElems = true) <\|` |
| <a id="newarr.result"></a>`newarr.result` | done | defines the result | `newarr.type`, `newarr.stack` | numElems is popped, a vector of the type is pushed, and control falls through<br>**Left out.** The length of the array, and that a negative count throws an exception, are matters of execution. | §III.4.20, Stack Transition ([§III.4.20](../by-section.md#III.4.20))<br>§III.4.20, Description, sentence 1 ("The newarr instruction pushes a reference to a new zero-based, one-dimensional array whose elements are of type etype") ([§III.4.20](../by-section.md#III.4.20))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1)) | the text | `.done Clause.result (.fallThrough (s.withStack (.array .vector t :: rest)))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. The judgment on control flow in a whole method states it, in its clause [`method-flow.maxStack`](../judgments/method-flow.md#method-flow.maxStack).

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `byrefLike t`: `t` is byref-like, or a generic parameter that allows byref-like types; `kind`:
the kind of the token; `etype`: the type it names; `s`: the state before the instruction. -/
def rule (byrefLike : Ty → Bool) (kind : TokenKind) (etype : Option Ty) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind.isType = true) <|
  .bind Clause.type etype fun t =>
  .test Clause.element (points t = none ∧ t ≠ .typedref ∧ t ≠ .void) <|
  .test Clause.notByrefLike (byrefLike t = false) <|
  .bind Clause.stack (top1 s.stack) fun (numElems, rest) =>
  .test Clause.count (count numElems = true) <|
  .done Clause.result (.fallThrough (s.withStack (.array .vector t :: rest)))
```

## Definitions the rule uses

Found by following the rule's own references: [`Numeric.kindOf`](../definitions.md#Codicil.Numeric.kindOf), [`Objects.TokenKind`](../definitions.md#Codicil.Objects.TokenKind), [`Objects.TokenKind.isType`](../definitions.md#Codicil.Objects.TokenKind.isType), [`Objects.points`](../definitions.md#Codicil.Objects.points), [`Objects.address`](../definitions.md#Codicil.Objects.address), [`Objects.count`](../definitions.md#Codicil.Objects.count), [`top1`](../definitions.md#Codicil.top1), [`State`](../definitions.md#Codicil.State), [`State.withStack`](../definitions.md#Codicil.State.withStack), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Numeric.Kind`](../definitions.md#Codicil.Numeric.Kind), [`Types.Reference`](../definitions.md#Codicil.Types.Reference), [`Types.reference`](../definitions.md#Codicil.Types.reference), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args), [`Types.ValueType`](../definitions.md#Codicil.Types.ValueType), [`Types.valueType`](../definitions.md#Codicil.Types.valueType), [`Types.BoxableValue`](../definitions.md#Codicil.Types.BoxableValue), [`Types.boxableValue`](../definitions.md#Codicil.Types.boxableValue), [`Types.hasBoxedForm`](../definitions.md#Codicil.Types.hasBoxedForm).

## Findings

A finding records a question about how to read the sources, with the reading used meanwhile and, where the maintainer has ruled, the ruling. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-163](../by-finding.md#f-163): Invalid, for both: the amended text puts byref-like types under the restrictions of managed pointers, and a parameter that allows one may be one.
- [F-149](../by-finding.md#f-149): Invalid: normative text names the types, among those tracked by the CLI, that the operand must have. That a Verifiability paragraph repeats the condition does not make it a weaker one.
- [F-129](../by-finding.md#f-129) (an acceptance rests on it): The unboxed value is none of the six, and as an operand it is invalid: the sources do not say what the instruction would mean. The boxed value is an O.
- [F-121](../by-finding.md#f-121): It is none of the six. As an operand of these instructions it is invalid: no source says what the instruction would mean.
- [F-122](../by-finding.md#f-122) (an acceptance rests on it): Those of native int. The CLI treats these pointers as unsigned integers of native size, whatever type verification keeps for them. Finding F-123 has the separate question of arithmetic on them. Both authors answered so.
