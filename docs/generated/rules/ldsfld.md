# ldsfld

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `ldsfld field` |
| Parameterised by | the field token field |
| Described in | §III.4.14, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="ldsfld.token"></a>`ldsfld.token` | test | condition; **invalid** if it fails |  | field is a fieldref or fielddef token | §III.4.14, Description, sentence 2 ("field is a metadata token (a fieldref or fielddef; see Partition II) referring to a static field member.") ([§III.4.14](../by-section.md#III.4.14))<br>§III.4.14, Correctness ([§III.4.14](../by-section.md#III.4.14)) | the text | `.test Clause.token (kind.isField = true) <\|` |
| <a id="ldsfld.field"></a>`ldsfld.field` | bind | condition; **invalid** if it fails |  | field names a field<br>**Left out.** What the token names is input. That a token names something at all is tested. That its row, its signature and its instantiation are well formed is a matter of the metadata (Partition II). | §III.4.14, Correctness ("Correct CIL ensures that field is a valid metadata token referring to a static field member.") ([§III.4.14](../by-section.md#III.4.14)) | the text | `.bind Clause.field field fun f =>` |
| <a id="ldsfld.static"></a>`ldsfld.static` | test | condition; **invalid** if it fails | `ldsfld.field` | the field is static | §III.4.14, Correctness ("referring to a static field member") ([§III.4.14](../by-section.md#III.4.14)) | the text | `.test Clause.static (f.isStatic = true) <\|` |
| <a id="ldsfld.notLiteral"></a>`ldsfld.notLiteral` | test | condition; **invalid** if it fails | `ldsfld.field` | the field is not literal | §II.16.1.2, the paragraph on literal ("literal fields become part of the metadata, but cannot be accessed by the code.") ([§II.16.1.2](../by-section.md#II.16.1.2))<br>§I.8.7, Definitions, the note after item iv ("fields so marked cannot be referenced from CIL") ([§I.8.7](../by-section.md#I.8.7)) | the text | `.test Clause.notLiteral (f.literal = false) <\|` |
| <a id="ldsfld.accessible"></a>`ldsfld.accessible` | test | condition; **unverifiable** if it fails | `ldsfld.field` | the field is accessible<br>**Left out.** What makes a field accessible (§I.8.5.3) is input. The sentence on fields that overlap one another, which ldflda and stfld have, is not in this section. | §I.8.8, paragraph 2, sentence 3 ("Type-safe implementations only access locations that are both visible and accessible to them.") ([§I.8.8](../by-section.md#I.8.8))<br>§I.8.5.3, whole section ([§I.8.5.3](../by-section.md#I.8.5.3))<br>Finding [F-155](../by-finding.md#f-155) | a working choice under an open finding | `.test Clause.accessible (f.accessible = true) <\|` |
| <a id="ldsfld.result"></a>`ldsfld.result` | done | defines the result | `ldsfld.field` | the intermediate type of the field is pushed, and control falls through<br>**Left out.** That reading a static field may run the type initializer of its class. | §III.4.14, Stack Transition ([§III.4.14](../by-section.md#III.4.14))<br>§III.4.14, Verifiability ("Verification tracks the type of the value on the stack as the intermediate type (§I.8.7) of the field type.") ([§III.4.14](../by-section.md#III.4.14))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1))<br>Finding [F-011](../by-finding.md#f-011)<br>Finding [F-037](../by-finding.md#f-037) | a working choice under an open finding | `.done Clause.result (.fallThrough (s.push (intermediateIn rd f.type)))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. It belongs to the judgment on a whole method, which is not yet written.

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `rd`: the reading of the shared definitions in force; `kind`: the kind of the token; `field`:
the field it names; `s`: the state before the instruction. -/
def rule (rd : Reading) (kind : TokenKind) (field : Option Field) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind.isField = true) <|
  .bind Clause.field field fun f =>
  .test Clause.static (f.isStatic = true) <|
  .test Clause.notLiteral (f.literal = false) <|
  .test Clause.accessible (f.accessible = true) <|
  .done Clause.result (.fallThrough (s.push (intermediateIn rd f.type)))
```

## Definitions the rule uses

Found by following the rule's own references: [`Objects.TokenKind`](../definitions.md#Codicil.Objects.TokenKind), [`Objects.TokenKind.isField`](../definitions.md#Codicil.Objects.TokenKind.isField), [`Objects.Field`](../definitions.md#Codicil.Objects.Field), [`State`](../definitions.md#Codicil.State), [`State.push`](../definitions.md#Codicil.State.push), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Types.Underlying`](../definitions.md#Codicil.Types.Underlying), [`Types.underlying`](../definitions.md#Codicil.Types.underlying), [`Types.Reduced`](../definitions.md#Codicil.Types.Reduced), [`Types.reduced`](../definitions.md#Codicil.Types.reduced), [`Types.Scalar`](../definitions.md#Codicil.Types.Scalar), [`Types.scalar`](../definitions.md#Codicil.Types.scalar), [`Types.Pointee`](../definitions.md#Codicil.Types.Pointee), [`Types.pointee`](../definitions.md#Codicil.Types.pointee), [`Types.Verification`](../definitions.md#Codicil.Types.Verification), [`Types.verificationIn`](../definitions.md#Codicil.Types.verificationIn), [`Types.Intermediate`](../definitions.md#Codicil.Types.Intermediate), [`Types.intermediateIn`](../definitions.md#Codicil.Types.intermediateIn), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args), [`Types.UnmanagedReading`](../definitions.md#Codicil.Types.UnmanagedReading), [`Types.Reading`](../definitions.md#Codicil.Types.Reading).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- What the prefixes on the instruction shall be is stated once, by the rule on the list of prefixes. Examples in `Codicil/Instr.lean` put its lines in front of this rule or of others like it. No definition does so for every family of the slice.

## Findings

A finding is an open question about how to read the sources. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-155](../by-finding.md#f-155): Unverifiable, for all three instructions, by §I.8.8. What makes a field accessible (§I.8.5.3) is input. The exception is for code that is run without having been verified.
- [F-011](../by-finding.md#f-011) (an acceptance rests on it): An unmanaged pointer on the stack has type native int, as stind says and as §I.12.1.1.1 and §I.8.7 together imply. ldind accepts as an address a managed pointer or a native int. Native int is the verification type of an unmanaged pointer type, and native int& is that of a managed pointer to one. The second of these follows a decision of the maintainer of 2026-12-21 on this working choice. Its ground: §I.12.1.1.1 translates an unmanaged pointer type into native unsigned int "for use by the VES"; rule 1 of the verification type (§I.8.7) gives native unsigned int the verification type native int; and rule 2 gives native int& for a managed pointer whose element has the reduced type native int. The letter of rule 2 does not give it. That rule is for "a managed pointer type S&" where the reduced type of S is one of the types it lists, and int32* is not one of them, so without the decision rule 3 applies, "Otherwise, the verification type is itself", and int32*& is its own verification type. The decision does not touch the reduced type, and so not the element type of an array. On the loads and stores: ldloca pushes a managed pointer to "the verification type (§I.8.7) of the local variable" (§III.3.44), which for a local variable of type int32* is native int&. That address may be stored to a local variable of type int32*& and to one of type native int&. ldarga and starg behave alike. A consequence of the decision: int32*& and int64*& have the same verification type, so a managed pointer to one unmanaged pointer type is pointer-element-compatible-with (§I.8.7.2) a managed pointer to any other (`unmanaged_byref_pointer`), and may be stored where the other is expected. The unmanaged pointer types themselves are related in the same way under this choice (`unmanaged_native_both`). The finding stays open for observation. Request OR-021 has cases on the stores, and request OR-016 has one on arithmetic. What follows about the other readings is said of a program in which no type is declared to implement, as an interface, an unmanaged pointer type or a managed pointer to one. The library's type of programs admits such a declaration, and no interface is such a type. There is one exception besides: where a generic parameter X is constrained to an unmanaged pointer type, or to a managed pointer to one, another reading may accept a store that this choice rejects. An example: take X whose only constraint is int32*, and a store of boxed X to a slot of type int32*. Under each other reading int32* is its own verification type, and rule 8 of verifier-assignable-to takes boxed X to it. Under this choice the slot has the verification type native int, and no rule takes boxed X to that (`boxed_param_unmanaged_constraint`). Whether a program may declare such a constraint is not settled; finding F-031 gives the passages of §II.9.11.
- [F-037](../by-finding.md#f-037) (an acceptance rests on it): "Itself" is the underlying type of T (`Reduced`): an enumeration over bool or char reduces to bool or char, and its verification type is int8 or int16.
