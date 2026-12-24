# isinst

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

| | |
|---|---|
| Forms covered | `isinst typeTok` |
| Parameterised by | the type token typeTok |
| Described in | §III.4.6, whole section |
| Written by | Two blind authors: each drafted the rule from the sources without seeing the other's draft, and the two drafts were reconciled. |

## Clauses

One row for each clause of the rule (a clause is one named condition or step), in the order of the rule. **Line** is how the clause stands in the rule: a `bind` line finds a value that later lines use, a `test` line states a condition, a `note` line states something that always holds, and the `done` line gives the result. **Needs** lists the clauses that must hold before this one is checked. If several conditions fail, the verdict is **invalid** if any of them is marked invalid, and **unverifiable** otherwise (section 5 of [the rule format](../../rule-format.md)). **Rests on** is the weakest ground among the clause's sources; a working choice is the reading the rules use while a finding is open, and findings are explained under **Findings** below. **Lean** is the line that states the clause; a clause shared with other rules is stated in its group.

| Clause | Line | Kind | Needs | Statement | Sources | Rests on | Lean |
|---|---|---|---|---|---|---|---|
| <a id="isinst.token"></a>`isinst.token` | test | condition; **invalid** if it fails |  | typeTok is a typeref, typedef or typespec token | §III.4.6, Correctness ("Correct CIL ensures that typeTok is a valid typeref or typedef or typespec token") ([§III.4.6](../by-section.md#III.4.6))<br>§III.1.9, paragraph 1 ([§III.1.9](../by-section.md#III.1.9))<br>§II.23.2.14, the grammar of TypeSpecBlob, which has no production for a generic parameter or for a built-in value type; the augments document says that a TypeSpec may name other types than those listed ([§II.23.2.14](../by-section.md#II.23.2.14))<br>Augments, Signatures, “5. TypeSpecs can encode more than specified”, amending §II.23.2.14 ([§II.23.2.14](../by-section.md#II.23.2.14)) | the text | `.test Clause.token (kind.isType = true) <\|` |
| <a id="isinst.initialized"></a>`isinst.initialized` | test | condition; **unverifiable** if it fails |  | obj is not an uninitialized this<br>**Left out.** Which operands are an uninitialized this is an input of the rule. The state does not carry it: a stack slot would have to be marked when ldarg loads one, and the mark kept through copies and along every path, until the base class constructor is called. | §III.1.8.1.4, paragraph 2 ("No operations can be performed on an uninitialized this except for storing into and loading from the object’s fields.") ([§III.1.8.1.4](../by-section.md#III.1.8.1.4))<br>Finding [F-140](../by-finding.md#f-140) | a working choice under an open finding | `.test Clause.initialized (s.stack.head?.isSome = true → topIsUninitThis = false) <\|` |
| <a id="isinst.object"></a>`isinst.object` | test | condition; **invalid** if it fails |  | obj is an object reference or null | §III.4.6, Correctness ("and that obj is always either null or an object reference") ([§III.4.6](../by-section.md#III.4.6))<br>§III.4.6, Description, paragraph 2, sentence 1 ("obj (type O)") ([§III.4.6](../by-section.md#III.4.6))<br>§III.1.1, the list of basic CLI types ("Object references (O) without distinction between the type of object referenced.") ([§III.1.1](../by-section.md#III.1.1))<br>§III.1.8.1.2.1, paragraphs 2-3 (arrays, and the null type) ([§III.1.8.1.2.1](../by-section.md#III.1.8.1.2.1))<br>§I.8.2.4, paragraph 1 ("A boxed type is an object type and a boxed value is an object.") ([§I.8.2.4](../by-section.md#I.8.2.4))<br>Finding [F-129](../by-finding.md#f-129) | a working choice under an open finding | `.test Clause.object (∀ obj ∈ s.stack.head?, Numeric.kindOf obj = some .object) <\|` |
| <a id="isinst.type"></a>`isinst.type` | bind | condition; **invalid** if it fails |  | typeTok names a type<br>**Left out.** What the token names is input. That a token names something at all is tested. That its row, its signature and its instantiation are well formed is a matter of the metadata (Partition II). | §III.4.6, Correctness ([§III.4.6](../by-section.md#III.4.6)) | the text | `.bind Clause.type typeTok fun t =>` |
| <a id="isinst.target"></a>`isinst.target` | test | condition; **invalid** if it fails | `isinst.type` | the type is one that an object can be an instance of: a value type that has a boxed form, a reference type, or a generic parameter | §III.4.6, Description, paragraph 1, sentences 2-3 ([§III.4.6](../by-section.md#III.4.6))<br>§I.8.2.4, the list of boxable types, and the sentence after it ([§I.8.2.4](../by-section.md#I.8.2.4))<br>Finding [F-147](../by-finding.md#f-147)<br>Finding [F-036](../by-finding.md#f-036)<br>Finding [F-033](../by-finding.md#f-033) | a working choice under an open finding | `.test Clause.target (boxable t = true) <\|` |
| <a id="isinst.stack"></a>`isinst.stack` | bind | condition; **invalid** if it fails | `isinst.type` | the stack holds a value, obj | §III.4.6, Stack Transition ([§III.4.6](../by-section.md#III.4.6))<br>§III.1.3, sentence 1 ("The stack transition diagram displays the state of the evaluation stack before and after the instruction is executed.") ([§III.1.3](../by-section.md#III.1.3))<br>§III.1.8, paragraph 5 ("Correct CIL generation always requires guaranteeing that the top items on the stack correspond to the types shown in the stack transition diagram.") ([§III.1.8](../by-section.md#III.1.8)) | the text | `.bind Clause.stack (top1 s.stack) fun (_, rest) =>` |
| <a id="isinst.result"></a>`isinst.result` | done | defines the result | `isinst.type`, `isinst.stack` | obj is popped, and control falls through. Pushed is boxed typeTok for a value type or a generic parameter, boxed T for Nullable<T>, and typeTok itself for a reference type<br>**Left out.** The test itself, which compares "the actual type (not the verifier tracked type) of obj" with typeTok, and that the result is null where it fails. The section states that test with verifier-assignable-to, and §I.8.7 names isinst among the uses of compatible-with; neither changes what verification tracks. | §III.4.6, Stack Transition ([§III.4.6](../by-section.md#III.4.6))<br>§III.4.6, Description, paragraph 1, sentences 2-3 ([§III.4.6](../by-section.md#III.4.6))<br>§III.4.6, Verifiability ("Verification tracks the type of result as typeTok.") ([§III.4.6](../by-section.md#III.4.6))<br>§III.1.8.1.1, the paragraph beginning "With the exception of the unconditional branch instructions", sentence 1 ([§III.1.8.1.1](../by-section.md#III.1.8.1.1))<br>Finding [F-148](../by-finding.md#f-148) | a working choice under an open finding | `.done Clause.result (.fallThrough (s.withStack (boxedForm nullable t :: rest)))` |

The limit on the depth of the stack (§III.1.7.4) is not a clause of this rule. The judgment on control flow in a whole method states it, in its clause [`method-flow.maxStack`](../judgments/method-flow.md#method-flow.maxStack).

## The rule as written

Each row of the table is a line of this rule. Where the rule uses a group of shared clauses, one line below may stand for several rows: the group's own lines state them.

```lean
/-- `nullable t`: `some a` where `t` is `System.Nullable<a>`; `kind`: the kind of the token;
`typeTok`: the type it names; `topIsUninitThis`: the value is an uninitialized `this`; `s`: the
state before the instruction. -/
def rule (nullable : Ty → Option Ty) (kind : TokenKind) (typeTok : Option Ty)
    (topIsUninitThis : Bool) (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.token (kind.isType = true) <|
  .test Clause.initialized (s.stack.head?.isSome = true → topIsUninitThis = false) <|
  .test Clause.object (∀ obj ∈ s.stack.head?, Numeric.kindOf obj = some .object) <|
  .bind Clause.type typeTok fun t =>
  .test Clause.target (boxable t = true) <|
  .bind Clause.stack (top1 s.stack) fun (_, rest) =>
  .done Clause.result (.fallThrough (s.withStack (boxedForm nullable t :: rest)))
```

## Definitions the rule uses

Found by following the rule's own references: [`Numeric.kindOf`](../definitions.md#Codicil.Numeric.kindOf), [`Objects.TokenKind`](../definitions.md#Codicil.Objects.TokenKind), [`Objects.TokenKind.isType`](../definitions.md#Codicil.Objects.TokenKind.isType), [`Objects.parameter`](../definitions.md#Codicil.Objects.parameter), [`Objects.boxedForm`](../definitions.md#Codicil.Objects.boxedForm), [`Objects.boxable`](../definitions.md#Codicil.Objects.boxable), [`top1`](../definitions.md#Codicil.top1), [`State`](../definitions.md#Codicil.State), [`State.withStack`](../definitions.md#Codicil.State.withStack), [`Succ`](../definitions.md#Codicil.Succ), [`Succ.fallThrough`](../definitions.md#Codicil.Succ.fallThrough), [`Numeric.Kind`](../definitions.md#Codicil.Numeric.Kind), [`Types.Reference`](../definitions.md#Codicil.Types.Reference), [`Types.reference`](../definitions.md#Codicil.Types.reference), [`Types.Width`](../definitions.md#Codicil.Types.Width), [`Types.TypeKind`](../definitions.md#Codicil.Types.TypeKind), [`Types.ArrayShape`](../definitions.md#Codicil.Types.ArrayShape), [`Types.ConventionKey`](../definitions.md#Codicil.Types.ConventionKey), [`Types.Receiver`](../definitions.md#Codicil.Types.Receiver), [`Types.Ty`](../definitions.md#Codicil.Types.Ty), [`Types.Args`](../definitions.md#Codicil.Types.Args), [`Types.ValueType`](../definitions.md#Codicil.Types.ValueType), [`Types.valueType`](../definitions.md#Codicil.Types.valueType), [`Types.BoxableValue`](../definitions.md#Codicil.Types.BoxableValue), [`Types.boxableValue`](../definitions.md#Codicil.Types.boxableValue), [`Types.hasBoxedForm`](../definitions.md#Codicil.Types.hasBoxedForm).

## Open points

Points raised against this rule that are not settled. Each is to be taken up when the rule is drafted again.

- Whether an uninitialized this may be used here is not settled (finding F-140). The working choice follows the words "No operations can be performed" of §III.1.8.1.4, and what they except. The state carries no mark for such a value: the rule takes the mark as an input. The judgment method-marks states which items of the stack are one, in the function `itemIsUninitThis` of `Codicil/Method/Marks.lean`. Where a whole method is followed, `Codicil/Method/Joined.lean` gives the rule the answer of that function, in the record `Facts` of `Codicil/Instr.lean`.

## Findings

A finding records a question about how to read the sources, with the reading used meanwhile and, where the maintainer has ruled, the ruling. The clauses of this rule cite these findings. A rejection rests on the findings of the clauses that failed. An acceptance rests on those marked, which have a reading that would reject more.

- [F-140](../by-finding.md#f-140): Every instruction that takes the value as an operand is an operation on it, and is unverifiable, as for the loads and stores. The sentence is about what the verification algorithm does, so the code is unverifiable and not invalid.
- [F-129](../by-finding.md#f-129) (an acceptance rests on it): The unboxed value is none of the six, and as an operand it is invalid: the sources do not say what the instruction would mean. The boxed value is an O.
- [F-147](../by-finding.md#f-147): Such a use is not defined, and is invalid. typeTok shall be a boxable type (`Boxable`): a value type that has a boxed form, a reference type of §I.8.7, or a generic parameter.
- [F-036](../by-finding.md#f-036): The definition of §I.8.7 (`Reference`): named classes, delegates and interfaces, and arrays. Pointer types, boxed types, generic parameters and the null type are not reference types.
- [F-033](../by-finding.md#f-033): The boxed form is defined for value types other than a typed reference, and for generic parameters, only (`HasBoxedForm`, `BoxableValue`), and the relations say nothing of any other: rules 6 and 7 apply only when the boxed content is a value type that can be boxed, and boxed C has no base class and no interfaces. A typed reference has no boxed form (`typedref_no_boxed_form`). The text: §I.8.2.4 defines the boxed type "For every value type"; §III.1.8.1.1 extends the notion to generic parameters and to nothing else; and of box, §III.4.1 says "When typeTok represents a non-nullable value type or a generic parameter, the resulting type is “boxed” typeTok; when typeTok is Nullable<T>, the resulting type is “boxed” T." and, of a reference type, "the resulting type is typeTok."
- [F-148](../by-finding.md#f-148) (an acceptance rests on it): The boxed form, typeTok being read as the Description interprets it. isinst returns the object it is given, or null, and an unboxed value is neither.
