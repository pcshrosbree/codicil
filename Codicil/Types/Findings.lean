import Codicil.Family

/-!
# The findings of the types, the relations and the merge

Every place where the sources do not settle something that the definitions under
`Codicil/Types/` need: the questions on which the two authors of the definitions read
the standard differently (F-028 to F-033, and F-044), the laws that fail (F-034,
F-035), the questions both authors raised and answered alike (F-036 to F-043, and
F-045), further questions one author raised, whose working choice the text applies
(F-046 to F-050), and three questions the maintainer asked after the definitions were
reconciled, about rules of the standard and of the augments document as they are printed
(F-051 to F-053).

Three questions are already findings of the library, and are not repeated here:

* F-008: the merge cites §III.1.8.1.2.2 for "S := T"; it is read as
  verifier-assignable-to, as both authors read it.
* F-011: an unmanaged pointer on the stack is native int. Both authors read §I.8.7
  alone and made an unmanaged pointer type a type of its own; the text applies F-011's
  working choice (`Reading.working`), and states the other readings
  (`Reading.unmanagedNativeAtIntermediate`, `Reading.unmanagedAsOwnType`).
* F-013: a question about the prefix `constrained.`; it bears on finding F-033 here.

The first rules to use the definitions are those for the loads and stores. The clauses
of `starg` and `stloc` that test
verifier-assignable-to cite F-011 and the fourteen findings here of which some
reading changes a store: F-030, F-031, F-036 to F-038, F-040, F-041, F-043 to F-047,
F-049 and F-051. The clauses that say what `ldarg`, `ldarga`, `ldloc` and `ldloca` push cite F-011
and F-037. The clause that tests delegate-assignable-to cites F-052. Rules that ask whether a
type has a boxed form cite F-033. A rule for an instruction that can push a
controlled-mutability managed pointer cites F-032, for the type pushed. The other nine
findings are cited by no clause, and the `pending` text of each says why
(`findings_pending` lists them). F-028, F-029, F-034 and F-035 are about the
merge, which no rule uses yet. F-039, F-042, F-048 and F-050 have readings that change no
outcome of the rules written so far, on any input that a valid program can supply. The
`pending` text of each gives the argument, for the loads and stores, for the arithmetic,
comparison and conversion instructions, for the instructions on objects, fields, arrays and
addresses, for the branches and the other transfers of control, and for the calls. F-053 is
about a relation that the library does not define. A reading marked `notEstablished` in F-042,
F-048 or F-050 says what was worked out for the same instructions. Where a finding says that a statement is argued, the library has no proof of
it.

Beside its definitions and laws, each module of `Codicil/Types/` lists what each rests
on, as records of type `Codicil.Stated`: the declarations a record covers, the places
in the sources it rests on, and the findings its statement depends on.
-/

namespace Codicil.Types

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-- The findings of the types, the relations and the merge. -/
inductive FindingId where
  | closestSupertype
  | boxedParamObjectType
  | vectorsInRule6
  | boxedParamAssignable
  | controlledPointers
  | boxedForm
  | mergeNotLeast
  | mergeNotComplete
  | referenceTypes
  | reducedItself
  | leastRelation
  | pointerElementAssignable
  | constraintVariable
  | unconstrainedBoxedParam
  | floatStackType
  | parameterCount
  | callingConvention
  | immediateBaseClass
  | explicitReceiver
  | voidResult
  | transientDomains
  | methodPointerLocations
  | builtinEnumeration
  | signatureDirections
  | delegateDirections
  | covariantReturnRule
  deriving DecidableEq, Repr

private def unused : Option String := some "No clause cites this finding yet. It is about \
  the merge of stack states, which no rule uses yet."

def FindingId.info : FindingId → Finding
  | .closestSupertype =>
    { number := 28
      kind := .silent
      about :=
        [ std .III [1, 8, 1, 3] "paragraph 2, rule 3"
        , std .I [8, 9, 9] "paragraph 1 (\"The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base\")"
        , std .I [8, 9, 11] "paragraph 1 (\"Object types form a single inheritance tree; interface types do not\")" ]
      summary := "Rule 3 of the merge reads \"Otherwise, if S and T are both object types, then \
        let V be the closest common supertype of S and T then U=V.\" The standard does not \
        define \"closest common supertype\": neither the order in which one type is closer \
        than another, nor what happens where no single closest one exists."
      workingChoice := "The first type on the chain of base classes of S that is also on the \
        chain of T: the nearest common base class (`Closest`, used by `Merge`). Object types \
        form a singly rooted tree, so among them it exists and is unique, and rule 3, which \
        presupposes one closest supertype, always has one. An interface is never the result. \
        The law that a successful merge gives a least upper bound then fails (finding F-034)."
      alternatives :=
        [ { reading := "Author 1's: a type to which both S and T are verifier-assignable-to and \
              which is verifier-assignable-to every other such type (`LeastClosest`, used by \
              `MergeLeast`); where there is none, the merge fails. The law of a least upper \
              bound then holds by this definition (`mergeLeast_isLUB`). It rejects merges the \
              working choice accepts (two classes extending B that both implement an interface \
              I that B does not), and it can give an interface where the working choice gives a \
              class, so that a later use of the merged value as that interface is accepted."
            effect := .rejectsMore }
        , { reading := "Any minimal common supertype, where there are several: the merge is then \
              not a function. Neither author takes it. It can give an interface or a class, \
              and so accepts some later uses and rejects others."
            effect := .rejectsMore } ]
      pending := unused }
  | .boxedParamObjectType =>
    { number := 29
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 3] "paragraph 2, rule 3 (\"if S and T are both object types\")"
        , std .I [8, 9] "the note after the list of explicit type definers (\"Array types, explicitly defined object types, and boxed types are object types\")"
        , std .I [8, 2, 4] "paragraph 1, sentence 4 (\"A boxed type is an object type and a boxed value is an object\")"
        , std .III [1, 8, 1, 1] "the paragraph \"In the verification semantics\" (\"This notion of boxed type is extended to generic parameters\")"
        , std .II [9, 11] "the paragraph after the first note (\"if none is specified, the CLI defaults to inheriting from System.Object\")" ]
      summary := "Is the boxed form of a generic parameter an object type for rule 3 of the \
        merge? The sentence that calls boxed types object types is a note, and §I.8.2.4 says \
        it of the boxed form of a value type. Of the supertypes of a boxed generic parameter \
        the relations name only its declared constraints (rule 8 of verifier-assignable-to); \
        whether the default of §II.9.11, System.Object, is one of them is finding F-041."
      workingChoice := "No (`ObjectType`): only the boxed forms of value types are object \
        types. The merge of a boxed generic parameter with a type it is not already related \
        to fails. The text gives no ground to choose between the readings. Under the working \
        choice of finding F-028 the other reading gives the same merges. Together with \
        either other reading of F-028 it accepts more, and this choice would then fall \
        under convention C-3: the reading that accepts less. The convention is not applied \
        while the two readings accept the same."
      alternatives :=
        [ { reading := "Author 1's: every boxed type is an object type, the boxed form of a \
              generic parameter included (`ObjectTypeWithBoxedParams`). Under author 1's \
              reading of finding F-028, a boxed X constrained to an interface I merges with a \
              class D that implements I, to I. Under the working choice of F-028 a boxed \
              generic parameter has no base class, so the merge fails either way. The reading \
              accepts more only together with author 1's reading of F-028 or with the \
              reading that takes any minimal common supertype, so its own effect is \
              recorded as not established."
            effect := .notEstablished } ]
      pending := unused }
  | .vectorsInRule6 =>
    { number := 30
      kind := .ambiguous
      about :=
        [ std .I [8, 7, 1] "rules 5 and 6"
        , std .I [8, 9, 1] "the paragraph after CLS Rule 16 (\"a vector is distinct from a single-dimensional array of the same element type that has a non-zero lower bound\")" ]
      summary := "Rule 6 of compatible-with reads \"T is an array with rank r and element type \
        V, and U is an array with the same rank r and element type W, and V is \
        array-element-compatible-with W.\" Does it relate vectors, which rule 5 already \
        covers, to general arrays of rank 1?"
      workingChoice := "No (`Rule6Shapes` under `Reading.working`): rule 6 relates general \
        arrays of the same rank. In a program that declares no general array as a base \
        type or an interface, a vector is then compatible-with no general array \
        (`vector_not_compatible_general`). Under the other reading rule 5 would say nothing \
        that rule 6 does not, and the standard treats a vector and a general array of rank 1 \
        as different types."
      alternatives :=
        [ { reading := "Author 2's (`Reading.vectorsInRule6`): rule 6 relates any two arrays of the same \
              rank. int32[] and a general array of rank 1 of int32 are each compatible-with the \
              other, and through rule 7 such a general array is compatible-with IList<int32>. \
              So the store of an int32[] to a slot whose type is the general array of rank 1 of \
              int32 is accepted, where the working choice rejects it."
            effect := .acceptsMore } ]
      ruling := some
        { number := 1
          date := "2026-12-20"
          chosen := 0
          basis := .text
          note := "The maintainer's words: \"Rule 6 does not cover vectors.\" A ruling on \
            the text does not end observation; a result that differs from it is recorded as a \
            divergence and does not by itself change the ruling." } }
  | .boxedParamAssignable =>
    { number := 31
      kind := .conflict
      about :=
        [ std .III [1, 8, 1, 1] "\"To accommodate generics\", the bullets on generic parameters and boxed generic parameters"
        , std .I [8, 7, 3] "paragraph 2 (\"A location type T is assignable-to a location type U if one of the following holds\")"
        , std .III [1, 8, 1, 2, 3] "rules 3, 8 and 9, and the note after them"
        , std .I [8, 7] "Informative text, \"transient types\""
        , std .III [3, 45] "Verifiability (\"produces a value of the null type (§III.1.8.1.2) that is assignable-to (§I.8.7.3)any other reference type\")"
        , std .II [9, 11] "paragraph 1 (\"assignable-to (§I.8.7.3) (when boxed) each of the declared constraints\")"
        , .augment "Static Interface Methods" "II.9.11, Constraints on Generic Parameters" .II [9, 11] ]
      summary := "§III.1.8.1.1 says \"boxed generic parameters: a boxed generic parameter is \
        assignable-to (§I.8.7.3)the constraint types declared on the generic parameter.\" Rule \
        8 of verifier-assignable-to says the same of verifier-assignable-to. Is it a rule of \
        assignable-to? Two more passages use assignable-to of a type that occurs only on the \
        stack: §III.3.45 says that the null type is assignable-to any other reference type, \
        which rule 9 of verifier-assignable-to says of verifier-assignable-to, and §II.9.11 \
        asks that a generic argument be assignable-to, when boxed, each declared constraint. \
        The sentence of §II.9.11 is about the generic arguments an instantiation supplies, \
        and is not confined to a boxed generic parameter; the augments document amends its \
        paragraph and keeps the word."
      workingChoice := "No: a boxed generic parameter is verifier-assignable-to each of its \
        constraints that is its own verification type, \
        by rule 8, and assignable-to only itself (`boxed_param_not_assignable`, proved for a \
        constraint that is its own verification type). §I.8.7.3 defines assignable-to on \
        location types, and a boxed type occurs only on the stack. If assignable-to already \
        held, rule 8 would add nothing to rule 3 of verifier-assignable-to; the same is true \
        of rule 9 and the sentence of §III.3.45 on the null type. Those two sentences are \
        read as saying in prose what rules 8 and 9 state, and the words of §II.9.11 as \
        meaning verifier-assignable-to, since a boxed type occurs only on the stack. The \
        bullet before it, \"a \
        generic parameter is only assignable-to (§I.8.7.3) itself\", restates a consequence \
        of §I.8.7.3 and adds no rule. Against this reading, three normative sentences name \
        assignable-to and its section. One qualification: rule 8 relates boxed X to the \
        constraint as it is declared, and verifier-assignable-to compares verification types. \
        So a constraint that is not its own verification type does not by itself make boxed \
        X verifier-assignable-to it under this choice. The other reading below gives a case \
        in which boxed X is not: a parameter whose only constraint is unsigned int32."
      alternatives :=
        [ { reading := "Author 2's: the sentence adds a rule to assignable-to (`BoxedConstraintRule`), \
              for a boxed generic parameter only; the rule does not add the null type to \
              assignable-to. Where every constraint of X is its own verification type, as a \
              class is, the reading adds no store. That is argued here, and not proved in the \
              library. Each pair the rule adds starts at boxed X, and verifier-assignable-to \
              already takes boxed X to its constraints, by rule 8. The rule for method \
              signatures does compare parameters and return types by assignable-to. But a \
              signature with a boxed generic parameter in it is none that a program can write, \
              since the boxed forms of generic parameters \"cannot be explicitly specified \
              using metadata signatures\" (§III.1.8.1.1), and none that ldftn pushes. Where a \
              constraint is not its own verification type, as with unsigned int32 or an \
              enumeration, the reading accepts more. Take X constrained to unsigned int32, and \
              a store of boxed X to a slot of type unsigned int32. The verification type of the \
              slot is int32. Under this reading boxed X is assignable-to unsigned int32, and \
              unsigned int32 is assignable-to int32 by rule 3 of §I.8.7.3; so boxed X is \
              assignable-to int32, and the store is accepted. Under the working choice rule 8 \
              takes boxed X to unsigned int32 only, which is the verification type of no slot, \
              and no other rule takes boxed X to another type; the store is rejected. Whether a \
              program may declare such a constraint is not settled. §II.9.11 says that a \
              generic parameter \"can be constrained by one or more types\", and a note there \
              says: \"There are no other restrictions on generic parameter constraints.\" But \
              what follows the note speaks only of inheriting from a base class and of \
              implementing interfaces."
            effect := .acceptsMore } ] }
  | .controlledPointers =>
    { number := 32
      kind := .ambiguous
      about :=
        [ std .I [8, 7] "Definitions, \"The verification type\", rule 2 (\"If T is a managed pointer type S&\")"
        , std .I [8, 7, 2] "rules 1 and 2 (\"managed pointer types\")"
        , std .III [1, 8, 1, 2, 2] "paragraph 1 (\"Unlike ordinary managed pointer types\")"
        , std .III [1, 8, 1, 2, 3] "rules 4 and 5, and the note after them" ]
      summary := "Do the rules of §I.8.7 for managed pointer types, rule 2 of the verification \
        type and the rules of §I.8.7.2, apply to a controlled-mutability managed pointer? \
        §III.1.8.1.2.2 sets these pointers apart from \"ordinary managed pointer types\", and \
        the note after §III.1.8.1.2.3 counts them among the types that occur only on the \
        stack."
      workingChoice := "No (`Reading.working`): a controlled-mutability pointer is its own \
        verification type, and for §I.8.7.2 it is not a managed pointer type, so compatible-with \
        on location types is reflexive on every type (`location_refl`). Only rules 4 and 5 of \
        verifier-assignable-to, which name these pointers, relate them to others."
      alternatives :=
        [ { reading := "Author 2's (`Reading.controlledAsOrdinary`): the element of a \
              controlled-mutability pointer is reduced as rule 2 says, and the pointer counts \
              as a managed pointer type for §I.8.7.2. A controlled pointer to unsigned int32 is \
              then assignable-to one to int32, and no rule relates a controlled pointer to \
              itself as a location type (`location_not_refl_controlledAsOrdinary`): author 2's \
              rule for two managed pointers is written for ordinary ones only. On these \
              examples verifier-assignable-to gives the same answers, by its rules 4 and 5; \
              that it does everywhere is not proved, since the rule for method signatures \
              compares parameters by assignable-to. For the loads and stores it changes \
              nothing. A judgment that it changes either relates two controlled-mutability \
              pointers or compares method signatures that have one in them, and no argument or \
              local variable has a type of either kind. That is argued, and not proved in the \
              library. It changes no verdict of the rules written so far for arithmetic, \
              comparison and conversion instructions; that too is argued. It does change the type \
              that an instruction pushes, where that is a controlled-mutability managed pointer to \
              an element type that is not its own verification type. Take an enumeration over \
              int32: the pointer pushed is to the enumeration under the working choice, and to \
              int32 here. An instruction that reaches a field through the pointer tells the two \
              apart. One that reaches the instance field of the enumeration is accepted under the \
              working choice and rejected here. One that reaches a field that the type int32 itself \
              declares is rejected under the working choice and accepted here. So the reading \
              rejects some code that the working choice accepts, and accepts some that it rejects. \
              The second case supposes a field of int32 that the code may reach. The sources name \
              none, and §III.1.8.1.2.2 says that the classes representing primitive types \"do not \
              expose mutators\". The field of the examples is an instance field of the type int32 \
              itself, which no valid declaration has: \"A struct shall have an acyclic finite \
              flattening graph\" (§II.13). So the second case shows what the rules do with such a \
              field, and not that a valid program has one. The effect recorded rests on the first \
              case. \
              The types pushed, and both cases for each kind of pointer, are checked on examples. \
              That no other rule written so far tells the two pointers apart is argued: what a \
              pointer points to is otherwise compared only in ways that treat a type and its \
              verification type alike."
            effect := .rejectsMore }
        , { reading := "The rules of §I.8.7 apply to both kinds of managed pointer, each kind kept \
              apart: the element is reduced as rule 2 says, and two controlled-mutability \
              pointers are compatible-with each other as location types when their verification \
              types are identical. A controlled pointer is then compatible-with itself, and \
              never with an ordinary pointer. Neither author took this reading, and the library \
              does not define it. For the loads and stores it changes nothing, for the reason \
              given under the first reading; that too is argued. The same holds of the rules \
              written so far for arithmetic, comparison and conversion instructions. It reduces the \
              element as the first reading does, and so changes the type that an instruction \
              pushes in the same way. For an element type that is not its own verification type, \
              such as an enumeration over int32, an instruction that reaches the instance field of \
              the enumeration through the pointer is accepted under the working choice and \
              rejected here, and one that reaches a field that the type int32 itself declares is \
              rejected under the working choice and accepted here. So this reading too rejects some \
              code that the working choice accepts, and accepts some that it rejects, with the same \
              reserve on the second case as under the first reading. That it pushes \
              the same pointer as the first reading is argued, since the library does not define it. \
              What each pointer reaches is checked on examples."
            effect := .rejectsMore } ] }
  | .boxedForm =>
    { number := 33
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 2, 3] "rules 6 and 7"
        , std .I [8, 2, 4] "paragraph 1, sentence 1 (\"For every value type, the CTS defines a corresponding reference type called the boxed type.\")"
        , std .III [4, 1] "Description (\"If typeTok is a reference type, the box instruction does returns val unchanged as obj.\")"
        , std .III [4, 1] "Verifiability, sentences 2-3, and the last sentence (\"The type operand typeTok shall not be a byref-like type.\")"
        , std .III [1, 8, 1, 1] "the paragraph \"In the verification semantics\""
        , std .I [8, 2, 4] "the list of boxable types, item 1 (\"A value type (including instantiations of generic value types) excluding typed references\")"
        , std .I [8, 6, 1, 3] "paragraph 4 (\"It shall not be boxed\")"
        , .augment "Ref Fields" "I.8.6.1.3" .I [8, 6, 1, 3]
        , std .I [8, 6, 1, 1] "paragraph 1, to which the augments document adds the paragraphs on the typed reference"
        , .augment "Ref Fields" "I.8.6.1.1" .I [8, 6, 1, 1]
        , .augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1] ]
      summary := "Rules 6 and 7 of verifier-assignable-to speak of \"boxed V\". What is the boxed \
        form of a type that is neither a value type nor a generic parameter, such as a class \
        C, and what is it verifier-assignable-to? §III.2.1 speaks of \"a boxed thisType\" where \
        thisType may be a reference type. And has a typed reference, which is a value type, a \
        boxed form? §I.8.2.4 defines a boxed type \"For every value type\", but excludes typed \
        references from the boxable types, and §I.8.6.1.3 says of the typed reference type \
        that \"It shall not be boxed\", words the augments document keeps where it moves \
        the sentence."
      workingChoice := "The boxed form is defined for value types other than a typed reference, \
        and for generic parameters, only \
        (`HasBoxedForm`, `BoxableValue`), and the relations say nothing of any other: rules 6 \
        and 7 apply only \
        when the boxed content is a value type that can be boxed, and boxed C has no base class \
        and no \
        interfaces. A typed reference has no boxed form (`typedref_no_boxed_form`). The text: §I.8.2.4 defines the boxed type \"For every value type\"; \
        §III.1.8.1.1 extends the notion to generic parameters and to nothing else; and of \
        box, §III.4.1 says \"When typeTok represents a non-nullable value type or a generic \
        parameter, the resulting type is “boxed” typeTok; when typeTok is Nullable<T>, the \
        resulting type is “boxed” T.\" and, of a reference type, \"the resulting type is \
        typeTok.\""
      alternatives :=
        [ { reading := "Author 1's: rule 6 takes the base class of whatever V is, so boxed C, for a \
              class C extending B, is verifier-assignable-to B. This differs from the ruled reading \
              only for a value whose type is the boxed form of a class, or of another type that has \
              none by the ruling. No instruction produces such a value, so no valid program supplies \
              one. On such a value the reading adds relations and removes none. That is argued, and \
              not proved in the library. Whether a rule forms \"a boxed thisType\" for a reference \
              type is the question of finding F-013."
            effect := .acceptsMore }
        , { reading := "Author 2's: every boxed type other than a boxed enumeration or generic parameter \
              has System.ValueType as its base, so rule 6 gives System.ValueType for boxed C, \
              whatever class C extends. What is said of the first reading holds of this one: \
              it differs from the ruled reading only for such a value, no valid program supplies \
              one, and it adds relations and removes none (argued). The question of finding F-013 is \
              apart here too."
            effect := .acceptsMore }
        , { reading := "A typed reference has a boxed form like any other value type, with the base \
              System.ValueType, as \"For every value type\" in §I.8.2.4 says when read alone. \
              The definitions were written so before the ruling. Where a rule asks whether a type \
              has a boxed form, a typed reference then meets the condition, and under the ruled \
              reading it does not. The sources have a sentence of their own on byref-like types and \
              box, which this reading leaves as it is: the augments document \
              says that typed references \"are byref-like types\" (§I.8.2.1.1), and §III.4.1 says \
              that \"The type operand typeTok shall not be a byref-like type.\" That is argued, and \
              not proved in the library."
            effect := .acceptsMore } ]
      ruling := some
        { number := 2
          date := "2026-12-20"
          chosen := 0
          basis := .text
          note := "The maintainer's words: \"A reference type has no boxed form; boxing it \
            gives the type itself (§III.4.1).\" The ruling also asked that a typed reference \
            have no boxed form if §I.8.2.4 excludes typed references from the boxable types. \
            It does, and the definitions were changed (`BoxableValue`)." } }
  | .mergeNotLeast =>
    { number := 34
      kind := .failedLaw
      about :=
        [ std .III [1, 8, 1, 3] "paragraph 2, rule 3"
        , std .III [1, 8, 1, 2, 3] "rules 1-9" ]
      summary := "Is a successful merge a least upper bound, under verifier-assignable-to, of \
        the two types, and slot by slot of the two stack states? Under the working choice of \
        finding F-028 it is not. Classes Left and Right extend System.Object and both \
        implement an interface Shared; they merge to System.Object, and Shared is an upper \
        bound that System.Object is not verifier-assignable-to (`Siblings.typeCounterexample`, \
        and `Siblings.stackCounterexample` for stacks of one slot). The passage responsible is \
        rule 3 of §III.1.8.1.3, read as finding F-028's working choice reads it."
      workingChoice := "The merge is defined as the working choice of finding F-028 reads the \
        text, and the law is recorded as failing. Where rule 1 or rule 2 applies the result is \
        a least upper bound (`comparable_least`)."
      alternatives :=
        [ { reading := "Under author 1's reading of finding F-028 the law holds, for types and \
              for stacks (`mergeLeast_isLUB`, `stackMergeLeast_isLUB`): Left and Right merge to \
              Shared (`Siblings.mergedLeast`). The effect is that of finding F-028's first other \
              reading."
            effect := .rejectsMore } ]
      pending := unused }
  | .mergeNotComplete =>
    { number := 35
      kind := .failedLaw
      about :=
        [ std .III [1, 8, 1, 3] "paragraph 2, rules 3 and 4"
        , std .III [1, 8, 1, 2, 3] "rules 1-9" ]
      summary := "Do two types that have a least upper bound under verifier-assignable-to \
        always merge? No, under either reading of finding F-028. Interfaces I1 and I2 both \
        require I0; I0 is their least upper bound, but neither is verifier-assignable-to the \
        other and interfaces are not object types, so rule 4 makes the merge fail \
        (`Interfaces.not_complete`, `merge_not_complete`). The passage responsible is rule 3 \
        of §III.1.8.1.3, which applies to object types only."
      workingChoice := "The merge is defined as the text states it, and the law is recorded as \
        failing."
      alternatives :=
        [ { reading := "Interface types count as object types in rule 3: under author 1's \
              reading of finding F-028 the counterexample then merges, to I0."
            effect := .acceptsMore } ]
      pending := unused }
  | .referenceTypes =>
    { number := 36
      kind := .conflict
      about :=
        [ std .I [8, 7] "Definitions, \"A type T is a reference type if and only if\", rules 1-2"
        , std .I [8, 2, 1] "the list item \"Reference types\""
        , std .I [8, 9, 2] "paragraph 2, sentence 1 (\"While pointer types are reference types\")"
        , std .I [8, 2, 4] "paragraph 1, sentence 4"
        , std .III [1, 8, 1, 2, 3] "rule 9" ]
      summary := "§I.8.7 says that a type is a reference type \"if and only if\" it is a \
        possibly-instantiated object, delegate or interface, or an array type. §I.8.2.1 and \
        §I.8.9.2 count pointer types as reference types, and §I.8.2.4 makes boxed types object \
        types. Which set is meant in rules 3 and 4 of compatible-with and rule 9 of \
        verifier-assignable-to, where the null type may go? Both authors raised this and \
        answered alike."
      workingChoice := "The definition of §I.8.7 (`Reference`): named classes, delegates and \
        interfaces, and arrays. Pointer types, boxed types, generic parameters and the null \
        type are not reference types."
      alternatives :=
        [ { reading := "Pointer types and boxed types are reference types too. Rule 9 then makes the \
              null type verifier-assignable-to those of them that are their own verification \
              type, such as a boxed type or a managed pointer to a class. Under the working \
              choice of finding F-011 the verification type of an unmanaged pointer type is \
              native int, which no reading counts as a reference type. The null type pushed by \
              ldnull may then be stored to a slot of type C&, for a class C, which the working \
              choice rejects. The reading changes no verdict of the rules written so far for \
              arithmetic, comparison and conversion instructions. That is argued, and not proved \
              in the library."
            effect := .acceptsMore } ] }
  | .reducedItself =>
    { number := 37
      kind := .conflict
      about :=
        [ std .I [8, 7] "Definitions, \"The reduced type of a type T\", rule 2"
        , std .I [8, 7] "Informative text, \"reduced types\" (\"The reduced types are a subset of the underlying types\")"
        , std .I [8, 5, 2] "the paragraph on enums (\"Instances of an enum, however, shall be assignable-to the underlying type, and vice versa\")"
        , std .II [14, 3] "paragraph 1, and the paragraph on binding (\"an unboxed enum freely interconverts with its underlying type\")" ]
      summary := "Rule 2 of the reduced type reads \"Otherwise, the reduced type is itself.\" \
        For an enumeration over bool or char, taken as T itself, the enumeration is its own \
        reduced, verification and intermediate type, and is not assignable-to its underlying \
        type, against §I.8.5.2; and the reduced types would not be a subset of the underlying \
        types. Both authors raised this and answered alike."
      workingChoice := "\"Itself\" is the underlying type of T (`Reduced`): an enumeration over \
        bool or char reduces to bool or char, and its verification type is int8 or int16."
      alternatives :=
        [ { reading := "\"Itself\" is T: such an enumeration is its own reduced, verification and \
              intermediate type, and is not assignable-to bool, char or int32. Take a slot of a \
              type E, an enumeration over bool. The store of an int32 to it is then rejected, \
              where the working choice accepts it. ldarg of the slot pushes E, where the \
              working choice pushes int32, and ldarga and ldloca push E&, where it pushes \
              int8&. No verdict of the rules written so far for arithmetic, comparison and \
              conversion instructions changes under this reading. That is argued, and not proved \
              in the library."
            effect := .rejectsMore } ] }
  | .leastRelation =>
    { number := 38
      kind := .ambiguous
      about :=
        [ std .I [8, 7, 1] "paragraph 1 (\"Formally, the compatible-with relation is the smallest relation that is closed under the following rules\")"
        , std .I [8, 7, 3] "paragraph 2 (\"if one of the following holds\")"
        , std .III [1, 8, 1, 2, 3] "paragraph 2 (\"if and only if\")" ]
      summary := "Only compatible-with is said to be the smallest relation closed under its \
        rules. Assignable-to is introduced with \"if\", and verifier-assignable-to with \"if and \
        only if\" over rules that refer to the relation itself. Is each the least relation \
        closed under its rules? Both authors raised this and answered alike."
      workingChoice := "Yes: each relation is the least closed under its rules, an inductive \
        definition (`Holds`), with finite derivations."
      alternatives :=
        [ { reading := "A larger relation that satisfies the rules is allowed, so that pairs no finite \
              use of the rules relates may be related. For example, a value of one class could \
              be stored to a slot of an unrelated class: with T for V, rule 2 of \
              verifier-assignable-to gives a pair from the pair itself. The reading does not \
              say which pairs a larger relation has."
            effect := .acceptsMore } ] }
  | .pointerElementAssignable =>
    { number := 39
      kind := .silent
      about :=
        [ std .III [1, 8, 1, 2, 3] "rules 4 and 5"
        , std .I [8, 7, 2] "paragraph 3 (pointer-element-compatible-with)" ]
      summary := "Rules 4 and 5 of verifier-assignable-to use \"V is \
        pointer-element-assignable-to W\", which no passage defines. Both authors raised this \
        and answered alike."
      workingChoice := "V& is pointer-element-compatible-with W& (§I.8.7.2): the two ordinary \
        managed pointers have the same verification type."
      alternatives :=
        [ { reading := "V is assignable-to W: a pointer to int32 could then flow to a \
              controlled-mutability pointer to native int."
            effect := .acceptsMore }
        , { reading := "V is verifier-assignable-to W: a controlled-mutability pointer to a class \
              is then verifier-assignable-to one to its base class."
            effect := .acceptsMore }
        , { reading := "Rules 4 and 5 are unusable, the term being undefined; the merge of the \
              last paragraph of §III.1.8.1.3 still holds by its own sentence."
            effect := .rejectsMore } ]
      pending := some "No clause cites this finding. Rules 4 and 5 lead only to a controlled-mutability \
        pointer, and such a pointer is verifier-assignable-to nothing but such pointers. No \
        argument or local variable has such a type (the note after the rules of \
        §III.1.8.1.2.3), so no store depends on how the two rules are read. The same argument \
        serves for the other rules written so far. How the two rules are read matters only where \
        a value is compared with a type that is itself a controlled-mutability pointer. The \
        type that a value is compared with is that of a location, or is one that a signature, a \
        token or a declaration gives or that the standard names. None of these is a \
        controlled-mutability pointer. That holds for the arithmetic, \
        comparison and conversion instructions, for the instructions on objects, fields, arrays \
        and addresses, for the branches and the other transfers of control, and for the calls. \
        It is argued, and not proved in the library. The effects given are those on the \
        relation." }
  | .constraintVariable =>
    { number := 40
      kind := .ambiguous
      about := [ std .III [1, 8, 1, 2, 3] "rule 8" ]
      summary := "Rule 8 of verifier-assignable-to reads \"T is boxed X for a generic parameter \
        X and V is a generic constraint declared on parameter X.\" V is bound nowhere, and U \
        does not occur. Both authors raised this and answered alike."
      workingChoice := "V is read as U: rule 8 relates boxed X to each type constraint declared \
        on X. Boxed X is then verifier-assignable-to each declared constraint that is its own \
        verification type, as a class or an interface is; finding F-031 has the other case."
      alternatives :=
        [ { reading := "As written: the rule holds for every U as soon as X has a declared constraint. A \
              value of type boxed X, for X constrained to a class C, may then be stored to a \
              slot of a class unrelated to C."
            effect := .acceptsMore } ] }
  | .unconstrainedBoxedParam =>
    { number := 41
      kind := .silent
      about :=
        [ std .III [1, 8, 1, 2, 3] "rules 6-8"
        , std .I [8, 7] "Definitions, the note after \"The direct base class\" rule 4 (\"generic parameters have no direct base class\")"
        , std .II [9, 11] "paragraph 1 (type constraints and special constraints)"
        , std .II [9, 11] "the paragraph after the first note (\"to inherit from at most one base class (if none is specified, the CLI defaults to inheriting from System.Object)\")" ]
      summary := "A generic parameter has no direct base class and no directly implemented \
        interfaces, so boxed X is verifier-assignable-to only what rule 8 names, the \
        constraints \"declared on\" X. Is boxed X verifier-assignable-to System.Object when \
        no constraint says so, or to System.ValueType under a value-type special constraint? \
        §II.9.11 says that where no base class is specified as a constraint \"the CLI \
        defaults to inheriting from System.Object\"; it does not say that this default is a \
        declared constraint. Both authors raised the question and answered alike; neither \
        cited that sentence."
      workingChoice := "No: besides itself, boxed X is verifier-assignable-to those of its \
        declared type constraints that are their own verification types, as a class or an \
        interface is, \
        and to what they are verifier-assignable-to, only. The special constraints name no \
        target, and the default of §II.9.11 is not read as a declared constraint. What a \
        program gives as the constraints of a parameter is input (`Program.constraints`). \
        Finding F-031 says what rule 8 gives for a constraint that is not its own \
        verification type."
      alternatives :=
        [ { reading := "Boxed X is always verifier-assignable-to System.Object, as the default of \
              §II.9.11 suggests, and to System.ValueType under a value-type constraint. A value \
              of type boxed X, for X with no constraint, may then be stored to a slot of type \
              System.Object."
            effect := .acceptsMore } ] }
  | .floatStackType =>
    { number := 42
      kind := .conflict
      about :=
        [ std .I [8, 7] "Definitions, \"The intermediate type of a type T\", rule 2"
        , std .III [1, 8, 1, 2, 1] "the informative table, column \"Verification Type (in stack state)\", rows float32 and float64"
        , std .III [1, 8, 1, 2, 1] "paragraph 1, sentence 3 (\"verification treats floating-point numbers on the stack as 64-bit quantities regardless of the actual representation\")"
        , std .I [8, 7] "Definitions, the note after \"The intermediate type of a type T\" (\"differing only for floating-point types\")" ]
      summary := "The intermediate type of float32 and float64 is F (§I.8.7); the informative \
        table of §III.1.8.1.2.1 gives float64 for both in the stack state, and the normative \
        paragraph before it says that verification treats floating-point numbers on the stack \
        \"as 64-bit quantities regardless of the actual representation\". The note after the \
        definition says that the two differ \"only for floating-point types\", so the standard \
        knows of the difference. Both authors raised this and answered alike."
      workingChoice := "F, by the numbered definition of §I.8.7: the Verifiability paragraphs \
        of the instructions that load an argument or a local (§III.3.38, §III.3.43) track the \
        intermediate type. The sentence of §III.1.8.1.2.1 is read as saying that verification \
        does not tell float32 from float64 on the stack, which F gives too; the table is \
        informative."
      alternatives :=
        [ { reading := "float64 is the stack type of both. Both readings map float32 and float64 to one \
              stack type, so the relations relate the same pairs; only the name of the type \
              pushed differs. For the loads and stores this has been worked out: ldarg of a \
              float32 or a float64 argument pushes float64 and not F, and no verdict changes. \
              No verdict of the rules written so far for arithmetic, comparison and conversion \
              instructions changes under this reading: only the name of the floating-point type \
              that is pushed differs. The same holds for the instructions on objects, fields, \
              arrays and addresses, for the branches and the other transfers of control, and for \
              the calls, on every input that a valid program can supply. That is argued, and not \
              proved in the library."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. Its other reading changes the name of the type that \
        ldarg pushes for a floating-point argument, and no verdict of a load or a store. Nor \
        does it change a verdict of the rules written so far for arithmetic, comparison and \
        conversion instructions, where again only the name of the floating-point type that is \
        pushed differs; that is argued. F and \
        float64 have the same intermediate type, so each is assignable-to the other by rule 3 \
        of §I.8.7.3, and by transitivity the two are verifier-assignable-to the same types. They \
        are also one type among those that the CLI tracks (§III.1.5). That serves for the \
        branches and the other transfers of control and for the calls. It serves for the \
        instructions on objects, fields, arrays and addresses as well, with one addition. \
        Compatible-with and array-element-compatible-with do tell the two names apart: float64 \
        is related to itself, and F is not related to float64. The two readings then differ on \
        whether a floating-point value on the stack is related to float64 by one of these. Where \
        a condition asks that, the code is invalid under both readings, for another reason, so no \
        valid program supplies the input. What a pointer points to and what a signature or a \
        token names keep their own types under both readings. All this is argued, and not proved \
        in the library." }
  | .parameterCount =>
    { number := 43
      kind := .silent
      about :=
        [ std .I [8, 7, 1] "method-signature compatible-with, rule 3"
        , std .II [14, 6, 1] "delegate-assignable-to, rule 2 (\"T and D have the same number of parameters\")" ]
      summary := "Rule 3 of method-signature compatible-with relates \"each parameter type of P \
        of T, and corresponding type Q of U\". It does not say that the two signatures have \
        the same number of parameters, or of generic parameters. Both authors raised this and \
        answered alike on the parameters."
      workingChoice := "The two have the same number of parameters (each is paired with one of \
        the other to the end of both lists), and, as author 2 records it, the same number of \
        generic parameters."
      alternatives :=
        [ { reading := "Only the parameters that have a counterpart are compared, or the numbers of \
              generic parameters are not compared. The address of a static method void M(int32, \
              int32), pushed by ldftn, may then be stored to a slot of type method void \
              *(int32)."
            effect := .acceptsMore } ] }
  | .callingConvention =>
    { number := 44
      kind := .ambiguous
      about :=
        [ std .I [8, 7] "\"For the purpose of type compatibility\", item iv"
        , .augment "Function Pointer Type Identity" "I.8.7 Assignment compatibility" .I [8, 7]
        , std .I [8, 7, 1] "method-signature compatible-with, rule 2"
        , std .II [14, 5] "the syntax of a method pointer type"
        , std .II [15, 3] "the list of calling conventions, the unmanaged ones among them"
        , std .II [23, 2, 12] "the two forms of Type that begin with FNPTR"
        , std .II [23, 2, 1] "the calling conventions of a MethodDefSig (\"DEFAULT, VARARG, or GENERIC\")"
        , std .II [23, 2, 2] "paragraph 1 (\"the syntax diagram for a MethodRefSig is identical with that for a MethodDefSig\")"
        , std .II [23, 2, 3] "paragraph 1 (\"its calling convention can specify an unmanaged target\")" ]
      summary := "The augments document changes item iv of §I.8.7 so that only whether a \
        calling convention is managed or unmanaged is part of a function pointer type: \"For \
        the purposes of type identity, the only important bit is whether the calling \
        convention is managed or unmanaged.\" Rule 2 of method-signature compatible-with still \
        says that the calling conventions \"shall match exactly\". What else of a convention \
        is compared? Both authors raised this. Which unmanaged convention is compared \
        matters only if a method pointer type can carry one, and on that two parts of the \
        standard disagree. The assembly syntax admits it: a method pointer type is written \
        with a calling convention (§II.14.5), and §II.15.3 lists unmanaged ones. The \
        signature encoding gives a method pointer type as FNPTR followed by a MethodDefSig or \
        a MethodRefSig (§II.23.2.12), whose calling conventions are \"DEFAULT, VARARG, or \
        GENERIC\" (§II.23.2.1, §II.23.2.2); the unmanaged conventions appear in §II.23.2.3, \
        for a StandAloneMethodSig. So the reading that compares the whole convention differs \
        from the working choice only for types that the signature encoding, as printed, has \
        no form for. The library takes types as given and reads no signature, so the \
        disagreement is recorded here and not as a finding of its own."
      workingChoice := "Author 2's record (`ConventionKey`): whether the convention is \
        managed, the number of generic parameters and where a variable argument list starts \
        are compared; which unmanaged convention is not."
      alternatives :=
        [ { reading := "Author 1's: only whether the convention is managed is part of the type, so two \
              signatures that differ in a variable argument list can be compatible. The address \
              of a static vararg method void M(int32), pushed by ldftn, may then be stored to a \
              slot of type method void *(int32), which the working choice rejects."
            effect := .acceptsMore }
        , { reading := "The whole convention is compared, unmanaged variants included, as rule 2 says. \
              If a method pointer type can carry an unmanaged convention (see the summary), a \
              value of type method unmanaged cdecl void *() may then not be stored to a slot of \
              type method unmanaged stdcall void *(), which the working choice accepts."
            effect := .rejectsMore } ] }
  | .immediateBaseClass =>
    { number := 45
      kind := .conflict
      about :=
        [ std .III [1, 8, 1, 2, 3] "rule 6"
        , std .I [8, 7] "Definitions, \"The direct base class of a type T\", rule 3 and the note after rule 4"
        , std .I [8, 9, 10] "paragraph 1"
        , std .I [8, 9, 7] "items 2 and 3" ]
      summary := "Rule 6 of verifier-assignable-to reads \"T is boxed V and U is the immediate \
        base class of V.\" \"Immediate base class\" is not defined. By rule 3 of the direct \
        base class a value type has the base it is declared to extend, but the note after \
        rule 4 says that \"the unboxed form of a value type\" has none, and §I.8.9.10 says \
        that \"In their unboxed form value types do not inherit from any type\"."
      workingChoice := "Author 2's (`directBase`): an unboxed value type has no direct base \
        class, as the note says, and the immediate base class in rule 6 is the base of the \
        boxed type, System.Enum for an enumeration and System.ValueType otherwise \
        (§I.8.9.10)."
      alternatives :=
        [ { reading := "Author 1's: the direct base class by rule 3, what the value type is declared to \
              extend. For a declaration that §I.8.9.10 allows, the two give the same base \
              class. They differ for a value type declared to extend some other type. No valid \
              program has such a declaration: \"Boxed value types shall inherit directly from \
              System.ValueType unless they are enumerations\". Take a value type V declared to \
              extend a class B whose own base class is System.Object. This reading accepts the \
              store of a boxed V to a slot of type B, which the working choice rejects, and \
              rejects its store to a slot of type System.ValueType, which the working choice \
              accepts. The effect recorded is what the reading does with such a declaration; on \
              a valid program it changes nothing."
            effect := .rejectsMore }
        , { reading := "The note read alone: an unboxed value type has no base class, so rule 6 never \
              applies to a boxed value type. The value that box int32 pushes may then not be \
              stored to a slot of type System.ValueType, where the working choice accepts the \
              store."
            effect := .rejectsMore } ] }
  | .explicitReceiver =>
    { number := 46
      kind := .ambiguous
      about :=
        [ std .I [8, 7, 1] "method-signature compatible-with, rule 1 and the note to it"
        , std .II [22, 26] "rules 31-32 (EXPLICITTHIS)" ]
      summary := "The note to rule 1 of method-signature compatible-with says that variables \
        whose signatures have HASTHIS with EXPLICITTHIS \"cannot be used in verified code and \
        are unsupported by method-signature compatible-with\". Author 2 raised this; author 1 \
        does not represent the case."
      workingChoice := "Author 2's: a signature whose `this` is an explicit variable, or not \
        known, is method-signature compatible-with nothing (`Receiver`)."
      alternatives :=
        [ { reading := "Rule 1 alone: such a signature carries the type of this and is compared like any \
              other. The address of an instance method void M() of a class C, pushed by ldftn, \
              may then be stored to a slot of type method instance explicit void *(class C)."
            effect := .acceptsMore } ] }
  | .voidResult =>
    { number := 47
      kind := .ambiguous
      about :=
        [ std .I [8, 7, 1] "method-signature compatible-with, rule 4"
        , std .I [8, 7] "paragraph 1 (\"No location or value shall have type System.Void.\")" ]
      summary := "Rule 4 of method-signature compatible-with compares the return types by \
        assignable-to, which is defined on location types; no location has type void. How \
        are two methods that return nothing compared? Author 2 raised this; author 1 takes the \
        same side."
      workingChoice := "`void` marks a missing result, and it is related to itself by rule 1 \
        of assignable-to and to nothing else."
      alternatives :=
        [ { reading := "Rule 4 needs location types: two signatures that return nothing are not \
              method-signature compatible-with each other. The address of a static method void \
              M(int32) may then not be stored to a slot of type method void *(unsigned int32), \
              where the working choice accepts the store. Two identical signatures are still \
              related, by identity."
            effect := .rejectsMore } ] }
  | .transientDomains =>
    { number := 48
      kind := .silent
      about :=
        [ std .I [8, 7, 1] "paragraph 1 (\"A signature type T\")"
        , std .I [8, 7, 3] "paragraph 2 (\"A location type T\")"
        , std .I [8, 7] "Informative text, \"transient types\""
        , std .III [1, 8, 1, 2, 3] "rules 2 and 3" ]
      summary := "Compatible-with is defined on signature types and assignable-to on location \
        types, yet rule 3 of verifier-assignable-to applies assignable-to to verification \
        types, which include the transient types, and its rule 2 lets V range over all types. \
        Are the relations of §I.8.7 defined on transient types? Author 1 raised this; author 2 \
        takes the same side."
      workingChoice := "The relations are defined on every type of the model, transient types \
        included; their rules relate a transient type to another only through rules 4 to 9 of \
        verifier-assignable-to."
      alternatives :=
        [ { reading := "Compatible-with and assignable-to do not hold of transient types at all. Rule 1 \
              of verifier-assignable-to still gives identity. For the loads and stores the \
              reading changes nothing. The relations of §I.8.7 relate a transient type to \
              itself only, and rule 1 restores that. The other judgments lost compare method \
              signatures with a transient type in them, and no argument or local variable has \
              such a type. The reading also changes nothing for the arithmetic, comparison and \
              conversion instructions, for the instructions on objects, fields, arrays and \
              addresses, for the branches and the other transfers of control, and for the calls. \
              The `pending` text gives the reason. That is argued, and not proved in the library."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. Its other reading removes from the relations of §I.8.7 \
        only that a transient type is related to itself, which rule 1 of verifier-assignable-to \
        restores, and judgments on method signatures with a transient type in them, which no \
        argument or local variable can have. So no store depends on the reading. For the \
        arithmetic, comparison and conversion instructions, for the instructions on objects, \
        fields, arrays and addresses, for the branches and the other transfers of control, and \
        for the calls, there are three cases. First, a comparison by verifier-assignable-to: rule \
        1 restores what is lost, as for a store. Second, a comparison by a relation of §I.8.7 \
        itself. The type compared with is there one that a location, a signature or a token \
        has, which is never transient. A transient type is related to no such type under either \
        reading. A result type may be void, which no location has. But void is not one of the \
        transient types, which §I.8.7 lists as boxed types, controlled-mutability managed pointer \
        types and the null type. How void is compared is finding F-047. Third, the signature of a \
        method pointer on the stack. It can carry a boxed type as the type of this (§I.8.6.1.5). \
        The signature it is compared with is one that a program writes, and has no transient type \
        in it. So the two are not related, under either reading. This is argued, and not proved in \
        the library." }
  | .methodPointerLocations =>
    { number := 49
      kind := .ambiguous
      about :=
        [ std .I [8, 7] "Informative text, \"storage types\" and \"transient types\""
        , std .I [8, 7, 1] "rule 9"
        , std .III [1, 8, 1, 2, 1] "the informative table, row \"Method pointer\""
        , std .II [14, 5] "paragraph 2, sentence 1 (\"a method whose signature is method-signature-compatible-with (§I.8.7.1) the type of the method pointer\")" ]
      summary := "The informative text says that method signatures are not storage types. How \
        does a method pointer take part in compatible-with on location types and \
        assignable-to? §II.14.5 says that a variable of method pointer type holds the address \
        of a method whose signature is method-signature-compatible-with the type of the \
        pointer, which speaks for the working choice. Author 2 raised this; author 1 takes the \
        same side."
      workingChoice := "A method signature types a method pointer, and rule 9 of \
        compatible-with applies to it through rule 1 of §I.8.7.2."
      alternatives :=
        [ { reading := "Method pointers are compared by identity alone as locations, so two compatible \
              but different signatures are not assignable-to each other. The address of a \
              static method void M(int32) may then not be stored to a slot of type method void \
              *(unsigned int32), where the working choice accepts the store."
            effect := .rejectsMore } ] }
  | .builtinEnumeration =>
    { number := 50
      kind := .silent
      about :=
        [ std .I [8, 7] "Definitions, \"The underlying type of a type T\", rule 1"
        , std .I [8, 2, 2] "Table I.1"
        , std .II [14, 3] "paragraph 1" ]
      summary := "The built-in value types of Table I.1 are types of the class library. The \
        texts do not say outright that none of them is an enumeration type. Author 1 raised \
        this; author 2 takes the same side."
      workingChoice := "No built-in type is an enumeration; only a declared type is."
      alternatives :=
        [ { reading := "A built-in type is an enumeration where its declaration in the library says so. \
              No admitted text declares one so. On the admitted texts it therefore changes no \
              load or store, and nothing for the arithmetic, comparison and conversion \
              instructions, for the instructions on objects, fields, arrays and addresses, for \
              the branches and the other transfers of control, or for the calls. That is argued, \
              and not proved in the library."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. Its other reading has an effect only if a declaration of \
        the class library makes a built-in type an enumeration. No admitted text has such a \
        declaration, so no input on which a load or a store would differ is known. The argument \
        does not depend on the instruction. By §II.14.3 a type is an enum \"if and only if it has \
        an immediate base type of System.Enum\", and no admitted text gives a built-in type that \
        base. The declaration would be one of the class library, and not of the program that is \
        verified. So the two readings agree on every declaration that the texts give, for the \
        arithmetic, comparison and conversion instructions, for the instructions on objects, \
        fields, arrays and addresses, for the branches and the other transfers of control, and \
        for the calls. That is argued, and not proved in the library." }
  | .signatureDirections =>
    { number := 51
      kind := .conflict
      about :=
        [ std .I [8, 7, 1] "method-signature compatible-with, rules 3 and 4"
        , std .II [14, 5] "paragraph 1, sentence 1 (\"Variables of type method pointer shall store the address of the entry point to a method whose signature is method-signature-compatible-with (§I.8.7.1) the type of the method pointer.\")"
        , std .III [3, 20] "Description (\"The arguments are passed as though by implicit starg (§III.3.61) instructions\"), Correctness (\"all other items must be identical in the two signatures\"), and Verifiability, item (c) and the last note (\"verification requires correctness\")"
        , std .III [1, 6] "paragraph 1 (\"the implicit assignment of argument values on the stack to the parameters of the called method\")"
        , std .I [12, 1, 2] "the rules on calling a method and on returning from one, and the last sentence"
        , std .I [12, 1, 3] "the paragraph on storage locations (\"represented using an internal floating-point type\")"
        , std .I [8, 7, 3] "rules 3 and 4, and the note after rule 5"
        , std .III [3, 57] "Verifiability, the note (\"as the operation is stack-to-stack no representation changes occur\")" ]
      summary := "§II.14.5 says that a variable of method pointer type holds the address of a \
        method \"whose signature is method-signature-compatible-with (§I.8.7.1) the type of the \
        method pointer\", so in the rules of §I.8.7.1 T is the method's signature and U the \
        pointer type. Rule 3 then asks that each parameter type of the method be assignable-to \
        the corresponding parameter type of the pointer type, and rule 4 that the return type \
        of the pointer type be assignable-to the return type of the method. As printed, a \
        method that takes a string and returns an object is method-signature compatible-with a \
        pointer type that takes an object and returns a string. Both directions are the reverse \
        of what a call through the pointer needs. The Verifiability paragraph of calli checks \
        the arguments against \"ftn’s tracked method signature\", which is the pointer type, \
        and tracks the result at that signature's return type. A calli checked against the \
        pointer type alone would therefore pass the method an object where its signature asks \
        for a string, and the caller would expect a string where the method returns an object. \
        The Correctness paragraph of calli asks for something else again: the method's \
        signature is to be method-signature compatible-with the signature given at the call \
        site, and, apart from the HASTHIS and EXPLICITTHIS flags, \"all other items must be \
        identical in the two signatures\". A note to the Verifiability paragraph adds that \
        \"verification requires correctness\". Taken at its word, the Correctness paragraph \
        makes a call through such a pointer incorrect unless the two signatures are identical, \
        whatever §I.8.7.1 relates. The conflict is left open. A second question is in the \
        same rules. They use assignable-to, which relates types of different nominal widths: \
        int32 and native int by its rule 4, and by its rule 3 float32 and float64, and the \
        integers of 8, 16 and 32 bits with one another. Whether that matters depends on \
        whether something converts the value to the type the method itself declares. The \
        standard describes conversions at a call. A call assigns the arguments \"to the \
        parameters of the called method\" as an implicit starg (§III.1.6); it \"truncates just \
        as any other store would when the argument is larger than the parameter\", and a \
        returned value is truncated to the return type of the method and extended again when \
        it is loaded (§I.12.1.2); floating-point arguments and return values are held in an \
        internal representation (§I.12.1.3). But §I.12.1.2 also says that the CLI does not \
        specify \"whether truncation of short integer arguments occurs at the call site or in \
        the target method\", and a call site that reaches a method through a pointer has the \
        pointer type's signature, not the method's. Of ret the standard notes that \"no \
        representation changes occur\". So where a conversion to the method's own types is \
        made, a difference of width does only what §I.8.7.3 says of any assignment by these \
        rules, which \"may change the representation and meaning of the assigned value\". \
        Where none is made, the method is given, or returns, a value converted for another \
        type than its own signature declares, and that is so whichever way rules 3 and 4 \
        point. Compatible-with relates value types by identity alone and does not raise the \
        second question."
      workingChoice := "As printed (the rule `signature` of `Holds`): each parameter type of T \
        is assignable-to the corresponding one of U, and the return type of U is assignable-to \
        that of T. The maintainer asked for this finding; the rule stays as printed until it \
        is ruled on."
      alternatives :=
        [ { reading := "The directions are the reverse of those printed: each parameter type of the \
              pointer type is assignable-to the method's, and the method's return type is \
              assignable-to the pointer type's. That is what a call through the pointer needs \
              where the types are reference types. It relates other pairs of signatures than \
              the working choice does: it accepts some that the working choice rejects and \
              rejects some that it accepts. It keeps the question of width, since rules 3 and 4 \
              of assignable-to hold in both directions. For example, the store of the address \
              of a static method void M(string) to a slot of type method void *(object) is \
              accepted under the working choice and rejected here. The store of the address of \
              void M(object) to a slot of type method void *(string) is rejected under the \
              working choice and accepted here."
            effect := .rejectsMore }
        , { reading := "The reversed directions, with compatible-with in place of assignable-to. Value \
              types are then related by identity alone, so no value changes width. It too \
              accepts some pairs that the working choice rejects and rejects others. The two \
              stores of the first reading's example come out here as they do there. The store \
              of the address of a static method void M(int32) to a slot of type method void \
              *(unsigned int32), which the working choice accepts, is rejected."
            effect := .rejectsMore }
        , { reading := "The two signatures are identical apart from the HASTHIS and EXPLICITTHIS flags, \
              as the Correctness paragraph of calli says. The store of the address of a static \
              method void M(int32) to a slot of type method void *(unsigned int32), which the \
              working choice accepts, is then rejected."
            effect := .rejectsMore } ] }
  | .delegateDirections =>
    { number := 52
      kind := .conflict
      about :=
        [ std .II [14, 6, 1] "the list \"Delegates can only be verifiably bound to target methods where\", item 1, and rules 3 and 4 of delegate-assignable-to"
        , std .I [8, 7, 3] "rules 3 and 4, and the note after rule 5" ]
      summary := "§II.14.6.1 defines delegate-assignable-to between \"A target method or \
        delegate of type T\" and \"a delegate of type D\", and says that a delegate can be \
        verifiably bound to a target method only where \"the signatures of the target method is \
        delegate-assignable-to the signature of the delegate\". Rule 3 asks that each parameter \
        type of the target, \"ignoring any this parameter if T is a method\", be assignable-to \
        the delegate's, and rule 4 that the delegate's return type be assignable-to the \
        target's. These are the directions of rules 3 and 4 \
        of method-signature compatible-with (finding F-051), with the same consequence: as \
        printed, a target that takes a string and returns an object may be bound to a delegate \
        that takes an object and returns a string, and a call of the delegate passes the \
        target an object and expects a string back. The question of width in F-051 arises \
        here in the same way, since these rules use assignable-to as well: it matters where \
        no conversion to the target's own types is made."
      workingChoice := "The relation is written as printed, like method-signature \
        compatible-with, until the maintainer rules."
      alternatives :=
        [ { reading := "The directions are the reverse of those printed: each parameter type of \
              the delegate is assignable-to the target's, and the target's return type is \
              assignable-to the delegate's."
            effect := .rejectsMore }
        , { reading := "The reversed directions, with compatible-with in place of \
              assignable-to, so that no value changes width."
            effect := .rejectsMore } ] }
  | .covariantReturnRule =>
    { number := 53
      kind := .conflict
      about :=
        [ .augment "Covariant Return Types" "I.8.7.1 Assignment compatibility for signature types" .I [8, 7, 1]
        , .augmentHeading "Covariant Return Types" "Covariant Return Types"
        , .augmentHeading "Covariant Return Types" "II.10.3.4 Impact of overrides on derived classes"
        , .augmentHeading "Covariant Return Types" "II.22.27" ]
      summary := "The augments document adds a relation, covariant-return-compatible-with, \
        between method signature types T and U. Its rule 3 asks, \"For the return type P of T, \
        and return type Q of U\", that Q be compatible-with P and a reference type, or that Q \
        be identical to P. The document uses the relation with T the overriding method and U \
        the method it overrides: under II.22.27 it is the signature of the method body that \
        is to be covariant-return-compatible-with that of the method declaration, and the \
        table under II.10.3.4 says that \"B::VirtualFunction would be implemented by \
        D::VirtualFunction which is not\" covariant-return-compatible-with it. The document's \
        own example has Base::VirtualMethod returning object and Derived::VirtualMethod, which \
        overrides it, returning string. Rule 3 as printed then asks that object be \
        compatible-with string, which it is not. So the rule as printed rejects the \
        document's example, and it accepts an override that returns object where the method \
        it overrides returns string. The introduction says that the feature \"allows an \
        overriding method to have a return type that is different than the one on the method \
        it overrides, but compatible with it\"."
      workingChoice := "None: the library does not define covariant-return-compatible-with. \
        It governs the overriding of methods, and none of the three type relations uses it. \
        If it is defined, rule 3 is to be written as printed until the maintainer rules."
      alternatives :=
        [ { reading := "Rule 3 with the two return types exchanged: P is compatible-with Q and \
              is a reference type, or P is identical to Q. This accepts the document's \
              examples."
            effect := .notEstablished } ]
      pending := some "The library does not define covariant-return-compatible-with." }

/-- The findings, in order. -/
def FindingId.all : List FindingId :=
  [ .closestSupertype, .boxedParamObjectType, .vectorsInRule6, .boxedParamAssignable
  , .controlledPointers, .boxedForm, .mergeNotLeast, .mergeNotComplete, .referenceTypes
  , .reducedItself, .leastRelation, .pointerElementAssignable, .constraintVariable
  , .unconstrainedBoxedParam, .floatStackType, .parameterCount, .callingConvention
  , .immediateBaseClass, .explicitReceiver, .voidResult, .transientDomains
  , .methodPointerLocations, .builtinEnumeration, .signatureDirections
  , .delegateDirections, .covariantReturnRule ]

instance : Findings FindingId where
  info := FindingId.info
  all := FindingId.all

/-- The findings are numbered in order from 28. -/
theorem findings_numbered :
    FindingId.all.map (fun f => (FindingId.info f).number) = (List.range 26).map (· + 28) := by
  decide

/-- Every finding gives at least one other reading. -/
theorem findings_have_readings : findingsHaveReadings FindingId = true := by decide

/-- The findings that say why no clause cites them. A clause cites each of the other
seventeen; `findings_cited_or_pending` in `Codicil/Registry.lean` checks
that. -/
theorem findings_pending :
    (FindingId.all.filter fun f => (FindingId.info f).pending.isSome)
      = [ .closestSupertype, .boxedParamObjectType
        , .mergeNotLeast, .mergeNotComplete, .pointerElementAssignable, .floatStackType
        , .transientDomains, .builtinEnumeration, .covariantReturnRule ] := by
  decide

end Codicil.Types
