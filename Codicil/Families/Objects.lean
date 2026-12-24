import Codicil.Stack
import Codicil.Families.Numeric
import Codicil.Tables.Objects
import Codicil.Types.Decide

/-!
# What the families of instructions on objects and addresses share

The families are `box`, `initobj`, `isinst`, `ldflda`, `ldsfld`, `stfld`, `ldobj`, `ldind`,
`stind`, `newarr`, `newobj`, `stelem` and `ldtoken`. Their rules are reconciled from the drafts
of two authors, neither of whom saw the other's. The rule for `ldind` was also compared with a
third draft, written before theirs and not shown to them. The tables are in
`Codicil/Tables/Objects.lean`. This module holds

* the findings of these families, as one type, F-140 to F-176;
* `Cited`, the findings that a clause of these families may cite: those above, and those of the
  shared definitions of types, of `ldind`, of the loads and stores and of the numeric
  instructions that ask the same question;
* what a metadata token names, as a rule reads it (`TokenKind`, `Field`, `Ctor`);
* what a managed pointer points to, the type that `box` and `isinst` track, and which types are
  boxable, each written twice;
* how a rule takes a decision of a relation for the types it looks up (`Decides`);
* the sources that several families cite.

**The kind of a value.** Where an instruction asks for an address, an object reference, a count
or an index, the rule asks for the kind of the value (`Numeric.kindOf`): an address is a value of
kind native int or &, an object reference one of kind O, a count or an index one of kind int32 or
native int. No second classification is made. Author 2's draft tested for the types int32 and
native int themselves, and so gave no kind to a short or unsigned integer; such a type is on the
stack only after `newobj` of a constructor of a built-in value type (finding F-171).

**What a rule does not test.** Three facts about an address are properties of a value when the
program runs, and are not in the state: that it is aligned, that it is null, and that it is past
the end of an object or an array. An access that is not aligned, without the prefix for it, "can
generate unaligned memory faults or incorrect data" (§I.12.6.2), and a null address throws an
exception. The third is finding F-145. Where an address came from is not in the state either
(findings F-146 and F-161).

**The uninitialized `this`** (§III.1.8.1.4, paragraph 2). The working choice is that of question A
for the loads and stores: an instruction that takes the value as an operand is an operation on
it, and is unverifiable. The marks that say which operand it is are inputs (findings F-140,
F-154 and F-159).

## The findings of the shared definitions

A clause that tests a relation cites the shared findings of which some reading changes what the
clause does, on an input a valid program can supply (`docs/rule-format.md`, section 6). Which
they are depends on the types that can meet at the clause:

* `relationFindings`: any value on the stack against any type of a location, by
  verifier-assignable-to;
* `assignFindings`: two types of locations, by assignable-to. The findings on boxed types and on
  the null type do not bear on it;
* `numericFindings`: a type of a location against a built-in numeric type;
* `ownerFindings` and `targetFindings`: a value against the type that declares a field, and
  against the `this` of a method;
* `elementFindings`: array-element-compatible-with.

Finding F-052 is about delegate-assignable-to, and the clause of `newobj` that tests it cites it.
-/

namespace Codicil.Objects

open Codicil Codicil.Types

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | uninitThis
  | boxReference
  | byrefLikeBox
  | enumInit
  | width
  | pastEnd
  | byrefParameter
  | isinstTarget
  | isinstResult
  | operandKind
  | nativeTarget
  | fieldToken
  | fieldObject
  | fieldHolder
  | addressUninitThis
  | fieldAccess
  | controlledField
  | refFieldAddress
  | refFieldStore
  | storeUninitThis
  | storedValue
  | initOnlyStore
  | storeSuffix
  | byrefLikeElement
  | constructorArguments
  | abstractClass
  | nullTarget
  | ldftnVirtual
  | delegatePointer
  | virtualOnType
  | delegateBranch
  | newobjResult
  | refElement
  | nullArray
  | boxedElement
  | literalHandle
  | valueTypeTarget
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .uninitThis =>
    { number := 140
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2"
        , std .III [1, 8] "paragraphs 4-5"
        , std .III [4, 1] "Correctness and Verifiability"
        , std .III [4, 6] "Correctness and Verifiability"
        , std .III [3, 62] "Correctness and Verifiability"
        , std .III [4, 21] "Correctness and Verifiability"
        , std .III [4, 27] "Correctness and Verifiability" ]
      summary := "May an uninitialized this be the operand of box, isinst, stind or stelem.ref, \
        or an argument of newobj? §III.1.8.1.4 says that \"No operations can be performed on an \
        uninitialized this except for storing into and loading from the object’s fields\". The \
        sections of the instructions state no exception for a constructor. Author 2 raised this. \
        Author 1's draft accepts such an operand, and does not mention the question. Findings \
        F-103, F-104, F-108, F-110 and F-117 ask the same of the loads and stores, and F-120 of \
        the numeric instructions."
      workingChoice := "Every instruction that takes the value as an operand is an operation on \
        it, and is unverifiable, as for the loads and stores. The sentence is about what the \
        verification algorithm does, so the code is unverifiable and not invalid."
      alternatives :=
        [ { reading := "Boxing, testing, storing or passing the reference does nothing to the \
              object, and is allowed. In a constructor, before the base class constructor is \
              called, ldarg.0 and box of a class are then accepted."
            effect := .acceptsMore }
        , { reading := "The prohibition is a condition of correct CIL: the instruction is \
              invalid."
            effect := .verdictOnly } ] }
  | .boxReference =>
    { number := 141
      kind := .ambiguous
      about :=
        [ std .III [4, 1] "Verifiability, sentence 1 (\"The top-of-stack shall be verifier-assignable-to the type represented by typeTok.\")"
        , std .III [4, 1] "Description, paragraph 2 (\"If typeTok is a reference type\")"
        , std .I [12, 1, 1, 2] "paragraph 1 (\"references shall only be used on operations that indicate that they operate on reference types (e.g., ceq and ldind.ref), or on operations whose metadata indicates that references are allowed\")"
        , std .III [1, 8, 1, 2, 3] "rule 8"
        , std .II [9, 11] "the note on generic parameters as constraints" ]
      summary := "May the value that box takes be an object reference where typeTok is not a \
        reference type? §III.4.1 asks only that the value be verifier-assignable-to typeTok, in \
        its Verifiability paragraph. §I.12.1.1.2 limits the operations that an object reference \
        may be used on. Author 2 raised this, and made the second a condition of validity. \
        Author 1 did not mention it."
      workingChoice := "The section of the instruction decides: the only condition on the value is \
        that it is verifier-assignable-to typeTok, and by convention C-1 a value that is not \
        makes the instruction unverifiable. box int32 of an object is unverifiable. box U of a \
        boxed T is accepted where T is constrained to the generic parameter U, by rule 8 of \
        verifier-assignable-to."
      convention := some .C1
      alternatives :=
        [ { reading := "Author 2's: an object reference may be boxed only to a reference type, and \
              box of one to any other type is invalid. The box U of a boxed T just named is then \
              rejected, and box int32 of an object is invalid where the working choice makes it \
              unverifiable."
            effect := .rejectsMore } ] }
  | .byrefLikeBox =>
    { number := 142
      kind := .ambiguous
      about :=
        [ std .III [4, 1] "Verifiability, last sentence (\"The type operand typeTok shall not be a byref-like type.\")"
        , std .I [8, 2, 4] "the list of boxable types, item 1 (\"Boxing a byref-like type is not verifiable (§I.8.2.1.1).\") and item 3"
        , std .II [10, 1, 7] "the production GenParAttribs and the meaning of each special constraint, none of which is about byref-like types; the augments document adds one"
        , .augment "ByRefLike types in generics" "II.10.1.7" .II [10, 1, 7]
        , .augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1] ]
      summary := "The augments document lets a generic parameter be instantiated with a byref-like \
        type where a special constraint says so. This \"expands the set of permissible types used \
        by this parameters, but limits the potential instructions that can be used on instances of \
        this generic parameter type\". It does not say which instructions. Is box of such a \
        parameter subject to the sentence on byref-like types? And is box of a byref-like type \
        invalid, since \"Byref-like types have the same restrictions as byrefs\", and boxing a \
        value of managed pointer type is disallowed? Both authors raised the first question, and \
        answered differently."
      workingChoice := "Author 2's: box of a generic parameter that allows byref-like types is \
        unverifiable, as box of a byref-like type is by the two sentences that name box. A \
        generic parameter that does not allow them is boxed as any other."
      alternatives :=
        [ { reading := "Author 1's: a generic parameter is not a byref-like type, whatever its \
              constraints, and box of it is verifiable."
            effect := .acceptsMore }
        , { reading := "Byref-like types have the restrictions of managed pointers: box of one, or \
              of a parameter that allows one, is invalid."
            effect := .verdictOnly } ] }
  | .enumInit =>
    { number := 143
      kind := .ambiguous
      about :=
        [ std .II [14, 3] "the paragraph \"Enums obey additional restrictions beyond those on other value types.\", last clause (\"and they shall not be initialized with the initobj instruction\")"
        , std .II [14, 3] "the paragraph on binding (\"For all other purposes, including verification and execution of code, an unboxed enum freely interconverts with its underlying type.\")"
        , std .III [4, 5] "Correctness" ]
      summary := "§II.14.3 says of enumerations that \"they shall not be initialized with the \
        initobj instruction\". §III.4.5 does not repeat it. Does it forbid a typeTok that names an \
        enumeration, or also the initialization of a location that is declared as one? Author 2 \
        raised this. Author 1's draft accepts both, and does not mention the sentence."
      workingChoice := "A typeTok that names an enumeration makes initobj invalid. A location \
        declared as an enumeration may be initialized with the underlying type as typeTok: the \
        address of such a location is tracked as a pointer to the verification type, and \
        §II.14.3 says that an unboxed enumeration \"freely interconverts with its underlying \
        type\"."
      alternatives :=
        [ { reading := "Author 2's: the location counts as well. initobj int32 at the address of a \
              location declared as an enumeration over int32 is then invalid. The tracked type of \
              the address does not show it, so the fact is an input."
            effect := .rejectsMore }
        , { reading := "The word \"they\" stands for the static literal fields named just before, \
              and initobj of an enumeration is allowed."
            effect := .acceptsMore } ] }
  | .width =>
    { number := 144
      kind := .ambiguous
      about :=
        [ std .III [3, 62] "Correctness, sentence 1, and Description (\"Type-safe operation requires that the stind instruction be used in a manner consistent with the type of the pointer.\")"
        , std .III [4, 13] "Verifiability, sentence 1"
        , std .III [4, 5] "Verifiability, sentences 1-2 (\"If typeTok is a non-reference type, the definition of subtyping implies that destType and typeTok shall be equal.\")"
        , std .I [8, 7, 3] "rule 3"
        , std .I [8, 7, 2] "the definition of pointer-element-compatible-with"
        , std .I [8, 7] "Definitions, \"The verification type (§III.1.8.1.2.1) of a type T\""
        , std .III [3, 44] "Verifiability, sentence 1"
        , std .III [3, 62] "Description, paragraph 2 (\"Storing into locations smaller than 4 bytes truncates the value as it moves from the stack to memory.\")"
        , std .I [12, 1, 2] "the items on what an instruction does with a short integer (\"For pointer dereference (ldind.*), the instruction itself identifies the type of the location\"; \"Storing into a 1- or 2-byte location truncates to fit and will not generate an overflow error.\")" ]
      summary := "How wide may a load, a store or an initialization be? The paragraphs relate the \
        types by assignable-to and verifier-assignable-to. By rule 3 of §I.8.7.3 two types with \
        one intermediate type are assignable-to each other, so int32 is assignable-to int8 and \
        float64 to float32. stind.i4, ldobj int32 and initobj int32 through an int8& are then \
        accepted, though the type named has four bytes and the type pointed to has one. Is the \
        relation meant as it is printed? What such an access does is not clear either. \
        §III.3.62 and §I.12.1.2 say that a store into a location of one or two bytes truncates \
        the value. If the location is the one that was declared, one byte is written. If the \
        instruction says what the location is, as §I.12.1.2 says of ldind, four are. The rules \
        compute no access, and do not choose. For initobj the text adds that destType and typeTok \
        \"shall be equal\", which it calls a consequence. Finding F-027 asks the same of ldind. \
        Both authors raised it, and answered differently. Findings F-109 and F-021 are about a \
        store to an argument and to a local variable."
      workingChoice := "As printed: assignable-to, or verifier-assignable-to where the text says \
        that. stind.i4, ldobj int32 and initobj int32 through an int8& are accepted, and so are \
        ldobj float64 and initobj float64 through a float32&. The sentence of §III.4.5 on \
        equality is read as a remark on what the sentence before it implies, and adds no \
        condition."
      alternatives :=
        [ { reading := "The two types have equal verification types, as for \
              pointer-element-compatible-with (§I.8.7.2). The accesses named above are then \
              rejected. This is author 2's reading for stind, and author 2 makes the failure \
              invalid. initobj bool at the address of a local variable of type bool is still \
              accepted: ldloca tracks that address as int8&, and the verification type of bool is \
              int8."
            effect := .rejectsMore }
        , { reading := "Author 2's for initobj: a typeTok that is not a reference type is the type \
              destType itself. initobj bool at the address of a bool local variable is then \
              rejected too, since destType is int8 there."
            effect := .rejectsMore } ] }
  | .pastEnd =>
    { number := 145
      kind := .ambiguous
      about :=
        [ .augment "Ref Fields" "III.1.1.5.2" .III [1, 1, 5, 2]
        , std .III [1, 1, 5, 2] "paragraph 1"
        , std .III [1, 8, 1, 1] "the paragraph on data values" ]
      summary := "The augments document adds to §III.1.1.5.2 that managed pointers past the end of \
        an object or an array \"are permitted but not dereferenceable\", and that null managed \
        pointers \"are permitted to be dereferenced resulting in a `NullReferenceException`\". \
        Is an instruction that dereferences a pointer past the end invalid? Author 2 raised this. \
        Author 1's draft does not mention it."
      workingChoice := "Whether a pointer is past the end is a property of a value when the \
        program runs, as alignment is. No rule tests it: a clause of each instruction that reads \
        or writes through the address says so. ldflda computes an address, and has no such \
        clause."
      alternatives :=
        [ { reading := "Author 2's: the dereference of a pointer that may be past the end is \
              invalid, on a fact given as input. ldind.i4 through an int32& that is past the end \
              of an array is then rejected."
            effect := .rejectsMore } ] }
  | .byrefParameter =>
    { number := 146
      kind := .conflict
      about :=
        [ std .I [12, 4, 1, 5, 2] "last paragraph (\"For code to be verifiable (see §I.8.8) byref parameters shall only be passed to other methods or referenced via the appropriate stind or ldind instructions.\")"
        , std .I [12, 4, 1, 5, 2] "the list after \"The CLI provides instructions to support byref parameters\", items 2-3"
        , std .I [12, 1, 6, 2, 3] "item 2 (\"use the ldarg instruction to load the address of the value type and then the ldobj instruction to load the value type onto the evaluation stack\"), which is informative"
        , std .I [12, 1, 6, 2, 4] "paragraph 1, last sentence (\"the this pointer on a non-static method of a value type is a byref parameter of the value type rather than an ordinary by-value parameter\"), which is informative"
        , std .III [4, 13] "Verifiability" ]
      summary := "§I.12.4.1.5.2 says that verifiable code may only pass a byref parameter on, or \
        use it with stind or ldind. Is initobj, ldobj, ldflda or stfld through such a parameter \
        unverifiable? Five lines above that sentence, a list of the \"instructions to support \
        byref parameters\" names \"ldind.*, stind.*, ldfld, etc.\" and \"copy value types (ldobj \
        and cpobj)\". And the informative §I.12.1.6.2.4 calls the this of a method of a value type a byref \
        parameter, so the sentence taken by its letter would make every access of such a method to \
        a field of its own value unverifiable. Finding F-111 has the storing of such a pointer. \
        Author 2 raised this. Author 1's draft does not mention it. Finding F-340 has the other \
        uses of such a pointer."
      workingChoice := "No condition: the two instructions of the sentence stand for the instructions \
        that use what a pointer points to, as the list does. The sections of the four \
        instructions state no such condition. A clause of each of the four says that the origin of \
        the address is not tested."
      alternatives :=
        [ { reading := "Author 2's: the sentence is applied to the letter, to the parameter and its \
              copies, on a fact given as input. ldobj of a value type through a byref parameter is \
              then unverifiable."
            effect := .rejectsMore } ] }
  | .isinstTarget =>
    { number := 147
      kind := .silent
      about :=
        [ std .III [4, 6] "Description, paragraph 1"
        , std .III [4, 6] "Correctness"
        , std .I [8, 2, 4] "the list of boxable types" ]
      summary := "isinst asks only for \"a valid typeref or typedef or typespec token\". Its \
        Description reads a value type or a generic parameter as its boxed form. It says nothing \
        of a typeTok that is a pointer type, a method pointer type, a typed reference or void, of \
        which no object is an instance. Both authors raised this and answered alike."
      workingChoice := "Such a use is not defined, and is invalid. typeTok shall be a boxable type \
        (`Boxable`): a value type that has a boxed form, a reference type of §I.8.7, or a generic \
        parameter."
      convention := some .C2
      alternatives :=
        [ { reading := "Any type token is allowed: the test fails for every object, and the result \
              is tracked as typeTok. isinst int32& is then accepted."
            effect := .acceptsMore } ] }
  | .isinstResult =>
    { number := 148
      kind := .conflict
      about :=
        [ std .III [4, 6] "Description, paragraph 1, sentences 2-3, and paragraph 2, sentence 2"
        , std .III [4, 6] "Verifiability (\"Verification tracks the type of result as typeTok.\")" ]
      summary := "The Description interprets a value type or a generic parameter typeTok \"as \
        “boxed” typeTok\", and Nullable<T> \"as “boxed” T\". The Verifiability paragraph \
        tracks the result \"as typeTok\". What is pushed where typeTok is a value type or a \
        generic parameter? Author 1 raised this; author 2's draft gives the same answer without \
        mentioning it."
      workingChoice := "The boxed form, typeTok being read as the Description interprets it. isinst \
        returns the object it is given, or null, and an unboxed value is neither."
      alternatives :=
        [ { reading := "typeTok itself, unboxed: isinst int32 tracks the result as int32. An add of \
              that result and an int32 is then accepted, which the working choice rejects. The \
              reading rejects uses that the working choice accepts too, such as a store to a slot \
              of type System.Object. So an accepted isinst rests on this choice."
            effect := .rejectsMore } ] }
  | .operandKind =>
    { number := 149
      kind := .ambiguous
      about :=
        [ std .III [1, 8] "paragraph 5"
        , std .III [4, 11] "Description, sentence 2 (\"obj is either an object, type O, a managed pointer, type &, or an unmanaged pointer, type native int.\")"
        , std .III [4, 28] "Description, sentence 1"
        , std .III [4, 20] "Description, sentence 2, and Verifiability"
        , std .III [4, 27] "Description, sentence 1, and Verifiability, item 4"
        , std .III [4, 27] "the instruction variant table, stelem.ref, printed page 425 (\"Replace array element at index with the ref value on the stack.\")" ]
      summary := "The Descriptions of ldflda and stfld name the types that obj may have, those of \
        newarr and stelem the types of the count and of the index, and the variant table of stelem speaks \
        for stelem.ref of \"the ref value on the stack\". For the count and the index a Verifiability paragraph \
        says the same again. Is an operand of another type invalid, or only unverifiable? Finding \
        F-022 asks this of the addresses of ldind, stind, initobj and ldobj. Both authors raised \
        it, and answered alike."
      workingChoice := "Invalid: normative text names the types, among those tracked by the CLI, \
        that the operand must have. That a Verifiability paragraph repeats the condition does not \
        make it a weaker one."
      convention := some .C1
      alternatives :=
        [ { reading := "A Description only describes, and a condition that stands outside a \
              Correctness paragraph makes the instruction unverifiable. newarr with an object \
              reference as the count is then unverifiable."
            effect := .verdictOnly } ] }
  | .nativeTarget =>
    { number := 150
      kind := .ambiguous
      about :=
        [ std .III [4, 11] "Correctness"
        , std .III [4, 28] "Correctness"
        , std .III [3, 42] "Correctness"
        , std .III [3, 62] "Correctness (\"Correct CIL ensures that addr is a pointer to T\")"
        , std .I [12, 1, 1, 1] "last paragraph"
        , std .III [1, 1, 5, 1] "paragraphs 1-2" ]
      summary := "Where the address or the obj is a native int, the Correctness paragraphs speak of \
        a type that it points to, and the state has none. Must it suit the instruction? Author 2 \
        raised this, and takes the type as an input. Author 1's draft tests nothing."
      workingChoice := "Nothing is tested of what a native int points to. Every such use is \
        unverifiable."
      alternatives :=
        [ { reading := "Author 2's: the type pointed to is a fact given as input, and one that does \
              not suit makes the instruction invalid. ldind.i4 through a native int that points to \
              an int64 is then invalid."
            effect := .verdictOnly } ] }
  | .fieldToken =>
    { number := 151
      kind := .conflict
      about :=
        [ std .III [4, 11] "Description, paragraph 2 (\"field is a metadata token (a fieldref or fielddef; see Partition II) that shall refer to a field member.\")"
        , std .III [4, 11] "Correctness (\"Correct CIL ensures that field is a valid fieldref token\")" ]
      summary := "For ldflda the Description allows a fieldref or a fielddef, and the Correctness \
        paragraph names a fieldref only. Both authors raised this and answered alike."
      workingChoice := "Both are allowed, as for ldsfld and stfld."
      alternatives :=
        [ { reading := "Only a fieldref is correct: ldflda with a fielddef token is invalid."
            effect := .rejectsMore } ] }
  | .fieldObject =>
    { number := 152
      kind := .ambiguous
      about :=
        [ std .III [4, 11] "Correctness (\"the type of obj is compatible-with the Class of field\")"
        , std .III [4, 28] "Correctness (\"obj and value will always have types appropriate for the assignment being performed\")"
        , std .III [4, 11] "Description, paragraph 2 (\"an instance field (in which case obj shall not be null)\")"
        , std .III [1, 8, 1, 2, 1] "paragraph 3"
        , std .I [8, 7, 1] "rules 1-9"
        , std .I [8, 9, 7] "paragraph 1 (\"The members of the class definition define the representation of both\")"
        , std .II [9, 11] "the note on access through a generic parameter (\"cannot be directly accessed/called via the generic parameter unless it is first boxed\")" ]
      summary := "ldflda asks that \"the type of obj is compatible-with the Class of field\". For \
        stfld, §III.4.28 names no relation: it asks that obj have a type \"appropriate for the assignment \
        being performed\". What is compared where obj is a pointer, null, or a boxed value? \
        Compatible-with relates no pointer type to a class, and has no rule for the null type or \
        a boxed type. Both authors raised this. They answered alike on pointers and null, and \
        differently on a boxed value type."
      workingChoice := "For a managed pointer, ordinary or controlled-mutability, the type pointed \
        to is compared. The null type is allowed where the class is a reference type \
        (§III.1.8.1.2.1). Any other object reference is compared as it stands, so a boxed value \
        type or generic parameter is compatible-with no class, and the instruction is invalid. The \
        same is taken for obj in stfld."
      alternatives :=
        [ { reading := "Author 2's: a boxed value type counts as the value type, since one class \
              definition defines the representation of both. ldflda of a field of a value type V on \
              a boxed V is then accepted."
            effect := .acceptsMore }
        , { reading := "A boxed generic parameter also reaches the fields of a class that is its \
              constraint, by rule 8 of verifier-assignable-to. The note of §II.9.11 supposes so: it \
              says that a field known through a constraint cannot be accessed through the \
              parameter unless it is first boxed. Neither author's draft accepts it."
            effect := .acceptsMore }
        , { reading := "The type pointed to is compared by verifier-assignable-to. A field of \
              System.Boolean is then reached through the address of a bool, which is tracked as \
              int8&."
            effect := .acceptsMore }
        , { reading := "The pointer type itself is compared, and ldflda through a managed pointer is \
              invalid."
            effect := .rejectsMore }
        , { reading := "For an instance field obj \"shall not be null\", so a value of the null type \
              is invalid."
            effect := .rejectsMore } ] }
  | .fieldHolder =>
    { number := 153
      kind := .ambiguous
      about :=
        [ std .III [4, 11] "Verifiability, sentence 2 (\"The tracked type of obj shall have, or be a managed pointer to a type which has, a static or instance field.\")"
        , std .III [4, 28] "Verifiability, sentence 2"
        , std .I [8, 10, 1] "paragraph 1 (\"A derived object type inherits all of the non-static fields of its base object type.\"; \"Static fields are not inherited.\")" ]
      summary := "The tracked type of obj \"shall have … a static or instance field\". Which field, \
        and when does a type have it? For an instance field both authors take the types derived \
        from the declaring class to have it. For a static field author 1 does too, and author 2 \
        does not, by §I.8.10.1."
      workingChoice := "The field is the one the token names. An instance field is had by every type \
        that is verifier-assignable-to the type that declares it. A static field is had by that \
        type only: ldflda C::f, with f static, on an object of a class derived from C is \
        unverifiable. The null type is allowed for both where the declaring type is a reference \
        type."
      alternatives :=
        [ { reading := "Author 1's: a derived type has the static fields of its base classes as \
              well. The ldflda just named is then accepted."
            effect := .acceptsMore }
        , { reading := "As written, any field will do: the ldflda just named is accepted where the \
              derived class has some field of its own."
            effect := .acceptsMore }
        , { reading := "The tracked type is the declaring type exactly, for instance fields too. \
              ldflda of a field of C on an object of a derived class is then unverifiable."
            effect := .rejectsMore } ] }
  | .addressUninitThis =>
    { number := 154
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2"
        , std .III [4, 11] "Description, sentence 1" ]
      summary := "Is ldflda on an uninitialized this among the exceptions that §III.1.8.1.4 makes \
        \"for storing into and loading from the object’s fields\"? It computes the address of a \
        field, and neither stores nor loads. Author 2 raised this. Author 1's draft accepts it, \
        and says that the state does not carry the fact."
      workingChoice := "It is neither, and is unverifiable. Finding F-104 has the like for ldarga."
      alternatives :=
        [ { reading := "Taking the address of a field is a step in loading from it or storing into \
              it, and is allowed."
            effect := .acceptsMore }
        , { reading := "The prohibition is a condition of correct CIL: the instruction is \
              invalid."
            effect := .verdictOnly } ] }
  | .fieldAccess =>
    { number := 155
      kind := .ambiguous
      about :=
        [ std .I [8, 8] "paragraph 2, sentence 3 (\"Type-safe implementations only access locations that are both visible and accessible to them.\")"
        , std .I [8, 5, 3] "whole section"
        , std .I [8, 5, 3, 2] "the item family (\"For verifiable code (see §I.8.8), there is an additional requirement\")"
        , std .III [4, 11] "Verifiability, sentences 4-5, and Exceptions"
        , std .III [4, 28] "Verifiability, sentences 3-4, and Exceptions"
        , std .III [4, 14] "Verifiability, and Exceptions (\"System.FieldAccessException is thrown if field is not accessible.\")" ]
      summary := "Is the access of a field that is not accessible unverifiable, or does it only \
        throw? The Verifiability paragraphs of ldflda and stfld say when a field is accessible: \
        \"A field is accessible only if every field that overlaps it is also accessible.\" That of \
        ldsfld does not speak of access. The Exceptions paragraph of each of the three has a \
        FieldAccessException for a field that is not. §I.8.8 says what a type-safe implementation \
        accesses, and that verification is the check that code is type-safe. Both authors raised \
        this. They answered alike on ldflda and stfld, and differently on ldsfld."
      workingChoice := "Unverifiable, for all three instructions, by §I.8.8. What makes a field \
        accessible (§I.8.5.3) is input. The exception is for code that is run without having been \
        verified. For family access §I.8.5.3.2 asks more of verifiable code, about the item \
        through which the field is reached: \"the reference shall be made through an item \
        whose exact type supports the exact type of the referent\". That depends on the type of \
        the obj on the stack, which ldflda and stfld take and ldsfld does not. It is not part of \
        the input, and no rule tests it; finding F-287 says the same of the calls."
      alternatives :=
        [ { reading := "Author 1's: verification tests access where the Verifiability paragraph \
              speaks of it. ldsfld of a private field of another class is then accepted, and \
              throws when it is run."
            effect := .acceptsMore }
        , { reading := "Access is no condition of verification: the sentence only says when the \
              exception is thrown. ldflda and stfld of such a field are accepted too."
            effect := .acceptsMore }
        , { reading := "Access that is denied makes the instruction invalid."
            effect := .verdictOnly } ] }
  | .controlledField =>
    { number := 156
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 2, 2] "paragraph 2, item 1 (\"As the object parameter for an ldfld, ldflda, stfld, call, callvirt, or constrained. callvirt instruction.\")"
        , std .III [2, 3] "Verifiability (\"A controlled-mutability managed pointer must obey the verifier rules given in (2) of §III.1.8.1.2.2.\"), and the rationale after it"
        , std .III [4, 11] "Verifiability, last sentence" ]
      summary := "A controlled-mutability managed pointer may be the obj of ldflda. Is the pointer \
        that ldflda then pushes an ordinary one? Author 1 raised this; author 2's draft gives the \
        same answer without mentioning it. And may a pointer that readonly. gives be the obj of \
        ldflda or stfld at all, since §III.2.3 names only (2)? Author 2 raised this; author 1's \
        draft gives the same answer."
      workingChoice := "The pointer pushed is ordinary, as the Verifiability paragraph of ldflda \
        says for every obj. And item 1 of the list allows every controlled-mutability managed \
        pointer as the obj, whichever instruction gave it: \"(2)\" is read as the paragraph with \
        its list."
      alternatives :=
        [ { reading := "The address of a field that is reached through such a pointer is itself a \
              controlled-mutability pointer, so that nothing is changed through it. A stind \
              through the result is then invalid, where the working choice accepts it."
            effect := .rejectsMore }
        , { reading := "A pointer that readonly. gives may be used as item 2 of the list says, and in \
              no other way: ldflda and stfld through one are rejected."
            effect := .rejectsMore } ] }
  | .refFieldAddress =>
    { number := 157
      kind := .silent
      about :=
        [ .augmentHeading "Ref Fields" "Ref Fields"
        , .augment "Ref Fields" "I.8.6.1.2" .I [8, 6, 1, 2]
        , std .III [1, 1, 5, 2] "the item beginning \"A managed pointer cannot point to another managed pointer\""
        , std .III [4, 11] "Verifiability, last sentence" ]
      summary := "The augments document allows instance fields of managed pointer type in byref-like \
        types, \"but support for pointers to ByRef fields or ByRefs to ByRefs is not added to the \
        ECMA specification\". ldflda of such a field would push a managed pointer to a managed \
        pointer. Both authors raised this and answered alike. Finding F-105 asks the same of \
        ldarga and ldloca."
      workingChoice := "The type that ldflda would push is one the texts say cannot exist, so they \
        give the use no meaning, and the instruction is invalid."
      convention := some .C2
      alternatives :=
        [ { reading := "The instruction is correct and only unverifiable: the sentence on managed \
              pointers limits what can be verified."
            effect := .verdictOnly }
        , { reading := "ldflda pushes a managed pointer to the verification type of the field, as \
              for any field, and is accepted."
            effect := .acceptsMore } ] }
  | .refFieldStore =>
    { number := 158
      kind := .conflict
      about :=
        [ std .III [1, 1, 5, 2] "the item \"Managed pointers cannot be stored in static variables, array elements, or fields of objects or value types.\""
        , .augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1]
        , .augmentHeading "Ref Fields" "Ref Fields" ]
      summary := "§III.1.1.5.2 says that managed pointers cannot be stored in fields. The augments \
        document allows managed pointer types for \"instance fields of byref-like types\", and \
        does not change that item. May stfld store to such a field? Author 2 raised this; author \
        1's draft gives the same answer without mentioning it."
      workingChoice := "Yes: a field that may have the type may be stored to. Which types may \
        declare such a field is a condition on the declaration."
      alternatives :=
        [ { reading := "The item stands as printed: stfld to a field of managed pointer type is \
              rejected."
            effect := .rejectsMore } ] }
  | .storeUninitThis =>
    { number := 159
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2"
        , std .III [4, 28] "Correctness and Verifiability" ]
      summary := "§III.1.8.1.4 allows \"storing into and loading from the object’s fields\" on an \
        uninitialized this. Does that cover stfld to a static field with the uninitialized this as \
        obj, and stfld of the uninitialized this as the value? Author 2 raised this. Author 1's \
        draft accepts both, and says that the section allows stores into the fields. Of the two \
        authors of the judgment method-marks, author 2 refuses a store to a static field through \
        the uninitialized this, and author 1's draft accepts it without a word on static fields."
      workingChoice := "Neither. A static field is not one of the object's fields, and a store of \
        the reference itself uses it as an operand (finding F-110 has the like for starg and \
        stloc). stfld to an instance field with the uninitialized this as obj is accepted."
      alternatives :=
        [ { reading := "stfld to a static field through the uninitialized this is a store into a \
              field, and is allowed."
            effect := .acceptsMore }
        , { reading := "Storing the reference does nothing to the object, and is allowed."
            effect := .acceptsMore }
        , { reading := "The prohibition is a condition of correct CIL: both are invalid."
            effect := .verdictOnly } ] }
  | .storedValue =>
    { number := 160
      kind := .ambiguous
      about :=
        [ std .III [4, 28] "Correctness (\"obj and value will always have types appropriate for the assignment being performed, subject to implicit conversion as specified in §III.1.6\")"
        , std .III [4, 28] "Verifiability, last sentence"
        , std .III [1, 6] "paragraph 2"
        , std .III [1, 6] "Table III.9, printed pages 305-306, which is informative" ]
      summary := "Which values are \"appropriate for the assignment\" that stfld performs? §III.1.6 \
        gives verifier-assignable-to for verified code, and the store of a native int to a managed \
        pointer as correct CIL. Its Table III.9, which is informative, has marks by the kind of the \
        value only. Both authors raised this, and answered differently. It is the question of \
        finding F-109 for starg, F-021 for stloc and F-001 for call and callvirt, and is to be \
        settled with them."
      workingChoice := "By convention C-1 and the normative paragraph of §III.1.6: the value is \
        verifier-assignable-to the type of the field, or is a native int and the field has a \
        managed pointer type. Any other value makes the instruction invalid. The second kind of \
        store is correct and unverifiable."
      convention := some .C1
      alternatives :=
        [ { reading := "Author 2's: correct is also an object reference for a field of any \
              reference type, and any managed pointer for a field of managed pointer type. A value \
              of one class stored to a field of an unrelated class is then unverifiable and not \
              invalid. Table III.9 gives these boxes a mark of validity too. (Its row for a typed \
              reference is marked ✗ throughout; finding F-112 has that conflict.)"
            effect := .verdictOnly }
        , { reading := "The Correctness sentence states no test: a value that does not suit is only \
              unverifiable, by the last sentence of the Verifiability paragraph."
            effect := .verdictOnly } ] }
  | .initOnlyStore =>
    { number := 161
      kind := .conflict
      about :=
        [ std .II [16, 1, 2] "the paragraph on initonly (\"These fields shall only be mutated inside a constructor.\") and the note after it (\"However, such code is not valid.\")"
        , std .I [8, 6, 1, 2] "the item on the init-only constraint (\"after initialization, no value can be stored in the location\"; the constraint \"shall only be placed on fields (static or instance) of compound types\")"
        , std .II [10, 5, 1] "the paragraph on instance constructors (\"Unlike other methods, instance constructors can write into fields of the type that are marked with the initonly attribute\")"
        , std .II [10, 5, 3] "paragraph 2 (\"Like instance constructors, type initializers can write into static fields of their type that are marked with the initonly attribute\")"
        , std .III [4, 28] "Verifiability, the note (\"It cannot, however, compromise memory integrity or type safety so it is not tested by verification.\")"
        , .augment "Init-only static fields" "Init-only static fields" .III [4, 28]
        , std .III [4, 11] "Verifiability, sentence 3, and the remark" ]
      summary := "§II.16.1.2 says where an init-only field may be changed: a static one \"only inside \
        the type initializer of the type in which it was declared\", an instance one \"only in one \
        of the instance constructors of the type in which it was defined\". §I.8.6.1.2 says of \
        static and instance fields alike that \"after initialization, no value can be stored in \
        the location\". §II.10.5.1 and §II.10.5.3 say that constructors and type initializers can \
        write to such fields, and set constructors apart from other methods in this. The note of §III.4.28 \
        says of a static field that a store elsewhere \"is not tested by verification\". The augments document \
        replaces the note with \"Changing the value of a static, init-only field outside the body \
        of the class initializer can compromise memory integrity and type safety\", and adds \
        \"Init-only instance fields are not affected.\" Is a stfld elsewhere invalid, \
        unverifiable, or accepted? Both authors raised the question, and answered differently. \
        Author 2 also raised it for a write through an address, by stind or initobj."
      workingChoice := "Invalid, by \"shall\" in §II.16.1.2, for both kinds of field, each with its \
        own place: a static init-only field stored to in an instance constructor is invalid too. \
        Where the instruction stands is input. A write through an address is not tested: ldflda of \
        an init-only field is already unverifiable, and the tracked type of the address does not \
        show where it came from. A clause of stind and one of initobj say so. By the note of \
        §II.16.1.2 such a write is not valid either. The maintainer has not ruled."
      alternatives :=
        [ { reading := "Both stores are unverifiable and not invalid: §II.16.1.2 and §I.8.6.1.2 are \
              about the contract of the field."
            effect := .verdictOnly }
        , { reading := "Only the store to a static field is rejected: the augments document says that \
              init-only instance fields are not affected. That sentence leaves instance fields as \
              they were. The reading has to assume besides that the passages of Partitions I and \
              II on instance fields put no condition on stfld."
            effect := .acceptsMore }
        , { reading := "Author 1's: both are accepted, by the note of §III.4.28, which the \
              augments document replaces. The note is about static fields and about verification. \
              The reading has to extend it to both kinds of field, and to assume that the passages of \
              Partitions I and II put no condition on a store to either."
            effect := .acceptsMore }
        , { reading := "Author 2's, for a write through an address: stind or initobj at the address \
              of an init-only field, elsewhere than in the initializer, is invalid, on a fact \
              given as input."
            effect := .rejectsMore } ] }
  | .storeSuffix =>
    { number := 162
      kind := .ambiguous
      about :=
        [ std .III [3, 62] "the instruction variant table (\"Store value of type int32 into memory at address\"), printed page 388"
        , std .III [3, 62] "Description (\"all of the other stind instructions are shortcuts for a stobj instruction that specifies the corresponding built-in value class\"; \"Type-safe operation requires that the stind instruction be used in a manner consistent with the type of the pointer.\")"
        , std .III [3, 62] "Correctness and Verifiability"
        , std .III [4, 29] "Verifiability, last sentence (\"Finally, srcType shall be verifier-assignable-to typeTok.\")"
        , std .I [12, 1, 1, 2] "paragraph 1 (\"references shall only be used on operations that indicate that they operate on reference types (e.g., ceq and ldind.ref), or on operations whose metadata indicates that references are allowed\")"
        , std .I [8, 7, 3] "rules 3-5" ]
      summary := "Neither the Correctness nor the Verifiability paragraph of stind mentions the type \
        that the form names. How is that type related to the value, and to the type T pointed to? \
        The Description calls the numeric forms shortcuts for stobj, and stobj compares the value \
        with its type operand. §I.12.1.1.2 limits the operations that an object reference may be \
        used on, and a numeric form indicates no reference type. Both authors raised this, and answered differently."
      workingChoice := "The value is compared with T only, as both paragraphs say. A native int \
        value stored by stind.i4 through an int32& is accepted, since native int is \
        verifier-assignable-to int32. The type that the form names is assignable-to T, and a \
        failure is unverifiable, since the Description speaks of type-safe operation. The \
        section names neither direction between the two types. For the numeric forms the choice \
        makes no difference: where one is assignable-to the other, they have one intermediate \
        type or are related by rule 4 of §I.8.7.3, which holds both ways (\"or vice-versa\"). \
        That is argued. Through a \
        native int nothing is compared, and stind.i4 of an object reference is only unverifiable \
        there."
      alternatives :=
        [ { reading := "Author 1's rule: the value has the type that the variant table names, so \
              that stind.i4 of a native int is invalid. It is not taken, because the same table \
              says \"of type int8\" for stind.i1, and no value on the stack has that type."
            effect := .rejectsMore }
        , { reading := "By the shortcut and §I.12.1.1.2: the value is also verifier-assignable-to the \
              type that the form names, or the instruction is invalid, whatever the address is. \
              stind.i4 of an object reference through a native int is then invalid, where the \
              working choice makes it unverifiable. So is stind.i4 of an int64 through an int64&. A \
              native int stored by stind.i4 stays accepted, since it is verifier-assignable-to \
              int32. Nothing that the working choice accepts is rejected: there the value is \
              verifier-assignable-to T, and T and the type of the form are assignable-to each \
              other, by rule 3 of §I.8.7.3 or, for an int32 and a native int, by rule 4. That is \
              argued."
            effect := .verdictOnly }
        , { reading := "As the two paragraphs are printed, the type that the form names is not \
              related to T. stind.i4 of an int64 through an int64& is then accepted."
            effect := .acceptsMore } ] }
  | .byrefLikeElement =>
    { number := 163
      kind := .conflict
      about :=
        [ std .I [8, 2, 1, 1] "last paragraph (\"The use of these types for fields, method return types, the element type of an array, or in boxing is not verifiable (§I.8.8).\")"
        , .augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1]
        , std .II [10, 1, 7] "the production GenParAttribs and the meaning of each special constraint, none of which is about byref-like types; the augments document adds one"
        , .augment "ByRefLike types in generics" "II.10.1.7" .II [10, 1, 7]
        , std .III [4, 20] "Description, sentence 4 (\"The elements of an array can be any type, including value types.\")" ]
      summary := "The 6th edition says that an array of one of two byref-like types is \"not \
        verifiable\". The augments document replaces that sentence and says that byref-like types \
        \"have the same restrictions as byrefs\", which \"cannot be used … as the element type of \
        an array\". Is newarr of a byref-like type invalid? And is it so for a generic parameter \
        that allows byref-like types? Both authors raised both questions. They answered alike on \
        the first, and differently on the second."
      workingChoice := "Invalid, for both: the amended text puts byref-like types under the \
        restrictions of managed pointers, and a parameter that allows one may be one."
      alternatives :=
        [ { reading := "Unverifiable, as the 6th edition says of the two types it names, and as for \
              box (finding F-142)."
            effect := .verdictOnly }
        , { reading := "Author 1's: a generic parameter is not a byref-like type, whatever its \
              constraints, and newarr with it as element type is accepted."
            effect := .acceptsMore } ] }
  | .constructorArguments =>
    { number := 164
      kind := .conflict
      about :=
        [ std .III [4, 21] "Correctness (\"the arguments on the stack are assignable-to (§I.8.7.3) the parameters of the constructor\")"
        , std .III [4, 21] "Verifiability of creation of non-delegate objects, item 3"
        , std .I [8, 7, 3] "paragraph 2 (\"A location type T is assignable-to a location type U\")"
        , std .III [1, 8, 1, 2, 3] "the note after the rules (\"verifier-assignable-to extends assignable-to to deal with types that can occur only on the stack, namely boxed types, controlled-mutability managed pointer types, and the null type.\")"
        , std .III [1, 8, 1, 2, 1] "paragraph 3"
        , std .III [1, 6] "paragraph 2" ]
      summary := "The Correctness paragraph of newobj asks that the arguments be assignable-to the \
        parameters. That relation is defined on the types of locations, and relates no boxed value \
        and no null to a parameter. Item 3 of the Verifiability paragraph asks for \
        verifier-assignable-to, which does. Both authors raised this, and answered differently."
      workingChoice := "Author 1's: an argument is correct if it is verifier-assignable-to its \
        parameter, or is a native int for a parameter of managed pointer type (§III.1.6). What is \
        verifiable is then correct. Findings F-109 and F-001 have the same question of the verdict, \
        and F-031 the same use of the word."
      alternatives :=
        [ { reading := "Author 2's: assignable-to as it is defined, with the null type allowed for a \
              parameter of a reference type. newobj with a boxed int32 for a parameter of type \
              object is then invalid, although item 3 accepts it."
            effect := .rejectsMore } ] }
  | .abstractClass =>
    { number := 165
      kind := .conflict
      about :=
        [ std .II [10, 1, 4] "\"abstract specifies that this type shall not be instantiated.\""
        , std .II [11] "paragraph 1 (\"an abstract class (§II.10.1.4) shall not be instantiated\")"
        , std .I [8, 9, 6, 2] "the paragraph on instances (\"It is an error to attempt to create an instance of an abstract object type, whether or not the type has abstract methods.\")"
        , std .III [4, 21] "Exceptions (\"System.InvalidOperationException is thrown if ctor’s class is abstract.\")"
        , std .III [4, 21] "Correctness and Verifiability"
        , std .III [3, 19] "Verifiability, item e (\"the method is not abstract (i.e., it has an implementation)\")" ]
      summary := "May newobj name a constructor of an abstract class? §II.10.1.4 and §II.11 say that \
        such a class \"shall not be instantiated\". §III.4.21 gives an exception for it, and \
        neither its Correctness nor its Verifiability paragraph states the condition, where the \
        section of call has such a condition for a method. §I.8.9.6.2 calls the attempt to create \
        an instance \"an error\", and does not say of what kind: that fits a rejection, and it fits \
        an exception when the instruction is run. Author 2 raised this. Author 1's draft \
        accepts the instruction, and notes the exception."
      workingChoice := "Invalid. That is two decisions. The first is to reject the instruction and \
        not to accept it: the text gives no ground to choose, and by convention C-3 the reading \
        that accepts less is taken. The second is that the rejection is invalid and not \
        unverifiable. C-3 does not decide that. It rests on the words \"shall not be \
        instantiated\" of §II.10.1.4 and §II.11, which say nothing of verification. The maintainer \
        has not ruled."
      convention := some .C3
      alternatives :=
        [ { reading := "Author 1's: the instruction is accepted, and throws an exception when it is \
              run."
            effect := .acceptsMore }
        , { reading := "It is unverifiable and not invalid."
            effect := .verdictOnly } ] }
  | .nullTarget =>
    { number := 166
      kind := .conflict
      about :=
        [ std .III [4, 21] "Verifiability of interface dispatch delegate creation for static and instance methods, item 2a"
        , std .III [4, 21] "Verifiability of virtual dispatch delegate creation, item 6"
        , std .III [1, 8, 1, 2, 1] "paragraph 3"
        , std .II [14, 6] "the list of the delegate methods, item 1 (\"the first argument shall be an instance of the class (or one of its derived classes) that defines the target method\")"
        , std .II [14, 6] "the paragraph after the example, sentence 2 (\"it shall be null if the method is a static method\")" ]
      summary := "May a delegate be made for an instance method with a target of the null type? \
        Items 2a and 6 of §III.4.21 ask that the target be verifier-assignable-to the this \
        signature, and the null type is, where that is a reference type. §II.14.6 says that the \
        first argument \"shall be an instance of the class\", and keeps null for a static method. \
        Author 2 raised this. Author 1's draft accepts null, and does not mention the question."
      workingChoice := "Accepted, by the two items and the rule on the null type. The sentence of \
        §II.14.6 is about the call of the constructor when it is made."
      alternatives :=
        [ { reading := "Author 2's: a target known to be null is invalid for an instance method."
            effect := .rejectsMore } ] }
  | .ldftnVirtual =>
    { number := 167
      kind := .conflict
      about :=
        [ std .III [4, 21] "Verifiability of interface dispatch delegate creation for static and instance methods, items 1 and 6"
        , std .III [3, 19] "Verifiability, the paragraph on a non-final virtual method (\"When using the call opcode to call a non-final virtual method on an instance other than a boxed value type\")"
        , std .II [14, 5] "paragraph 1, sentence 2 (\"A pointer to a static or instance method is obtained with the ldftn instruction, while a pointer to a virtual method is obtained with the ldvirtftn instruction.\")"
        , std .II [15, 2] "the paragraph on abstract virtual methods (\"the address of an abstract virtual method shall be computed with the ldvirtftn instruction, and the ldftn instruction shall not be used\"), and the rationale after it"
        , .augment "Static Interface Methods" "II.15.2 Static, Instance and Virtual Methods (page 177)" .II [15, 2] ]
      summary := "For the sequence ldftn; newobj, item 1 asks that function be \"a methoddef, \
        methodref or methodspec metadata token for a static or non-virtual instance method\". \
        Item 6 then has a condition \"when function is a non-final virtual method\". Item 1 \
        excludes every virtual instance method. May a delegate be made in this way for one? Two \
        passages elsewhere point in opposite directions. §II.14.5 gives ldftn for \"a static or \
        instance method\" and ldvirtftn for \"a virtual method\", which speaks for item 1. \
        §II.15.2 forbids ldftn only for an abstract virtual method, and its rationale supposes it \
        for another: \"With a concrete virtual method there is always an implementation available \
        from the class that contains the definition, thus there is no need at runtime to have an \
        instance of a class available.\" That speaks for item 6. A static virtual method, which the \
        augments document adds, is a static method, and passes item 1. Both authors raised the \
        question, and answered differently."
      workingChoice := "Item 1 as printed: a virtual instance method makes the instruction \
        unverifiable. The text gives no ground to choose, and by convention C-3 the reading that \
        accepts less is taken. Item 6 is stated as well, for instance methods only: it mirrors the \
        paragraph of §III.3.19, which is about a call on an instance. A static virtual method takes a \
        null target, and the augments document says that a call of one \"doesn't involve any \
        instance or `this` pointer\". The maintainer has not ruled."
      convention := some .C3
      alternatives :=
        [ { reading := "Every virtual instance method may pass item 1, and one that is not final is \
              then subject to item 6. A delegate for a non-final virtual method with argument 0 as \
              its target is accepted, and one for a final virtual method with any target of the \
              class."
            effect := .acceptsMore }
        , { reading := "Author 2's: a non-final virtual method passes by item 6, as an exception to \
              item 1, and a final virtual method is rejected by item 1."
            effect := .acceptsMore }
        , { reading := "Author 1's, for static virtual methods: item 6 is taken by its letter, which \
              does not say that the method is an instance method. A delegate for a static virtual \
              method that is not final is then unverifiable, since its target is null and not \
              argument 0."
            effect := .rejectsMore } ] }
  | .delegatePointer =>
    { number := 168
      kind := .conflict
      about :=
        [ std .II [14, 6] "the list of the delegate methods, item 1 (\"the first having type System.Object, and the second having type System.IntPtr\"; \"the second argument shall be a method pointer to the method to be called\")"
        , std .II [14, 6, 1] "paragraph 2"
        , std .III [4, 21] "Correctness, and Verifiability (\"No other cases are verifiable.\")"
        , std .III [3, 41] "Verifiability"
        , std .III [1, 8, 1, 5] "the concluding note (\"See Partition II for the signature of delegates and a validity requirement regarding the signature of the method used in the constructor\")"
        , std .II [14, 6] "the paragraph after the example, last sentence (\"with a signature that matches that of the delegate class being instantiated\")"
        , std .II [14, 6, 1] "the sentence before the list of conditions (\"Delegates can only be verifiably bound to target methods where\")"
        , std .I [8, 9, 3] "paragraph 1 (\"methods on particular objects that are delegate-assignable-to (§II.14.6.1) the signature of the delegate\")" ]
      summary := "The constructor of a delegate has a second parameter of type native int, and takes \
        a method pointer for it. The Correctness paragraph of newobj asks that each argument be \
        assignable-to its parameter, and no rule relates a method pointer to native int. Which \
        second arguments are correct, and does it matter whether the instructions form one of the \
        two sequences? Both authors raised the first question. Finding F-121 has the neighbouring \
        question for the operand tables: there a method pointer is no native int. A second question \
        is what a signature that does not fit makes the instruction. The last sentence of §II.14.6 \
        asks for a method pointer whose signature \"matches\", and a note in §III.1.8.1.5 calls \
        what Partition II asks of the signature \"a validity requirement\". §II.14.6.1 states the \
        relation, and states it for a delegate that is \"verifiably bound\"."
      workingChoice := "A method pointer or a native int is correct for the parameter, in a sequence \
        or not. Outside the two sequences the instruction is unverifiable: \"No other cases are \
        verifiable.\" §II.14.6.1 has method pointers that come from other instructions than ldftn \
        and ldvirtftn (\"or one of the load IL instructions\"). Anything else is invalid. That \
        includes an int32: it is assignable-to native int, but §II.14.6 asks for a method pointer. \
        In a sequence the instruction before newobj pushes a method pointer, so no valid program \
        has another second argument there. The rule takes the sequence and the stack as separate \
        inputs. It relates the target on the stack to the function of the sequence. It does not check \
        that the second argument is the method pointer that the sequence produced, and accepts a \
        native int with a sequence. \
        A signature that does not fit makes the instruction unverifiable. The passages that \
        say what fits are §II.14.6.1 and item 5 of the two lists of §III.4.21, and both are \
        conditions of verification. §I.8.9.3 also asks that a method be delegate-assignable-to the \
        signature of the delegate, and refers to §II.14.6.1. The word \"matches\" names no relation, and the passage with \"validity\" \
        is a note. Outside the two sequences no signature is tested, since the state does not say \
        which method the pointer is for."
      alternatives :=
        [ { reading := "Author 1's: a method pointer is correct only within a sequence, so a delegate \
              made from one that was stored and loaded again is invalid. Outside a sequence the \
              working choice makes it unverifiable, so only the verdict changes."
            effect := .verdictOnly }
        , { reading := "Author 2's: the second argument shall be a method pointer, so a delegate \
              made from a native int is invalid. Outside a sequence only the verdict changes. For \
              the rule alone, a native int given with a sequence is accepted by the working choice \
              and rejected here. No valid program supplies that input."
            effect := .rejectsMore }
        , { reading := "A method pointer is correct, and so is every argument that is \
              assignable-to native int, an int32 included. Outside a sequence only the verdict changes: the instruction is unverifiable \
              and not invalid. For the rule alone, an int32 given with a sequence is rejected by \
              the working choice and accepted here. No valid program supplies that input."
            effect := .acceptsMore }
        , { reading := "The Correctness paragraph by its letter: a method pointer is not \
              assignable-to native int, and every delegate made from one is invalid."
            effect := .rejectsMore }
        , { reading := "Recorded by author 2, who did not take it: §II.14.6 also asks for a method \
              pointer \"with a signature that matches that of the delegate class being \
              instantiated\", and the note of §III.1.8.1.5 speaks of validity, so a function whose signature is not delegate-assignable-to that of \
              the delegate makes the instruction invalid, and not only unverifiable."
            effect := .verdictOnly } ] }
  | .virtualOnType =>
    { number := 169
      kind := .ambiguous
      about :=
        [ std .III [4, 21] "Verifiability of virtual dispatch delegate creation, items 1, 2 and 6"
        , std .II [14, 6] "the list of the delegate methods, item 1"
        , std .II [11] "the last paragraph, on null (\"even though it is not an instance of any particular class\")" ]
      summary := "For the sequence dup; ldvirtftn; newobj, item 2 asks for \"a virtual method on type \
        T\", T being the type of the target. Is that a method that T declares, or one that T has? \
        Author 1 raised this. Author 2 takes it as a fact given as input, and asks besides that \
        the target be an instance of the declaring class, as a condition of validity (§II.14.6)."
      workingChoice := "One that T has: function is a virtual instance method, and the target is \
        verifier-assignable-to its this signature (item 6). Nothing more is tested. Author 2 \
        takes two facts as input. The second, that the target is an instance of the class, can be \
        false where item 6 holds: a null target is the case. Whether it can be false for another \
        target, and whether the first, that the method is on the type of the target, can be false \
        there at all, could not be settled."
      alternatives :=
        [ { reading := "One that T itself declares: a delegate for a virtual method that T inherits \
              is then unverifiable."
            effect := .rejectsMore }
        , { reading := "Author 2's: the target is an instance of the class that defines the method, \
              or the instruction is invalid. A null is no instance of a class (§II.11), so a \
              delegate with a target of the null type, which the working choice accepts (finding \
              F-166), is rejected."
            effect := .rejectsMore } ] }
  | .delegateBranch =>
    { number := 170
      kind := .ambiguous
      about :=
        [ std .III [4, 21] "Verifiability of virtual dispatch delegate creation, item 7 (\"no branch instructions target the ldvirtftn or newobj instructions within the sequence\")"
        , std .III [1, 8, 1, 5] "paragraph 2 (\"The verification algorithm shall fail if a branch target is within these instruction sequences (other than at the start of the sequence).\")"
        , std .III [1, 7, 3] "paragraph 1 (\"The starting address of a protected block, filter clause, or handler shall be a valid branch target\")"
        , std .I [12, 4, 2, 8, 1] "the paragraphs on entry (\"it is not valid for control to fall through into such blocks\"; \"at which time the evaluation stack shall be empty\")" ]
      summary := "Which entries into a sequence that makes a delegate count as branch targets? \
        Author 2 raised this; author 1's draft gives the same answer without mentioning it."
      workingChoice := "The targets of branch instructions, as the numbered items say."
      alternatives :=
        [ { reading := "The start of a protected block, a filter or a handler counts as well, since \
              §III.1.7.3 calls it a branch target. For the rule alone, a sequence with one inside it \
              is then unverifiable. No valid method shows the difference. Inside a sequence the \
              stack holds a target or a method pointer, and control falls through from one \
              instruction to the next. By §I.12.4.2.8.1 control may not fall through into a filter \
              or a handler, and into a protected block only with an empty stack."
            effect := .rejectsMore } ] }
  | .newobjResult =>
    { number := 171
      kind := .ambiguous
      about :=
        [ std .III [4, 21] "Verifiability of creation of non-delegate objects, last sentence (\"Verification tracks the type of obj as T.\")"
        , std .I [8, 7] "Definitions, \"The intermediate type of a type T\""
        , std .III [1, 8, 1, 2, 1] "paragraph 1" ]
      summary := "newobj of a constructor of a built-in value type leaves a value on the stack that \
        is tracked \"as T\". Is that T itself, or its intermediate type, as a load would push? \
        Author 2 raised this; author 1's draft gives the same answer without mentioning it."
      workingChoice := "T itself, as the sentence says: newobj of a constructor of unsigned int32 \
        pushes unsigned int32."
      alternatives :=
        [ { reading := "The intermediate type of T: int32 in the example. The rules here ask for the \
              kind of a value (`Numeric.kindOf`), which is the same for both, and the relations \
              treat a type and its intermediate type alike. So no verdict is known to change. That \
              is argued, and not proved in the library."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. Its other reading changes the name of the type \
        that newobj pushes for a built-in value type, and no verdict that is known. Author 2 \
        recorded that it accepts more, since author 2's rule for newarr took no short integer as a \
        count; the rule here takes one." }
  | .refElement =>
    { number := 172
      kind := .ambiguous
      about :=
        [ std .III [4, 27] "Correctness (\"the type in the instruction is array-element-compatible-with its declared element type\")"
        , std .III [4, 27] "the instruction variant table, stelem.ref, printed page 425"
        , std .III [4, 27] "Description, paragraph 4 (\"Note that stelem.ref implicitly casts value to the element type of array before assigning the value to the array element.\")" ]
      summary := "The Correctness paragraph compares \"the type in the instruction\" with the element \
        type of the array. stelem.ref names no type. What is asked of the element type? Both \
        authors raised this and answered alike."
      workingChoice := "That it is a reference type (§I.8.7): the instruction stores an object \
        reference, and casts it to the element type when it is run."
      alternatives :=
        [ { reading := "The type in the instruction is System.Object, which shall be \
              array-element-compatible-with the element type. stelem.ref to an array of strings is \
              then invalid."
            effect := .rejectsMore }
        , { reading := "Nothing is asked. stelem.ref of a class to an array of int32 is then only \
              unverifiable, by the Verifiability paragraph. And stelem.ref of a null to one, which \
              fails no other condition, is accepted."
            effect := .acceptsMore } ] }
  | .nullArray =>
    { number := 173
      kind := .ambiguous
      about :=
        [ std .III [4, 27] "Verifiability, item 1 (\"the tracked type of array is T[], for some T\")"
        , std .III [4, 27] "Exceptions (\"System.NullReferenceException is thrown if array is null.\")"
        , std .III [4, 27] "Correctness (\"Correct CIL requires that array be a zero-based, one-dimensional array\")"
        , std .III [1, 8, 1, 2, 1] "paragraph 3"
        , std .III [4, 26] "Correctness (\"array shall be null or a single dimensional array.\"), and Verifiability, item 1"
        , std .III [4, 7] "Correctness (\"array shall be either null or a single dimensional, zero-based array.\"), and Verifiability, item 1" ]
      summary := "May the array of stelem.ref be a value of the null type? The tracked type is then \
        T[] for no T. The sections of stelem and ldelem allow null in their Correctness \
        paragraphs, and have the same words on T[] in their Verifiability paragraphs. Both authors \
        raised this, and answered differently."
      workingChoice := "Author 2's: accepted. §III.1.8.1.2.1 allows the null type where a value of a \
        reference type is required, and the Exceptions paragraph says what happens. The index and \
        the value are tested as for any array; what compares the value with T is not."
      alternatives :=
        [ { reading := "Author 1's: the null type is not T[] for any T, and the permission is for a \
              value of \"some particular reference type\". stelem.ref with a null array is \
              unverifiable."
            effect := .rejectsMore } ] }
  | .boxedElement =>
    { number := 174
      kind := .ambiguous
      about :=
        [ std .III [4, 27] "Verifiability, item 2 (\"for stelem.ref the tracked type of value is a reference type and is (array-element-)compatible-with T\")"
        , std .I [8, 7] "Definitions, \"A type T is a reference type if and only if\", and the note after them"
        , std .I [8, 7, 1] "array-element-compatible-with"
        , std .III [1, 8, 1, 2, 3] "the note after the rules" ]
      summary := "May a boxed value be stored by stelem.ref? A boxed type is not a reference type by \
        §I.8.7, and array-element-compatible-with relates it to no class. So a boxed int32 cannot be \
        stored in an array of object in verifiable code, by the letter. Author 2 raised this. \
        Author 1's draft gives the same answer, and does not say so."
      workingChoice := "By the letter: unverifiable. A value of the null type is accepted \
        (§III.1.8.1.2.1). Whether the relation is array-element-compatible-with or compatible-with, \
        which the parenthesis leaves open, makes no difference for a value of a reference type; \
        that is argued."
      alternatives :=
        [ { reading := "The value is compared as verifier-assignable-to does, which takes a boxed \
              value to its base class and its interfaces. stelem.ref of a boxed int32 to an array of \
              object is then accepted."
            effect := .acceptsMore } ] }
  | .literalHandle =>
    { number := 175
      kind := .ambiguous
      about :=
        [ std .I [8, 6, 1, 2] "the item on the literal constraint (\"Fields that are so marked are not permitted to be referenced from CIL (they shall be in-lined to their constant value at compile time), but are available using reflection and tools that directly deal with the metadata.\")"
        , std .III [4, 17] "Description (\"The value pushed on the stack can be used in calls to reflection methods in the system class library\")"
        , std .II [16, 1, 2] "the paragraph on literal (\"literal fields become part of the metadata, but cannot be accessed by the code.\")" ]
      summary := "May ldtoken name a literal field? §I.8.6.1.2 says that such a field is \"not \
        permitted to be referenced from CIL\", and that it is \"available using reflection\". \
        ldtoken names the field in CIL, and pushes a handle that is for use by reflection. Neither \
        author raised this. Neither draft has a condition, so both accept it."
      workingChoice := "Accepted. ldtoken does not access the field: it gives the handle by which \
        reflection reaches it, and §I.8.6.1.2 allows that. ldflda, ldsfld and stfld do access the \
        field, and are invalid for a literal one."
      alternatives :=
        [ { reading := "§I.8.6.1.2 is taken by its letter: a token in the instruction is a reference \
              from CIL, whatever it is used for. ldtoken of a literal field is then invalid."
            effect := .rejectsMore } ] }
  | .valueTypeTarget =>
    { number := 176
      kind := .conflict
      about :=
        [ std .II [14, 6] "the list of the delegate methods, item 1 (\"the first having type System.Object\"; \"the first argument shall be an instance of the class (or one of its derived classes) that defines the target method\")"
        , std .II [14, 6] "the paragraph after the example, sentence 2 (\"The first argument to the constructor shall be the object on which the method is to be called\")"
        , std .II [14, 6, 1] "paragraph 2 (\"an object reference, if the target is an instance method\"), and the list of conditions for a binding, item 2"
        , std .III [4, 21] "Correctness, and Verifiability of virtual dispatch delegate creation, item 6"
        , std .III [4, 21] "Verifiability of interface dispatch delegate creation for static and instance methods, items 2a and 6"
        , std .I [8, 6, 1, 5] "the item on the type of the this pointer, sub-items 2 and 3"
        , std .I [8, 9, 7] "item 1, paragraphs 1 and 2"
        , std .II [13, 3] "paragraph 2 (\"instance and virtual methods of value types shall be coded to expect a managed pointer\")" ]
      summary := "Can a delegate be made verifiably for an instance method of a value type V? \
        §II.14.6 gives the constructor of a delegate a first parameter of type System.Object, and \
        says that its argument is the object on which the method is to be called. §II.14.6.1 speaks \
        of \"an object reference, if the target is an instance method\", and makes no exception for \
        a value type. Both that section and the two lists of §III.4.21 ask that the target be \
        verifier-assignable-to the this signature of the method. For a method of V that is not \
        virtual §I.8.6.1.5 and §I.8.9.7 give V& for that signature. By the letter no target then \
        suits. A V& is not verifier-assignable-to System.Object, so newobj of the delegate is \
        invalid. Neither boxed V nor null is verifier-assignable-to V&, so with one of them it is \
        unverifiable. For a virtual method of V the answer depends on its this signature. \
        §I.8.6.1.5 gives boxed V, which boxed V suits, and §II.13.3 speaks for V&, which it does \
        not. Findings F-102 and F-268 have that question. Item 6 of the list for ldftn speaks of a \
        target that is a boxed value type, and so supposes that there can be one. A method that is \
        named on System.Object, or on another base class or an interface of boxed V, has that type \
        for its this signature, and boxed V suits it. The project's advisor raised this after the \
        drafts were reconciled. Neither author's draft mentions it."
      workingChoice := "By the letter, with no exception for a value type: the target is \
        verifier-assignable-to the this signature of function, and correct for a parameter of type \
        System.Object. The this signature is an input of the rule. Where it is V&, no target makes \
        a verifiable delegate. For a method of V that is not virtual the input is V&. For a virtual \
        one, after dup; ldvirtftn, a boxed V is accepted if the input is boxed V, and \
        unverifiable if it is V&, which is what the working choices of F-102 and F-268 give. After \
        ldftn a virtual method is unverifiable in any case (finding F-167)."
      alternatives :=
        [ { reading := "The object on which the method is called is the boxed V, since \"A class \
              definition for a value type defines both the (unboxed) value type and the associated \
              boxed type\" (§I.8.9.7), and a call through the delegate passes the method a pointer \
              to the value in it. For a target, the this signature of every instance method of V is \
              then read as boxed V. A delegate for such a method with a boxed V as its target is \
              accepted, after ldftn for a method that is not virtual, and after dup; ldvirtftn for \
              a virtual one. Nothing that the working choice accepts is rejected, since it accepts \
              no target where the this signature is V&. Against this reading, §II.13.3 states the \
              conversion of a boxed value to a managed pointer for a virtual method only."
            effect := .acceptsMore }
        , { reading := "The same for a virtual method only, by sub-item 3 of §I.8.6.1.5 and by the \
              conversion of §II.13.3. A boxed V is then the target of a verifiable delegate after \
              dup; ldvirtftn, also where the working choices of F-102 and F-268 give V&. For a \
              method that is not virtual there is still no verifiable delegate."
            effect := .acceptsMore } ] }

instance : Findings FindingId where
  info := FindingId.info
  all :=
    [ .uninitThis, .boxReference, .byrefLikeBox, .enumInit, .width, .pastEnd, .byrefParameter
    , .isinstTarget, .isinstResult, .operandKind, .nativeTarget, .fieldToken, .fieldObject
    , .fieldHolder, .addressUninitThis, .fieldAccess, .controlledField, .refFieldAddress
    , .refFieldStore, .storeUninitThis, .storedValue, .initOnlyStore, .storeSuffix
    , .byrefLikeElement, .constructorArguments, .abstractClass, .nullTarget, .ldftnVirtual
    , .delegatePointer, .virtualOnType, .delegateBranch, .newobjResult, .refElement, .nullArray
    , .boxedElement, .literalHandle, .valueTypeTarget ]

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

/-- A finding that a clause of these families may cite. -/
inductive Cited where
  /-- A finding of this module. -/
  | own (f : FindingId)
  /-- A finding of `Codicil/Types/Findings.lean`. -/
  | types (f : Types.FindingId)
  /-- A finding that `ldind` states: F-011, F-022 or F-027. -/
  | ldind (f : Ldind.FindingId)
  /-- A finding of the loads and stores. -/
  | loads (f : LoadsStores.FindingId)
  /-- A finding of the numeric instructions. -/
  | numeric (f : Numeric.FindingId)
  deriving DecidableEq, Repr

instance : Findings Cited where
  info
    | .own f => Findings.info f
    | .types f => Findings.info f
    | .ldind f => Findings.info f
    | .loads f => Findings.info f
    | .numeric f => Findings.info f
  all :=
    (Findings.all (F := FindingId)).map .own ++ (Findings.all (F := Types.FindingId)).map .types
      ++ (Findings.all (F := Ldind.FindingId)).map .ldind
      ++ (Findings.all (F := LoadsStores.FindingId)).map .loads
      ++ (Findings.all (F := Numeric.FindingId)).map .numeric

/-! ## The findings that a test of a relation depends on -/

/-- Any value on the stack against any type of a location, by verifier-assignable-to: the
findings of `LoadsStores.relationFindings`. -/
def relationFindings : List Cited :=
  [ .ldind .unmanagedPointer, .types .vectorsInRule6, .types .boxedParamAssignable
  , .types .referenceTypes, .types .reducedItself, .types .leastRelation
  , .types .constraintVariable, .types .unconstrainedBoxedParam, .types .parameterCount
  , .types .callingConvention, .types .immediateBaseClass, .types .explicitReceiver
  , .types .voidResult, .types .methodPointerLocations, .types .signatureDirections ]

/-- Two types of locations, by assignable-to. F-031, F-036, F-040, F-041 and F-045 are about
values that occur only on the stack, and are not among them. -/
def assignFindings : List Cited :=
  [ .ldind .unmanagedPointer, .types .vectorsInRule6, .types .reducedItself
  , .types .leastRelation, .types .parameterCount, .types .callingConvention
  , .types .explicitReceiver, .types .voidResult, .types .methodPointerLocations
  , .types .signatureDirections ]

/-- A type of a location against a built-in numeric type, by assignable-to. -/
def numericFindings : List Cited :=
  [.ldind .unmanagedPointer, .types .reducedItself, .types .leastRelation]

/-- A value against the type that declares a field, a class or a value type, by
verifier-assignable-to. -/
def ownerFindings : List Cited := [.types .leastRelation, .types .constraintVariable]

/-- The target of a delegate against the `this` of a method, by verifier-assignable-to. -/
def targetFindings : List Cited :=
  [ .types .vectorsInRule6, .types .leastRelation, .types .constraintVariable
  , .types .unconstrainedBoxedParam, .types .immediateBaseClass ]

/-- A value against the element type of a vector, by array-element-compatible-with. -/
def elementFindings : List Cited :=
  [ .types .vectorsInRule6, .types .referenceTypes, .types .reducedItself, .types .leastRelation
  , .types .parameterCount, .types .callingConvention, .types .explicitReceiver
  , .types .voidResult, .types .methodPointerLocations, .types .signatureDirections ]

/-- The findings that the type a load pushes depends on. -/
def pushedFindings : List Cited := [.ldind .unmanagedPointer, .types .reducedItself]

/-! ## Sources that several families cite -/

/-- For the clause that the stack holds what the instruction takes. -/
def stackSources : List (Source Cited) := [.text LoadsStores.diagram, .text LoadsStores.stackHolds]

/-- The same, for an instruction that takes two operands. -/
def stackSourcesOfTwo : List (Source Cited) :=
  [.text LoadsStores.diagramOfTwo, .text LoadsStores.stackHolds]

/-- For the clause that a token is one of the three that name a type. -/
def typeTokenSources : List (Source Cited) :=
  [ .text (std .III [1, 9] "paragraph 1")
  , .text (std .II [23, 2, 14] "the grammar of TypeSpecBlob, which has no production for a generic parameter or for a built-in value type; the augments document says that a TypeSpec may name other types than those listed")
  , .text (.augment "Signatures" "5. TypeSpecs can encode more than specified" .II [23, 2, 14]) ]

/-- Which types count as native int, and the findings on them. -/
def nativeSources : List (Source Cited) :=
  [ .text (std .I [12, 1, 1, 1] "last paragraph (\"these types are translated into type native unsigned int for use by the VES\")")
  , .text (std .III [1, 1] "the list of basic CLI types")
  , .finding (.numeric .methodPointer)
  , .finding (.numeric .unmanagedKind) ]

/-- Which types count as O, and the findings on them. -/
def referenceSources : List (Source Cited) :=
  [ .text (std .III [1, 1] "the list of basic CLI types (\"Object references (O) without distinction between the type of object referenced.\")")
  , .text (std .III [1, 8, 1, 2, 1] "paragraphs 2-3 (arrays, and the null type)")
  , .text (std .I [8, 2, 4] "paragraph 1 (\"A boxed type is an object type and a boxed value is an object.\")")
  , .finding (.numeric .genericOperand) ]

/-- For the clause that no operand is an uninitialized `this`. -/
def initializedSources : List (Source Cited) :=
  [.text LoadsStores.uninitThis, .finding (.own .uninitThis)]

/-- For the clause on access to a field. -/
def accessSources : List (Source Cited) :=
  [ .text (std .I [8, 8] "paragraph 2, sentence 3 (\"Type-safe implementations only access locations that are both visible and accessible to them.\")")
  , .text (std .I [8, 5, 3] "whole section")
  , .finding (.own .fieldAccess) ]

/-- For the clause that says that a pointer past the end is not tested. -/
def dereferenceSources : List (Source Cited) :=
  [ .text (.augment "Ref Fields" "III.1.1.5.2" .III [1, 1, 5, 2])
  , .text (std .III [1, 8, 1, 1] "the paragraph on data values")
  , .finding (.own .pastEnd) ]

/-- Why a pointer past the end is not tested. -/
def dereferenceLeftOut : String :=
  "\"Managed pointers which point at the address just past the end of an object, or the address \
   where an element just past the end of an array would be stored, are permitted but not \
   dereferenceable.\" (the augments document, on §III.1.1.5.2). Whether a pointer is one of these \
   is a property of the value when the program runs, like its alignment, and the state does not \
   carry it. A null pointer throws an exception."

/-- For the clause that says that the origin of an address is not tested: a byref parameter. -/
def parameterSources : List (Source Cited) :=
  [ .text (std .I [12, 4, 1, 5, 2] "last paragraph (\"byref parameters shall only be passed to other methods or referenced via the appropriate stind or ldind instructions\"), and the list of instructions that support byref parameters")
  , .finding (.own .byrefParameter) ]

/-- For the same clause: the address of an init-only field. -/
def initOnlyHomeSources : List (Source Cited) :=
  [ .text (std .II [16, 1, 2] "the paragraph on initonly, and the note after it (\"However, such code is not valid.\")")
  , .finding (.own .initOnlyStore) ]

/-- Why the origin of an address is not tested. -/
def originLeftOut : String :=
  "The type of an address does not show where the address came from, and the state does not carry \
   it."

/-- What a token names is input. -/
def tokenLeftOut : String :=
  "What the token names is input. That a token names something at all is tested. That its row, its \
   signature and its instantiation are well formed is a matter of the metadata (Partition II)."

/-! ## What a token names -/

/-- The kind of a metadata token, as the sections of the instructions name it (§III.1.9). A
fieldref and a methodref are rows of one table (§II.22.25), and the sections tell them apart. -/
inductive TokenKind where
  | typeDef | typeRef | typeSpec
  | fieldDef | fieldRef
  | methodDef | methodRef | methodSpec
  /-- Any other table, or the heap of user strings. -/
  | other
  deriving DecidableEq, Repr

/-- "a typedef, typeref, or typespec" -/
def TokenKind.isType : TokenKind → Bool
  | .typeDef | .typeRef | .typeSpec => true
  | _ => false

/-- "a fieldref or fielddef" -/
def TokenKind.isField : TokenKind → Bool
  | .fieldDef | .fieldRef => true
  | _ => false

/-- "a methoddef, methodref or methodspec" -/
def TokenKind.isMethod : TokenKind → Bool
  | .methodDef | .methodRef | .methodSpec => true
  | _ => false

/-- What a rule reads of the field that a token names. All of it is input. -/
structure Field where
  /-- "the Class of field": the type that declares it. -/
  owner : Ty
  /-- The type of the field. -/
  type : Ty
  isStatic : Bool
  /-- Marked `literal` (§II.16.1.2): the field is a constant, and does not exist at run time. -/
  literal : Bool
  /-- Marked `initonly` (§II.16.1.2). -/
  initOnly : Bool
  /-- It holds an object reference, and another field overlaps it. -/
  overlappedObjectRef : Bool
  /-- It is accessible from the method that holds the instruction (§I.8.5.3). For family access
  the additional requirement of §I.8.5.3.2 on the item it is reached through is not included. -/
  accessible : Bool
  /-- Every field that overlaps it is accessible from that method. -/
  overlapsAccessible : Bool
  deriving DecidableEq

/-- What a rule reads of the constructor that a token names. All of it is input. -/
structure Ctor where
  /-- The type that declares it. -/
  owner : Ty
  /-- The types of its parameters, without `this`. -/
  params : List Ty
  /-- It is marked as an instance constructor (§II.10.5.1). -/
  isCtor : Bool
  /-- Its type is abstract (§II.10.1.4). -/
  isAbstract : Bool
  /-- It is accessible from the site of the instruction (§I.8.5.3). -/
  accessible : Bool
  deriving DecidableEq

/-! ## What a pointer points to -/

/-- `t` is a managed pointer to `v`, an ordinary or a controlled-mutability one
(§III.1.8.1.2.2, paragraph 2, items 1-2). -/
def Points (t v : Ty) : Prop := t = .byref v ∨ t = .controlled v

/-- The executable form of `Points`. -/
def points : Ty → Option Ty
  | .byref v | .controlled v => some v
  | _ => none

theorem points_iff (t v : Ty) : Points t v ↔ points t = some v := by
  cases t <;> simp [Points, points]

/-- A value that is a managed pointer is of kind &. -/
theorem kindOf_points (t v : Ty) (h : Points t v) : Numeric.kindOf t = some .managed := by
  rcases h with rfl | rfl <;> rfl

/-- And a value of kind & is a managed pointer to something. -/
theorem points_of_kindOf (t : Ty) (h : Numeric.kindOf t = some .managed) : ∃ v, Points t v := by
  cases t with
  | byref v => exact ⟨v, .inl rfl⟩
  | controlled v => exact ⟨v, .inr rfl⟩
  | integer w _ => cases w <;> cases h
  | enumeration _ w _ => cases w <;> cases h
  | named k _ _ => cases k <;> cases h
  | boxed v => simp only [Numeric.kindOf] at h; split at h <;> cases h
  | _ => cases h

/-- The value is an address: a native int, or a managed pointer of either sort. -/
def Address (t : Ty) : Prop := Numeric.KindOf t .nativeInt ∨ Numeric.KindOf t .managed

/-- The executable form of `Address`. -/
def address (t : Ty) : Bool :=
  match Numeric.kindOf t with
  | some .nativeInt | some .managed => true
  | _ => false

theorem address_iff (t : Ty) : Address t ↔ address t = true := by
  unfold Address address
  rw [Numeric.kindOf_iff, Numeric.kindOf_iff]
  cases h : Numeric.kindOf t with
  | none => simp
  | some k => cases k <;> simp

/-- The value is a count or an index: an int32 or a native int. -/
def Count (t : Ty) : Prop := Numeric.KindOf t .int32 ∨ Numeric.KindOf t .nativeInt

/-- The executable form of `Count`. -/
def count (t : Ty) : Bool :=
  match Numeric.kindOf t with
  | some .int32 | some .nativeInt => true
  | _ => false

theorem count_iff (t : Ty) : Count t ↔ count t = true := by
  unfold Count count
  rw [Numeric.kindOf_iff, Numeric.kindOf_iff]
  cases h : Numeric.kindOf t with
  | none => simp
  | some k => cases k <;> simp

/-! ## The obj of a field instruction -/

/-- The type whose field `obj` reaches: what a managed pointer points to, and otherwise the type
itself. -/
def Holder (obj v : Ty) : Prop := Points obj v ∨ ((∀ x, ¬ Points obj x) ∧ v = obj)

/-- The executable form of `Holder`. -/
def holder (obj : Ty) : Ty := (points obj).getD obj

theorem holder_iff (obj v : Ty) : Holder obj v ↔ v = holder obj := by
  unfold Holder holder
  simp only [points_iff]
  cases points obj <;> simp [eq_comm]

/-- `obj` suits the class of the field (finding F-152): it is of the null type and the class is a
reference type; or it is a native int, of which nothing is tested; or the type it reaches is
compatible-with the class. -/
def ObjectSuits (p : Program) (rd : Reading) (obj owner : Ty) : Prop :=
  (obj = .null ∧ Reference owner) ∨ Numeric.KindOf obj .nativeInt ∨
    Holds p rd (.sig (holder obj) owner)

/-- `obj` has the field (finding F-153). For an instance field the type it reaches is
verifier-assignable-to the class that declares it, which the null type is where that is a
reference type. For a static field the two types are the same: they have one verification type,
since that is how a managed pointer names what it points to. -/
def HasField (p : Program) (rd : Reading) (obj : Ty) (f : Field) : Prop :=
  if f.isStatic then
    (obj = .null ∧ Reference f.owner) ∨ verificationIn rd (holder obj) = verificationIn rd f.owner
  else VerifierIn p rd (holder obj) f.owner

/-! ## The type that box and isinst track -/

/-- The type is a generic parameter. -/
def Parameter (t : Ty) : Prop := ∃ n, t = .param n

/-- The executable form of `Parameter`. -/
def parameter : Ty → Bool
  | .param _ => true
  | _ => false

theorem parameter_iff (t : Ty) : Parameter t ↔ parameter t = true := by
  cases t <;> simp [Parameter, parameter]

/-- `BoxedForm nullable t u`: for the type operand `t`, `box` and `isinst` track `u`. `nullable t`
is `some a` where `t` is `System.Nullable<a>` (§I.8.2.4), which the program gives. "When typeTok
represents a non-nullable value type or a generic parameter, the resulting type is “boxed”
typeTok; when typeTok is Nullable<T>, the resulting type is “boxed” T. When typeTok is a
reference type, the resulting type is typeTok." (§III.4.1, Verifiability) -/
inductive BoxedForm (nullable : Ty → Option Ty) : Ty → Ty → Prop where
  | ofNullable {t a : Ty} : nullable t = some a → BoxedForm nullable t (.boxed a)
  | ofValue {t : Ty} : nullable t = none → ValueType t → BoxedForm nullable t (.boxed t)
  | ofParameter {t : Ty} : nullable t = none → Parameter t → BoxedForm nullable t (.boxed t)
  | ofOther {t : Ty} : nullable t = none → ¬ ValueType t → ¬ Parameter t → BoxedForm nullable t t

/-- The executable form of `BoxedForm`. -/
def boxedForm (nullable : Ty → Option Ty) (t : Ty) : Ty :=
  match nullable t with
  | some a => .boxed a
  | none => if valueType t || parameter t then .boxed t else t

theorem boxedForm_iff (nullable : Ty → Option Ty) (t u : Ty) :
    BoxedForm nullable t u ↔ u = boxedForm nullable t := by
  constructor
  · intro h
    cases h with
    | ofNullable e => simp [boxedForm, e]
    | ofValue e v => simp [boxedForm, e, (valueType_iff _).1 v]
    | ofParameter e v => simp [boxedForm, e, (parameter_iff _).1 v]
    | ofOther e v w =>
      rw [valueType_iff] at v
      rw [parameter_iff] at w
      simp [boxedForm, e, v, w]
  · rintro rfl
    unfold boxedForm
    cases e : nullable t with
    | some a => exact .ofNullable e
    | none =>
      by_cases v : valueType t = true
      · simp only [v, Bool.true_or, ite_true]; exact .ofValue e ((valueType_iff t).2 v)
      · by_cases w : parameter t = true
        · simp only [w, Bool.or_true, ite_true]; exact .ofParameter e ((parameter_iff t).2 w)
        · simp only [v, w, Bool.or_false, Bool.false_eq_true, ite_false]
          exact .ofOther e (fun h => v ((valueType_iff t).1 h)) (fun h => w ((parameter_iff t).1 h))

/-- The type is boxable (§I.8.2.4): a value type other than a typed reference, a reference type
of §I.8.7, or a generic parameter. -/
def Boxable (t : Ty) : Prop := HasBoxedForm t ∨ Reference t

/-- The executable form of `Boxable`. -/
def boxable (t : Ty) : Bool := hasBoxedForm t || reference t

theorem boxable_iff (t : Ty) : Boxable t ↔ boxable t = true := by
  simp [Boxable, boxable, hasBoxedForm_iff, reference_iff]

/-! ## Three operands -/

/-- The three top items, the topmost first, and the rest. -/
def top3 : List Ty → Option (Ty × Ty × Ty × List Ty)
  | c :: b :: a :: rest => some (c, b, a, rest)
  | _ => none

theorem top3_iff (stack : List Ty) (c b a : Ty) (rest : List Ty) :
    top3 stack = some (c, b, a, rest) ↔ stack = c :: b :: a :: rest := by
  unfold top3
  split <;> simp_all

/-! ## Deciding a relation for the types a rule looks up -/

/-- A decision of one relation for the types that two lookups find, if both find one. No other
pair needs one. -/
abbrev Decides (p : Program) (rd : Reading) (judge : Ty → Ty → Fact) (src dst : Option Ty) :=
  ∀ (x : {t // t ∈ src}) (y : {t // t ∈ dst}), Decidable (Holds p rd (judge x.val y.val))

/-- The judgment of verifier-assignable-to, which compares verification types. `Decides` for it is
`LoadsStores.Decision`. -/
abbrev verifies (rd : Reading) (q r : Ty) : Fact :=
  .ver (verificationIn rd q) (verificationIn rd r)

/-- A condition on what a lookup finds, decided from a decision for what it finds. -/
@[instance_reducible] def onFound {α : Type} {P : α → Prop} (o : Option α)
    (d : ∀ x : {t // t ∈ o}, Decidable (P x.val)) : Decidable (∀ t ∈ o, P t) :=
  match o, d with
  | none, _ => isTrue fun _ h => nomatch h
  | some t, d =>
    match d ⟨t, rfl⟩ with
    | isTrue h => isTrue fun u e => by cases e; exact h
    | isFalse h => isFalse fun a => h (a t rfl)

theorem found {α β : Type} {o : Option α} {f : α → Option β} {v : α} {t : β} (hv : v ∈ o) (ht : t ∈ f v) :
    t ∈ o.bind f := by
  cases hv; exact ht

theorem mapped {α β : Type} {o : Option α} {f : α → β} {v : α} (hv : v ∈ o) : f v ∈ o.map f := by
  cases hv; rfl

theorem first2 {s : List Ty} {b a : Ty} {rest : List Ty} (h : (b, a, rest) ∈ top2 s) :
    b ∈ s[0]? ∧ a ∈ s[1]? := by
  cases s with
  | nil => cases h
  | cons x s => cases s with
    | nil => cases h
    | cons y s => cases h; exact ⟨rfl, rfl⟩

theorem first3 {s : List Ty} {c b a : Ty} {rest : List Ty} (h : (c, b, a, rest) ∈ top3 s) :
    c ∈ s[0]? ∧ b ∈ s[1]? ∧ a ∈ s[2]? := by
  rw [Option.mem_def, top3_iff] at h
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- `ObjectSuits` decided from a decision of compatible-with for the type reached. -/
@[instance_reducible] def decideSuits {p : Program} {rd : Reading} {obj owner : Ty}
    (d : Decidable (Holds p rd (.sig (holder obj) owner))) :
    Decidable (ObjectSuits p rd obj owner) :=
  letI : Decidable (Reference owner) := decidable_of_iff _ (reference_iff owner).symm
  letI : Decidable (Numeric.KindOf obj .nativeInt) := decidable_of_iff _ (Numeric.kindOf_iff obj _).symm
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- `HasField` decided from a decision of verifier-assignable-to for the type reached. -/
@[instance_reducible] def decideHasField {p : Program} {rd : Reading} {obj : Ty} {f : Field}
    (d : Decidable (VerifierIn p rd (holder obj) f.owner)) : Decidable (HasField p rd obj f) :=
  letI : Decidable (Reference f.owner) := decidable_of_iff _ (reference_iff f.owner).symm
  if h : f.isStatic = true then
    decidable_of_iff ((obj = .null ∧ Reference f.owner) ∨
      verificationIn rd (holder obj) = verificationIn rd f.owner) (by simp [HasField, h])
  else decidable_of_iff (VerifierIn p rd (holder obj) f.owner) (by simp [HasField, h])

/-! ## What the shared definitions rest on -/

/-- The tables of `Codicil/Tables/Objects.lean`, and the definitions of this module. -/
def objectsStated : List (Stated FindingId) :=
  [ { declarations :=
        [ "Codicil.Objects.SignatureRow", "Codicil.Objects.StackColumn", "Codicil.Objects.Mark"
        , "Codicil.Objects.SignatureBox", "Codicil.Objects.SignatureBoxes"
        , "Codicil.Objects.SignatureTable", "Codicil.Objects.signatureTable"
        , "Codicil.Objects.signatureTable_iff", "Codicil.Objects.signatureTable_shaded"
        , "Codicil.Objects.signatureNotes"
        , "Codicil.Objects.signatureFurtherNotes", "Codicil.Objects.notedCoercion"
        , "Codicil.Objects.notedCoercion_printed" ]
      defines := "Table III.9, Signature Matching, with its notes, and the one example of a \
        difference that the augments document gives"
      cites :=
        [ std .III [1, 6] "the paragraph before Table III.9, Table III.9 and its notes, printed pages 305-306"
        , .augment "Implict argument coercion rules" "Implict argument coercion rules" .III [1, 6] ]
      findings := [ .storedValue ] }
  , { declarations :=
        [ "Codicil.Objects.Variant", "Codicil.Objects.ldindVariants", "Codicil.Objects.stindVariants"
        , "Codicil.Objects.stelemVariants", "Codicil.Objects.typeOf" ]
      defines := "the instruction variant tables of ldind, stind and stelem"
      cites :=
        [ std .III [3, 42] "the instruction variant table, printed page 367"
        , std .III [3, 62] "the instruction variant table, printed page 388"
        , std .III [4, 27] "the instruction variant table, printed page 425" ]
      findings := [ .storeSuffix, .refElement ] }
  , { declarations :=
        [ "Codicil.Objects.Points", "Codicil.Objects.points", "Codicil.Objects.points_iff"
        , "Codicil.Objects.kindOf_points", "Codicil.Objects.points_of_kindOf"
        , "Codicil.Objects.Address", "Codicil.Objects.address", "Codicil.Objects.address_iff"
        , "Codicil.Objects.Count", "Codicil.Objects.count", "Codicil.Objects.count_iff" ]
      defines := "what a managed pointer points to, and which values are an address, a count or an \
        index"
      cites :=
        [ std .III [1, 8, 1, 2, 2] "paragraph 2, items 1-2"
        , std .III [3, 42] "Description, paragraph 1"
        , std .III [4, 20] "Description, sentence 2"
        , std .III [4, 27] "Description, sentence 1" ]
      findings := [ .operandKind ] }
  , { declarations :=
        [ "Codicil.Objects.Holder", "Codicil.Objects.holder", "Codicil.Objects.holder_iff"
        , "Codicil.Objects.ObjectSuits", "Codicil.Objects.HasField" ]
      defines := "whether the obj of ldflda or stfld suits the class of the field, and has the field"
      cites :=
        [ std .III [4, 11] "Correctness, and Verifiability, sentence 2"
        , std .III [4, 28] "Correctness, and Verifiability, sentence 2"
        , std .III [1, 8, 1, 2, 1] "paragraph 3"
        , std .I [8, 10, 1] "paragraph 1" ]
      findings := [ .fieldObject, .fieldHolder, .nativeTarget ] }
  , { declarations :=
        [ "Codicil.Objects.Parameter", "Codicil.Objects.parameter", "Codicil.Objects.parameter_iff"
        , "Codicil.Objects.BoxedForm", "Codicil.Objects.boxedForm", "Codicil.Objects.boxedForm_iff"
        , "Codicil.Objects.Boxable", "Codicil.Objects.boxable", "Codicil.Objects.boxable_iff" ]
      defines := "the type that box and isinst track for a type operand, and which types are boxable"
      cites :=
        [ std .III [4, 1] "Verifiability, sentences 2-3"
        , std .III [4, 6] "Description, paragraph 1"
        , std .I [8, 2, 4] "the paragraph that defines nullable types, the list of boxable types and the sentence after it" ]
      findings := [ .isinstTarget, .isinstResult ]
      elsewhere := [33] } ]

/-! ## Types and decisions that the examples use -/

namespace Examples

open Siblings

open Codicil.Numeric (int32 int64 nativeInt)

/-- unsigned int32. -/
abbrev uint32 : Ty := .integer .w32 true
/-- int8. -/
abbrev int8 : Ty := .integer .w8 false
/-- unsigned native int. -/
abbrev nativeUInt : Ty := .integer .native true

/-- The declarations of `Siblings.program`, with two constraints: the generic parameter 1 is
constrained to the parameter 0, and the parameter 2 to the class `left`. -/
def generic : Program :=
  { program with constraints := fun n => if n = 1 then [.param 0] else if n = 2 then [left] else [] }

/-- `System.Nullable<T>` is the value type 8 with one argument. -/
def nullable : Ty → Option Ty
  | .named .value 8 (.cons a .nil) => some a
  | _ => none

/-- A decision of a judgment that the procedures of `Codicil/Types/Decide.lean` settle. What they
answer is proved right there. -/
@[instance_reducible] def settled {p : Program} {rd : Reading} {f : Fact}
    (h : Decide.decide p rd 40 f ≠ .undecided) : Decidable (Holds p rd f) :=
  match e : Decide.decide p rd 40 f with
  | .holds => isTrue (Decide.decide_holds e)
  | .doesNotHold => isFalse (Decide.decide_doesNotHold e)
  | .undecided => absurd e h

/-- The decision for two types, from one for their judgment. -/
@[instance_reducible] def given {p : Program} {rd : Reading} {judge : Ty → Ty → Fact} {x y : Ty}
    (d : Decidable (Holds p rd (judge x y))) : Decides p rd judge (some x) (some y) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  change some x = some a at ha
  change some y = some b at hb
  cases Option.some.inj ha
  cases Option.some.inj hb
  exact d

/-- The decision for two types whose judgment the procedures settle. -/
@[instance_reducible] def pair {p : Program} {rd : Reading} {judge : Ty → Ty → Fact} {x y : Ty}
    (h : Decide.decide p rd 40 (judge x y) ≠ .undecided := by decide) :
    Decides p rd judge (some x) (some y) := given (settled h)

/-- The decision for two types that are not related, from a proof. -/
@[instance_reducible] def apart {p : Program} {rd : Reading} {judge : Ty → Ty → Fact} {x y : Ty}
    (h : ¬ Holds p rd (judge x y)) : Decides p rd judge (some x) (some y) := given (isFalse h)

/-- Nothing to decide: the first lookup finds nothing. -/
@[instance_reducible] def noFirst {p : Program} {rd : Reading} {judge : Ty → Ty → Fact}
    {dst : Option Ty} : Decides p rd judge none dst := fun x => nomatch x.property

/-- Nothing to decide: the second lookup finds nothing. -/
@[instance_reducible] def noSecond {p : Program} {rd : Reading} {judge : Ty → Ty → Fact}
    {src : Option Ty} : Decides p rd judge src none := fun _ y => nomatch y.property

/-- In `Siblings.program`, under the working choices, what a controlled-mutability managed
pointer is related to is one too. -/
theorem controlled_closed {f : Fact} (h : Holds program .working f) :
    match f with
    | .ver a b => LoadsStores.Controlled a → LoadsStores.Controlled b
    | _ => True := by
  induction h with
  | equal => exact id
  | via _ _ l r =>
    rintro ⟨x, rfl⟩
    obtain ⟨z, e⟩ := r (l ⟨x, rfl⟩)
    exact ⟨z, eq_of_verification_controlled e⟩
  | assignment a _ =>
    rintro ⟨x, rfl⟩
    exact ⟨x, stuck_only_itself a (.inl ⟨x, rfl⟩)⟩
  | controlled => exact fun _ => ⟨_, rfl⟩
  | restrict | boxParent | boxInterface | constraintType | nullRef =>
    rintro ⟨_, e⟩
    cases e
  | _ => trivial

theorem controlled_not_int32 (v : Ty) :
    ¬ Verifier program (.controlled v) int32 := fun h => by
  obtain ⟨_, e⟩ := controlled_closed h ⟨v, rfl⟩
  exact Bool.noConfusion (show false = true from congrArg LoadsStores.controlled e)

/-- In `Siblings.program` the class `left` is related to nothing but itself, `System.Object` and
`Shared`. -/
theorem left_not {r : Ty} (h : r ∉ upLeft := by decide) : ¬ Verifier program left r :=
  fun e => h (closedLeft e (by decide))

/-- The same for `System.Object`, which is related to itself only. -/
theorem root_not {r : Ty} (h : r ∉ upRoot := by decide) : ¬ Verifier program root r :=
  fun e => h (closedRoot e (by decide))

/-- The decision for `left` and a type it is not related to. -/
@[instance_reducible] def leftApart {r : Ty} (h : r ∉ upLeft := by decide) :
    Decides program .working (verifies .working) (some left) (some r) := given (isFalse (left_not h))

/-- In `Siblings.program`, under the working choices, nothing but itself is related to a value type
that is declared. -/
theorem to_value {f : Fact} (h : Holds program .working f) :
    match f with
    | .sig x y | .method x y | .loc x y | .assign x y | .ver x y =>
      ∀ n a, y = .named .value n a → x = y
    | _ => True := by
  induction h with
  | same | identity | equal => intro _ _ _; rfl
  | through _ _ a b | chain _ _ a b =>
    intro n r e
    have h := b n r e
    exact (a n r (h.trans e)).trans h
  | methods _ a | ordinary _ _ _ a | compatible _ a | assignment _ a => exact a
  | @parent t u hr e =>
    rintro n a rfl
    cases t with
    | array => cases e
    | named k m b =>
      cases k with
      | iface => cases e
      | value => cases hr
      | classType | delegate =>
        simp only [directBase, program] at e
        split at e <;> cases e
    | _ => cases hr
  | @implements t u _ e =>
    rintro n a rfl
    have h := mem_interfaces e
    simp only [program] at h
    split at h <;> simp [shared] at h
  | @variant k _ _ _ hk =>
    intro _ _ e
    cases e
    rcases hk with h | h <;> cases h
  | @representation t u e =>
    rintro n a rfl
    exact eq_of_intermediate_named e
  | native32 _ e | toNative _ e => rintro _ _ rfl; cases e
  | @via t v u _ _ a b =>
    rintro n r rfl
    have h := b n r rfl
    exact eq_of_verification_named ((a n r h).trans h)
  | @boxParent v u e =>
    rintro n a rfl
    cases v <;> simp [directBase] at e <;> (try (split at e <;> cases e))
  | @boxInterface v u _ e =>
    rintro n a rfl
    have h := mem_interfaces e
    simp only [program] at h
    split at h <;> simp [shared] at h
  | constraintType e => rintro _ _ rfl; simp [program] at e
  | nullRef e => rintro _ _ rfl; cases e
  | vectors | arrays | list | signature | pointers | controlled | restrict => intro _ _ e; cases e
  | _ => trivial

/-- The decision for a declared value type and a type other than it. -/
@[instance_reducible] def apartValue {x : Ty}
    (h : verificationIn .working x ≠ Numeric.Examples.value := by decide) :
    Decides program .working (verifies .working) (some x) (some Numeric.Examples.value) :=
  given (isFalse fun e => h (to_value e _ _ rfl))

/-- In `Siblings.program` an int32 is not related to an int64. -/
theorem int32_not_int64 : ¬ Verifier program int32 int64 := fun h => by
  rcases LoadsStores.Examples.numeric_closed h (.inr rfl) with e | e <;> cases e

/-- Two types are not array-element-compatible-with each other where neither rule applies. -/
theorem not_element {p : Program} {rd : Reading} {x y : Ty}
    (h : ¬ Holds p rd (.sig (underlying x) (underlying y)))
    (n : reduced (underlying x) ≠ reduced (underlying y)) : ¬ Holds p rd (.elem x y) := fun e => by
  cases e with
  | elements e => exact h e
  | bits e => exact n e

end Examples

end Codicil.Objects
