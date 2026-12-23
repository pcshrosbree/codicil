import Codicil.Families.LoadsStores
import Codicil.Tables.Numeric

/-!
# What the families of numeric instructions share

The families are `add`, `sub`, `mul`, `and`, `or`, `xor`, `shl`, `ceq` and `conv` (the forms
`conv.i`, `conv.i8`, `conv.u`, `conv.u2` and `conv.u8`). Their rules are reconciled from the
drafts of two authors, neither of whom saw the other's. The rule for `add` was also compared
with a third draft, written before theirs and not shown to them. The tables the rules read are
in `Codicil/Tables/Numeric.lean`. This module holds

* the findings of these families, as one type, so that a question that arises for several
  families is one finding that each of them can cite. They are F-120 to F-139, and F-007, which
  the third draft of `add` had raised and which keeps its number;
* `Cited`, the findings that a clause of `add` or `sub` may cite: those above, and those that
  `ldind` states. The other seven families cite findings of this module only;
* the kind of a type on the stack, written twice: which of the six types that the CLI tracks,
  the headings of the tables, it counts as;
* the predicate that a type is an unmanaged pointer type, and the type that an unshaded box gives, each
  written twice;
* the sources that several families cite.

**What the stack holds.** Under the working choices of the shared definitions the stack holds
intermediate types (§I.8.7, "The intermediate type of a type T"; §III.1.8.1.2.1, the column
"Verification Type (in stack state)" of the table), and types that occur only on the stack:
boxed types, controlled-mutability managed pointers and the null type. A short or unsigned
integer type, `bool`, `char`, an enumeration, `float32` or `float64` is none of these. Each still
has the kind that the CLI tracks for it, as author 1's draft has it, so that the rules here do
not depend on which type verification keeps on the stack: under the other reading of finding
F-037 an enumeration over `bool` or `char` is on the stack, and under that of finding F-042
`float64` is. The tables are written on "the type as tracked by the CLI rather than the more
detailed types used by tools such as CIL verification" (§III.1.5). Author 2's draft gave these
types no kind.

One question that runs through all nine families is not settled: **the uninitialized `this`**
(§III.1.8.1.4, paragraph 2). The maintainer decided on 2026-12-21, on the same question for the
loads and stores, that the working choice stands until the cases of request OR-019 have been
observed. The rules here follow that working choice (finding F-120), and take the marks that the
state does not carry as inputs.

## The findings of the shared definitions

The rules use some of the shared definitions on types, which rest on findings of their own.
Whether a clause of the nine families cites such a finding follows the three rules of
`docs/rule-format.md`, section 6. A clause cites it if some reading of it changes what the clause
does, on an input that a valid program can supply or whose validity the sources do not settle.

* **F-011** (is an unmanaged pointer on the stack a native int?): cited, by `add.addresses` and
  `sub.addresses`. Under the reading that keeps an unmanaged pointer type on the stack, `add` and
  `sub` of such a pointer fail that clause, and are unverifiable unless another clause makes them
  invalid. Under the two others the pointer is a native int, and
  `add` and `sub` treat it as one, so that adding an int32 to it is accepted. No other
  clause depends on it. An unmanaged pointer type has the kind native int, so the other seven
  families give the same outcome whichever type a load has pushed.
* **F-032** (do the rules of §I.8.7 for managed pointers apply to controlled-mutability managed
  pointers?): not cited. The rules ask only whether an operand is such a pointer. They reject it
  whatever it points to, relate it to no other type, and push none.
* **F-033** (what is the boxed form of a reference type, or of a typed reference?): not cited.
  A boxed type is an O if its content has a boxed form (`HasBoxedForm`). The readings differ on
  the boxed form of a class and of a typed reference. No instruction pushes a value of either
  type, so no valid program supplies one.
* **F-036** (which types are reference types?): not cited. `KindOf` uses the shared `Reference` to
  say which types are O. The other reading adds the pointer types and the boxed types. Here a
  managed pointer is a &, with a row and a column of its own, an unmanaged pointer type is a
  native int, and a boxed type is an O already, except those of F-033, which no instruction
  pushes. So no operand that a valid program supplies changes its kind.
* **F-037** (is the reduced type of an enumeration over `bool` or `char` that enumeration
  itself?): not cited. Under the other reading a load pushes the enumeration, where the working
  choice pushes int32. Both have the kind int32, so every outcome is the same. The five target
  types of `conv` are integer types, on which the readings agree.
* **F-042** (is F or `float64` the floating-point type on the stack?): not cited. Both have the
  kind F, so no verdict changes. Under the other reading `add`, `sub` and `mul` would push
  `float64` where they push F. No rule tells the two names apart, and a reading that only
  renames the type pushed does not count.

`kindOf_intermediate` proves that a type and its intermediate type have the same kind, under
every `Reading`. That covers the readings of F-011 and F-032 (and of F-030, which is about
arrays). The library does not define the other readings of F-033, F-036, F-037 and F-042, so
what is said of them here is argued, and not proved.
-/

namespace Codicil.Numeric

open Codicil Codicil.Types

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | untrackedOperand
  | uninitThis
  | methodPointer
  | unmanagedKind
  | pointerArithmetic
  | mixedDifference
  | objectOffset
  | sameType
  | shiftTable
  | ceqShading
  | genericOperand
  | objectConversion
  | managedConversion
  | shortExtension
  | shiftByWidth
  | orderedReferences
  | floatUnsigned
  | checkedSignExtension
  | conversionException
  | withinObject
  | shadedResult
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .untrackedOperand =>
    { number := 7
      kind := .silent
      about :=
        [ std .III [1, 5] "paragraph 1 and the tables"
        , std .I [12, 1] "the sentence beginning \"User-defined value types can appear\""
        , std .I [8, 2, 1, 1] "the paragraph on System.TypedReference, sentence 2"
        , .augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1] ]
      summary := "The operand type tables have rows and columns for six types. Neither a \
        user-defined value type nor a typed reference on the stack has a row or column. \
        §I.12.1 says of user-defined value types that \"the only built-in operations on them \
        are those that compute their address and copy them between the stack and memory\", \
        which leaves arithmetic, the bitwise operations, shifts, comparison and conversion \
        out. But no place says whether one of these instructions applied to such an operand \
        is invalid or only unverifiable. Of a typed reference §I.8.2.1.1 says that \"Typed \
        references have the same restrictions as byrefs\", and the augments document, under \
        \"Ref Fields\", rewords that sentence to call them byref-like types. Neither passage \
        says what any of these instructions does with a typed reference. Neither author \
        recorded the question, and both drafts give the working choice."
      workingChoice := "An operand whose type has no row or column in the table makes the \
        instruction invalid, like a box marked ✗."
      convention := some .C2
      alternatives :=
        [ { reading := "Such an operand makes the instruction unverifiable, and not invalid: \
              the tables mark what is invalid, and they do not mark this."
            effect := .verdictOnly } ] }
  | .uninitThis =>
    { number := 120
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2"
        , std .III [1, 8] "paragraphs 4-5"
        , std .III [3, 21] "Correctness and Verifiability"
        , std .III [3, 27] "Correctness and Verifiability" ]
      summary := "May an uninitialized this be an operand of one of these instructions? \
        §III.1.8.1.4 says that \"No operations can be performed on an uninitialized this except \
        for storing into and loading from the object’s fields\". The sections of the \
        instructions state no exception for a constructor. The question decides whether ceq \
        may compare the reference, with a null for example. For the other instructions an \
        object reference is rejected in any case, and the question adds a failed clause. \
        Findings F-103, F-104, F-108, F-110 and F-117 ask the same of the loads and stores."
      workingChoice := "Every instruction that takes the value as an operand is an operation \
        on it, and fails a verifiability clause, as in the working choice of finding F-117 \
        for dup and pop. The sentence is about what the verification algorithm does, so \
        the failure makes the code unverifiable and not invalid, unless another clause \
        makes it invalid."
      alternatives :=
        [ { reading := "Comparing or converting the reference does nothing to the object, and \
              is allowed. In a constructor, before the base class constructor is called, \
              ldarg.0, ldnull and ceq are then accepted. Author 1's draft gives this answer \
              and does not mention the question."
            effect := .acceptsMore }
        , { reading := "The prohibition is a condition of correct CIL: the instruction is \
              invalid."
            effect := .verdictOnly } ] }
  | .methodPointer =>
    { number := 121
      kind := .ambiguous
      about :=
        [ std .III [1, 5] "paragraph 1 (\"The types tracked by the CLI are: int32, int64, native int, F, O, and &.\")"
        , std .III [1, 1] "the list of basic CLI types (\"Pointer types ( native unsigned int and &) without distinction as to the type pointed to.\")"
        , std .II [14, 5] "the note"
        , std .I [8, 9] "paragraph 1 (\"pointers including function pointers\")"
        , std .II [14, 6] "the list of the delegate methods, item 1 (the instance constructor)"
        , std .I [8, 2, 2] "Table I.1, the row of native int"
        , std .III [4, 21] "Correctness, and Verifiability, the rules for creating a delegate"
        , std .III [3, 41] "Description, paragraph 1 and the note"
        , std .III [3, 41] "Verifiability"
        , std .III [3, 20] "Verifiability, item a"
        , std .I [12, 1, 1, 1] "last paragraph"
        , std .I [8, 9] "the note after the list of explicit type definers"
        , std .III [1, 8, 1, 2, 1] "the informative table, row \"Method pointer\"" ]
      summary := "ldftn pushes a method pointer, and \"Verification tracks the method \
        signature\" of it (§III.3.41); the informative table of §III.1.8.1.2.1 has \"Same type\" \
        for it in the stack state. So it is on the stack with a type of its own. Which of the \
        six types that the CLI tracks is it, for the operand type tables? For native int: \
        §III.1.1 lists among the basic CLI types \"Pointer types ( native unsigned int and &) \
        without distinction as to the type pointed to\"; and the note of §II.14.5, which is \
        informative, says: \"Like other pointers, method pointers are compatible with unsigned \
        int64 on 64-bit architectures, and with unsigned int32 and on 32-bit architectures. The \
        preferred usage, however, is unsigned native int, which works on both 32- and 64-bit \
        architectures.\" §I.8.9 opens by counting function pointers among pointers: \"Implicit \
        types (e.g., built-in types, arrays, and pointers including function pointers) are \
        defined when they are used.\" And §II.14.6 gives the constructor of a delegate a second \
        parameter \"having type System.IntPtr\", which Table I.1 gives as the name of native int \
        in the class library, and says that \"the second argument shall be a method pointer to \
        the method to be called\". The Correctness paragraph of newobj asks, of every \
        constructor, \"that the arguments on the stack are assignable-to (§I.8.7.3) the \
        parameters of the constructor\" (§III.4.21). Taken together, correct CIL passes a method \
        pointer for a parameter of type native int, though no rule of §I.8.7.3 relates the two \
        types. But §III.4.21 has verification rules of its own for the \
        creation of a delegate. So the passage shows that a method pointer is passed where a \
        native int is declared, and not what arithmetic on one means. Against it: the instruction pushes a pointer to native code \"or to \
        some other implementation-specific description of method\", and the note of §III.3.41 \
        says that this \"can be an address (as specified), a data structure that contains the \
        address, or any value that can be used to compute the address\"; the last paragraph of \
        §I.12.1.1.1 translates unmanaged pointers into native unsigned int and does not name \
        method pointers; for calli, verification checks that \"the tracked type of ftn is a method \
        signature\" (§III.3.20); and the note in §I.8.9 lists \"Pointer types, function pointer types, \
        and value types\" as three things. No passage says what arithmetic, comparison or \
        conversion of a method pointer means. The two authors answered differently."
      workingChoice := "It is none of the six. As an operand of these instructions it is \
        invalid: no source says what the instruction would mean."
      convention := some .C2
      alternatives :=
        [ { reading := "Author 1's: it is a native int for the tables. It is accepted wherever \
              a native int is, and the result is what the table gives for a native int. ceq of \
              two method pointers is then accepted, and so is conv.u of one."
            effect := .acceptsMore }
        , { reading := "It is a native int for correctness, but verification tracks it as \
              another type, and every use of it that is correct for a native int is \
              unverifiable. A use that is invalid for a native int stays invalid."
            effect := .verdictOnly } ] }
  | .unmanagedKind =>
    { number := 122
      kind := .ambiguous
      about :=
        [ std .III [1, 5] "paragraph 1 and Tables III.2, III.4, III.5, III.6 and III.8"
        , std .I [12, 1, 1, 1] "last paragraph (\"these types are translated into type native unsigned int for use by the VES\")"
        , std .III [1, 1, 5, 1] "paragraphs 1-2 (\"this is, in fact, how they are treated by the CLI\"; \"can be used in any way that an integer can be used\")" ]
      summary := "Which row and column of the tables is that of an unmanaged pointer that is \
        still an unmanaged pointer type on the stack? Such a type is on the stack only under \
        one reading of the library's finding F-011 (`Reading.unmanagedAsOwnType`). Under its \
        working choice, and under its other reading, a value loaded from a location of \
        unmanaged pointer type is a native int, and the question does not arise."
      workingChoice := "Those of native int. The CLI treats these pointers as unsigned integers \
        of native size, whatever type verification keeps for them. Finding F-123 has the \
        separate question of arithmetic on them. Both authors answered so."
      alternatives :=
        [ { reading := "The tables ask for a numeric type on the stack, and an unmanaged pointer \
              type is none: the bitwise or of such a pointer and an int32 is invalid."
            effect := .rejectsMore }
        , { reading := "Every operation of these instructions on such a pointer that is \
              otherwise correct is unverifiable, the comparison of two addresses included."
            effect := .rejectsMore } ] }
  | .pointerArithmetic =>
    { number := 123
      kind := .ambiguous
      about :=
        [ std .III [1, 1, 5] "the list, and the sentence after it (\"None of these operations is allowed in verifiable code.\")"
        , std .III [1, 1, 5] "the paragraph after that sentence (\"performing arithmetic on them can endanger the memory safety of the system (hence it is not verifiable)\")"
        , std .III [1, 1, 5, 1] "paragraph 2 (\"can be used in any way that an integer can be used\")"
        , std .III [1, 5] "Table III.2, the row and the column of native int"
        , std .I [8, 9, 2] "paragraph 2"
        , std .III [1, 8, 1, 1] "the paragraph on data values (\"uses only type assignments\")" ]
      summary := "§III.1.1.5 defines adding an integer to a pointer, subtracting an integer from \
        one, and subtracting two pointers, and says: \"None of these operations is allowed in \
        verifiable code.\" Table III.2 has no box for unmanaged pointers apart from those of \
        native int, which are not shaded. How far does the ban reach where an operand of add or \
        sub is an unmanaged pointer? For a pointer that has become a native int on the stack, \
        the type does not tell. For one that a reading of finding F-011 keeps as its own type, \
        it does. The unverifiable add is the effect that finding F-011 describes for that \
        reading, and observation request OR-016 has the case."
      workingChoice := "add and sub are unverifiable if the type of an operand is an unmanaged \
        pointer type, unless another clause makes them invalid. The type of an operand that is a native int says nothing of where the \
        value came from, and no clause asks. Author 2's draft has this condition."
      alternatives :=
        [ { reading := "Author 1's draft: the unshaded boxes of native int hold for such an \
              operand too, so that add of an int32 to it is verifiable."
            effect := .acceptsMore }
        , { reading := "The ban follows the value: verification records that a native int was \
              loaded as an unmanaged pointer, and an otherwise correct add or sub of it is \
              unverifiable. Against \
              this reading, §III.1.8.1.1 says that the algorithm \"uses only type \
              assignments\"."
            effect := .rejectsMore }
        , { reading := "Some of these uses are not correct CIL either: an integer minus an \
              unmanaged pointer, which §III.1.1.5 says \"is not permitted\", and arithmetic \
              that is not known to stay within one array or object, for which alone the \
              operations are defined. They are invalid, and not only unverifiable."
            effect := .verdictOnly } ] }
  | .mixedDifference =>
    { number := 124
      kind := .conflict
      about :=
        [ std .II [14, 4] "the list of arithmetic operations, last item"
        , std .III [1, 1, 5] "the list, items 2 and 3"
        , std .III [1, 5] "Table III.2, native int with &, in both orders" ]
      summary := "§III.1.1.5 and §II.14.4 say that \"Two pointers, regardless of kind, can be \
        subtracted\", the one from the other. An unmanaged pointer is a native int in Table \
        III.2. The box for & minus native int gives &, as for an offset, and the box for native \
        int minus & does not list sub. Does the sentence allow an unmanaged and a managed \
        pointer to be subtracted in both orders?"
      workingChoice := "The table decides. native int minus & is invalid. & minus native int is \
        the subtraction of an offset, and unverifiable. The sentence before it in §III.1.1.5 \
        agrees for an integer: \"Note that subtracting a pointer from an integer is not \
        permitted.\""
      alternatives :=
        [ { reading := "Both orders are correct where the native int is an unmanaged pointer, \
              with a signed integer as the result, and both are unverifiable."
            effect := .verdictOnly } ] }
  | .objectOffset =>
    { number := 125
      kind := .conflict
      about :=
        [ std .I [12, 1, 4] "paragraph 1, sentence 4, informative (\"managed pointer (types & and O)\")"
        , std .III [1, 1, 4] "sentences 1-2 (\"There are no arithmetic instructions that allow object references as operands\")"
        , std .III [1, 5] "Table III.2, the row and the column of O" ]
      summary := "The informative §I.12.1.4 says: \"Addition and subtraction allow an integer to \
        be added to or subtracted from a managed pointer (types & and O).\" §III.1.1.4 says that \
        no arithmetic instruction allows an object reference, and every box of Table III.2 in \
        the row and the column of O is marked ✗."
      workingChoice := "add and sub of an object reference are invalid. The table and §III.1.1.4 \
        agree, and the other text is informative."
      alternatives :=
        [ { reading := "O is treated as & is, for an offset. The boxes for & and an integer are \
              shaded, so add and sub of an object reference and an integer are then correct \
              and unverifiable, where the working choice makes them invalid."
            effect := .verdictOnly } ] }
  | .sameType =>
    { number := 126
      kind := .conflict
      about :=
        [ std .I [12, 1, 4] "paragraph 1, sentence 3, informative (\"Binary operations other than addition and subtraction require that both operands be of the same type.\")"
        , std .III [1, 1, 1] "the items \"4-byte integers\", \"Native-size integers\" and \"8-byte integers\""
        , std .III [1, 5] "Tables III.2, III.4, III.5 and III.6, the boxes for two different types" ]
      summary := "The informative §I.12.1.4 says that binary operations other than add and sub \
        \"require that both operands be of the same type\". The tables admit int32 with native \
        int for mul, and, or, xor and ceq, native int with & for ceq, and a shift of any of the \
        three integer types by an int32 or a native int. The branches on two operands read the \
        same table as ceq, and the question is the same for them."
      workingChoice := "The tables decide. Each instruction's section refers to its table, and \
        §III.1.1.1 agrees: \"Native-size integers can be combined with 4-byte integers using any \
        of the normal arithmetic instructions\"."
      alternatives :=
        [ { reading := "Two operands of different types make mul, and, or, xor, shl, ceq and \
              the branches on two operands invalid."
            effect := .rejectsMore } ] }
  | .shiftTable =>
    { number := 127
      kind := .conflict
      about :=
        [ std .III [3, 58] "Description, sentences 1, 2 and 4"
        , std .III [3, 58] "Correctness and Verifiability (\"See Table 5: Integer Operations.\")"
        , std .III [1, 5] "the paragraph before Table III.5, sentence 6 (\"The shl and shr instructions return the same type as their first operand, and their second operand shall be of type int32 or native int.\")"
        , std .III [1, 5] "Table III.5 and Table III.6" ]
      summary := "The Description of shl sends the reader to Table III.6 for \"which operand \
        types are allowed, and their corresponding result type\". Its Correctness and \
        Verifiability paragraph says \"See Table 5: Integer Operations.\" The two tables differ \
        on four pairs (`integerTable_shiftTable_differ`). For int32 shifted by native int, \
        Table III.6 gives int32 and Table III.5 native int. For int64 shifted by int32 or by \
        native int, Table III.6 gives int64 and Table III.5 has ✗. For int64 shifted by int64, \
        Table III.6 has ✗ and Table III.5 gives int64. The paragraph that introduces Table \
        III.5 states in words the rule of Table III.6."
      workingChoice := "Table III.6. The Description names it for these two questions, and the \
        sentences in words agree with it. Only the grid of Table III.5 does not, and that \
        table is introduced for other instructions."
      alternatives :=
        [ { reading := "Table III.5 decides which pairs are allowed: int64 shifted by an int32 \
              or by a native int is invalid."
            effect := .rejectsMore }
        , { reading := "Table III.5 decides which pairs are allowed: int64 shifted by an int64 \
              is accepted, and gives int64."
            effect := .acceptsMore }
        , { reading := "Table III.5 decides the result: int32 shifted by a native int gives a \
              native int, and not an int32. shl itself is accepted alike. What a later \
              instruction makes of the result was looked at for the instructions of this \
              library and for those still to come in the first slice, from their sections. \
              Wherever the condition is verifier-assignable-to or assignable-to, the two \
              results do the same: each is assignable-to the other (`int32_native_both`), and \
              the relations are transitive. So it is for the stores to an argument, a local \
              variable or a field, for the arguments of a call and for ret. The tables of these \
              families differ on the two only for ceq, beq and bne.un with a &: unverifiable for a native int, \
              invalid for an int32. A store to an argument of managed pointer type is likewise \
              correct for a native int only, and unverifiable. So is ldind, whose address may \
              be a native int. newarr and stelem.ref name both types. In each of these cases the \
              difference is between invalid and unverifiable. endfilter is the case that makes \
              this reading reject more. §III.3.34 says that its value \"shall be of type int32\", \
              and that \"The stack shall contain exactly one item (of type int32).\" On those \
              words as printed, the native int that this reading has shl push is rejected there, \
              where the int32 of the working choice is accepted. The rule for endfilter does so \
              (`Endfilter.lean`). Two sections do not settle the matter for themselves: §III.3.18 says \
              of brtrue \"value (of type native int)\", where §III.3.17 names both types for \
              brfalse, and §III.3.66 gives no type for the value that switch takes. The rules \
              for the three accept both types (findings F-204 and F-207)."
            effect := .rejectsMore }
        , { reading := "Only what both tables admit is allowed: every shift of an int64 is \
              invalid."
            effect := .rejectsMore } ] }
  | .ceqShading =>
    { number := 128
      kind := .ambiguous
      about :=
        [ std .III [3, 21] "Verifiability (\"There are no additional verification requirements.\")"
        , std .III [3, 21] "Correctness"
        , std .III [1, 5] "the paragraph before Table III.4, and the shaded boxes of the table" ]
      summary := "The Verifiability paragraph of ceq says that \"There are no additional \
        verification requirements\". The Correctness paragraph names Table III.4, in which the \
        boxes for native int with & are shaded, and \"Shaded boxes boxes indicate a CIL \
        instruction that is not verifiable\". Is ceq of a native int and a managed pointer \
        unverifiable?"
      workingChoice := "Yes. \"Additional\" means beyond the table, and the shading is part of \
        the table. Both authors answered so."
      alternatives :=
        [ { reading := "Every correct ceq is verifiable, that of a native int and a managed \
              pointer included."
            effect := .acceptsMore } ] }
  | .genericOperand =>
    { number := 129
      kind := .ambiguous
      about :=
        [ std .III [1, 5] "paragraph 1 (\"The types tracked by the CLI are: int32, int64, native int, F, O, and &.\")"
        , std .I [12, 3, 2, 1] "the list of what the evaluation stack holds"
        , std .I [8, 7] "Definitions, \"A type T is a reference type if and only if\", and the note after it (\"generic parameters are not reference types\")"
        , std .III [1, 8, 1, 1] "the item on generic parameters, and the paragraph \"In the verification semantics\""
        , std .III [4, 1] "Description, paragraph 1 and the paragraph on a generic parameter"
        , std .I [8, 2, 4] "paragraph 1 (\"A boxed type is an object type and a boxed value is an object.\")"
        , std .III [1, 1] "the list of basic CLI types (\"Object references (O) without distinction between the type of object referenced.\")" ]
      summary := "A value whose type is a generic parameter is on the stack with that type. When \
        the program runs it may be an int32, an object reference or a value of a value type. \
        The standard does not say which of the six types it counts as for the tables. The box \
        instruction turns it into a value of type \"boxed\" !0, which is an object reference \
        whatever the instantiation: a new object; or the reference it was; or, for a nullable type \
        without a value, null (\"a null reference is pushed onto the stack\", §III.4.1)."
      workingChoice := "The unboxed value is none of the six, and as an operand it is invalid: \
        the sources do not say what the instruction would mean. The boxed value is an O."
      convention := some .C2
      alternatives :=
        [ { reading := "The unboxed value is a correct operand whose meaning depends on the \
              instantiation, and the instruction is unverifiable."
            effect := .verdictOnly }
        , { reading := "A generic parameter that its constraints show to be a reference type is \
              an O. ceq of two such values, or of one and a null, is then accepted."
            effect := .acceptsMore }
        , { reading := "Recorded by author 2, who did not take it: a boxed generic parameter is \
              not known to be of an object class, and is no O either. ceq of one and a null is then \
              rejected. Against it, §I.8.2.4 says that \"A boxed type is an object type and a boxed \
              value is an object\", and §III.1.1 lists \"Object references (O) without distinction \
              between the type of object referenced\"."
            effect := .rejectsMore } ] }
  | .objectConversion =>
    { number := 130
      kind := .conflict
      about :=
        [ std .III [1, 1, 4] "sentence 3 (\"There are no conversion operations defined on object references.\")"
        , std .III [1, 5] "Table III.8, the column of O, and footnote 4"
        , std .I [12, 1, 1, 2] "paragraph 1 (\"the number of specified operations is severely limited\")"
        , std .I [12, 1, 5] "the list of what object references can be, informative"
        , std .III [3, 27] "Correctness and Verifiability" ]
      summary := "§III.1.1.4 says that no conversion operation is defined on object references. \
        Table III.8, to which the Correctness paragraph of conv refers, admits an O for the \
        conversions to int64, unsigned int64, native int and native unsigned int, in shaded \
        boxes (\"Stop GC tracking\")."
      workingChoice := "The table: these conversions are correct and unverifiable. It is the more \
        particular text, and says what they do. Both authors answered so."
      alternatives :=
        [ { reading := "§III.1.1.4: a conversion of an object reference is invalid."
            effect := .verdictOnly } ] }
  | .managedConversion =>
    { number := 131
      kind := .ambiguous
      about :=
        [ std .III [1, 1, 5, 2] "the items on converting a managed pointer, and the cases a to d"
        , std .I [12, 3, 2, 1] "last item (\"A managed pointer (type &) can be explicitly converted to an unmanaged pointer (type native unsigned int ), although this is not verifiable\")"
        , std .III [1, 5] "Table III.8, the column of &"
        , std .III [3, 27] "Correctness and Verifiability"
        , .augment "Transient pointers" "Transient pointers" .III [3, 39]
        , .augment "Transient pointers" "Transient pointers" .III [3, 44] ]
      summary := "§III.1.1.5.2 says that \"Managed pointers that do not point to managed memory \
        can be converted (using conv.u or conv.ovf.u) into unmanaged pointers, but this is not \
        verifiable\", and lists when the conversion is safe. Table III.8 admits & for four \
        targets, in shaded boxes: int64, unsigned int64, native int and native unsigned int. \
        Do the words on conv.u limit the table?"
      workingChoice := "No: all four boxes hold, and each conversion is correct and \
        unverifiable. The passage on safety is about what may be done with the address \
        afterwards."
      alternatives :=
        [ { reading := "Of these four targets only native unsigned int is allowed: conv.i, \
              conv.i8 and conv.u8 of a managed pointer are invalid."
            effect := .verdictOnly }
        , { reading := "The conversion is correct only where the pointer is known not to point \
              to managed memory, or where another of the safe cases holds. Otherwise it is \
              invalid."
            effect := .verdictOnly } ] }
  | .shortExtension =>
    { number := 132
      kind := .conflict
      about :=
        [ std .III [3, 27] "Description, paragraph 2, last sentence (\"If the result is smaller than an int32, then the value is sign-extended to fill the slot.\")"
        , std .III [1, 5] "Table III.8, footnote 1"
        , std .III [1, 1, 1] "the item \"Short integers\", the paragraph beginning \"Convert instructions that yield short integer values\"" ]
      summary := "The Description of conv says that a result smaller than an int32 is \
        sign-extended. Footnote 1 of Table III.8 says that it \"is zero extended (if the result \
        type is unsigned)\", and §III.1.1.1 that \"the more significant bits are all zero for the \
        unsigned conversions\". Which holds for conv.u2?"
      workingChoice := "Zero extension: two passages speak of the unsigned conversions by name."
      alternatives :=
        [ { reading := "Sign extension, as the Description says. The result is an int32 either \
              way."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. It is about the value that conv.u2 computes. \
        The rules track types, and conv.u2 pushes an int32 under both readings." }
  | .shiftByWidth =>
    { number := 133
      kind := .ambiguous
      about :=
        [ std .III [3, 58] "Description, sentence 3 (\"The return value is unspecified if shiftAmount is greater than or equal to the width of value.\")"
        , std .III [1, 5] "the paragraph before Table III.6 (\"If the “Shift-By” operand is larger than the width of the “To-Be-Shifted” operand, then the results are unspecified.\")" ]
      summary := "What is the result of a shift by exactly the width of the value? §III.3.58 \
        counts it among the unspecified results. The paragraph before Table III.6 speaks only \
        of a larger shift."
      workingChoice := "It is unspecified, as the section of the instruction says."
      alternatives :=
        [ { reading := "Only the result of a larger shift is unspecified."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. It is about a value: verification \"does not \
        take advantage of any data values\" (§III.1.8.1.1), so no clause limits the shift." }
  | .orderedReferences =>
    { number := 134
      kind := .conflict
      about :=
        [ std .III [1, 5] "Table III.4, the box O by O and footnote 2 (\"cgt.un is allowed and verifiable on ObjectRefs (O).\")"
        , std .III [1, 5] "the paragraph before Table III.4 (\"Boxes with a list of instructions are valid only for those instructions.\")"
        , std .III [1, 1, 4] "sentence 2 (\"the only comparison operations permitted are equality and inequality between two object references\")"
        , std .III [3, 23] "Description" ]
      summary := "The box of Table III.4 for two object references lists beq, bne.un and ceq, and \
        a box with a list is valid only for the instructions listed. Its footnote says that \
        cgt.un is allowed there too. §III.1.1.4 permits equality and inequality only. §III.3.23 \
        says what cgt.un computes \"for floating-point numbers\" and \"for integer values\", and \
        names no case for object references. Until 2026-12-22 this finding also held a question \
        on two managed pointers, which is now finding F-224."
      workingChoice := "The footnote is part of the box it is attached to: cgt.un is admitted and \
        verifiable for two object references (`CompareBox.Admits`)."
      alternatives :=
        [ { reading := "The printed list alone: cgt.un on two object references is invalid. \
              Author 1's reading of the table for one instruction gave this."
            effect := .rejectsMore } ]
      ruling := some
        { number := 3
          date := "2026-12-22"
          chosen := 0
          basis := .text
          note := "The maintainer's words: \"Okay, I agree with those recommendations. Go with \
            those.\" The recommendation, which the advisor made: \"Rule option 1 on the text now \
            (normative Table III.4 footnote 2 explicitly admits cgt.un on O × O; no first-slice \
            request is pending for cgt.un, and the separate part of F-134 on signed comparisons \
            of managed pointers stays open).\" Option 1 is the reading chosen here. The separate \
            part is now finding F-224, and is not ruled on. A ruling on the text does not end \
            observation; a result that differs from it is recorded as a divergence and does not \
            by itself change the ruling." }
      pending := some "No clause cites this finding. The library has no rule for cgt.un, and no \
        rule reads the box for that instruction." }
  | .floatUnsigned =>
    { number := 135
      kind := .ambiguous
      about :=
        [ std .III [3, 27] "Description, paragraph 3, the sentence on conv.r.un"
        , std .III [1, 5] "Table III.8, the row \"All Float Types\", column F" ]
      summary := "May conv.r.un take a floating-point value? The row \"All Float Types\" admits F. \
        The Description says that conv.r.un \"takes an integer off the stack\"."
      workingChoice := "It takes an integer only. The sentence is about that instruction alone."
      alternatives :=
        [ { reading := "The row alone decides, and conv.r.un of an F is accepted."
            effect := .acceptsMore } ]
      pending := some "No clause cites this finding. The library has no rule for conv.r.un." }
  | .checkedSignExtension =>
    { number := 136
      kind := .conflict
      about :=
        [ std .III [1, 5] "Table III.8, the box for int64 from int32 (\"Sign extend\")"
        , std .III [3, 29] "Description, paragraph 1, last sentence"
        , .augment "Unsigned data conversion with overflow detection"
            "III.3.19, conv.ovf.to type.un (page 354)" .III [3, 29] ]
      summary := "Table III.8 is used for conv.ovf.i8.un as well, and its box for int64 from \
        int32 says \"Sign extend\". But that instruction treats the value as unsigned, and the \
        augments document says that the integer \"is reinterpreted as an unsigned value before \
        the conversion\"."
      workingChoice := "The box is transcribed as printed. For conv.ovf.i8.un the amended \
        Description governs."
      alternatives :=
        [ { reading := "The box holds for conv.ovf.i8.un as printed, so that an int32 with its \
              high bit set gives a negative int64."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. The library has no rule for conv.ovf.i8.un, \
        and the question is about a value." }
  | .conversionException =>
    { number := 137
      kind := .conflict
      about :=
        [ std .I [12, 3, 2, 1] "last item (\"although this is not verifiable and might produce a runtime exception\")"
        , std .III [3, 27] "Exceptions (\"No exceptions are ever thrown.\")" ]
      summary := "Can conv.u of a managed pointer throw an exception? §I.12.3.2.1 says that the \
        conversion of a managed pointer to an unmanaged one \"might produce a runtime \
        exception\". §III.3.27 says that conv throws none."
      workingChoice := "No, as the section of the instruction says. The other sentence can be \
        about conv.ovf.u."
      alternatives :=
        [ { reading := "conv.u of a managed pointer may throw."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. The rules say nothing of exceptions, and \
        this conversion is unverifiable under both readings." }
  | .withinObject =>
    { number := 138
      kind := .conflict
      about :=
        [ std .III [1, 1, 5] "paragraph 1 (\"For pointers into the same array or object\")"
        , std .II [14, 4] "the sentence before the list of arithmetic operations"
        , std .I [12, 1, 5] "the paragraph after the list on managed pointers, informative (\"intended only for use on pointers to elements of the same array\")"
        , .augment "Ref Fields" "III.1.1.5.2" .III [1, 1, 5, 2] ]
      summary := "Is arithmetic on pointers defined within one object that is not an array? \
        §III.1.1.5 and §II.14.4 define it for \"the same array or object\". The informative \
        §I.12.1.5 says that for other uses than within one array \"the behavior is \
        unspecified\"."
      workingChoice := "Yes, as the normative sections say."
      alternatives :=
        [ { reading := "Only within one array."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. Which object an address points into is a \
        fact about values. The rules make every such use of a managed pointer unverifiable." }
  | .shadedResult =>
    { number := 139
      kind := .silent
      about :=
        [ std .III [1, 5] "Table III.2, the boxes \"& (add)\" and \"& (add, sub)\""
        , std .III [1, 1, 5] "the list, items 1 and 2 (\"results in a pointer of the same kind\")" ]
      summary := "Where add or sub of a managed pointer and an integer is admitted, Table III.2 \
        gives the result as &. The standard does not say what type the resulting pointer \
        points to."
      workingChoice := "If a type is needed, it is that of the pointer operand: \"a pointer of the \
        same kind\"."
      alternatives :=
        [ { reading := "The result is a managed pointer to a type that verification does not \
              know, or to another type."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. Every box of Table III.2 whose result is & \
        is shaded, so the rule fails before its result, and no rule pushes such a pointer." }

instance : Findings FindingId where
  info := FindingId.info
  all :=
    [ .untrackedOperand, .uninitThis, .methodPointer, .unmanagedKind, .pointerArithmetic
    , .mixedDifference, .objectOffset, .sameType, .shiftTable, .ceqShading, .genericOperand
    , .objectConversion, .managedConversion, .shortExtension, .shiftByWidth
    , .orderedReferences, .floatUnsigned, .checkedSignExtension, .conversionException
    , .withinObject, .shadedResult ]

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

-- F-134 is ruled on, by the text (R-003).
example : (Findings.info FindingId.orderedReferences).basis = .ruling .text := by decide

/-- The findings that a clause of `add` or `sub` may cite. -/
inductive Cited where
  /-- A finding of the numeric families. -/
  | own (f : FindingId)
  /-- A finding that `ldind` states: F-011. -/
  | ldind (f : Ldind.FindingId)
  deriving DecidableEq, Repr

instance : Findings Cited where
  info
    | .own f => Findings.info f
    | .ldind f => Findings.info f
  all :=
    (Findings.all (F := FindingId)).map .own ++ (Findings.all (F := Ldind.FindingId)).map .ldind

/-! ## The kind of a type on the stack -/

/-- int32, as a type on the stack. -/
abbrev int32 : Ty := .integer .w32 false
/-- int64, as a type on the stack. -/
abbrev int64 : Ty := .integer .w64 false
/-- native int, as a type on the stack. -/
abbrev nativeInt : Ty := .integer .native false

/-- `KindOf t k`: for the operand type tables, a value of type `t` is one of the type `k` "as
tracked by the CLI" (§III.1.5, paragraph 1).

* An integer type has the kind of its size: int32 for one of 1, 2 or 4 bytes, int64 for one of 8,
  native int for one of native size, signed or not. "the CLI makes no distinction between signed
  and unsigned integers on the stack" (§III.1.5). `bool` and `char` are int32: "For the purpose of
  stack operations the bool (§III.1.1.2) and char types are treated as unsigned 1-byte and 2-byte
  integers respectively" (§III.1.1.1). An enumeration has the kind of its underlying type.
* An unmanaged pointer type is a native int (finding F-122).
* `float32`, `float64` and F are F.
* A managed pointer is a &, and a controlled-mutability managed pointer is one too; a clause of
  its own rejects it, where a table admits a &.
* The null type, the boxed form of a type that has one, and the reference types are O.

No other type has a kind. Of those the stack can hold, they are the method pointers (finding
F-121), the generic parameters (finding F-129), and the user-defined value types and the typed
reference (finding F-007). -/
def KindOf (t : Ty) (k : Kind) : Prop :=
  match k with
  | .int32 =>
    ∃ v, Underlying t v ∧ (v = .boolean ∨ v = .character ∨
      ∃ u, v = .integer .w8 u ∨ v = .integer .w16 u ∨ v = .integer .w32 u)
  | .int64 => ∃ u, Underlying t (.integer .w64 u)
  | .nativeInt => (∃ u, Underlying t (.integer .native u)) ∨ ∃ v, t = .unmanaged v
  | .float => t = .f32 ∨ t = .f64 ∨ t = .floating
  | .managed => ∃ v, t = .byref v ∨ t = .controlled v
  | .object => t = .null ∨ (∃ v, t = .boxed v ∧ HasBoxedForm v) ∨ Reference t

/-- The executable form of `KindOf`. -/
def kindOf (t : Ty) : Option Kind :=
  match t with
  | .integer .w8 _ | .integer .w16 _ | .integer .w32 _ => some .int32
  | .integer .w64 _ => some .int64
  | .integer .native _ => some .nativeInt
  | .boolean | .character | .boolEnum _ | .charEnum _ => some .int32
  | .enumeration _ .w8 _ | .enumeration _ .w16 _ | .enumeration _ .w32 _ => some .int32
  | .enumeration _ .w64 _ => some .int64
  | .enumeration _ .native _ => some .nativeInt
  | .unmanaged _ => some .nativeInt
  | .f32 | .f64 | .floating => some .float
  | .byref _ => some .managed
  | .controlled _ => some .managed
  | .null => some .object
  | .boxed v => if hasBoxedForm v then some .object else none
  | t => if reference t then some .object else none

theorem kindOf_iff (t : Ty) (k : Kind) : KindOf t k ↔ kindOf t = some k := by
  cases t with
  | integer w u =>
    cases w <;> cases k <;> simp [KindOf, kindOf, underlying_iff, underlying, Reference]
  | enumeration n w u =>
    cases w <;> cases k <;> simp [KindOf, kindOf, underlying_iff, underlying, Reference]
  | boxed v =>
    cases k <;> simp [KindOf, kindOf, underlying_iff, underlying, Reference, hasBoxedForm_iff]
  | named j n a =>
    cases j <;> cases k <;>
      simp [KindOf, kindOf, underlying_iff, underlying, Reference, reference]
  | _ =>
    cases k <;> simp [KindOf, kindOf, underlying_iff, underlying, Reference, reference]

/-- A type and its intermediate type have the same kind, under every `Reading`. So the kind of a value that a load pushes is that of the type of the location. -/
theorem kindOf_intermediate (rd : Reading) (t : Ty) : kindOf (intermediateIn rd t) = kindOf t := by
  obtain ⟨a, c, d⟩ := rd
  cases t with
  | integer w u => cases w <;> cases c <;> cases d <;> rfl
  | enumeration n w u => cases w <;> cases c <;> cases d <;> rfl
  | _ => cases c <;> cases d <;> rfl

/-- The kinds of two operands, when both have one: `a` is that of value1 and `b` that of
value2. -/
def KindsOf (value1 value2 : Ty) (a b : Kind) : Prop := KindOf value1 a ∧ KindOf value2 b

/-- The executable form of `KindsOf`. -/
def kindsOf (value1 value2 : Ty) : Option (Kind × Kind) :=
  match kindOf value1, kindOf value2 with
  | some a, some b => some (a, b)
  | _, _ => none

theorem kindsOf_iff (value1 value2 : Ty) (a b : Kind) :
    KindsOf value1 value2 a b ↔ kindsOf value1 value2 = some (a, b) := by
  unfold KindsOf kindsOf
  rw [kindOf_iff, kindOf_iff]
  cases kindOf value1 <;> cases kindOf value2 <;> simp

/-! ## Unmanaged pointer types -/

/-- The type is an unmanaged pointer type. A value has such a type on the stack only under the
reading of the library's finding F-011 that keeps it apart (`Reading.unmanagedAsOwnType`). -/
def ExplicitAddress (t : Ty) : Prop := ∃ v, t = .unmanaged v

/-- The executable form of `ExplicitAddress`. -/
def explicitAddress : Ty → Bool
  | .unmanaged _ => true
  | _ => false

theorem explicitAddress_iff (t : Ty) : ExplicitAddress t ↔ explicitAddress t = true := by
  cases t <;> simp [ExplicitAddress, explicitAddress]

/-! ## The type a box gives -/

/-- The type on the stack of a result of kind `k`, for the kinds that an unshaded box gives. For
& and O there is none: no unshaded box gives either (finding F-139). -/
def StackType (k : Kind) (t : Ty) : Prop :=
  match k with
  | .int32 => t = int32
  | .int64 => t = int64
  | .nativeInt => t = nativeInt
  | .float => t = .floating
  | .managed | .object => False

/-- The executable form of `StackType`. -/
def stackType : Kind → Option Ty
  | .int32 => some int32
  | .int64 => some int64
  | .nativeInt => some nativeInt
  | .float => some .floating
  | .managed => none
  | .object => none

theorem stackType_iff (k : Kind) (t : Ty) : StackType k t ↔ stackType k = some t := by
  cases k <;> simp [StackType, stackType, eq_comm]

/-- The box of Table III.2 is not shaded, and its result has type `t` on the stack. -/
def White (box : NumericBox) (t : Ty) : Prop := box.shaded = false ∧ StackType box.result t

/-- The executable form of `White`. -/
def white (box : NumericBox) : Option Ty :=
  if box.shaded then none else stackType box.result

theorem white_iff (box : NumericBox) (t : Ty) : White box t ↔ white box = some t := by
  unfold White white
  rw [stackType_iff]
  cases box.shaded <;> simp

/-- For a box of Table III.2, `white` fails exactly when the box is shaded. -/
theorem white_isSome (a b : Kind) (box : NumericBox) (h : binaryTable a b = some box) :
    (white box).isSome = !box.shaded := by
  cases a <;> cases b <;> simp [binaryTable] at h <;> subst h <;> rfl

/-- Every box of Table III.2 that admits `mul` gives a type: for `mul`, `white` rejects nothing
that the table admits. -/
theorem mul_white (a b : Kind) (box : NumericBox) (h : binaryFor .mul a b = some box) :
    (white box).isSome = true := by
  cases a <;> cases b <;> simp [binaryFor, binaryTable, NumericBox.admits] at h <;> subst h <;> rfl

/-- Every box of Table III.5 that is not marked ✗ gives a type. -/
theorem integerTable_stackType (a b k : Kind) (h : integerTable a b = some k) :
    (stackType k).isSome = true := by
  cases a <;> cases b <;> simp [integerTable] at h <;> subst h <;> rfl

/-- Every box of Table III.6 that is not marked ✗ gives a type. -/
theorem shiftTable_stackType (a b k : Kind) (h : shiftTable a b = some k) :
    (stackType k).isSome = true := by
  cases a <;> cases b <;> simp [shiftTable] at h <;> subst h <;> rfl

/-! ## Sources that several families cite -/

/-- For the clause that no operand is an uninitialized `this`. -/
def initializedSources : List (Source FindingId) :=
  [.text LoadsStores.uninitThis, .finding .uninitThis]

/-- For the clause that every operand has a kind. -/
def kindSources : List (Source FindingId) :=
  [ .text (std .III [1, 5] "paragraph 1 (\"The types tracked by the CLI are: int32, int64, native int, F, O, and &.\")")
  , .text (std .III [1, 1] "the list of basic CLI types")
  , .text (std .III [1, 1, 1] "the opening list (\"The CLI only operates on the numeric types\"), and the item \"Unsigned integers\"")
  , .text (std .III [1, 1, 1] "the items \"Short integers\" (\"For the purpose of stack operations the bool (§III.1.1.2) and char types are treated as unsigned 1-byte and 2-byte integers respectively.\") and \"Floating-point numbers\"")
  , .text (std .III [1, 5] "the paragraph before Table III.5, sentence 4 (\"the CLI makes no distinction between signed and unsigned integers on the stack\")")
  , .text (std .I [8, 7] "Definitions, \"The underlying type of a type T\", rule 1")
  , .text (std .I [12, 1] "the paragraph after Table I.6 (\"the only built-in operations on them are those that compute their address and copy them between the stack and memory\")")
  , .text (std .I [12, 1, 1, 1] "last paragraph (\"these types are translated into type native unsigned int for use by the VES\")")
  , .text (std .I [12, 3, 2, 1] "paragraph 3, the list of what the evaluation stack holds")
  , .text (.augment "Transient pointers" "Transient pointers" .I [12, 3, 2, 1])
  , .text (std .III [1, 1, 5, 1] "paragraphs 1-2 (unmanaged pointers \"can be used in any way that an integer can be used\")")
  , .text (std .I [8, 7] "Definitions, \"The intermediate type of a type T\", rules 1-3 and the note after them")
  , .text (std .III [1, 8, 1, 2, 1] "paragraph 1, and the informative table, column \"Verification Type (in stack state)\"")
  , .text (std .III [3, 41] "Verifiability, sentence 1 (\"Verification tracks the method signature\")")
  , .finding .untrackedOperand
  , .finding .methodPointer
  , .finding .unmanagedKind
  , .finding .genericOperand ]

/-- For the same clause where the table admits an O. -/
def objectSources : List (Source FindingId) :=
  [ .text (std .I [8, 7] "Definitions, \"A type T is a reference type if and only if\", rules 1-2, and the note after them")
  , .text (std .I [12, 1, 1, 2] "paragraph 1")
  , .text (std .III [1, 8, 1, 2, 1] "paragraphs 2-3 (arrays, and the null type)")
  , .text (std .III [3, 45] "Description, sentence 1 (\"The ldnull pushes a null reference (type O) on the stack.\")")
  , .text (std .III [1, 8, 1, 1] "the paragraph \"In the verification semantics\", and the one after it (boxed types)")
  , .text (std .III [4, 1] "Description, and Verifiability, sentences 2-3")
  , .text (std .I [8, 2, 4] "the list of boxable types, item 1 (\"excluding typed references\")")
  , .text (.augment "Ref Fields" "I.8.6.1.1" .I [8, 6, 1, 1]) ]

/-- Why the clause on the uninitialized `this` reads an input. -/
def marksLeftOut : String :=
  "Which operands are an uninitialized this is an input of the rule. The state does not carry \
   it: a stack slot would have to be marked when ldarg loads one, and the mark kept through \
   copies and along every path, until the base class constructor is called."

/-- What the result would have to do to the marks. -/
def marksAfter : String :=
  " If the state marked the stack slots that hold an uninitialized this, the marks of the \
   operands would go with them, the value pushed would have none, and the marks beneath would \
   stay."

/-- What a rule leaves out of arithmetic on managed pointers. -/
def offsetsLeftOut : String :=
  "That arithmetic on managed pointers is defined only \"For pointers into the same array or \
   object\" (§III.1.1.5; the informative §I.12.1.5 says \"elements of the same array\", finding \
   F-138), and that the result must be an address the garbage collector allows (§III.1.1.5, last \
   paragraph). These are facts about values, and verification \"does not take advantage of any \
   data values\" (§III.1.8.1.1). Every such use is shaded, and so unverifiable already."

/-! ## What the shared definitions rest on -/

/-- The tables of `Codicil/Tables/Numeric.lean`, and the definitions of this module. -/
def numericStated : List (Stated FindingId) :=
  [ { declarations :=
        [ "Codicil.Numeric.BinaryTable", "Codicil.Numeric.binaryTable"
        , "Codicil.Numeric.binaryTable_iff", "Codicil.Numeric.Row", "Codicil.Numeric.NumericBox"
        , "Codicil.Numeric.BinaryOp", "Codicil.Numeric.NumericBox.Admits"
        , "Codicil.Numeric.NumericBox.admits", "Codicil.Numeric.NumericBox.admits_iff"
        , "Codicil.Numeric.BinaryFor", "Codicil.Numeric.binaryFor"
        , "Codicil.Numeric.binaryFor_iff", "Codicil.Numeric.mul_not_shaded" ]
      defines := "Table III.2, Binary Numeric Operations, and the table read for one instruction"
      cites := [ std .III [1, 5] "paragraph 2 and Table III.2, printed page 302" ] }
  , { declarations :=
        [ "Codicil.Numeric.ComparisonTable", "Codicil.Numeric.comparisonTable"
        , "Codicil.Numeric.comparisonTable_iff", "Codicil.Numeric.comparisonTable_symmetric"
        , "Codicil.Numeric.CompareBox", "Codicil.Numeric.CompareOp"
        , "Codicil.Numeric.equalityOps", "Codicil.Numeric.CompareBox.Admits"
        , "Codicil.Numeric.CompareBox.admits", "Codicil.Numeric.CompareBox.admits_iff"
        , "Codicil.Numeric.CompareFor", "Codicil.Numeric.compareFor"
        , "Codicil.Numeric.compareFor_iff" ]
      defines := "Table III.4, Binary Comparison or Branch Operations, with its footnotes, and the table read for one instruction"
      cites :=
        [ std .III [1, 5] "the paragraph before Table III.4, Table III.4 and footnotes 1-2, printed pages 302-303"
        , std .I [12, 1, 4] "the paragraph \"Load constant\", last sentence (\"[.s]\")" ]
      findings := [ .orderedReferences ]
      elsewhere := [224] }
  , { declarations :=
        [ "Codicil.Numeric.IntegerTable", "Codicil.Numeric.integerTable"
        , "Codicil.Numeric.integerTable_iff", "Codicil.Numeric.integerTable_symmetric"
        , "Codicil.Numeric.Complement", "Codicil.Numeric.complement"
        , "Codicil.Numeric.complement_iff" ]
      defines := "Table III.5, Integer Operations, and its unary reading for not"
      cites :=
        [ std .III [1, 5] "the paragraph before Table III.5 and Table III.5, printed page 303" ] }
  , { declarations :=
        [ "Codicil.Numeric.ShiftTable", "Codicil.Numeric.shiftTable"
        , "Codicil.Numeric.shiftTable_iff", "Codicil.Numeric.integerTable_shiftTable_differ" ]
      defines := "Table III.6, Shift Operations, and where it and Table III.5 disagree"
      cites :=
        [ std .III [1, 5] "the paragraph before Table III.6 and Table III.6, printed pages 303-304" ]
      findings := [ .shiftTable ] }
  , { declarations :=
        [ "Codicil.Numeric.ConversionTable", "Codicil.Numeric.conversionTable"
        , "Codicil.Numeric.conversionTable_iff", "Codicil.Numeric.ConvertRow"
        , "Codicil.Numeric.ConvertAction", "Codicil.Numeric.ConvertBox"
        , "Codicil.Numeric.truncateBox", "Codicil.Numeric.toZeroBox", "Codicil.Numeric.stopGCBox" ]
      defines := "Table III.8, Conversion Operations, with its footnotes"
      cites :=
        [ std .III [1, 5] "the paragraph before Table III.8, Table III.8 and footnotes 1-4, printed pages 304-305" ]
      findings := [ .objectConversion, .managedConversion, .shortExtension, .checkedSignExtension ] }
  , { declarations :=
        [ "Codicil.Numeric.KindOf", "Codicil.Numeric.kindOf", "Codicil.Numeric.kindOf_iff"
        , "Codicil.Numeric.Kind", "Codicil.Numeric.KindsOf", "Codicil.Numeric.kindsOf"
        , "Codicil.Numeric.kindsOf_iff", "Codicil.Numeric.kindOf_intermediate" ]
      defines := "which of the six types tracked by the CLI a type counts as"
      cites :=
        [ std .III [1, 5] "paragraph 1 (\"The types tracked by the CLI are: int32, int64, native int, F, O, and &.\")"
        , std .III [1, 1] "the list of basic CLI types"
        , std .III [1, 1, 1] "the opening list, and the items \"Short integers\", \"Unsigned integers\" and \"Floating-point numbers\""
        , std .III [1, 5] "the paragraph before Table III.5, sentence 4 (\"the CLI makes no distinction between signed and unsigned integers on the stack\")"
        , std .I [12, 1] "the paragraph after Table I.6"
        , std .I [12, 1, 1, 1] "last paragraph"
        , std .I [12, 1, 1, 2] "paragraphs 1-2 (O and &)"
        , std .I [12, 3, 2, 1] "paragraph 3, the list of what the evaluation stack holds"
        , .augment "Transient pointers" "Transient pointers" .I [12, 3, 2, 1]
        , std .III [1, 1, 5, 1] "paragraphs 1-2"
        , std .I [8, 7] "Definitions, \"The underlying type of a type T\", \"The intermediate type of a type T\", and \"A type T is a reference type if and only if\""
        , std .I [8, 9] "the note after the list of explicit type definers (\"Array types, explicitly defined object types, and boxed types are object types\")"
        , std .I [8, 2, 4] "the list of boxable types, item 1"
        , .augment "Ref Fields" "I.8.6.1.1" .I [8, 6, 1, 1]
        , std .III [1, 8, 1, 1] "the paragraph \"In the verification semantics\""
        , std .III [1, 8, 1, 2, 1] "paragraphs 1-3, and the informative table"
        , std .III [1, 8, 1, 2, 2] "paragraph 1 (controlled-mutability managed pointers)"
        , std .III [3, 41] "Verifiability, sentence 1"
        , std .III [3, 45] "Description, sentence 1"
        , std .III [4, 1] "Verifiability, sentences 2-3" ]
      findings := [ .untrackedOperand, .methodPointer, .unmanagedKind, .genericOperand ] }
  , { declarations :=
        [ "Codicil.Numeric.ExplicitAddress", "Codicil.Numeric.explicitAddress"
        , "Codicil.Numeric.explicitAddress_iff" ]
      defines := "whether a type on the stack is an unmanaged pointer type"
      cites := [ std .III [1, 1, 5, 1] "paragraph 1" ]
      findings := [ .pointerArithmetic ]
      elsewhere := [11] }
  , { declarations :=
        [ "Codicil.Numeric.White", "Codicil.Numeric.white", "Codicil.Numeric.white_iff"
        , "Codicil.Numeric.StackType", "Codicil.Numeric.stackType"
        , "Codicil.Numeric.stackType_iff", "Codicil.Numeric.white_isSome"
        , "Codicil.Numeric.mul_white", "Codicil.Numeric.integerTable_stackType"
        , "Codicil.Numeric.shiftTable_stackType" ]
      defines := "the type on the stack that an unshaded box gives"
      cites :=
        [ std .III [1, 5] "paragraph 2 and Tables III.2, III.5 and III.6, the result types in the boxes" ]
      findings := [ .shadedResult ] } ]

/-! ## Types and helpers that the examples use -/

namespace Examples

/-- A class. -/
def cls : Ty := .named .classType 5 .nil
/-- A managed pointer to int32. -/
def ptr : Ty := .byref int32
/-- A controlled-mutability managed pointer to int32. -/
def readonlyPtr : Ty := .controlled int32
/-- int32*, kept as its own type. -/
def star : Ty := .unmanaged int32
/-- A method pointer, to a managed static method that takes nothing and returns nothing. -/
def ftn : Ty := .method ⟨true, 0, none⟩ .staticMethod .nil .void
/-- A user-defined value type. -/
def value : Ty := .named .value 9 .nil

/-- What a rule says of a stack, in short: the type it pushes, or the verdict. -/
inductive Outcome where
  | pushes (t : Ty)
  | rejects (v : Verdict)
  /-- Control does not fall through, or the stack is empty afterwards. No rule here gives
  this. -/
  | other
  deriving DecidableEq

/-- The outcome in short. -/
def outcome {C F : Type} [Clauses C F] (r : Result C (Succ Ty)) : Outcome :=
  match r with
  | .ok ⟨some ⟨t :: _⟩, _⟩ => .pushes t
  | .ok _ => .other
  | .fail cs => .rejects (verdictOf cs)

/-- Invalid, in the printed table of an example. -/
abbrev inv : Outcome := .rejects .invalid
/-- Unverifiable, in the printed table of an example. -/
abbrev unv : Outcome := .rejects .unverifiable
/-- Accepted, pushing int32. -/
abbrev i4 : Outcome := .pushes int32
/-- Accepted, pushing int64. -/
abbrev i8 : Outcome := .pushes int64
/-- Accepted, pushing native int. -/
abbrev ni : Outcome := .pushes nativeInt
/-- Accepted, pushing F. -/
abbrev fl : Outcome := .pushes .floating

/-- One type of each kind, in the order of the rows and columns of the tables. -/
def columns : List Ty := [int32, int64, nativeInt, .floating, ptr, cls]

/-- The row of a binary rule for value1 of type `a`: the outcome for value2 of each of the six
kinds. -/
def row {C F : Type} [Clauses C F] (run : List Ty → Result C (Succ Ty)) (a : Ty) :
    List Outcome :=
  columns.map fun b => outcome (run [b, a])

end Examples

end Codicil.Numeric
