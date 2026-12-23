import Codicil.Families.Numeric
import Codicil.Exceptions.Flow

/-!
# What the branches and the other transfers of control share

The families are `br`, `brfalse`, `brtrue`, `beq`, `bge`, `bge.un`, `bgt`, `bgt.un`, `ble`,
`ble.un`, `blt`, `blt.un`, `bne.un`, `switch`, `ret`, `leave`, `throw`, `rethrow`, `endfilter` and
`endfinally`. Their rules are reconciled from the drafts of two authors, neither of whom saw the
other's. The rule for `leave` was also compared with a third draft, written before theirs and not
shown to them. This module holds

* the findings of these families, F-200 to F-224, as one type. F-224, on the signed ordered
  comparisons of two managed pointers, was a part of finding F-134 until 2026-12-22;
* `Cited`, the findings that a clause of one of them may cite: those above, those of the numeric
  instructions, those that a test of verifier-assignable-to depends on, and those of the shared
  definitions on exception handling;
* what a rule reads about the method and the place of the instruction (`Site`), the operand of a
  branch (`OffsetForm`, `Fits`) and the address it names (`ValidTarget`, `ValidTargets`);
* two results that `Codicil/State.lean` has no name for (`exits`, `fallThroughOrEach`);
* the shared rules: `equalityRule` for `beq` and `bne.un`, `orderingRule` for the eight ordering
  branches, and `unaryRule` for `brfalse` and `brtrue`, with the data of their clauses. Each
  family writes its rule out line by line, with clauses of its own, and proves that it is the
  shared rule for its instruction.

**The order of the lines.** The rules put the conditions that do not read the target first: the
offset, then the stack and the operands. The line that finds the target comes after them, and only
the conditions that read the target stand below it. So a bad target never hides a failure on the
operands. The other way round something is hidden: when an operand line that finds a value fails
(too few items, an operand without a kind, a box marked ✗), the target is not looked at. The
verdict is `invalid` in either case.

**The marks.** Whether an operand is an uninitialized `this` is an input beside the stack. The mark is
about a value that the instruction takes, so the test of it stands below the line that finds the
value, although it reads the mark and not the type found. On a stack with too few items there is no
such value, and nothing is said of its mark.

**Table III.4** is `Codicil.Numeric.compareFor`. The drafts of both authors had a table of their
own, and each agrees with it box by box.

**The kind of a type on the stack** is `Codicil.Numeric.kindOf`. It gives a method pointer no kind
(finding F-121, convention C-2). So a branch or a `switch` on a method pointer is invalid here.
**Both drafts of this batch read it otherwise:** each counted a method pointer as a native int, and
accepted it wherever a native int is.

Which findings on the kind of an operand a clause cites depends on what the clause asks. The ten
branches on two operands read a table, and cite F-007, F-121, F-122 and F-129. The other
instructions read no table; `brfalse`, `brtrue` and `switch` cite F-201 in place of F-007. `throw`
and `endfilter` cite neither: their sections say what the operand shall be. `brfalse` does not cite F-122:
§III.3.17 names the unmanaged pointer. `throw` and `endfilter` cite neither F-121 nor F-122: they
reject a native int as invalid, so they give the same outcome under every reading of the two.

**The uninitialized `this`.** `brfalse`, `brtrue`, `beq`, `bne.un`, `throw` and `ret` take the mark
of an operand as an input, and are unverifiable when it is set (finding F-202). The eight ordering
branches, `switch` and `endfilter` have no such clause: they reject every object reference, and so
an uninitialized `this`, as invalid.

**Exception handling.** The conditions are those of `Codicil/Exceptions/Flow.lean`. None is
restated here. A clause that reads one of them cites the findings on it (F-060 to F-080) that have a
reading by which the clause would do something else.
-/

namespace Codicil.Branches

open Codicil Codicil.Types Codicil.Numeric
open Codicil.Exceptions (Code Table)
open Codicil.LoadsStores (controlled)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | targetVerdict
  | untrackedOperand
  | uninitThis
  | unaryTypes
  | brtrueOperand
  | bgtUnObjects
  | sameArray
  | switchOperand
  | belowReturned
  | returnType
  | byrefReturn
  | constructorReturns
  | objectConstructor
  | thisEscapes
  | endfilterType
  | endfilterOnlyItem
  | filterValue
  | noPathAfter
  | delegateLeave
  | emptyAfterTransfer
  | returnWidth
  | bgeMeaning
  | endsWithRethrow
  | shortSpelling
  | signedManaged
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .targetVerdict =>
    { number := 200
      kind := .ambiguous
      about :=
        [ std .III [1, 7, 2] "paragraph 1, sentence 1"
        , std .III [1, 7, 6] "the heading (\"Branch verification constraints\") and its one sentence"
        , std .III [2] "paragraph 1, the sentence beginning \"It is not valid CIL to branch\""
        , std .III [3, 15] "Description, paragraph 2, and Correctness"
        , std .III [3, 46] "Correctness" ]
      summary := "The target of a branch, a switch or a leave is not the first byte of an \
        instruction of the method. Is the instruction invalid, or only unverifiable? The \
        sentence \"The target of all branch instruction shall be a valid branch target \
        (see§III.1.7.2) within the method holding that branch instruction\" stands under the \
        heading \"Branch verification constraints\". But §III.1.7.2 says that the first bytes of \
        the instructions are \"the only valid instruction targets\"; §III.2 says that \"It is not \
        valid CIL to branch to the instruction following the prefix\"; the Correctness paragraph \
        of leave says that \"Correct CIL requires the computed destination lie within the current \
        method\"; and those of the branches ask for \"all of the control transfer rules specified \
        above\", the rule on prefixes among them."
      workingChoice := "Invalid, for every branch, switch and leave. Both authors answered so."
      alternatives :=
        [ { reading := "Only unverifiable where no Correctness paragraph names the condition: a \
              branch or a switch to an address outside the method, or within an instruction, is \
              correct CIL that is not verifiable."
            effect := .verdictOnly } ] }
  | .untrackedOperand =>
    { number := 201
      kind := .silent
      about :=
        [ std .III [3, 17] "Description, sentence 1"
        , std .III [3, 18] "Description, paragraphs 1 and 2"
        , std .III [3, 66] "Description, paragraph 2"
        , std .I [12, 3, 2, 1] "paragraph 3, the list of what the evaluation stack holds" ]
      summary := "The stack can hold a value of a user-defined value type or a typed reference. \
        The sections of brfalse and brtrue name the types of their operand among those the CLI \
        tracks, that of switch names none, and none of the three speaks of these values. May \
        one of them be the operand? Finding F-007 asks the same of the instructions that read an \
        operand type table. For throw the question is not open: its Correctness paragraph says \
        that \"Correct CIL ensures that object is always either null or an object reference (i.e., \
        of type O)\" (§III.4.31), and by convention C-1 any other operand is invalid. Nor is it for \
        endfilter, whose value \"shall be of type int32\" (§III.3.34); what a value of any other type \
        makes the code is finding F-214. Author 1 raised the question for this batch. Author 2's draft gives \
        the working choice and records no question."
      workingChoice := "No: the use is invalid. It is in none of the lists, and no source says \
        what it would mean."
      convention := some .C2
      alternatives :=
        [ { reading := "Such an operand makes brfalse, brtrue or switch unverifiable, and not \
              invalid."
            effect := .verdictOnly } ] }
  | .uninitThis =>
    { number := 202
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2"
        , std .III [3, 5] "Description, sentence 2 (\"The effect is identical to performing a ceq instruction followed by a brtrue target.\")"
        , std .III [3, 17] "Description, sentence 1"
        , std .III [4, 31] "Verifiability"
        , std .III [3, 57] "Verifiability"
        , std .II [10, 5, 1] "paragraph 1, sentence 3" ]
      summary := "May an uninitialized this be the operand of one of these instructions? \
        §III.1.8.1.4 says that \"No operations can be performed on an uninitialized this except \
        for storing into and loading from the object’s fields\". The sections of the \
        instructions state no exception for a constructor. The question decides whether brfalse, \
        brtrue, beq and bne.un may test the reference, and whether throw may throw it. For ret it \
        makes no difference to a valid method: only a constructor has an uninitialized this, and \
        an instance constructor \"shall not return a value\" (§II.10.5.1). Neither draft has a \
        clause on this. Author 1 does not mention the question, and author 2 leaves it to the \
        analysis of the method. The project's lead added the clause, under the working choice \
        that the maintainer let stand for the loads and stores and that finding F-120 follows for \
        the numeric instructions."
      workingChoice := "Every instruction that takes the value as an operand is an operation on \
        it, and is unverifiable. beq so agrees with ceq (finding F-120), as §III.3.5 says it does."
      alternatives :=
        [ { reading := "Testing the reference does nothing to the object, and is allowed; so is \
              throwing it. The rules of both drafts accept these uses."
            effect := .acceptsMore }
        , { reading := "The prohibition is a condition of correct CIL: the instruction is \
              invalid."
            effect := .verdictOnly } ] }
  | .unaryTypes =>
    { number := 203
      kind := .ambiguous
      about :=
        [ std .III [3, 17] "Description, sentence 1, and Correctness"
        , std .III [3, 18] "Description, paragraphs 1 and 2, and Correctness"
        , std .III [1, 8] "paragraph 5" ]
      summary := "The Description of brfalse lists the types of value, and that of brtrue names \
        two. As to the operand, the Correctness paragraphs of both require only \"a minimum of one \
        item on the stack\". Is an operand of another type, an F for example, invalid, or only unverifiable? \
        Author 2 raised the question. Author 1's draft gives the working choice and records no \
        question."
      workingChoice := "Invalid: the Description is normative text that names the types, among \
        those the CLI tracks, that the operand has."
      convention := some .C1
      alternatives :=
        [ { reading := "The Correctness paragraph is complete, and the types of the Description \
              bind verification only: an operand of another type is unverifiable."
            effect := .verdictOnly } ] }
  | .brtrueOperand =>
    { number := 204
      kind := .ambiguous
      about :=
        [ std .III [3, 18] "Description, paragraphs 1 and 2"
        , std .III [3, 17] "Description, sentence 1"
        , std .III [3, 5] "Description, sentence 2"
        , std .III [3, 21] "Description, paragraph 1" ]
      summary := "Which types may the operand of brtrue have? §III.3.18 says \"value (of type \
        native int)\", and goes on: \"If the value is an object reference (type O) then brinst (an \
        alias for brtrue) transfers control if it represents an instance of an object\". It names \
        no other type. The section of the opposite instruction, brfalse, says \"value (of type \
        int32, int64, object reference, managed pointer, unmanaged pointer or native int)\". And \
        §III.3.5 says of beq that \"The effect is identical to performing a ceq instruction \
        followed by a brtrue target\", where ceq pushes an int32 (§III.3.21). The two authors \
        answered differently."
      workingChoice := "int32, native int and O, which is author 2's answer. The int32 is needed \
        for what §III.3.5 says of beq. No sentence says that brtrue takes an int64 or a managed \
        pointer, and either is invalid. The question is open for the maintainer."
      convention := some .C2
      alternatives :=
        [ { reading := "The words of §III.3.18 as printed: native int and O only. brtrue of an \
              int32, the result of ceq for example, is then invalid."
            effect := .rejectsMore }
        , { reading := "Author 1's: the list of brfalse in §III.3.17, since brtrue is its \
              opposite. An int64 and a managed pointer are then accepted too."
            effect := .acceptsMore } ] }
  | .bgtUnObjects =>
    { number := 205
      kind := .conflict
      about :=
        [ std .III [1, 5] "Table III.4, the box O by O and footnote 2"
        , std .III [3, 9] "Description, paragraph 1"
        , std .III [1, 1, 4] "sentence 2" ]
      summary := "The box of Table III.4 for two object references lists beq, bne.un and ceq, and \
        its footnote adds cgt.un. §III.3.9 says of bgt.un that \"The effect is identical to \
        performing a cgt.un instruction followed by a brtrue target\". Is bgt.un allowed on two \
        object references? Both authors raised the question."
      workingChoice := "No. The list and its footnote name the instructions, and bgt.un is not \
        among them. §III.1.1.4 agrees: \"the only comparison operations permitted are equality \
        and inequality between two object references\"."
      alternatives :=
        [ { reading := "bgt.un of two object references is accepted, as the cgt.un and the brtrue \
              that it is said to be identical to are."
            effect := .acceptsMore } ] }
  | .sameArray =>
    { number := 206
      kind := .ambiguous
      about :=
        [ std .III [1, 5] "Table III.4, the box & by & and footnote 1"
        , std .I [12, 1, 5] "the paragraph beginning \"Arithmetic operations upon managed pointers\", informative" ]
      summary := "The box of Table III.4 for two managed pointers has a check mark and is not \
        shaded. Its footnote says that, except for the tests of equality, \"these combinations \
        make sense if both operands are known to be pointers to elements of the same array\", and \
        that \"there is no security issue for a CLI that does not check this constraint\". Is it a \
        condition on an ordering branch that the two pointers point into one array? Both authors \
        raised the question. That the informative §I.12.1.5 lists only the unsigned comparisons \
        of managed pointers is in finding F-224."
      workingChoice := "No. The footnote says when the comparison makes sense, and that it need \
        not be checked. Whether two pointers point into one array is a fact about values, and \
        verification \"does not take advantage of any data values\" (§III.1.8.1.1)."
      alternatives :=
        [ { reading := "It is a condition of verifiability. The types do not show that it holds, \
              so an ordering branch on two managed pointers is unverifiable."
            effect := .rejectsMore } ] }
  | .switchOperand =>
    { number := 207
      kind := .silent
      about :=
        [ std .III [3, 66] "Stack Transition, Description, paragraphs 1 and 2, Correctness and Verifiability" ]
      summary := "§III.3.66 names no type for the operand of switch. It says that switch \"pops \
        value off the stack and compares it, as an unsigned integer, to n\", the number of \
        targets, which is an unsigned int32 in the instruction stream. Which types may value have?"
      workingChoice := "int32, int64 and native int, each of which can be compared as an unsigned \
        integer. The section does not say what the comparison would mean for an F, an object \
        reference or a managed pointer, and each is invalid. Both authors answered so. Author 2 \
        named convention C-1. The section names no type, so it is C-2."
      convention := some .C2
      alternatives :=
        [ { reading := "int32 only, the type of n."
            effect := .rejectsMore }
        , { reading := "int32 and native int only, which can be combined with one another \
              (§III.1.1.1), and not int64."
            effect := .rejectsMore }
        , { reading := "A value that is no integer makes the switch unverifiable, and not \
              invalid."
            effect := .verdictOnly } ] }
  | .belowReturned =>
    { number := 208
      kind := .ambiguous
      about :=
        [ std .III [3, 57] "Description, paragraph 1, last sentence"
        , std .III [3, 57] "Correctness"
        , std .I [12, 4] "the list of restrictions, item 3"
        , std .III [1, 8] "paragraph 5" ]
      summary := "The stack \"shall be empty except for the value to be returned\" (§III.3.57), and \
        \"shall be empty after the return value is popped by a ret instruction\" (§I.12.4). What \
        is a ret that leaves something on the stack: invalid, or only unverifiable? The \
        Correctness paragraph of ret speaks of \"control constraints\", and §III.1.8 asks for \"the \
        top items on the stack\" only. Author 1 raised the question. Author 2's draft gives the \
        working choice and records no question."
      workingChoice := "Invalid. Both sentences say what shall be, §I.12.4 gives its sentence \
        among the restrictions that \"shall be observed\", and neither stands under \
        Verifiability."
      alternatives :=
        [ { reading := "Unverifiable: this is no control constraint, and the top of the stack is \
              what the diagram shows."
            effect := .verdictOnly } ] }
  | .returnType =>
    { number := 209
      kind := .ambiguous
      about :=
        [ std .III [3, 57] "Verifiability"
        , std .III [3, 57] "Description, paragraph 1, sentence 2"
        , std .III [1, 8] "paragraph 5" ]
      summary := "The value returned is not verifier-assignable-to the declared return type. Is \
        ret invalid, or only unverifiable? The Verifiability paragraph states the condition: \
        \"Verification requires that the type of retVal is verifier-assignable-to the declared \
        return type of the current method.\" The Description says that the return type \
        \"determines the type of value to be fetched from the top of the stack\". The two authors \
        divided the matter differently."
      workingChoice := "Unverifiable, in every case, which is author 1's answer. The one condition \
        on the type is stated with verifier-assignable-to in a Verifiability paragraph. The same \
        question is open for the arguments of a call (F-001), for stloc (F-021) and for starg \
        (F-109), and the four are to be ruled on together."
      convention := some .C1
      alternatives :=
        [ { reading := "Author 2's: a value whose basic type differs from that of the return type \
              is invalid, apart from an int32 for a native int and the reverse. Finer mismatches \
              are unverifiable. An int64 returned from a method that returns int32 is then \
              invalid."
            effect := .verdictOnly }
        , { reading := "The same division, as author 2's draft states it, with what follows for a \
              generic parameter X: a value of type boxed X returned as a constraint of X that is \
              its own verification type and is not a reference type, int8 for example, is \
              rejected, as invalid, since boxed X is an object reference and the constraint is \
              not, although the \
              relation verifier-assignable-to holds (\"a boxed generic parameter is \
              assignable-to\" its constraint types, §III.1.8.1.1). That it holds rests on the \
              working choice of finding F-040, and finding F-031 has the case of a constraint \
              that is not its own verification type."
            effect := .rejectsMore }
        , { reading := "The basic types must be the same, and an int32 is not returned where a \
              native int is declared, or the reverse."
            effect := .rejectsMore } ] }
  | .byrefReturn =>
    { number := 210
      kind := .conflict
      about :=
        [ std .I [8, 2, 1, 1] "paragraph 1, last sentence, and the rationale after it"
        , std .III [1, 8, 1, 2, 1] "the paragraph after the informative table, and its rationale"
        , .augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1]
        , .augment "ByRefLike types in generics" "II.10.1.7" .II [10, 1, 7]
        , std .I [8, 6, 1, 3] "the paragraph on the typed reference"
        , .augment "Ref Fields" "I.8.6.1.1" .I [8, 6, 1, 1]
        , .augment "Ref Fields" "I.8.6.1.3" .I [8, 6, 1, 3]
        , std .II [14, 4, 2] "the list on managed pointers, item 1, informative" ]
      summary := "May verifiable code return a managed pointer, a typed reference or a value of \
        another byref-like type? §I.8.2.1.1 says: \"Using a managed pointer type for the return \
        type of methods (§I.8.6.1.5) is not verifiable (§I.8.8).\" §III.1.8.1.2.1 says: \"A method \
        can be defined as returning a managed pointer, but calls upon such methods are not \
        verifiable. When returning byrefs, verification is done at the return site, not at the \
        call site.\" Its rationale says that some of these returns are \"perfectly verifiable\" and \
        some not, and that telling them apart \"is a burden, and therefore not included in this \
        standard\". The augments document says that \"Byref-like types have the same restrictions \
        as byrefs\", and that a typed reference is a byref-like type. For the accepting reading \
        speak the words \"verification is done at the return site\"; the informative §II.14.4.2, \
        by which a managed pointer can be returned as a value; and, for a typed reference, the \
        amended §I.8.6.1.1: \"This type shall only be used for parameters, the type of a field, \
        return values and local variables.\" The two authors answered differently."
      workingChoice := "No: such a ret is unverifiable, for all three. This is author 2's answer. \
        A generic parameter that allows byref-like types counts as one of them. Whether the \
        declared return type is a byref-like type other than the typed reference is an input."
      alternatives :=
        [ { reading := "Author 1's: a managed pointer is returned like any other value, and the \
              ret is verifiable if the value is verifier-assignable-to the return type. \
              Verification rejects the call of such a method, and not the return."
            effect := .acceptsMore }
        , { reading := "The ret is verifiable where the pointer is shown to outlive the method, \
              such as one to a field of an object."
            effect := .acceptsMore }
        , { reading := "The return is not correct CIL either, and the ret is invalid. For a \
              managed pointer this rests on §I.8.2.1.1, by which managed pointer types \"are only \
              allowed for\" the uses it lists. The augments document adds to the list instance \
              fields of byref-like types, and not return types. For a typed reference the 6th \
              edition had a prohibition by name: \"nor shall it be used as the type of a field, \
              element of an array, or return value\" (§I.8.6.1.3). The augments document removes it, \
              and its §I.8.6.1.1 lists return values among the uses of the type. What is left for \
              this reading, for a typed reference as for any byref-like type, is that such types \
              have \"the same restrictions as byrefs\" (§I.8.2.1.1, as amended)."
            effect := .verdictOnly } ] }
  | .constructorReturns =>
    { number := 211
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2, sentence 1"
        , std .III [1, 8, 1] "last paragraph" ]
      summary := "\"An object constructor shall not return unless a constructor for the base \
        class or a different construct for the object’s class has been called on the newly \
        constructed object.\" Is a ret that breaks this invalid, or only unverifiable? The \
        sentence is in the description of the verification algorithm, and the section of ret does \
        not repeat it. Both authors raised the question. The two authors of the judgment \
        method-marks differ in the same way: for author 1 such a ret is invalid, for author 2 \
        unverifiable."
      workingChoice := "Unverifiable. The sentence says what verification asks, and §III.1.8.1 \
        says that validity conditions are given with the instructions and in Partition II."
      alternatives :=
        [ { reading := "Invalid: \"shall not return\" binds the constructor, and not only the \
              verifier."
            effect := .verdictOnly } ] }
  | .objectConstructor =>
    { number := 212
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2, sentence 1"
        , std .I [8, 9, 9] "paragraph 1, sentence 1" ]
      summary := "System.Object \"does not inherit from any other object type\" (§I.8.9.9), so its \
        constructor has no constructor of a base class to call. Is it exempt from the condition \
        that a constructor calls another before it returns? Author 2 raised the question. Author \
        1's draft makes no exemption and records no question. Both authors of the judgment \
        method-marks exempt it: in their drafts the constructor of System.Object starts with no \
        constructor owed. That judgment follows the working choice here, and does not tell \
        System.Object apart."
      workingChoice := "No exemption: the text states none."
      alternatives :=
        [ { reading := "The constructor of System.Object may return at once: there is nothing to \
              call."
            effect := .acceptsMore } ] }
  | .thisEscapes =>
    { number := 213
      kind := .ambiguous
      about :=
        [ .augmentHeading "Ref Fields" "III.1.7.7 Opt-in restrictions › III.1.7.7.1 (Version 11 and above) Escaping `this` from value type instance methods"
        , std .III [3, 57] "Description, paragraph 1" ]
      summary := "In a module that opts in, with version 11 or above in its RefSafetyRulesAttribute, \
        \"Valid IL shall ensure that the `this` argument of an \
        instance method on a value type does not escape the method\" unless one of two conditions \
        holds. The first is an annotation: \"The method and any method it overrides are annotated \
        with `System.Diagnostics.CodeAnalysis.UnscopedRefAttribute`. For a property accessor, the \
        annotation may be applied to the property instead.\" The second is about where the instance \
        is: \"The value type instance resides in unmanaged memory, stack-allocated \
        storage, or pinned GC heap storage.\" Returning the pointer, or one derived from it, is one \
        way to escape. What does the rule for ret make of it? Whether a value comes from this is a \
        fact about the data flow of the whole method, and where the instance resides is a fact of \
        run time. Author 1's draft has one input, that the value escapes and the exemption by \
        annotation does not hold, makes such a ret invalid, and does not count the exemption by residence. Author \
        2's draft has inputs for the escape and for each of the exemptions, and makes a ret \
        invalid where the value escapes and no exemption holds."
      workingChoice := "The rule for ret states no condition and takes no input. It records the \
        passage. The judgment method-marks, which says what is kept along the paths of a method, \
        keeps nothing of where a pointer came from (finding F-340), so that no judgment states the \
        condition."
      alternatives :=
        [ { reading := "Author 1's: ret is invalid if the value returned is this, or is derived \
              from it, unless the exemption by annotation holds in full (the method, any method \
              it overrides, or the property of an accessor), wherever the instance resides."
            effect := .rejectsMore }
        , { reading := "Author 2's: the same, unless the instance is given to reside in unmanaged \
              memory, stack-allocated storage or pinned storage."
            effect := .rejectsMore } ] }
  | .endfilterType =>
    { number := 214
      kind := .ambiguous
      about :=
        [ std .III [3, 34] "Description, sentence 2"
        , std .III [3, 34] "Correctness and Verifiability" ]
      summary := "The value that endfilter takes \"shall be of type int32\". Is one of another type \
        invalid, or only unverifiable? The sentence is in the Description; the Correctness \
        paragraph speaks only of \"control transfer restrictions\"; and the Verifiability \
        paragraph names the type again. Author 1 raised the question. Author 2's draft gives the \
        working choice and records no question."
      workingChoice := "Invalid, a native int included: normative text names the type, among \
        those the CLI tracks, that the operand must have."
      convention := some .C1
      alternatives :=
        [ { reading := "Unverifiable: the Verifiability paragraph states the condition, and the \
              Correctness paragraph does not."
            effect := .verdictOnly } ] }
  | .endfilterOnlyItem =>
    { number := 215
      kind := .conflict
      about :=
        [ std .III [3, 34] "Stack Transition"
        , std .III [3, 34] "Verifiability"
        , std .III [1, 8] "paragraph 5" ]
      summary := "The stack transition diagram of endfilter shows items beneath the value. Its \
        Verifiability paragraph says that \"The stack shall contain exactly one item (of type \
        int32).\" What is an endfilter with more than one item on the stack? Both authors raised \
        the question."
      workingChoice := "Unverifiable. The condition is in the Verifiability paragraph, and the \
        diagram allows the other items."
      alternatives :=
        [ { reading := "Invalid: \"The verifiability section specifies only requirements for \
              correct CIL generation that are not captured in that diagram\" (§III.1.8, paragraph \
              5), so the sentence is a requirement of correct CIL."
            effect := .verdictOnly }
        , { reading := "Accepted: the diagram governs, and the sentence is about the type of the \
              item. Author 1 recorded this reading."
            effect := .acceptsMore } ] }
  | .filterValue =>
    { number := 216
      kind := .ambiguous
      about :=
        [ std .III [3, 34] "Description, sentences 2 and 3, the list, and the sentence after it"
        , std .III [1, 8, 1, 1] "the paragraph on data values" ]
      summary := "The value that endfilter takes shall be \"one of a specific set of values\", 0 or \
        1. \"The result of using any other integer value is unspecified.\" Must verification know \
        that the value is 0 or 1? Author 2 raised the question. Author 1's draft gives the working \
        choice, and says so where it says what the clause on the type leaves out."
      workingChoice := "No. The types on the stack do not show the value, and verification \"does \
        not take advantage of any data values\" (§III.1.8.1.1)."
      alternatives :=
        [ { reading := "Yes: an endfilter is unverifiable unless the value is shown to be 0 or 1."
            effect := .rejectsMore } ] }
  | .noPathAfter =>
    { number := 217
      kind := .conflict
      about :=
        [ std .III [1, 8, 1, 1] "the paragraph beginning \"With the exception of the unconditional branch instructions\", sentence 1"
        , std .I [12, 4, 2, 8, 1] "the note beginning \"Most instructions can allow control to fall through\""
        , std .III [3, 34] "Description, paragraph 2, last sentence"
        , std .III [3, 35] "Description, paragraph 2, sentence 2"
        , std .III [3, 46] "Description, paragraph 1, sentence 1" ]
      summary := "\"With the exception of the unconditional branch instructions, throw, rethrow, \
        and ret, there is a control flow path from every instruction to the subsequent \
        instruction\" (§III.1.8.1.1). The sentence does not name leave, endfilter or endfinally. \
        The note in §I.12.4.2.8.1 names all three among the instructions that do not fall \
        through. Do they have a fall-through successor, that is, a path to the next instruction \
        besides any transfer to a target? (A leave with offset zero names that instruction as its \
        target.) Both authors raised the question for endfilter and endfinally, and author 1 for leave too."
      workingChoice := "No. leave \"unconditionally transfers control to target\", so it is an \
        unconditional branch; and the sections of endfilter and endfinally say that control goes \
        back to the exception mechanism."
      alternatives :=
        [ { reading := "Yes, by the words of §III.1.8.1.1: the state also goes to the next \
              instruction, and has to be merged with the state there. A method that is accepted \
              without that path can then be rejected."
            effect := .rejectsMore } ] }
  | .delegateLeave =>
    { number := 218
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 5] "paragraph 2"
        , std .III [4, 21] "Verifiability, item 7 of each list on the creation of a delegate"
        , std .III [3, 46] "Description, paragraphs 1 and 2"
        , std .I [12, 4, 2, 8, 2, 7] "the heading" ]
      summary := "Verification fails \"if a branch target is within these instruction sequences \
        (other than at the start of the sequence)\", those that create a delegate. Is the target \
        of a leave a branch target in this sense? §I.12.4.2.8.2.7 has a heading \"Branches\" that \
        does not list leave, which has a subclause of its own. Author 2 raised the question. \
        Author 1's draft states no condition on these sequences for any instruction."
      workingChoice := "Yes: leave \"is similar to the br instruction\" and transfers control to \
        its target, and the condition is about where control can arrive."
      alternatives :=
        [ { reading := "No: leave is no branch, and a leave to an address within such a sequence \
              is accepted."
            effect := .acceptsMore } ] }
  | .emptyAfterTransfer =>
    { number := 219
      kind := .ambiguous
      about :=
        [ std .I [12, 4] "the list of restrictions, item 5"
        , std .III [1, 7, 5] "paragraphs 1-3"
        , .augmentHeading "Backward branch constraints" "Backward branch constraints" ]
      summary := "The augments document deletes the section \"Backward branch constraints\", and \
        gives its number as II.1.7.5, for §III.1.7.5. Item 5 of the list in §I.12.4 makes a like \
        demand: that the stack \"shall normally be empty at the instruction following an \
        unconditional control transfer instruction\". The augments document does not mention it. \
        Does it still stand? Both authors raised the question. Both authors of the judgment \
        method-flow raised it again, and answered differently: author 2's draft \
        states item 5, author 1's does not."
      workingChoice := "It stands: the deletion is of §III.1.7.5 only."
      alternatives :=
        [ { reading := "Author 1's, for the whole method: the reason that the augments document \
              gives for the deletion (“These constraints were not enforced by any mainstream .NET \
              runtime”) covers item 5 too, and it is no longer a condition. The method `br 3; pop; \
              ret; ldnull; br 1` is then accepted, where the working choice makes it invalid: the \
              last branch brings a null to address 1, which follows a br and which no earlier \
              instruction names."
            effect := .acceptsMore } ] }
  | .returnWidth =>
    { number := 220
      kind := .conflict
      about :=
        [ std .III [3, 57] "Verifiability, the note"
        , std .III [1, 1, 1] "the item \"Short integers\", the list of when a value is truncated" ]
      summary := "The value returned is an int32 and the return type is a short integer. Is the \
        value truncated? §III.1.1.1 counts the return from a method among the cases of \
        truncation. The note in §III.3.57 says that \"as the operation is stack-to-stack no \
        representation changes occur\". Author 2 raised the question."
      workingChoice := "It is truncated: the note is informative."
      alternatives :=
        [ { reading := "It is not truncated, and the caller may find a value outside the range of \
              the type."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. It is about the value that the caller \
        receives. The rule for ret tracks types, and gives the same outcome under both readings." }
  | .bgeMeaning =>
    { number := 221
      kind := .conflict
      about := [ std .III [3, 6] "Description, sentence 2, and the list after it" ]
      summary := "The Description of bge says first that its effect \"is identical to performing a \
        clt.un instruction followed by a brfalse target\", and then that for integers it is that \
        of clt followed by brfalse. Which holds for integers? Author 2 raised the question."
      workingChoice := "clt: the list says so of integers by name."
      alternatives :=
        [ { reading := "clt.un, for integers too."
            effect := .notEstablished } ]
      pending := some "No clause cites this finding. It is about which way the branch goes, and \
        the rule gives a successor for each way. The rows of Table III.4 are the same for clt and \
        clt.un." }
  | .endsWithRethrow =>
    { number := 222
      kind := .conflict
      about :=
        [ std .I [12, 4] "the list of restrictions, item 6"
        , std .III [4, 24] "Description"
        , std .I [12, 4, 2, 8, 1] "the note beginning \"Most instructions can allow control to fall through\"" ]
      summary := "\"All paths shall terminate with one of these instructions: ret, throw, jmp, or \
        (tail. followed by call, calli, or callvirt).\" The list leaves out rethrow. May a path \
        end with one? Author 2 raised the question."
      workingChoice := "Yes: a rethrow throws, and control does not go on to the next instruction."
      alternatives :=
        [ { reading := "No: the list is complete, and a method with a path that ends in a rethrow \
              is not valid."
            effect := .rejectsMore } ] }
  | .shortSpelling =>
    { number := 223
      kind := .ambiguous
      about :=
        [ std .I [12, 1, 5] "the list on object references, item 3, informative (\"beq, beq.s, bne, bne.s, ceq\")"
        , std .III [3, 14] "the Format table"
        , std .II [15, 4, 1] "the grammar of MethodBodyItem, the item Instr" ]
      summary := "The informative §I.12.1.5 names the instructions bne and bne.s. §III.3.14 has \
        bne.un and bne.un.s only. Are bne and bne.s further names of these? Author 2 raised the \
        question."
      workingChoice := "No: they are a loose way of writing bne.un and bne.un.s."
      alternatives :=
        [ { reading := "Yes: both are further spellings of the instruction in the assembly syntax. \
              The grammar of Partition II does not exclude them: it lists no instruction, and for \
              one it refers to Partition VI (§II.15.4.1, the item Instr), which is not among the \
              sources that this project reads."
            effect := .acceptsMore } ]
      pending := some "No clause cites this finding. It is about the text form of the \
        instruction, and the rules take the decoded one." }
  | .signedManaged =>
    { number := 224
      kind := .conflict
      about :=
        [ std .III [1, 5] "Table III.4, the box & by & and footnote 1"
        , std .I [12, 1, 5] "the list on managed pointers, item 3, informative" ]
      summary := "Are the signed ordered comparisons allowed on two managed pointers? The box of \
        Table III.4 for two managed pointers has a check mark, for all the instructions, where the \
        informative §I.12.1.5 names only the unsigned ordered comparisons besides equality. That \
        list does not say that it is complete, and the two texts conflict only if it is read so. \
        Until \
        2026-12-22 this question was a part of finding F-134. The ruling on that finding does not \
        cover it."
      workingChoice := "The check mark for two managed pointers holds for every instruction of the \
        table."
      alternatives :=
        [ { reading := "The signed ordered comparisons are not allowed on two managed pointers. \
              The branches bge, bgt, ble and blt on two managed pointers are then invalid."
            effect := .rejectsMore } ] }

instance : Findings FindingId where
  info := FindingId.info
  all :=
    [ .targetVerdict, .untrackedOperand, .uninitThis, .unaryTypes, .brtrueOperand, .bgtUnObjects
    , .sameArray, .switchOperand, .belowReturned, .returnType, .byrefReturn, .constructorReturns
    , .objectConstructor, .thisEscapes, .endfilterType, .endfilterOnlyItem, .filterValue
    , .noPathAfter, .delegateLeave, .emptyAfterTransfer, .returnWidth, .bgeMeaning
    , .endsWithRethrow, .shortSpelling, .signedManaged ]

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

-- F-224 is open. The ruling on F-134, of which it was a part, does not cover it.
example : (Findings.info FindingId.signedManaged).basis = .workingChoice := by decide

/-- The findings that a clause of these families may cite. -/
inductive Cited where
  /-- A finding of this module. -/
  | own (f : FindingId)
  /-- A finding of the numeric instructions: on the kind of an operand, or on Table III.4. -/
  | numeric (f : Numeric.FindingId)
  /-- A finding that a test of verifier-assignable-to depends on
  (`LoadsStores.relationFindings`). Only `ret` cites these. -/
  | shared (f : LoadsStores.Cited)
  /-- A finding of the shared definitions on exception handling
  (`Codicil/Exceptions/Findings.lean`). -/
  | exceptions (f : Exceptions.FindingId)
  deriving DecidableEq, Repr

instance : Findings Cited where
  info
    | .own f => Findings.info f
    | .numeric f => Findings.info f
    | .shared f => Findings.info f
    | .exceptions f => Findings.info f
  all :=
    (Findings.all (F := FindingId)).map .own
      ++ (Findings.all (F := Numeric.FindingId)).map .numeric
      ++ (Findings.all (F := LoadsStores.Cited)).map .shared
      ++ (Findings.all (F := Exceptions.FindingId)).map .exceptions

/-! ## The operand of a branch, and the address it names -/

/-- The two forms of a branch: the long form, with an offset of 4 bytes, and the short form,
`.s`, with one of 1 byte. -/
inductive OffsetForm where
  | long | short
  deriving DecidableEq, Repr

/-- The offset is one that the form can hold: a signed integer of 4 bytes or of 1 byte
(§III.1.7.2, paragraphs 2 and 3). -/
def Fits (form : OffsetForm) (offset : Int) : Prop :=
  match form with
  | .long => -2147483648 ≤ offset ∧ offset ≤ 2147483647
  | .short => -128 ≤ offset ∧ offset ≤ 127

instance (form : OffsetForm) (offset : Int) : Decidable (Fits form offset) :=
  match form with
  | .long => inferInstanceAs (Decidable (-2147483648 ≤ offset ∧ offset ≤ 2147483647))
  | .short => inferInstanceAs (Decidable (-128 ≤ offset ∧ offset ≤ 127))

/-- `ValidTarget code next offset target`: an offset counted from the address `next`, "the byte
following the branch instruction" (§III.1.7.2, paragraph 2), names the address `target`, and an
instruction of the method begins there. An instruction with prefixes begins at the first of them
(§III.1.7.1), so an address past a prefix is not a target. -/
def ValidTarget (code : Code) (next : Nat) (offset : Int) (target : Nat) : Prop :=
  (next : Int) + offset = (target : Int) ∧ target ∈ code.starts

/-- The executable form of `ValidTarget`: the target, if it is valid. -/
def validTarget (code : Code) (next : Nat) (offset : Int) : Option Nat :=
  if 0 ≤ (next : Int) + offset ∧ ((next : Int) + offset).toNat ∈ code.starts then
    some ((next : Int) + offset).toNat
  else none

theorem validTarget_iff (code : Code) (next : Nat) (offset : Int) (target : Nat) :
    ValidTarget code next offset target ↔ validTarget code next offset = some target := by
  unfold ValidTarget validTarget
  constructor
  · rintro ⟨h1, h2⟩
    have ht : ((next : Int) + offset).toNat = target := by omega
    rw [ite_eq_left ⟨by omega, by rw [ht]; exact h2⟩, ht]
  · intro h
    split at h
    · rename_i hc
      cases h
      exact ⟨by omega, hc.2⟩
    · cases h

/-- The targets of a `switch`: one valid target for each offset, in order. -/
def ValidTargets (code : Code) (next : Nat) : List Int → List Nat → Prop
  | [], [] => True
  | offset :: offsets, target :: targets =>
    ValidTarget code next offset target ∧ ValidTargets code next offsets targets
  | _, _ => False

/-- The executable form of `ValidTargets`: the targets, if every one is valid. -/
def validTargets (code : Code) (next : Nat) : List Int → Option (List Nat)
  | [] => some []
  | offset :: offsets =>
    match validTarget code next offset, validTargets code next offsets with
    | some target, some targets => some (target :: targets)
    | _, _ => none

theorem validTargets_iff (code : Code) (next : Nat) (offsets : List Int) (targets : List Nat) :
    ValidTargets code next offsets targets ↔ validTargets code next offsets = some targets := by
  induction offsets generalizing targets with
  | nil => cases targets <;> simp [ValidTargets, validTargets]
  | cons offset offsets ih =>
    cases targets with
    | nil =>
      simp only [ValidTargets, validTargets, false_iff]
      split <;> simp
    | cons target targets =>
      simp only [ValidTargets, validTargets, ih, validTarget_iff]
      cases validTarget code next offset <;> cases validTargets code next offsets <;> simp

/-- What a branch reads about the method and about its own place in it. All of it is given. -/
structure Site (Tok : Type) where
  /-- The addresses at which the instructions of the method begin. -/
  code : Code
  /-- The method's exception table. -/
  table : Table Tok
  /-- The addresses within the sequences that create a delegate, other than the first of each:
  those of the `ldvirtftn` and the `newobj` in `dup; ldvirtftn; newobj`, and that of the `newobj`
  in `ldftn; newobj` (§III.4.21). -/
  interior : List Nat
  /-- The address of the instruction, its source. -/
  address : Nat
  /-- The address of the instruction after it. -/
  next : Nat

/-! ## Results that `Codicil/State.lean` has no name for -/

/-- Control goes to no instruction of the method that the rule can name: it leaves the method, or
goes to the exception mechanism. -/
def exits {α : Type} : Succ α := ⟨none, []⟩

/-- Control falls through in state `s`, or goes to any of `targets` in the same state. -/
def fallThroughOrEach {α : Type} (targets : List Nat) (s : State α) : Succ α :=
  ⟨some s, targets.map fun target => (target, s)⟩

/-! ## The kind of an operand -/

/-- The type has one of the kinds `ks` (`Numeric.KindOf`). -/
def KindIn (ks : List Kind) (t : Ty) : Prop := ∃ k, KindOf t k ∧ k ∈ ks

/-- The executable form of `KindIn`. -/
def kindIn (ks : List Kind) (t : Ty) : Bool :=
  match kindOf t with
  | some k => ks.contains k
  | none => false

theorem kindIn_iff (ks : List Kind) (t : Ty) : KindIn ks t ↔ kindIn ks t = true := by
  unfold KindIn kindIn
  simp only [kindOf_iff]
  cases kindOf t <;> simp

/-- The kinds that brfalse takes: "int32, int64, object reference, managed pointer, unmanaged
pointer or native int" (§III.3.17). An unmanaged pointer has the kind native int. -/
def brfalseKinds : List Kind := [.int32, .int64, .nativeInt, .object, .managed]

/-- The kinds that brtrue takes, by the working choice of finding F-204. -/
def brtrueKinds : List Kind := [.int32, .nativeInt, .object]

/-- The kinds that switch takes, by the working choice of finding F-207. -/
def switchKinds : List Kind := [.int32, .int64, .nativeInt]

/-- The box of Table III.4 that an ordering instruction finds is never shaded: the shaded boxes
list the tests of equality only. So the rule of the ordering branches needs no clause on
shading. -/
theorem ordering_not_shaded (op : CompareOp) (h : equalityOps.contains op = false) (a b : Kind)
    (box : CompareBox) (hb : compareFor op a b = some box) : box.shaded = false := by
  have hn : op ∉ equalityOps := by simpa using h
  cases a <;> cases b <;>
    simp [compareFor, comparisonTable, CompareBox.admits, hn] at hb <;>
    first
      | (obtain ⟨_, rfl⟩ := hb; rfl)
      | (subst hb; rfl)

/-- An ordering branch rejects two object references: the box does not list it. -/
theorem ordering_rejects_objects (op : CompareOp) (h : equalityOps.contains op = false)
    (h' : op ≠ .cgt_un) : compareFor op .object .object = none := by
  have hn : op ∉ equalityOps := by simpa using h
  simp [compareFor, comparisonTable, CompareBox.admits, hn, h']

/-! ## Sources that several families cite -/

/-- The section that describes a branch, its name, and what its Correctness paragraph says of
control transfer. -/
structure Page where
  sect : List Nat
  name : String
  /-- The first word of the sentence on the offset, which two sections capitalize. -/
  targetWord : String := "target"
  correctness : String :=
    "Correctness (\"Correct CIL shall observe all of the control transfer rules specified above\")"

/-- A place in the section. -/
def Page.at (pg : Page) (para : String) : Source Cited := .text (std .III pg.sect para)

/-- The places on the kinds of types on the stack, without the findings: a clause names those it
depends on. -/
def kindPlaces : List (Source Cited) :=
  kindSources.filterMap fun
    | .text place => some (.text place)
    | .finding _ => none

/-- The places on what is an object reference. -/
def objectPlaces : List (Source Cited) :=
  objectSources.filterMap fun
    | .text place => some (.text place)
    | .finding _ => none

/-- For the clause that no operand is an uninitialized `this`. -/
def initializedSources : List (Source Cited) :=
  [.text LoadsStores.uninitThis, .finding (.own .uninitThis)]

/-- The note that lists the instructions that do not fall through. -/
def noFallThrough : Place :=
  std .I [12, 4, 2, 8, 1] "the note beginning \"Most instructions can allow control to fall through\""

/-- The words of the sections on control transfers and blocks. -/
def noTransfer : String :=
  "Description (\"Control transfers into and out of try, catch, filter, and finally blocks cannot \
   be performed by this instruction.\")"

/-- What the judgment on control flow in a whole method adds, for a branch that also falls
through. -/
def pathsLeftOut : String :=
  "The merge of the states that arrive at an instruction, the \"type-consistency of the stack, \
   locals and arguments\" that Verifiability asks for, is for the judgment on control flow in a \
   whole method (§III.1.8.1.3), whose clause `method-flow.merge` states it for the stack. So are \
   the rules on fall through: \"Since the conditional branches and switch \
   have a fall-through case, they shall also obey the rules for fall through\" \
   (§I.12.4.2.8.2.7, last note). By §I.12.4.2.8.1 control does not fall through into a filter or a \
   handler, or out of a protected block, a filter or a handler, and it falls into a protected \
   block only with an empty stack. These rules are the same for every instruction that falls \
   through, and no rule of an instruction states them. The clauses `method-flow.noFallIntoHandler`, \
   `method-flow.noFallOutOfBlock` and `method-flow.fallsIntoTryEmpty` of that judgment do. Author \
   2's draft had them as clauses here."

/-! ## The clauses on the offset and on the target -/

open ClauseKind Verdict

def offsetInfo (pg : Page) : ClauseInfo Cited where
  kind := requires invalid
  text := "the offset is a signed integer of 4 bytes for " ++ pg.name ++ ", and of 1 byte for "
    ++ pg.name ++ ".s"
  sources :=
    [ pg.at "the Format table (<int32> and <int8>)"
    , pg.at ("Description (\"" ++ pg.targetWord ++ " is represented as a signed offset (4 bytes for "
        ++ pg.name ++ ", 1 byte for " ++ pg.name ++ ".s)\")")
    , .text (std .III [1, 7, 2] "paragraph 2, sentence 1 (\"a 1-byte or 4-byte signed relative offset\"), and paragraph 3") ]

def targetInfo (pg : Page) : ClauseInfo Cited where
  kind := requires invalid
  text := "the target, the address of the next instruction plus the offset, is the first byte of \
    an instruction of the method; for an instruction with prefixes that is its first prefix"
  sources :=
    [ pg.at "Description (\"from the beginning of the instruction following the current instruction\")"
    , pg.at "Description (\"If the target instruction has one or more prefix codes, control can only be transferred to the first of these prefixes.\")"
    , pg.at pg.correctness
    , .text (std .III [1, 7, 2] "paragraph 1, sentence 1, and paragraph 2, sentence 2")
    , .text (std .III [1, 7, 6] "the one sentence")
    , .text (std .III [1, 7, 1] "the paragraph beginning \"Instruction prefixes extend\"")
    , .text (std .III [2] "paragraph 1 (\"It is not valid CIL to branch to the instruction following the prefix, but the prefix itself is a valid branch target.\")")
    , .finding (.own .targetVerdict) ]

/-- The condition of §III.1.8.1.5 on the target. The rule for `newobj` (the batch `objects`)
states the same condition from the other end, that no branch goes to an instruction within the
sequence. Both read the same facts about the method. -/
def delegateInfo : ClauseInfo Cited where
  kind := requires unverifiable
  text := "the target is not within a sequence of instructions that creates a delegate, other than \
    at its start"
  sources :=
    [ .text (std .III [1, 8, 1, 5] "paragraph 2 (\"The verification algorithm shall fail if a branch target is within these instruction sequences (other than at the start of the sequence).\")")
    , .text (std .III [4, 21] "Verifiability of virtual dispatch delegate creation, item 7 (\"no branch instructions target the ldvirtftn or newobj instructions within the sequence\")")
    , .text (std .III [4, 21] "Verifiability of interface dispatch delegate creation for static and instance methods, item 7 (\"no branch instructions target the newobj instruction within the sequence\")") ]
  leftOut := some "Which addresses lie within such a sequence is an input: it is read off the \
    instructions of the method, which a rule for one instruction does not have. The rule for \
    newobj states the same condition from the other end."

def sourceInfo (pg : Page) : ClauseInfo Cited where
  kind := requires invalid
  text := "if the instruction is within a protected block, a filter or a handler, the target is \
    within the same one"
  sources :=
    [ .text (std .I [12, 4, 2, 8, 2, 7] "source, rule 1")
    , .text (std .I [12, 4, 2, 8, 2] "the paragraph beginning \"For the source and each target\"")
    , pg.at noTransfer
    , pg.at pg.correctness ]

def protectedTargetInfo (pg : Page) : ClauseInfo Cited where
  kind := requires invalid
  text := "if the target is within a protected block and is not its first instruction, the \
    instruction is within the same block"
  sources :=
    [ .text (std .I [12, 4, 2, 8, 2, 7] "target, rule 1, and the note after rule 2 (\"Code can branch to the first instruction of a protected block, but not into the middle of one.\")")
    , .text (std .I [12, 4, 2, 8, 2] "the paragraph beginning \"For the source and each target\"")
    , .text (std .I [12, 4, 2, 8, 2, 9] "Examples 1 and 2")
    , pg.at noTransfer
    , pg.at pg.correctness
    , .finding (.exceptions .branchToTryStartStack), .finding (.exceptions .branchIntoTry) ]
  leftOut := some "That the stack be empty where a branch enters a protected block is not stated: \
    §I.12.4.2.8.1 asks it of entry by fall through only (finding F-072)."

def handlerTargetInfo (pg : Page) : ClauseInfo Cited where
  kind := requires invalid
  text := "if the target is within a filter or a handler, the instruction is within the same one"
  sources :=
    [ .text (std .I [12, 4, 2, 8, 2, 7] "target, rule 2")
    , .text (std .I [12, 4, 2, 8, 2] "the paragraph beginning \"For the source and each target\"")
    , .text (std .III [1, 7, 2] "paragraph 1")
    , pg.at noTransfer
    , pg.at pg.correctness ]

/-! ## The branches on two operands -/

/-- The clauses of `beq` and `bne.un`. -/
inductive EqualityClause where
  | offset | pop | initialized | notControlled | operands | table | verifiable
  | target | delegate | source | protectedTarget | handlerTarget | result
  deriving DecidableEq, Repr

/-- The clauses of the eight ordering branches. They have none on the uninitialized `this` or on
shading: see `ordering_rejects_objects` and `ordering_not_shaded`. -/
inductive OrderingClause where
  | offset | pop | notControlled | operands | table
  | target | delegate | source | protectedTarget | handlerTarget | result
  deriving DecidableEq, Repr

/-- The clause of `beq` and `bne.un` that says the same. -/
def OrderingClause.asEquality : OrderingClause → EqualityClause
  | .offset => .offset
  | .pop => .pop
  | .notControlled => .notControlled
  | .operands => .operands
  | .table => .table
  | .target => .target
  | .delegate => .delegate
  | .source => .source
  | .protectedTarget => .protectedTarget
  | .handlerTarget => .handlerTarget
  | .result => .result

/-- The data of each clause of a branch on two operands. `tableFindings` are the findings on Table
III.4 that the branch depends on. -/
def binaryInfo (pg : Page) (tableFindings : List Cited) : EqualityClause → ClauseInfo Cited
  | .offset => offsetInfo pg
  | .pop =>
    { kind := requires invalid
      text := "the stack holds at least two items, value1 and above it value2"
      sources :=
        [ pg.at "Stack Transition"
        , pg.at "Correctness (\"shall guarantee that the top two items on the stack correspond to the types shown in Table 4: Binary Comparison or Branch Operations.\")"
        , .text LoadsStores.diagramOfTwo
        , .text LoadsStores.stackHolds ] }
  | .initialized =>
    { kind := requires unverifiable
      text := "neither value1 nor value2 is an uninitialized this"
      sources := initializedSources
      leftOut := some marksLeftOut }
  | .notControlled =>
    { kind := requires invalid
      text := "neither value1 nor value2 is a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses ] }
  | .operands =>
    { kind := requires invalid
      text := "value1 and value2 each have one of the six types tracked by the CLI (int32, \
        int64, native int, F, &, O); a type of a location counts as the type that loading it \
        gives, and a method pointer has none of the six"
      sources :=
        kindPlaces ++ objectPlaces ++
          [ .finding (.numeric .untrackedOperand), .finding (.numeric .methodPointer)
          , .finding (.numeric .unmanagedKind), .finding (.numeric .genericOperand) ] }
  | .table =>
    { kind := requires invalid
      text := "the box of Table III.4 for the types of value1 and value2 is not marked ✗, and is a \
        check mark or lists " ++ pg.name
      sources :=
        [ pg.at "Description (\"The acceptable operand types are encapsulated in Table 4: Binary Comparison or Branch Operations.\")"
        , pg.at "Correctness (\"shall guarantee that the top two items on the stack correspond to the types shown in Table 4: Binary Comparison or Branch Operations.\")"
        , .text (std .III [1, 5] "the paragraph before Table III.4 (\"Boxes marked ✓ indicate that all instructions are valid for that combination of operand types. Boxes marked ✗ indicate invalid CIL sequences.\"; \"Boxes with a list of instructions are valid only for those instructions.\") and Table III.4, printed pages 302-303")
        , .text (std .III [1, 1, 4] "sentence 2 (\"the only comparison operations permitted are equality and inequality between two object references\")") ]
        ++ tableFindings.map .finding }
  | .verifiable =>
    { kind := requires unverifiable
      text := "that box of Table III.4 is not shaded"
      sources :=
        [ .text (std .III [1, 5] "the paragraph before Table III.4 (\"Shaded boxes boxes indicate a CIL instruction that is not verifiable.\") and Table III.4, printed pages 302-303") ] }
  | .target => targetInfo pg
  | .delegate => delegateInfo
  | .source => sourceInfo pg
  | .protectedTarget => protectedTargetInfo pg
  | .handlerTarget => handlerTargetInfo pg
  | .result =>
    { kind := defines
      text := "value1 and value2 are popped; control falls through or goes to the target, in that \
        state"
      sources :=
        [ pg.at "Stack Transition"
        , pg.at "Description, sentence 1"
        , .text LoadsStores.fallsThrough
        , .text (std .III [1, 8, 1, 1] "the same paragraph, sentence 2 (\"There is also a control flow path from each branch instruction (conditional or unconditional) to the branch target\")") ]
      leftOut := some pathsLeftOut }

/-- The shape of the rule for `beq` and `bne.un`, with the family's name `n c` for each clause
`c`. -/
def equalityShape {C : Type} (n : EqualityClause → C) : Shape C :=
  .test (n .offset) <|
  .bind (n .pop) <|
  .test (n .initialized) <|
  .test (n .notControlled) <|
  .bind (n .operands) <|
  .bind (n .table) <|
  .test (n .verifiable) <|
  .bind (n .target) <|
  .test (n .delegate) <|
  .test (n .source) <|
  .test (n .protectedTarget) <|
  .test (n .handlerTarget) <|
  .done (n .result)

/-- **The shared rule of `beq` and `bne.un`.** `op` is the instruction, as Table III.4 names it. -/
def equalityRule {C Tok : Type} (n : EqualityClause → C) (op : CompareOp) (form : OffsetForm)
    (offset : Int) (site : Site Tok) (topIsUninitThis belowIsUninitThis : Bool) (s : State Ty) :
    Rule C (Succ Ty) (equalityShape n) :=
  .test (n .offset) (Fits form offset) <|
  .bind (n .pop) (top2 s.stack) fun (value2, value1, rest) =>
  .test (n .initialized) (topIsUninitThis = false ∧ belowIsUninitThis = false) <|
  .test (n .notControlled) (controlled value1 = false ∧ controlled value2 = false) <|
  .bind (n .operands) (kindsOf value1 value2) fun (a, b) =>
  .bind (n .table) (compareFor op a b) fun box =>
  .test (n .verifiable) (box.shaded = false) <|
  .bind (n .target) (validTarget site.code site.next offset) fun target =>
  .test (n .delegate) (target ∉ site.interior) <|
  .test (n .source) (Exceptions.branchSource site.table site.address target = true) <|
  .test (n .protectedTarget) (Exceptions.branchTarget1 site.table site.address target = true) <|
  .test (n .handlerTarget) (Exceptions.branchTarget2 site.table site.address target = true) <|
  .done (n .result) (.fallThroughOr target (s.withStack rest))

/-- The shape of the rule for the eight ordering branches. -/
def orderingShape {C : Type} (n : OrderingClause → C) : Shape C :=
  .test (n .offset) <|
  .bind (n .pop) <|
  .test (n .notControlled) <|
  .bind (n .operands) <|
  .bind (n .table) <|
  .bind (n .target) <|
  .test (n .delegate) <|
  .test (n .source) <|
  .test (n .protectedTarget) <|
  .test (n .handlerTarget) <|
  .done (n .result)

/-- **The shared rule of the eight ordering branches.** -/
def orderingRule {C Tok : Type} (n : OrderingClause → C) (op : CompareOp) (form : OffsetForm)
    (offset : Int) (site : Site Tok) (s : State Ty) : Rule C (Succ Ty) (orderingShape n) :=
  .test (n .offset) (Fits form offset) <|
  .bind (n .pop) (top2 s.stack) fun (value2, value1, rest) =>
  .test (n .notControlled) (controlled value1 = false ∧ controlled value2 = false) <|
  .bind (n .operands) (kindsOf value1 value2) fun (a, b) =>
  .bind (n .table) (compareFor op a b) fun _ =>
  .bind (n .target) (validTarget site.code site.next offset) fun target =>
  .test (n .delegate) (target ∉ site.interior) <|
  .test (n .source) (Exceptions.branchSource site.table site.address target = true) <|
  .test (n .protectedTarget) (Exceptions.branchTarget1 site.table site.address target = true) <|
  .test (n .handlerTarget) (Exceptions.branchTarget2 site.table site.address target = true) <|
  .done (n .result) (.fallThroughOr target (s.withStack rest))

/-! ## The branches on one operand -/

/-- The clauses of `brfalse` and `brtrue`. -/
inductive UnaryClause where
  | offset | pop | initialized | notControlled | operand
  | target | delegate | source | protectedTarget | handlerTarget | result
  deriving DecidableEq, Repr

/-- The data of each clause of a branch on one operand, but for the one on the type of the operand,
`operand`, which each of the two families gives. -/
def unaryInfo (pg : Page) (operand : ClauseInfo Cited) : UnaryClause → ClauseInfo Cited
  | .offset => offsetInfo pg
  | .pop =>
    { kind := requires invalid
      text := "the stack holds an item, value"
      sources :=
        [ pg.at "Stack Transition"
        , pg.at "Correctness (\"shall guarantee there is a minimum of one item on the stack\")"
        , .text LoadsStores.diagram
        , .text LoadsStores.stackHolds ] }
  | .initialized =>
    { kind := requires unverifiable
      text := "value is not an uninitialized this"
      sources := initializedSources
      leftOut := some marksLeftOut }
  | .notControlled =>
    { kind := requires invalid
      text := "value is not a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses ] }
  | .operand => operand
  | .target => targetInfo pg
  | .delegate => delegateInfo
  | .source => sourceInfo pg
  | .protectedTarget => protectedTargetInfo pg
  | .handlerTarget => handlerTargetInfo pg
  | .result =>
    { kind := defines
      text := "value is popped; control falls through or goes to the target, in that state"
      sources :=
        [ pg.at "Stack Transition"
        , pg.at "Description, paragraph 1"
        , .text LoadsStores.fallsThrough
        , .text (std .III [1, 8, 1, 1] "the same paragraph, sentence 2 (\"There is also a control flow path from each branch instruction (conditional or unconditional) to the branch target\")") ]
      leftOut := some pathsLeftOut }

/-- The shape of the rule for `brfalse` and `brtrue`. -/
def unaryShape {C : Type} (n : UnaryClause → C) : Shape C :=
  .test (n .offset) <|
  .bind (n .pop) <|
  .test (n .initialized) <|
  .test (n .notControlled) <|
  .test (n .operand) <|
  .bind (n .target) <|
  .test (n .delegate) <|
  .test (n .source) <|
  .test (n .protectedTarget) <|
  .test (n .handlerTarget) <|
  .done (n .result)

/-- **The shared rule of `brfalse` and `brtrue`.** `kinds` are the kinds the operand may have. -/
def unaryRule {C Tok : Type} (n : UnaryClause → C) (kinds : List Kind) (form : OffsetForm)
    (offset : Int) (site : Site Tok) (topIsUninitThis : Bool) (s : State Ty) :
    Rule C (Succ Ty) (unaryShape n) :=
  .test (n .offset) (Fits form offset) <|
  .bind (n .pop) (top1 s.stack) fun (value, rest) =>
  .test (n .initialized) (topIsUninitThis = false) <|
  .test (n .notControlled) (controlled value = false) <|
  .test (n .operand) (kindIn kinds value = true) <|
  .bind (n .target) (validTarget site.code site.next offset) fun target =>
  .test (n .delegate) (target ∉ site.interior) <|
  .test (n .source) (Exceptions.branchSource site.table site.address target = true) <|
  .test (n .protectedTarget) (Exceptions.branchTarget1 site.table site.address target = true) <|
  .test (n .handlerTarget) (Exceptions.branchTarget2 site.table site.address target = true) <|
  .done (n .result) (.fallThroughOr target (s.withStack rest))

/-! ## What the shared definitions rest on -/

def branchesStated : List (Stated FindingId) :=
  [ { declarations :=
        [ "Codicil.Branches.ValidTarget", "Codicil.Branches.validTarget"
        , "Codicil.Branches.validTarget_iff", "Codicil.Branches.ValidTargets"
        , "Codicil.Branches.validTargets", "Codicil.Branches.validTargets_iff" ]
      defines := "the address that an offset names, if an instruction of the method begins there"
      cites :=
        [ std .III [1, 7, 1] "the paragraph beginning \"Instruction prefixes extend\""
        , std .III [1, 7, 2] "paragraphs 1-2" ]
      findings := [ .targetVerdict ] }
  , { declarations := [ "Codicil.Branches.Fits", "Codicil.Branches.OffsetForm" ]
      defines := "whether an offset is one that the long or the short form can hold"
      cites := [ std .III [1, 7, 2] "paragraphs 2-3" ] }
  , { declarations :=
        [ "Codicil.Branches.KindIn", "Codicil.Branches.kindIn", "Codicil.Branches.kindIn_iff"
        , "Codicil.Branches.brfalseKinds", "Codicil.Branches.brtrueKinds"
        , "Codicil.Branches.switchKinds" ]
      defines := "whether the type of an operand has one of a list of kinds, and the lists for brfalse, brtrue and switch"
      cites :=
        [ std .III [3, 17] "Description, sentence 1"
        , std .III [3, 18] "Description, paragraphs 1 and 2"
        , std .III [3, 66] "Description, paragraph 2" ]
      findings := [ .untrackedOperand, .brtrueOperand, .switchOperand ]
      elsewhere := [121, 122, 129] }
  , { declarations := [ "Codicil.Branches.exits", "Codicil.Branches.fallThroughOrEach" ]
      defines := "the successors of an instruction that leaves the method or goes to the exception mechanism, and of switch"
      cites :=
        [ std .III [1, 8, 1, 1] "the paragraph beginning \"With the exception of the unconditional branch instructions\""
        , std .I [12, 4, 2, 8, 1] "the note beginning \"Most instructions can allow control to fall through\"" ]
      findings := [ .noPathAfter ] } ]

/-! ## Examples of the shared definitions, and what the families' examples use -/

namespace Examples

open Numeric.Examples

/-- A made-up method, with an instruction at each of the addresses 0 to 11. Every instruction in it is
taken to be one byte long, the branch included, which no branch is. So an example on it shows how the
rule counts from the next address it is given, and not that this address is the right one. `Br.lean`
and `Switch.lean` have examples in which the next address agrees with the length of the
instruction. -/
def code : Code := ⟨List.range 12, 12⟩

/-- One exception entry: a protected block over the addresses 3 and 4, with a catch handler over 5
and 6. -/
def table : Table Nat := [⟨3, 2, 5, 2, .catch 0⟩]

/-- An instruction at `address`. The address 8 is within a sequence that creates a delegate. -/
def site (address : Nat) : Site Nat := ⟨code, table, [8], address, address + 1⟩

/-- The verdict on a stack, for value1 of type `a` and value2 of each of the six kinds, in the
order int32, int64, native int, F, & and O. `none` means accepted. -/
def verdicts {C F : Type} [Clauses C F] (run : List Ty → Result C (Succ Ty)) (a : Ty) :
    List (Option Verdict) :=
  columns.map fun b => (run [b, a]).verdict?

/-- Accepted. -/
abbrev ok : Option Verdict := none
/-- Invalid. -/
abbrev inv : Option Verdict := some .invalid
/-- Unverifiable. -/
abbrev unv : Option Verdict := some .unverifiable

-- The limits of an offset, on both sides, for each form.
example : Fits .short 127 ∧ ¬ Fits .short 128 := by decide
example : Fits .short (-128) ∧ ¬ Fits .short (-129) := by decide
example : Fits .long 2147483647 ∧ ¬ Fits .long 2147483648 := by decide
example : Fits .long (-2147483648) ∧ ¬ Fits .long (-2147483649) := by decide

-- An offset is counted from the next instruction. An address below zero is no target, and is not
-- taken for 0; nor is the address just past the last instruction.
example : validTarget code 1 0 = some 1 := by decide
example : validTarget code 1 (-1) = some 0 := by decide
example : validTarget code 1 (-2) = none := by decide
example : validTarget code 1 10 = some 11 := by decide
example : validTarget code 1 11 = none := by decide

-- An instruction with a prefix: it begins at 2, and its opcode stands at 4. The prefix is a
-- target, and the opcode is not.
example : validTarget ⟨[0, 1, 2, 6], 7⟩ 1 1 = some 2 := by decide
example : validTarget ⟨[0, 1, 2, 6], 7⟩ 1 3 = none := by decide

-- A type without a kind has none of a list of kinds, whatever the list.
example : kindIn brfalseKinds (.param 0) = false := by decide
example : kindIn brfalseKinds ptr = true ∧ kindIn brtrueKinds ptr = false := by decide

-- The targets keep their order and their number.
example : validTargets code 1 [7, 0, 7] = some [8, 1, 8] := by decide
example : validTargets code 1 [7, 30] = none := by decide

end Examples

end Codicil.Branches
