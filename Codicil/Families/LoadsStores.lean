import Codicil.Family
import Codicil.State
import Codicil.Stack
import Codicil.Types.Laws
import Codicil.Families.LdindFindings
import Codicil.Families.LdlocFindings

/-!
# What the families of loads and stores share

The families are `ldarg`, `ldarga`, `starg`, `ldloca`, `stloc`, `ldc.i4`, `ldc.i8`,
`ldnull`, `ldstr`, `dup`, `pop` and `nop`, with `ldloc`, which was drafted in a batch of its
own. Their rules are reconciled from the drafts of two authors for each batch, neither of whom
saw the other's. This module holds

* the findings of these families, as one type, so that a question that arises for
  several families is one finding that each of them can cite. They are F-101 to F-114,
  F-116 to F-119, F-301 to F-304, which the authors of the rule for `ldloc` raised, and
  F-021, which the lead's earlier rule for `stloc` had raised and which keeps its number;
* `Cited`, the findings that a clause of `ldarg`, `ldarga`, `starg`, `ldloc`, `ldloca` or
  `stloc` may cite: those above, those of the shared definitions on types, and those that
  `LdindFindings.lean` and `LdlocFindings.lean` state. The other seven families read no program and no reading of the shared
  definitions, and cite findings of this module only;
* the predicate "is a controlled-mutability managed pointer", written twice;
* the places in the standard that several families cite;
* `Decision`, the form in which `starg` and `stloc` take the fact that
  verifier-assignable-to can be decided for the two types they look up, with the
  decisions their examples use.

Two questions run through several families and are not settled. The maintainer decided on
2026-12-21 to make no ruling on either until the cases of requests OR-019 and OR-020 have been
observed. The working choices stand meanwhile.

* **The uninitialized `this`** (§III.1.8.1.4, paragraph 2). The working choice lets
  `ldarg` load it and makes every other use by an instruction of these families
  unverifiable: findings F-103, F-104, F-108, F-110 and F-117. The state carries no
  mark for such a value, so the rules take the mark as an input.
* **The type of `this` in a virtual method of a value type**: finding F-102. The rules
  take the types of the arguments as input, and the finding is about that input.
-/

namespace Codicil.LoadsStores

open Codicil Codicil.Types

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | varargIndex
  | receiverType
  | loadUninitThis
  | addressUninitThis
  | pointerToPointer
  | methodPointerSlot
  | typedrefSlot
  | overwriteUninitThis
  | stargCorrectness
  | storeUninitThis
  | byrefTransport
  | typedrefTable
  | storeRounding
  | valueTypeInit
  | stlocMatch
  | controlledUse
  | stackUninitThis
  | ldstrType
  | stringOffsetZero
  | objectInit
  | shortFormLow
  | localsCount
  | entryConstructors
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .varargIndex =>
    { number := 101
      kind := .ambiguous
      about :=
        [ std .III [3, 38] "Correctness"
        , std .III [3, 38] "Description, paragraph 3"
        , std .III [3, 39] "Description, paragraph 2, and Correctness"
        , std .III [3, 61] "Description, paragraph 2, and Correctness, sentence 1"
        , std .I [12, 3, 2, 3] "last paragraph" ]
      summary := "The Correctness paragraphs of ldarg and ldarga ask for \"a valid argument \
        index\", and that of starg for \"a valid argument slot\". The Descriptions say that in \
        a method with a variable-length argument list the instructions \"can be used only for \
        the initial fixed arguments, not those in the variable part of the signature\", \
        without saying what a use beyond them makes the code. Is an index into the variable \
        part a valid argument index whose use is otherwise forbidden, or not a valid argument \
        index at all? The method does not know the number of its variable arguments, so the \
        rule cannot tell an index into the variable part from an index past every argument."
      workingChoice := "A valid argument index is an index into the arguments that the \
        method's signature declares, this first for an instance method: in a method with a \
        variable-length argument list, the fixed arguments only. Any other index makes the \
        instruction invalid."
      alternatives :=
        [ { reading := "An index into the variable part is a valid argument index. Only the \
              Description forbids its use, and gives no verdict, so the use is unverifiable \
              and not invalid. The rule cannot tell such an index from one past every \
              argument, so the reading changes the verdict for both, in methods with a \
              variable-length argument list."
            effect := .verdictOnly } ] }
  | .receiverType =>
    { number := 102
      kind := .conflict
      about :=
        [ std .I [8, 6, 1, 5] "the item on the type of the this pointer, sub-items 2 and 3, and the note on a method that satisfies both a type's and an interface's method definition"
        , std .I [8, 9, 7] "item 1, paragraphs 1 and 2"
        , std .I [12, 1, 6, 2, 4] "paragraph 1, sentences 2 and 6, informative"
        , std .II [13, 3] "the paragraph beginning \"Instance and virtual methods of classes\", the note after it, and Table II.2"
        , std .III [2, 1] "Description, the case \"If thisType is a value type and thisType implements method\"" ]
      summary := "What is the type of argument 0 inside a virtual method of a value type V? \
        The passages contradict each other, and Partition I has passages on both sides. \
        §I.8.6.1.5 says that the type of \
        the this pointer is \"inferred as “boxed” T, if T is a value type and the method \
        definition is virtual\", and §I.8.9.7: \"Instance methods on value types receive a this \
        pointer that is a managed pointer to the unboxed type whereas virtual methods \
        (including those on interfaces implemented by the value type) receive an instance of \
        the boxed type.\" §II.13.3 says: \"instance and virtual methods of value types shall be \
        coded to expect a managed pointer (see Partition I) to an unboxed instance of the value \
        type. The CLI shall convert a boxed value type into a managed pointer to the unboxed \
        value type when a boxed value type is passed as the this pointer to a virtual method \
        whose implementation is provided by the unboxed value type.\" Its note calls that \
        conversion \"the same as unboxing the instance\". §III.2.1 agrees with Partition II: \
        for a value type that implements the method, the managed pointer \"is passed unmodified \
        as the ‘this’ pointer to a call of method implemented by thisType\". Table II.2 of \
        §II.13.3 gives \"managed pointer to value type\" as the type of this for call and for \
        callvirt alike, where the declaring type is a value type, \"Boxed or Unboxed\". \
        Partition I itself says the same in the informative §I.12.1.6.2.4: \"Non-static methods (i.e., instance \
        and virtual methods) are supported on value types\", and \"the this pointer on a \
        non-static method of a value type is a byref parameter of the value type rather than \
        an ordinary by-value parameter\". The first paragraph of §I.8.9.7, item 1, tells the \
        two cases apart by how the method is called and not by whether it is virtual: \"When a \
        non-static method (i.e., an instance or virtual method) is called on the value type, \
        its this pointer is a managed reference to the instance, whereas when the method is \
        called on the associated boxed type, the this pointer is an object reference.\" A note in \
        §I.8.6.1.5 gives &T for the type's own method definition, against the sub-item it \
        follows, and boxed T for an interface's. The rules for ldarg, ldarga and starg read the \
        type of argument 0 from the list of argument types they are given. The choice shows \
        most plainly in ldarga 0: with V& in the list it is invalid, since it would give a \
        pointer to a pointer (finding F-105); with boxed V it is accepted, and pushes a managed \
        pointer to boxed V."
      workingChoice := "Inside the body of a virtual method that V implements, argument 0 has \
        type V&, a managed pointer to the unboxed value: §II.13.3 says what the method \"shall \
        be coded to expect\", and that the CLI converts a boxed value to it. The rules take the \
        list of argument types as given, and it is to be given so. No judgment of the library \
        states it."
      alternatives :=
        [ { reading := "§I.8.6.1.5 and the second paragraph of §I.8.9.7, item 1, govern inside the \
              body as well: argument 0 has type boxed V. The reading accepts some code that \
              the working choice rejects, and rejects some that it accepts. ldarga 0 is then \
              accepted, where it is invalid with V&. With V&, ldarg.0 followed by a stloc to a \
              local variable of type V& is verifiable; with boxed V the stloc is unverifiable, \
              since boxed V is not verifier-assignable-to V&."
            effect := .rejectsMore } ]
      pending := some "The list of argument types is an input of the rules, so no clause \
        states this choice. The judgments on a whole method do not supply the list either." }
  | .loadUninitThis =>
    { number := 103
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2"
        , std .III [3, 38] "Description, paragraph 1"
        , std .III [3, 19] "Verifiability, the paragraph on calling a base class constructor"
        , std .III [4, 21] "Description, \"From the constructor’s point of view, the uninitialized object is argument 0\""
        , std .II [10, 5, 1] "the example (\"ldarg.0 // load this pointer\")" ]
      summary := "§III.1.8.1.4 says that in a constructor this is uninitialized until the base \
        class constructor has been called, and that \"No operations can be performed on an \
        uninitialized this except for storing into and loading from the object’s fields.\" Is \
        loading it onto the stack with ldarg 0 already an operation on it? The uses the \
        standard allows, a field access and the call of a base class constructor, take the \
        value from the stack, and ldarg 0 is how it gets there."
      workingChoice := "ldarg may load an uninitialized this: the load is not itself an \
        operation on it. The restriction falls on \
        what is then done with the value."
      alternatives :=
        [ { reading := "The load is itself an operation on an uninitialized this and is \
              forbidden. Against this reading, a constructor could then never use its this, \
              not even to call the base class constructor, and the standard's example of an \
              instance constructor in §II.10.5.1 loads it with ldarg.0 for that call."
            effect := .rejectsMore } ] }
  | .addressUninitThis =>
    { number := 104
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2"
        , std .III [3, 39] "Verifiability" ]
      summary := "May ldarga 0 take the address of the argument slot that holds an \
        uninitialized this? §III.1.8.1.4 allows no operation on an uninitialized this except \
        storing into and loading from the object's fields. §III.3.39 states no exception for a \
        constructor. The section does not say whether taking the address of the slot is an \
        operation on the value the slot holds. Through the address, this could be read or \
        replaced without any instruction that names argument 0."
      workingChoice := "Taking the address of the argument slot that holds an uninitialized \
        this is outside the uses that §III.1.8.1.4 allows, \
        and is unverifiable."
      alternatives :=
        [ { reading := "Taking the address of the slot does not use what the slot holds, and \
              is allowed."
            effect := .acceptsMore } ] }
  | .pointerToPointer =>
    { number := 105
      kind := .silent
      about :=
        [ std .III [3, 39] "Verifiability"
        , std .III [3, 44] "Verifiability, sentence 1"
        , std .III [1, 1, 5, 2] "the item beginning \"A managed pointer cannot point to another managed pointer\""
        , std .I [8, 6, 1, 2] "the list of location constraints, to which the augments document adds the byref constraint"
        , .augment "Ref Fields" "I.8.6.1.2" .I [8, 6, 1, 2]
        , std .I [12, 1, 6, 1] "Table I.8, rows Argument and Local Variable, informative" ]
      summary := "Where the type of the argument or the local variable is itself a managed \
        pointer type S&, ldarga or ldloca would push a managed pointer to S&. \"A managed \
        pointer cannot point to another managed pointer\", says §III.1.1.5.2, and the augments \
        document says the same in the item on the byref constraint that it adds to §I.8.6.1.2. \
        Table I.8, which is informative, gives ldarga and ldloca as the way \
        to compute the address of a by-value home, and ldarg and ldloc of a byref one. No \
        passage says whether ldarga or ldloca on a slot of type S& is invalid, unverifiable or \
        allowed."
      workingChoice := "The type the instruction would push is one the standard says cannot \
        exist, so the standard gives the use no meaning, and the instruction is invalid."
      convention := some .C2
      alternatives :=
        [ { reading := "The instruction is correct and only unverifiable: the sentence on \
              managed pointers limits what can be verified."
            effect := .verdictOnly }
        , { reading := "The instruction is allowed, and pushes a managed pointer to a managed \
              pointer, as the Verifiability paragraph says when read alone."
            effect := .acceptsMore } ] }
  | .methodPointerSlot =>
    { number := 106
      kind := .conflict
      about :=
        [ std .III [1, 8, 1, 2, 1] "the informative table, row Method pointer, printed page 312"
        , std .III [3, 39] "Verifiability"
        , std .III [3, 44] "Verifiability, sentence 1"
        , std .II [14, 5] "paragraph 1, sentence 1"
        , std .II [7, 1] "the grammar of Type, row Type ‘&’, printed page 122"
        , std .III [1, 1, 5, 2] "the item beginning \"A managed pointer cannot point to another managed pointer\"" ]
      summary := "May ldarga or ldloca take the address of a slot whose type is a method \
        pointer? The informative table of §III.1.8.1.2.1 has \"Not valid\" for a method pointer \
        in its column \"Managed Pointer to Type\". The Verifiability paragraphs of ldarga and \
        ldloca make no exception for such a slot, §II.14.5 speaks of variables of method \
        pointer type, and the grammar of Type excludes only managed pointer types and typedref \
        from what a managed pointer type may point to."
      workingChoice := "The address of a slot of method-pointer type may be taken. The \
        normative paragraphs state no exception, and a method pointer \
        is not a managed pointer."
      alternatives :=
        [ { reading := "The table states what the paragraphs leave out: the address of a slot \
              of method pointer type cannot be taken."
            effect := .rejectsMore } ] }
  | .typedrefSlot =>
    { number := 107
      kind := .conflict
      about :=
        [ std .II [7, 1] "the grammar of Type, row Type ‘&’, printed page 122"
        , .augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1]
        , std .I [8, 6, 1, 2] "the list of location constraints, to which the augments document adds the byref constraint"
        , .augment "Ref Fields" "I.8.6.1.2" .I [8, 6, 1, 2]
        , std .I [8, 6, 1, 3] "paragraph 3, last sentence"
        , .augment "Ref Fields" "I.8.6.1.3" .I [8, 6, 1, 3]
        , .augment "Ref Fields" "II.23.2.12" .II [23, 2, 12]
        , .augment "Ref Fields" "I.8.6.1.1" .I [8, 6, 1, 1]
        , std .III [4, 11] "Verifiability, last sentence" ]
      summary := "May ldarga or ldloca take the address of a slot of type typedref? The same \
        question arises for ldflda and a field of that type, which the augments document allows \
        (§I.8.6.1.1). In the \
        grammar of Type, §II.7.1 says of the row Type ‘&’ that \"Type shall not be a managed \
        pointer type or typedref\", and §I.8.6.1.3 that \"it is not possible to specify a byref \
        whose type is typed reference\". The augments document says that typed references are \
        byref-like types (§I.8.2.1.1) and that \"a managed pointer can point to a byref-like \
        type\" (§I.8.6.1.2), and adds TYPEDBYREF to the forms of Type (§II.23.2.12). It \
        removes the paragraph of §I.8.6.1.3 that holds the sentence quoted, and the text it puts \
        in §I.8.6.1.1 instead leaves that sentence out. It does not amend the grammar of \
        §II.7.1."
      workingChoice := "The address of a slot of type typedref may be taken. The amended \
        text permits a managed pointer to a byref-like type, \
        and a typed reference is one."
      alternatives :=
        [ { reading := "The exclusion in the grammar still stands, and applies to the type an \
              instruction pushes as well as to a type written in a signature: the address of a \
              slot or of a field of type typedref cannot be taken."
            effect := .rejectsMore } ] }
  | .overwriteUninitThis =>
    { number := 108
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2"
        , std .III [3, 61] "Verifiability" ]
      summary := "May starg 0 replace this before the base class constructor has been called? \
        §III.1.8.1.4 allows no operation on an uninitialized this except storing into and \
        loading from the object's fields, and the Verifiability paragraph of starg states no \
        exception for a constructor. The text does not say whether writing to the slot is an \
        operation on the value it held. The two authors of the judgment method-marks answered \
        differently: author 1's draft refuses the store, and author 2's allows it and no longer \
        takes argument 0 for this."
      workingChoice := "A store to argument 0 while it holds an uninitialized this replaces \
        that value. Replacing an uninitialized this is an operation outside those \
        §III.1.8.1.4 allows, and is unverifiable."
      alternatives :=
        [ { reading := "The store writes to the argument slot and does nothing to the \
              uninitialized object. It is judged like any other store. A judgment on the whole \
              method then has to keep whether argument 0 still holds this, as author 2's draft of \
              the judgment method-marks does. Even so, a store in a finally handler is not seen at \
              the target of the leave, which has the frame of the leave (finding F-318): in `.try \
              { leave L } finally { ldnull; starg.s 0; endfinally } L: ldarg.0; call B::.ctor; ret` \
              the ldarg.0 at L loads null and is taken for this, and the method is accepted though \
              no constructor is called on the object."
            effect := .acceptsMore } ] }
  | .stargCorrectness =>
    { number := 109
      kind := .ambiguous
      about :=
        [ std .III [3, 61] "Correctness, sentence 2"
        , std .III [3, 61] "Description, paragraph 1, sentence 2"
        , std .III [3, 61] "Verifiability"
        , std .I [8, 3, 1] "sentence 1"
        , std .III [1, 5] "paragraph 1"
        , std .III [1, 6] "paragraph 2, and Table III.9 (informative), printed pages 305 and 306"
        , .augment "Implict argument coercion rules" "Implict argument coercion rules"
            .III [1, 6] ]
      summary := "The Correctness paragraph of starg says: \"In addition to the stores allowed \
        by Verified CIL, Correct CIL also allows a native int to be stored as a byref (&)\". \
        Does that close the set of correct stores, so that any other store of a value not \
        verifier-assignable-to the argument's type is invalid? Or does it only say of one case \
        that it is correct, and leave every other mismatch unverifiable? Table III.9, for the \
        implicit starg of a call, marks most mismatched pairs as invalid and shades, as not \
        verifiable, only the native int passed to a byref. The table is informative, and the \
        augments document says that §III.1.6 does not match existing practice. Finding F-001 \
        asks the same of the parallel sentences on call and callvirt, and its working choice \
        is the one taken here: a wrong argument makes a call invalid. The sentence for \
        call opens \"Unlike Verified CIL\"; the one for callvirt opens as this one does, \"In \
        addition to the arguments types allowed by Verified CIL\". So the opening words do \
        not set starg apart from the calls, and the two findings should be ruled on together."
      workingChoice := "The sentence closes the set of correct stores. A store is correct \
        when the value's type is \
        verifier-assignable-to the argument's type, or the value is a native int and the \
        argument's type is a managed pointer type. Any other store is invalid. The store of a \
        native int to a byref is correct and unverifiable."
      convention := some .C1
      alternatives :=
        [ { reading := "The sentence says that one case is correct, and sets no condition on \
              the rest: every store whose value is not verifier-assignable-to the argument's \
              type is unverifiable and not invalid."
            effect := .verdictOnly }
        , { reading := "Other stores that keep the representation of the value are correct \
              too, for example an object reference stored to an argument of an unrelated class. \
              They are unverifiable and not invalid."
            effect := .verdictOnly } ] }
  | .storeUninitThis =>
    { number := 110
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2"
        , std .III [3, 61] "Verifiability"
        , std .III [3, 63] "Verifiability" ]
      summary := "May an uninitialized this be stored in an argument or a local variable? \
        §III.1.8.1.4 allows \"storing into and loading from the object’s fields\" and no other \
        operation. starg and stloc of the value store the reference itself and not into a \
        field of the object. Neither section mentions the case."
      workingChoice := "Storing an uninitialized this to an argument or a local variable \
        is outside the operations §III.1.8.1.4 allows, and is \
        unverifiable."
      alternatives :=
        [ { reading := "The store only makes a second name for the same object. It is allowed, \
              and the argument or local variable then holds an uninitialized this too."
            effect := .acceptsMore } ] }
  | .byrefTransport =>
    { number := 111
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 1, 5, 2] "last paragraph"
        , std .I [12, 4, 1, 5, 3] "the paragraph beginning \"Like a regular byref parameter\""
        , std .III [1, 1, 5, 2] "the item \"Managed pointers can be passed as arguments and stored in local variables.\""
        , std .I [12, 1, 6, 1] "Table I.8, row Argument, informative" ]
      summary := "§I.12.4.1.5.2 says that for code to be verifiable \"byref parameters shall \
        only be passed to other methods or referenced via the appropriate stind or ldind \
        instructions\", and §I.12.4.1.5.3 that verification imposes the same restrictions on \
        typed reference parameters. Read strictly, that forbids storing such a parameter in \
        another argument or a local variable of the same method. §III.1.1.5.2 says that managed \
        pointers can be stored in local variables. Finding F-340 has the other uses of such a \
        pointer."
      workingChoice := "Storing a byref or a typed reference within the method's own frame is \
        allowed. The restriction is on what is done with the pointer in the end: passing it on \
        or using what it points to."
      alternatives :=
        [ { reading := "A byref or typed reference parameter may go only to one of the uses \
              the sentence names. Storing it in an argument or a local variable is \
              unverifiable. The reading is recorded for the two stores, which put the pointer \
              in a place the sentence does not name. Whether it also reaches dup and pop is \
              not worked out: a copy made by dup can still go to a use the sentence names, and \
              pop puts the pointer to no use. To apply the reading to any of the four, a rule \
              would have to know that a managed pointer on the stack came from a parameter, \
              which the stack state does not record."
            effect := .rejectsMore } ] }
  | .typedrefTable =>
    { number := 112
      kind := .conflict
      about :=
        [ std .III [1, 6] "paragraph 1, and Table III.9 (informative), row Typed Reference and note 3, printed page 306"
        , .augment "Implict argument coercion rules" "Implict argument coercion rules"
            .III [1, 6]
        , std .III [3, 61] "Verifiability" ]
      summary := "Table III.9 describes the implicit starg of a call. Every box of its row for \
        a parameter of typed reference type is marked as invalid, the box for a value type on \
        the stack included, with note 3: \"There are special instructions to construct and pass \
        a RefAny.\" The Verifiability paragraph of starg accepts a value that is \
        verifier-assignable-to the argument's type, and a typed reference is \
        verifier-assignable-to itself. May a typed reference be stored to an argument of type \
        typedref?"
      workingChoice := "A typed reference may be stored to an argument of type typedref. \
        Table III.9 is informative, and the normative paragraph of starg \
        governs."
      alternatives :=
        [ { reading := "The table governs: a store to an argument of type typedref is invalid."
            effect := .rejectsMore } ] }
  | .storeRounding =>
    { number := 113
      kind := .ambiguous
      about :=
        [ std .I [12, 1, 3] "the paragraph beginning \"Storage locations for floating-point numbers\""
        , std .III [1, 1, 1] "the item \"Floating-point numbers\""
        , std .III [3, 61] "Description, paragraph 3"
        , std .III [3, 63] "Description, paragraph 2" ]
      summary := "The Descriptions of starg and stloc say that \"Floating-point values are \
        rounded from their native size (type F) to the size associated with the argument\", \
        and that of stloc says \"argument\" too, where it must mean the local variable. \
        §I.12.1.3 says that arguments and local variables hold floating-point numbers in an \
        internal representation, which can have more range and precision than the nominal type. \
        Does the store round to the nominal size?"
      workingChoice := "The size associated with an argument or a local variable is that of its \
        internal representation, which may be larger than the nominal size."
      alternatives :=
        [ { reading := "The store rounds to float32 or float64, as the signature says. Only \
              the value changes."
            effect := .notEstablished } ]
      pending := some "The question is about values and not about types: verification computes \
        the same stack under both readings." }
  | .valueTypeInit =>
    { number := 114
      kind := .conflict
      about :=
        [ std .I [12, 4, 1] "item 2"
        , std .II [13, 2] "the item on local variables"
        , std .I [12, 3, 2] "the item \"A local variable array\""
        , std .I [12, 1, 6, 2, 1] "sentence 2, informative"
        , std .II [15, 4, 1, 3] "the paragraph beginning \"If init is specified\", and the note after it"
        , std .II [25, 4, 4] "the table of flags, row CorILMethod_InitLocals, printed page 286"
        , std .III [3, 44] "Verifiability, sentence 2"
        , std .III [3, 43] "Verifiability, sentence 1" ]
      summary := "Does the localsinit flag alone make a local variable of value type \
        initialized, so that its address can be loaded? §I.12.4.1 says that with the flag set \
        the local variables array is initialized to 0 for integer and floating-point types, and \
        goes on: \"Value types are not initialized by the CLI, but verified code will supply a \
        call to an initializer as part of the method’s entry point code.\" §II.13.2, on value \
        types, says: \"Local variables shall be initialized to zero if the localsinit bit in \
        the method header (§II.25.4.4) is set.\" §I.12.3.2 says of every local variable: \"Local \
        variables are initialized to 0 before entry if the localsinit flag for the method is \
        set\"."
      workingChoice := "The localsinit flag suffices for a local variable of value type too. \
        With localsinit set, ldloca of a local variable of any type loads \
        the address of an initialized value. The same holds for a load: with localsinit set, \
        ldloc of a local variable of value type loads an initialized value, where the other \
        reading makes the load unverifiable until the method has initialized the variable."
      alternatives :=
        [ { reading := "§I.12.4.1 governs: for a local variable of value type the flag is not \
              enough, and ldloca is unverifiable until the method has initialized the variable. \
              Against this reading, ldloca is itself the way to give an initializer the \
              address."
            effect := .rejectsMore } ] }
  | .stlocMatch =>
    { number := 21
      kind := .ambiguous
      about :=
        [ std .III [3, 63] "Description, paragraph 1, sentence 2"
        , std .III [3, 63] "Correctness and Verifiability"
        , std .I [12, 3, 2] "the item \"A local variable array\""
        , std .I [8, 3, 1] "sentence 1"
        , std .III [1, 5] "paragraph 1"
        , std .III [1, 8] "paragraph 5"
        , std .III [3, 61] "Correctness, sentence 2" ]
      summary := "The Description of stloc says that \"The type of value shall match the type \
        of the local variable as specified in the current method’s locals signature.\" It does \
        not say what it is for two types to match, or whether a mismatch makes the instruction \
        invalid. The Correctness paragraph has conditions on the index only, and, unlike that \
        of starg, says nothing of the stores correct CIL allows. The Verifiability paragraph \
        states a condition of its own, with verifier-assignable-to."
      workingChoice := "\"Shall match\" creates no condition of validity. The only condition on \
        the type of the value is the one in the Verifiability paragraph, and a value that fails \
        it makes the instruction unverifiable."
      convention := some .C1
      alternatives :=
        [ { reading := "\"Shall match\" is a condition of validity, and a type matches the \
              type of the local variable wherever it is verifier-assignable-to it. A value that \
              is not makes the instruction invalid."
            effect := .verdictOnly }
        , { reading := "\"Shall match\" is a condition of validity on the basic types the CLI \
              tracks. An int64 stored to an int32 local variable is invalid; a mismatch between \
              two object types stays unverifiable."
            effect := .verdictOnly }
        , { reading := "\"Shall match\" is a condition of validity, and match is narrower than \
              verifier-assignable-to: for example, the two types must be the same. A value \
              whose type is verifier-assignable-to the type of the local variable without \
              matching it then makes the instruction invalid, where the working choice accepts \
              it. Against this reading, §III.1.8 says that verification tests the requirements \
              for correct CIL as well, and the Verifiability paragraph of stloc tests only \
              verifier-assignable-to."
            effect := .rejectsMore } ] }
  | .controlledUse =>
    { number := 116
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 2, 2] "paragraph 2, its list, and the sentence after the list"
        , std .III [3, 33] "Correctness and Verifiability"
        , std .III [3, 54] "Correctness (the heading has no text) and Verifiability"
        , std .III [3, 61] "Verifiability"
        , std .III [3, 63] "Verifiability" ]
      summary := "§III.1.8.1.2.2 says that controlled-mutability managed pointers \"can only be \
        used in the following ways\", lists three, each as an operand of named instructions, \
        and adds: \"All other operations (including stobj, stind.*, initobj, and mkrefany) are \
        invalid.\" Is duplicating such a pointer (dup), dropping it (pop), or storing it to an \
        argument or a local variable (starg, stloc) one of the other operations? The sections \
        of dup and pop say \"No additional requirements.\""
      workingChoice := "As the text reads, dup, pop, starg and stloc are among the other \
        operations: each of the four instructions is invalid when \
        the value on top of the stack is a controlled-mutability managed pointer."
      alternatives :=
        [ { reading := "The list limits what is done through the pointer and not the moving of \
              the pointer itself. dup and pop of one are accepted. starg and stloc of one are \
              judged by the type of the argument or local variable alone: the pointer is not \
              verifier-assignable-to an ordinary managed pointer type, so starg is still \
              invalid, by the clause on correct stores, and stloc is unverifiable."
            effect := .acceptsMore }
        , { reading := "Dropping the pointer uses it for nothing and does not pass it on: pop \
              alone is accepted."
            effect := .acceptsMore }
        , { reading := "A store is judged by verifier-assignable-to alone: a stloc of a \
              controlled-mutability managed pointer is unverifiable and not invalid. This is \
              what the third draft of the rule for stloc gives when it is applied to these \
              types: it had no clause on these pointers, and its own types did not tell one \
              from another managed pointer."
            effect := .verdictOnly } ] }
  | .stackUninitThis =>
    { number := 117
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2"
        , std .III [3, 33] "Correctness and Verifiability"
        , std .III [3, 54] "Verifiability" ]
      summary := "May dup copy, or pop drop, an uninitialized this? §III.1.8.1.4 says that \"No \
        operations can be performed on an uninitialized this except for storing into and \
        loading from the object’s fields\". The sections of dup and pop say \"No additional \
        requirements.\" The two authors of the judgment method-marks answered differently: author \
        1's draft refuses both, and author 2's allows both."
      workingChoice := "Neither dup nor pop of an uninitialized this is one of the operations \
        §III.1.8.1.4 allows, and both are \
        unverifiable."
      alternatives :=
        [ { reading := "Both only move the value. They are allowed, and a copy made by dup is an \
              uninitialized this too. Author 2's draft of the judgment method-marks reads it so: \
              `ldarg.0; dup; call B::.ctor; pop; ret` is then accepted."
            effect := .acceptsMore }
        , { reading := "Dropping the value makes no use of the object: pop alone is allowed."
            effect := .acceptsMore } ] }
  | .ldstrType =>
    { number := 118
      kind := .silent
      about :=
        [ std .III [4, 16] "Description, paragraph 1"
        , std .III [4, 16] "Stack Transition and Verifiability"
        , std .I [8, 2, 2] "Table I.1, row string" ]
      summary := "What type does verification track for the value ldstr pushes? The section \
        says that the instruction \"pushes a new string object\", and says nothing of the type \
        in the stack state."
      workingChoice := "The class System.String."
      alternatives :=
        [ { reading := "An object reference of no more exact type, System.Object. Every later \
              use of the value that needs a System.String is then rejected."
            effect := .rejectsMore } ] }
  | .stringOffsetZero =>
    { number := 119
      kind := .ambiguous
      about :=
        [ std .II [24, 2, 4] "last two paragraphs"
        , std .III [1, 9] "paragraph 1"
        , std .III [4, 16] "Correctness" ]
      summary := "Can a token with offset 0 in the user string heap name a string literal? \
        §III.1.9 says that \"offsets in the heap are numbered zero upwards\". §II.24.2.4 says \
        that the first entry of the heap \"is the empty 'blob' that consists of the single byte \
        0x00\", and that every string has \"an additional terminal byte (so all byte counts are \
        odd, not even)\", which the empty blob, with a byte count of zero, has not."
      workingChoice := "The empty blob at offset 0 is not a string, and a token with offset \
        0 is not a valid string literal token. An empty string is a blob of one byte."
      alternatives :=
        [ { reading := "The empty blob stands for the empty string, and a token with offset 0 \
              names it."
            effect := .acceptsMore } ]
      pending := some "The rule for ldstr takes as input which tokens are valid string literal \
        tokens. This finding is about what that input must hold, and no clause states it." }
  | .objectInit =>
    { number := 301
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 1] "item 2, sentence 1"
        , std .II [11] "paragraph 2, sentence 2"
        , std .III [3, 43] "Verifiability, sentence 1"
        , std .III [3, 43] "Description, paragraph 1, sentence 2"
        , std .III [3, 44] "Verifiability, sentence 2"
        , std .III [1, 8, 1, 1] "paragraph 2, sentence 3" ]
      summary := "Does a load of a local variable of an object type need the localsinit flag at \
        all? §I.12.4.1 says that \"The local variables array always has null for object types and \
        for fields within value types that hold objects\", and only then what the flag adds. \
        §II.11 says of a variable that has a class as its type, \"for example, by calling a \
        method that has a local variable of a class type\", that \"the value shall initially be \
        null\". So such a variable is never without a value. But the Verifiability paragraph of \
        ldloc makes no exception for it. It asks that the instruction \"guarantee that it is not \
        loading an uninitialized value\", and names two ways in which the initialization is \
        done: by the localsinit flag, or \"by previous instructions (where the CLI performs \
        definite-assignment analysis)\". That of ldloca asks the same of \"loading the address of \
        an uninitialized value\", and names the same two."
      workingChoice := "The flag is needed for a local variable of an object type as for any \
        other. The Verifiability paragraphs name the ways in which the initialization is done, \
        and that a variable is null at entry is not one of them. Both authors of the rule for \
        ldloc raised the question, and neither takes the null at entry for an initialization: \
        each asks of such a variable what it asks of any other, on which the two differ \
        (finding F-006)."
      alternatives :=
        [ { reading := "A local variable of an object type always holds null at entry, so \
              neither ldloc nor ldloca of one ever meets an uninitialized value, and the flag \
              is not needed for it. The reading accepts both instructions on such a variable in \
              a method without localsinit. The condition would then read the variable's type."
            effect := .acceptsMore } ] }
  | .shortFormLow =>
    { number := 302
      kind := .ambiguous
      about :=
        [ std .III [3, 43] "Description, paragraph 1, sentence 4"
        , std .III [3, 43] "the table of forms, row 11 <unsigned int8>"
        , std .III [3, 43] "Correctness, sentence 1"
        , std .III [3, 38] "Description, paragraph 2, sentence 2"
        , std .III [3, 38] "Correctness"
        , std .III [3, 63] "Description, paragraph 1, sentence 3"
        , std .III [3, 63] "Correctness, sentence 1" ]
      summary := "May the short form name a slot from 0 to 3? §III.3.43 says that \"The ldloc.s \
        instruction provides an efficient encoding for accessing local variables 4–255.\" Its \
        operand is an unsigned int8, which can hold 0 to 3 as well, and the Correctness \
        paragraph asks only that \"indx is a valid local index\". The sections of ldarg and \
        stloc have the like sentence: \"The ldarg.s instruction is an efficient encoding for \
        loading argument numbers 4–255\" (§III.3.38), and \"the stloc.s instruction provides an \
        efficient encoding for local variables 4–255\" (§III.3.63). Both authors of the rule for \
        ldloc raised the question. Neither author of the rules for ldarg and stloc did."
      workingChoice := "The short form may name slots 0 to 3. The sentence says what it is \
        efficient for, beside the forms of one byte for the first four slots, and sets no condition on the operand. The \
        short form with an operand from 0 to 3 is judged like every other form that names the \
        slot."
      alternatives :=
        [ { reading := "\"4–255\" is the range of the operand: the short form with an operand \
              from 0 to 3 is not correct CIL. The reading rejects ldloc.s 0, ldarg.s 0 and \
              stloc.s 0, which the working choice does not reject on that ground. A rule would \
              then have to take the form of the instruction, which the library's instructions \
              do not keep."
            effect := .rejectsMore } ] }
  | .localsCount =>
    { number := 303
      kind := .conflict
      about :=
        [ std .III [3, 43] "Correctness, sentence 2, and the rationale after it"
        , std .III [3, 44] "Correctness, sentence 2, and the rationale after it"
        , std .III [3, 63] "Correctness, sentence 2, and the rationale after it"
        , std .II [23, 2, 6] "the paragraph on Count, sentence 2" ]
      summary := "How many local variables can a method have? §III.3.43 says that \"indx shall \
        lie in the range 0–65534 inclusive (specifically, 65535 is not valid)\". Its rationale is \
        that \"likely implementations will use a 2-byte integer to track both a local’s index, as \
        well as the total number of locals for a given method\", which leaves room for 65535 \
        local variables, the last with index 65534. The sections of ldloca and stloc give the \
        same range and the same rationale. §II.23.2.6 says of Count, the number of local \
        variables in a locals signature: \"It can be any number between 1 and 0xFFFE.\" That is \
        at most 65534 local variables, the last with index 65533. So the last index that the \
        three sections admit is one that no local variable can have. Author 2 of the judgment \
        method-flow, who did not see this finding, had a clause that a signature declares between \
        1 \
        and 65534 local variables, which is the working choice. It is a condition on the input and \
        not on the judgment."
      workingChoice := "§II.23.2.6 says what a locals signature may hold: at most 0xFFFE local \
        variables. The range in the three sections is a condition of its own, and index 65534 \
        fails because no local variable has it. Both authors of the rule for ldloc raised the \
        question, and both answered so."
      alternatives :=
        [ { reading := "A method may have 65535 local variables, as the range and its rationale \
              suppose. An instruction that names index 65534 is then correct in such a method."
            effect := .acceptsMore } ]
      pending := some "The rules for ldloc, ldloca and stloc take the types of the local \
        variables as input. This finding is about how many that input may hold, and no clause \
        states it. The judgment on control flow in a whole method takes the method as decoded, and \
        does not state it either." }
  | .entryConstructors =>
    { number := 304
      kind := .conflict
      about :=
        [ std .II [25, 4, 4] "the table of flags, row CorILMethod_InitLocals, printed page 286"
        , std .II [15, 4, 1, 3] "the paragraph beginning \"If init is specified\""
        , std .II [13, 2] "the item on local variables"
        , std .I [12, 4, 1] "item 2" ]
      summary := "Does the localsinit flag run constructors when a method is entered? The table \
        of §II.25.4.4 describes the flag as \"Call default constructor on all local \
        variables.\" §II.15.4.1.3 says of the init keyword that \"the variables are initialized \
        to their default values according to their type: reference types are initialized to null \
        and value types are zeroed out\", §II.13.2 that \"Local variables shall be initialized to \
        zero if the localsinit bit in the method header (§II.25.4.4) is set\", and §I.12.4.1 that \
        \"Value types are not initialized by the CLI\". Author 2 of the rule for ldloc raised the \
        question. Author 1 quotes the row of the table among the passages by which the flag \
        initializes every local variable, and does not ask it."
      workingChoice := "No constructor runs. The flag gives each local variable the default value \
        of its type: null, or zero."
      alternatives :=
        [ { reading := "The flag calls the default constructor of each local variable's type, as \
              the table says. The type of a value loaded, and whether the flag is set, stay the \
              same."
            effect := .notEstablished } ]
      pending := some "The question is about what happens when a method is entered, and not about \
        types. No verdict of the rules written so far depends on it: they read whether the flag \
        is set, and not what it does." }

instance : Findings FindingId where
  info := FindingId.info
  all :=
    [ .varargIndex, .receiverType, .loadUninitThis, .addressUninitThis, .pointerToPointer
    , .methodPointerSlot, .typedrefSlot, .overwriteUninitThis, .stargCorrectness
    , .storeUninitThis, .byrefTransport, .typedrefTable, .storeRounding, .valueTypeInit
    , .stlocMatch, .controlledUse, .stackUninitThis, .ldstrType, .stringOffsetZero
    , .objectInit, .shortFormLow, .localsCount, .entryConstructors ]

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

/-! ## Citing the findings of the shared definitions

A clause cites a finding of the shared definitions when some reading of the finding changes
what the clause does, on an input that a valid program can supply or on one whose validity
the sources do not settle: whether the condition holds, or the type pushed, where some
load or store tells the two types apart. `docs/rule-format.md`, section 6, gives the rule,
and the `pending` text of each finding that is not cited gives the reason. -/

/-- The findings that a clause of `ldarg`, `ldarga`, `starg`, `ldloc`, `ldloca` or `stloc` may
cite. -/
inductive Cited where
  /-- A finding of the loads and stores. -/
  | own (f : FindingId)
  /-- A finding of `Codicil/Types/Findings.lean`. -/
  | types (f : Types.FindingId)
  /-- A finding that `ldind` states: F-011. -/
  | ldind (f : Ldind.FindingId)
  /-- A finding that `ldloc` states: F-006. -/
  | ldloc (f : Ldloc.FindingId)
  deriving DecidableEq, Repr

instance : Findings Cited where
  info
    | .own f => Findings.info f
    | .types f => Findings.info f
    | .ldind f => Findings.info f
    | .ldloc f => Findings.info f
  all :=
    (Findings.all (F := FindingId)).map .own ++ (Findings.all (F := Types.FindingId)).map .types
      ++ (Findings.all (F := Ldind.FindingId)).map .ldind
      ++ (Findings.all (F := Ldloc.FindingId)).map .ldloc

/-- The findings that a test of verifier-assignable-to depends on, in the order of their
numbers: F-011, F-030, F-031, F-036, F-037, F-038, F-040, F-041, F-043 to F-047, F-049 and
F-051. -/
def relationFindings : List Cited :=
  [ .ldind .unmanagedPointer, .types .vectorsInRule6, .types .boxedParamAssignable
  , .types .referenceTypes, .types .reducedItself, .types .leastRelation
  , .types .constraintVariable, .types .unconstrainedBoxedParam, .types .parameterCount
  , .types .callingConvention, .types .immediateBaseClass, .types .explicitReceiver
  , .types .voidResult, .types .methodPointerLocations, .types .signatureDirections ]

/-- The findings that the type a load pushes depends on: F-011 and F-037. -/
def pushedFindings : List Cited := [ .ldind .unmanagedPointer, .types .reducedItself ]

/-! ## Places that several families cite -/

/-- The path from an instruction to the next. -/
def fallsThrough : Place :=
  std .III [1, 8, 1, 1] "the paragraph beginning \"With the exception of the unconditional branch \
    instructions\", sentence 1"

/-- What is said of an uninitialized `this`. -/
def uninitThis : Place :=
  std .III [1, 8, 1, 4] "paragraph 2 (\"No operations can be performed on an uninitialized this \
    except for storing into and loading from the object’s fields.\")"

/-- That the stack must hold what a stack transition diagram shows. -/
def stackHolds : Place :=
  std .III [1, 8] "paragraph 5 (\"Correct CIL generation always requires guaranteeing that the top \
    items on the stack correspond to the types shown in the stack transition diagram.\")"

/-- What a stack transition diagram shows. -/
def diagram : Place :=
  std .III [1, 3] "sentence 1 (\"The stack transition diagram displays the state of the evaluation \
    stack before and after the instruction is executed.\")"

/-- How the diagram of an instruction that takes two operands is read. The sentence is about the
example that the section gives, which has two. -/
def diagramOfTwo : Place :=
  std .III [1, 3] "\"This diagram indicates that the stack shall have at least two elements on it\""

/-- The uses of a controlled-mutability managed pointer. -/
def controlledUses : Place :=
  std .III [1, 8, 1, 2, 2] "paragraph 2, its list, and the sentence after the list (\"All other \
    operations (including stobj, stind.*, initobj, and mkrefany) are invalid.\")"

/-! ## Controlled-mutability managed pointers -/

/-- "The readonly. prefix and unbox instructions can produce what is called a
controlled-mutability managed pointer." (§III.1.8.1.2.2, paragraph 1) -/
def Controlled (t : Ty) : Prop := ∃ v, t = .controlled v

/-- The executable form of `Controlled`. -/
def controlled : Ty → Bool
  | .controlled _ => true
  | _ => false

theorem controlled_iff (t : Ty) : Controlled t ↔ controlled t = true := by
  cases t <;> simp [Controlled, controlled]

/-- What the shared definition of this module rests on. -/
def loadsStoresStated : List (Stated FindingId) :=
  [ { declarations :=
        [ "Codicil.LoadsStores.Controlled", "Codicil.LoadsStores.controlled"
        , "Codicil.LoadsStores.controlled_iff" ]
      defines := "whether a type on the stack is a controlled-mutability managed pointer"
      cites := [ std .III [1, 8, 1, 2, 2] "paragraph 1, sentence 1" ] } ]

/-! ## Deciding verifier-assignable-to for the two types a store looks up -/

/-- A decision of verifier-assignable-to for the value `src` and the slot type `dst` that a
store finds, if it finds both. No other pair needs one. -/
abbrev Decision (p : Program) (rd : Reading) (src dst : Option Ty) :=
  ∀ (x : {t // t ∈ src}) (y : {t // t ∈ dst}), Decidable (VerifierIn p rd x.val y.val)

/-! ## The decisions the examples use

Each is built from a proof, about the program `Siblings.program` of
`Codicil/Types/Laws.lean`. -/

namespace Examples

open Siblings

/-- The decision for a pair that is related, under the reading given. -/
@[instance_reducible] def yes {rd : Reading} {x y : Ty} (h : VerifierIn program rd x y) :
    Decision program rd (some x) (some y) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  change some x = some a at ha
  change some y = some b at hb
  cases Option.some.inj ha
  cases Option.some.inj hb
  exact isTrue h

/-- The decision for a pair that is not related, under the reading given. -/
@[instance_reducible] def no {rd : Reading} {x y : Ty} (h : ¬ VerifierIn program rd x y) :
    Decision program rd (some x) (some y) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  change some x = some a at ha
  change some y = some b at hb
  cases Option.some.inj ha
  cases Option.some.inj hb
  exact isFalse h

/-- Nothing to decide: the stack is empty. -/
@[instance_reducible] def noTop (dst : Option Ty) : Decision program .working none dst :=
  fun x => nomatch x.property

/-- Nothing to decide: there is no such slot. -/
@[instance_reducible] def noSlot (src : Option Ty) : Decision program .working src none :=
  fun _ y => nomatch y.property

/-- Only a managed pointer type has a managed pointer type as its verification type. -/
theorem verification_byref {rd : Reading} {t x : Ty} (h : verificationIn rd t = .byref x) :
    ∃ y, t = .byref y := by
  obtain ⟨_, c, d⟩ := rd
  cases t with
  | byref y => exact ⟨y, rfl⟩
  | integer w s => cases w <;> cases c <;> cases d <;> cases h
  | enumeration n w s => cases w <;> cases c <;> cases d <;> cases h
  | _ => cases c <;> cases d <;> cases h

/-- Only a managed pointer type has a managed pointer type as its intermediate type. -/
theorem intermediate_byref {rd : Reading} {t x : Ty} (h : intermediateIn rd t = .byref x) :
    ∃ y, t = .byref y := by
  obtain ⟨_, c, d⟩ := rd
  cases t with
  | byref y => exact ⟨y, rfl⟩
  | integer w s => cases w <;> cases c <;> cases d <;> cases h
  | enumeration n w s => cases w <;> cases c <;> cases d <;> cases h
  | _ => cases c <;> cases d <;> cases h

/-- In `Siblings.program`, under every `Reading`, only a managed pointer is related to a
managed pointer, and the two have the same verification type. -/
theorem only_byref_to_byref {rd : Reading} {f : Fact} (h : Holds program rd f) :
    match f with
    | .assign a b | .ver a b | .loc a b => ∀ y, b = .byref y →
        ∃ x, a = .byref x ∧ verificationIn rd (.byref x) = verificationIn rd (.byref y)
    | _ => True := by
  induction h with
  | ordinary _ hu _ _ => rintro y rfl; cases hu
  | pointers h =>
    intro y hy
    cases hy
    cases h with
    | pointerEq e => exact ⟨_, rfl, e⟩
  | identity | equal => rintro y rfl; exact ⟨y, rfl, rfl⟩
  | chain _ _ ih1 ih2 =>
    intro y hy
    obtain ⟨x1, h1, e1⟩ := ih2 y hy
    obtain ⟨x2, h2, e2⟩ := ih1 x1 h1
    exact ⟨x2, h2, e2.trans e1⟩
  | @representation t u e =>
    rintro y rfl
    obtain ⟨x, rfl⟩ := intermediate_byref (x := pointee rd y) e
    exact ⟨x, rfl, e⟩
  | native32 _ e => rintro y rfl; cases e
  | toNative _ e => rintro y rfl; cases e
  | compatible _ ih => exact ih
  | @via t v u _ _ ih1 ih2 =>
    rintro y rfl
    obtain ⟨x1, h1, e1⟩ := ih2 (pointee rd y) rfl
    obtain ⟨x2, h2, e2⟩ := ih1 x1 h1
    obtain ⟨x, rfl⟩ := verification_byref h2
    exact ⟨x, rfl, (verification_fixed rd (.byref x)).symm.trans ((congrArg _ h2).trans
      (e2.trans (e1.trans (verification_fixed rd (.byref y)))))⟩
  | assignment _ ih => exact ih
  | controlled => intro y h; cases h
  | restrict => intro y h; cases h
  | @boxParent v u e =>
    rintro y rfl
    cases v <;> simp [directBase] at e <;> (try (split at e <;> cases e))
  | @boxInterface v u _ hu =>
    rintro y rfl
    have h := mem_interfaces hu
    simp only [program] at h
    split at h <;> simp [shared] at h
  | constraintType hu => rintro y rfl; simp [program] at hu
  | nullRef hr => rintro y rfl; cases hr
  | _ => trivial

/-- Two managed pointers with different verification types are not related, in
`Siblings.program`. -/
theorem byref_not_byref {rd : Reading} {x y : Ty}
    (hne : verificationIn rd (.byref x) ≠ verificationIn rd (.byref y)) :
    ¬ VerifierIn program rd (.byref x) (.byref y) := by
  intro h
  obtain ⟨z, hz, e⟩ := only_byref_to_byref h (pointee rd y) rfl
  exact hne ((verification_fixed rd (.byref x)).symm.trans ((congrArg _ hz).trans
    (e.trans (verification_fixed rd (.byref y)))))

/-- A native int is not verifier-assignable-to a managed pointer, in `Siblings.program`. -/
theorem native_not_byref {rd : Reading} (t : Ty) :
    ¬ VerifierIn program rd (.integer .native false) (.byref t) := by
  intro h
  obtain ⟨x, hx, _⟩ := only_byref_to_byref h _ rfl
  obtain ⟨x, hx⟩ := verification_byref hx
  cases hx

/-- A boxed value is not verifier-assignable-to a managed pointer, in `Siblings.program`. -/
theorem boxed_not_byref {rd : Reading} (v t : Ty) :
    ¬ VerifierIn program rd (.boxed v) (.byref t) := by
  intro h
  obtain ⟨x, hx, _⟩ := only_byref_to_byref h _ rfl
  obtain ⟨x, hx⟩ := verification_byref hx
  cases hx

/-- A controlled-mutability managed pointer is not verifier-assignable-to a managed pointer,
in `Siblings.program`, under every `Reading`. -/
theorem controlled_not_byref {rd : Reading} (v t : Ty) :
    ¬ VerifierIn program rd (.controlled v) (.byref t) := by
  intro h
  obtain ⟨x, hx, _⟩ := only_byref_to_byref h _ rfl
  obtain ⟨x, hx⟩ := verification_byref hx
  cases hx

/-- In `Siblings.program`, under every `Reading`, whatever a type with intermediate type
native int or int32 is related to has intermediate type native int or int32. -/
theorem numeric_closed {rd : Reading} {f : Fact} (h : Holds program rd f) :
    let R := fun t => intermediateIn rd t = .integer .native false ∨
      intermediateIn rd t = .integer .w32 false
    match f with
    | .sig x y | .method x y | .loc x y | .assign x y | .ver x y => R x → R y
    | _ => True := by
  dsimp only
  have fixed : ∀ t, intermediateIn rd (verificationIn rd t) = intermediateIn rd t := by
    intro t; simp only [intermediateIn, verification_fixed]
  induction h with
  | same | identity | equal => exact id
  | through _ _ a b | chain _ _ a b => exact fun e => b (a e)
  | methods _ a | ordinary _ _ _ a | compatible _ a | assignment _ a => exact a
  | representation e => simp only [e]; exact id
  | native32 _ e => exact fun _ => .inr e
  | toNative _ e => exact fun _ => .inl e
  | @via t v u _ _ a b =>
    simp only [fixed] at a b
    exact fun e => b (a e)
  | @parent t _ hr _ | @implements t _ hr _ =>
    intro e
    exfalso
    clear fixed
    obtain ⟨_, c, d⟩ := rd
    cases t <;> first
      | (cases hr; done)
      | (cases c <;> cases d <;> rcases e with e | e <;> cases e)
  | vectors | arrays | list | variant | signature | pointers | controlled | restrict
  | boxParent | boxInterface | constraintType | nullRef =>
    intro e
    clear fixed
    obtain ⟨_, c, d⟩ := rd
    cases c <;> cases d <;> rcases e with e | e <;> cases e
  | _ => trivial

/-- A native int is not verifier-assignable-to the class `left`, in `Siblings.program`. -/
theorem native_not_left : ¬ Verifier program (.integer .native false) left := by
  intro h
  rcases numeric_closed h (Or.inl rfl) with e | e <;> cases e

/-- Under the reading of finding F-011 that keeps an unmanaged pointer type apart, a native
int is not verifier-assignable-to one, in `Siblings.program`. -/
theorem native_not_unmanaged (t : Ty) :
    ¬ VerifierIn program .unmanagedAsOwnType (.integer .native false) (.unmanaged t) := by
  intro h
  rcases numeric_closed h (Or.inl rfl) with e | e <;> cases e

/-- In `Siblings.program`, under the working choices, a vector is related only to vectors
and to named types. -/
theorem from_vector {f : Fact} (h : Holds program .working f) :
    let R := fun t => (∃ v, t = .array .vector v) ∨ ∃ k n a, t = .named k n a
    match f with
    | .sig x y | .method x y | .loc x y | .assign x y | .ver x y => R x → R y
    | _ => True := by
  dsimp only
  induction h with
  | same | identity | equal => exact id
  | through _ _ a b | chain _ _ a b => exact fun e => b (a e)
  | methods _ a | ordinary _ _ _ a | compatible _ a | assignment _ a => exact a
  | @parent t u hr e =>
    intro _; right
    rcases directBase_named_or_declared hr e with h | ⟨n, a, h⟩
    · exact h
    · simp only [program] at h
      split at h <;> cases h <;> exact ⟨_, _, _, rfl⟩
  | @implements t u _ e =>
    intro _; right
    have h := mem_interfaces e
    simp only [program] at h
    split at h <;> simp [shared] at h <;> exact ⟨_, _, _, h⟩
  | vectors => intro; exact .inl ⟨_, rfl⟩
  | @arrays s z v w hs _ _ =>
    rintro (⟨x, h⟩ | ⟨k, n, a, h⟩)
    · cases h; simp [Rule6Shapes, Reading.working] at hs
    · cases h
  | list | variant => intro; exact .inr ⟨_, _, _, rfl⟩
  | @representation t u e =>
    rintro (⟨x, rfl⟩ | ⟨k, n, a, rfl⟩)
    · cases u with
      | integer w _ => cases w <;> cases e
      | enumeration _ w _ => cases w <;> cases e
      | array => cases e; exact .inl ⟨_, rfl⟩
      | _ => cases e
    · exact .inr ⟨k, n, a, eq_of_intermediate_named e.symm⟩
  | native32 e | toNative e => rintro (⟨x, rfl⟩ | ⟨k, n, a, rfl⟩) <;> cases e
  | @via t v u _ _ a b =>
    intro hR
    have h1 : (∃ v, verification t = .array .vector v) ∨
        ∃ k n a, verification t = .named k n a := by
      rcases hR with ⟨x, rfl⟩ | ⟨k, n, a, rfl⟩
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, _, _, rfl⟩
    rcases b (a h1) with ⟨x, e⟩ | ⟨k, n, a, e⟩
    · cases u with
      | array => cases e; exact .inl ⟨_, rfl⟩
      | _ => cases e
    · exact .inr ⟨k, n, a, eq_of_verification_named e⟩
  | signature | pointers | controlled | restrict | boxParent | boxInterface | constraintType
  | nullRef => rintro (⟨x, h⟩ | ⟨k, n, a, h⟩) <;> cases h
  | _ => trivial

/-- Under the working choice of finding F-030, a vector is not verifier-assignable-to a
general array, in `Siblings.program`. -/
theorem vector_not_general (v w : Ty) (n : Nat) :
    ¬ Verifier program (.array .vector v) (.array (.general n) w) := by
  intro h
  rcases from_vector h (.inl ⟨_, rfl⟩) with ⟨x, e⟩ | ⟨k, m, a, e⟩ <;> cases e

end Examples

end Codicil.LoadsStores
