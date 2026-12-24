import Codicil.Families.Newobj
import Codicil.Families.Ret
import Codicil.Groups.Prefixes

/-!
# What the rules for `call` and `callvirt` share

The two rules read the same facts about the method named (`Callee`) and about the method that holds
the instruction (`Caller`), and state most of their conditions alike. Those conditions are written once
here, each with its data and with the line of a rule that states it. A family cannot restate one
differently, because it does not restate it.

**The type of `this`** (`thisSig`) goes by the class that the method reference names. It is the type
that an explicit signature gives; a managed pointer to `S` where the class is a value type `S`,
whether or not the method is virtual; and otherwise the class itself (finding F-268).

**An argument, or a `this`,** is correct if it is verifier-assignable-to the type asked for, or if it is
a native int or an unmanaged pointer where a managed pointer is asked for. Any other is invalid. The
second is correct and unverifiable (finding F-001). A controlled-mutability managed pointer counts as an
ordinary one as `this`, and is no correct argument.

**`tail.`** has five conditions here, each stated once. Two of them read neither the method nor the
stack, and stand above the line that finds the method; the one on the return type reads the method, and
stands below it; two read the values taken from the stack. A sixth, that no pointer into the frame is
passed, is a condition of correct CIL that no clause states, since the state does not say where a pointer
points (finding F-274).

**`constrained.`** may stand on the instruction with an operand that names no type. That is invalid, by the
rule on the list of prefixes. A condition that depends only on the prefix is then tested as with any
operand, and one that reads the type is not. The conditions of an ordinary call on `this` are not applied
after the prefix, whatever its operand names.

**The value pushed** is the intermediate type of the return type. After `readonly.` a managed pointer
is pushed as a controlled-mutability one.

What a token names, whether a method is accessible, whether a type is a byref-like type other than a
typed reference, and which values are an uninitialized `this` are inputs.

The rules were reconciled from the drafts of two authors, and compared with third drafts, written
before theirs and not shown to them, whose place they take. The third drafts were three rules, for
`call`, for `callvirt` and for `constrained. callvirt`. Their findings keep their numbers here.
-/

namespace Codicil.Calls

open Codicil Codicil.Types Codicil.Objects
open Codicil.Prefixes (Prefixed constrainedAmended)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | argumentTypes | badToken | subclass | abstractCall | unboxedValueType | virtualAncestor
  | byrefReturn | pointerTo | notAPointer
  | thisSignature | argument0 | controlledThis | interfaceCall | byrefLike | tailThis | framePointers
  | tailFault | tailCrossReference | tailFallsThrough | voidResult | uninitThis | callvirtStatic
  | callvirtConstructor | constrainedCall | constrainedDomain | beginInvoke | endInvoke
  | genericConstraints | access | explicitThis | globalMethod | constructorAgain
  deriving DecidableEq, Repr

/-- The heading of the augments document on static, instance and virtual methods. -/
private def staticAmended : Place :=
  .augment "Static Interface Methods" "II.15.2 Static, Instance and Virtual Methods (page 177)"
    .II [15, 2]

/-- The heading of the augments document on default interface methods, for family access. -/
private def familyAmended : Place :=
  .augment "Default Interface Methods" "Proposed specification change" .I [8, 5, 3, 2]

private def byrefLikeAmended : Place :=
  .augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1]

def FindingId.info : FindingId → Finding
  | .argumentTypes =>
    { number := 1
      kind := .ambiguous
      about :=
        [ std .III [3, 19] "Correctness"
        , std .III [4, 2] "Correctness"
        , std .III [3, 19] "Description, the paragraph beginning \"The arguments are passed as though by implicit starg (§III.3.61) instructions\""
        , std .III [4, 2] "Description, the paragraph beginning \"The arguments are passed as though by implicit starg (§III.3.61) instructions\""
        , std .I [12, 4, 1, 4] "item 1"
        , std .I [12, 3, 2, 1] "the item beginning \"When a method is called\""
        , std .III [1, 8, 1, 2, 1] "paragraph 3 (\"a value of null type is also permitted\")"
        , std .III [1, 6] "paragraph 2, and Table III.9 (informative)"
        , .augment "Implict argument coercion rules" "Implict argument coercion rules"
            .III [1, 6] ]
      summary := "When does an argument, or a this pointer, of the wrong type make a call invalid, \
        and when only unverifiable? The Correctness paragraph of call asks for \"the correct number \
        and type of arguments\", and that of callvirt that \"the values on the stack correspond to \
        the types of the parameters of the method being called\". Neither says by what relation. \
        Both add that correct CIL \"also allows a native int to be passed as a byref (&)\", and both \
        sections say that \"The arguments are passed as though by implicit starg (§III.3.61) \
        instructions\". The Correctness paragraph of starg has the same sentence on a native int, \
        and finding F-109 asks there what this one asks here. Two places in Partition I name a kind \
        of type: §I.12.4.1.4 says that \"For methods on objects (including boxed value types), the \
        this pointer is of type O (object reference)\", and §I.12.3.2.1 that an unmanaged pointer \
        may match a parameter that requires a managed pointer, and that \"The reverse, however, is \
        not permitted\". Table III.9, in §III.1.6, compares the kinds of the two types. It is \
        informative, and the augments document says that \"Implicit argument coercion as defined in \
        section III.1.6 does not match with existing practice in CLR runtimes\", with one example \
        and no replacement wording. The two authors answered differently, and the third drafts gave \
        a third answer."
      workingChoice := "The sentences close the set of correct arguments, as the working choice of \
        finding F-109 reads the one of starg. An argument, or a this pointer, is correct if it is \
        verifier-assignable-to the type that the signature asks for, or if it is a native int or an \
        unmanaged pointer and the signature asks for a managed pointer. The second is correct and \
        unverifiable. Any other makes the call invalid. A null is allowed where a reference type is \
        asked for (§III.1.8.1.2.1). This is author 1's answer."
      convention := some .C1
      alternatives :=
        [ { reading := "The Correctness paragraphs state a requirement on types in general words \
              only, and say of one case that it is correct. A this pointer or an argument that is \
              not verifier-assignable-to what the signature asks for makes the call unverifiable, \
              and never invalid. This was the working choice of this finding before the batch that \
              wrote these rules."
            effect := .verdictOnly }
        , { reading := "Author 2's: the call is invalid where the kinds of the two types do not fit, \
              such as an int64 for an int32. Where they fit and the types are not related, it is \
              unverifiable, such as an object of another class, or a native int for a managed pointer. \
              The kinds are compared on the intermediate types of the argument and the parameter. \
              They are drawn from the columns of Table III.9: int32; native int, with the \
              unmanaged pointers and the method pointers; managed pointer; and object reference. Any \
              other type is a kind of its own. Two types of one kind fit. So do an int32 and a native \
              int, either way, and a native int for a managed pointer, but not the reverse. The kinds \
              are compared for every argument, also for one that is \
              verifier-assignable-to its parameter. So this reading rejects a boxed generic \
              parameter for a parameter whose type is its constraint, where the constraint is no \
              type of objects: itself a generic parameter (finding F-040), or a type such as int8, if \
              a constraint may be one (finding F-031). The working choice accepts it."
            effect := .rejectsMore }
        , { reading := "Table III.9 governs as printed. Every box of its row for a parameter of \
              typed reference type is marked as invalid, so that a typed reference cannot be passed \
              as an argument. Finding F-112 has the same question for starg. This reading also \
              turns some rejections as invalid into rejections as unverifiable."
            effect := .rejectsMore } ] }
  | .badToken =>
    { number := 9
      kind := .ambiguous
      about :=
        [ std .III [1, 8] "paragraph 5, sentence 1"
        , std .III [3, 19] "Verifiability, item (a)"
        , std .III [3, 19] "Description, paragraph 1"
        , std .III [4, 2] "Correctness, sentence 1" ]
      summary := "Under Verifiability, call lists \"method refers to a valid methodref, \
        methoddef, or methodspec token\" among the things verification checks. §III.1.8 says \
        that \"The verifiability section of each operation description specifies \
        requirements both for correct CIL generation and for verification\", and item (a) \
        does not say which of the two it is. The Description defines call only for a token \
        that names a method, so it gives no meaning to a call whose token names none. \
        For callvirt the standard differs. Its Correctness paragraph says that correct CIL \
        \"ensures that the destination method exists\", so for callvirt a bad token is plainly \
        invalid."
      workingChoice := "A token that does not refer to a method makes the call invalid."
      alternatives :=
        [ { reading := "Item (a) is a condition of verification, as its place in the list \
              says: a token that does not refer to a method makes the call unverifiable, and \
              not invalid."
            effect := .verdictOnly } ] }
  | .subclass =>
    { number := 13
      kind := .conflict
      about :=
        [ std .III [2, 1] "Verifiability, sentences 2 and 3"
        , std .III [2, 1] "Description, the three cases of thisType"
        , constrainedAmended
        , std .III [1, 8, 1, 2, 3] "rules 6 and 7"
        , std .III [1, 8, 1, 1] "the paragraph \"In the verification semantics\" (\"if the value type is Nullable<T> (Partition I.8.2.4), a value of type “boxed” T is introduced\")" ]
      summary := "For constrained. callvirt the standard says: \"In addition all the normal \
        verification rules of the callvirt instruction apply after the ptr transformation as \
        described above.\" The next sentence says: \"This is \
        equivalent to requiring that a boxed thisType must be a subclass of the class which \
        method belongs to.\" The two sentences contradict each other. Take a value type that \
        overrides a method of System.Object, or implements one of an interface, and a token that \
        names that method by System.Object or by the interface. The \
        transformation then leaves ptr as it is, a managed pointer to thisType. That is not \
        verifier-assignable-to System.Object, to the interface or to boxed thisType, so the normal \
        rules of callvirt reject the call. But boxed thisType derives from System.Object and \
        implements the interface, and is what the second sentence asks about. For a generic \
        parameter, verification cannot know which case of the transformation applies, so the first \
        sentence gives no one type to test, and the second does. There are further questions. \
        \"Subclass\" is not one of the standard's type relations. Read \
        literally, it leaves out a method that belongs to an interface thisType implements. Nor \
        does the text say what the boxed form is of a reference type or of Nullable<T>, or how a \
        method that belongs to the value type itself is compared: for such a method nothing is \
        boxed, and ptr \"is passed unmodified as the ‘this’ pointer to a call of method implemented \
        by thisType\"."
      workingChoice := "\"Subclass of\" is read as verifier-assignable-to. Under that relation \
        a boxed type is verifier-assignable-to its base class and to the interfaces it \
        implements. A reference type is compared as it is, as box leaves it (ruling R-002 on \
        finding F-033). Nullable<T> is compared as boxed T, as box makes it, but where the method \
        belongs to Nullable<T> itself. The class that the method belongs to is compared in its boxed \
        form where it is a value type, so that a method of the value type itself is accepted, \
        virtual or not. Where the signature gives an explicit type for this, that type takes the \
        place of the class. This is author 2's answer."
      alternatives :=
        [ { reading := "\"Subclass\" is read literally: boxed thisType must derive from the \
              class the method belongs to. A call to a method of an interface that thisType \
              implements is then unverifiable."
            effect := .rejectsMore }
        , { reading := "Boxed thisType is compared with the type of the this pointer that the \
              signature gives. For a method of the value type itself that is a managed pointer, so \
              the call is unverifiable. This is author 1's reading for a method that is not \
              virtual."
            effect := .rejectsMore }
        , { reading := "Boxed Nullable<T> is compared as it stands, with nothing said of T. This is \
              author 1's draft. A method of an interface that T implements is then unverifiable."
            effect := .rejectsMore }
        , { reading := "The words \"a boxed thisType\" are said of a reference type too, which has no \
              boxed form. constrained. callvirt of a reference type is then never verifiable."
            effect := .rejectsMore }
        , { reading := "The first of the two sentences governs, and the second is a gloss that \
              does not hold in every case: the normal rules of callvirt are applied to ptr as the \
              transformation leaves it. Where thisType is a value type that implements the method, \
              ptr stays a managed pointer to thisType. For a method that the token names by \
              System.Object or by an interface, that pointer is not verifier-assignable-to the \
              class of the method, and the call is rejected; the working choice accepts it. \
              For a generic parameter the reading names no one case of the transformation. The \
              reading also accepts something that the working choice rejects: a method that \
              thisType implements whose signature gives an explicit this of the type of ptr, \
              since ptr is then compared with that type as it stands."
            effect := .rejectsMore } ] }
  | .abstractCall =>
    { number := 17
      kind := .ambiguous
      about :=
        [ std .III [1, 8] "paragraph 5, sentence 1"
        , std .II [15, 2] "the sentence beginning \"Abstract virtual methods\""
        , std .II [3] "the sentence beginning \"Note that even if a program follows the \
            syntax\""
        , std .III [3, 19] "Verifiability, item (e)" ]
      summary := "Partition II says that \"Abstract virtual methods (which shall only be \
        defined in abstract classes or interfaces) shall be called only with a callvirt \
        instruction\", and that \"valid code shall adhere to restrictions presented in this \
        Partition and in Partition III\". Read together, the two say that a call \
        instruction whose method is abstract is not valid CIL. §III.3.19 lists \"the method \
        is not abstract\" among \
        the things verification checks. That does not settle the verdict by itself: §III.1.8 \
        says that \"The verifiability section of each operation description specifies \
        requirements both for correct CIL generation and for verification\", and item (e) \
        does not say which of the two it is. The augments document amends the first paragraph of \
        §II.15.2 for static methods of interfaces. What becomes of this condition after \
        constrained. is finding F-282."
      workingChoice := "A call instruction whose method is abstract is invalid."
      alternatives :=
        [ { reading := "Item (e) is a condition of verification, as its place in the list \
              says: a call to an abstract method is unverifiable, and not invalid. \
              Against this reading, the two sentences of Partition II quoted above make such \
              a call invalid whichever list item (e) stands in."
            effect := .verdictOnly } ] }
  | .unboxedValueType =>
    { number := 18
      kind := .conflict
      about :=
        [ std .II [13, 3] "paragraph 1, last sentence"
        , std .II [13, 3] "Table II.2, the row for callvirt"
        , std .III [2, 1] "Description, the sentence \"Normally the callvirt instruction is \
            not valid on value types.\""
        , std .III [4, 2] "Description, the note on calls to methods on value types"
        , std .I [8, 6, 1, 5] "the item on the type of the this pointer"
        , std .II [13, 3] "paragraph 2"
        , std .I [12, 1, 6, 2, 4] "the second item after paragraph 1, on a boxed instance, informative"
        , std .I [4, 2] "the sentence \"Unless text is identified as being informative, it is \
            normative.\""
        , std .III [1, 8, 1, 2, 2] "paragraph 2, item 1"
        , std .I [8, 9, 7] "item 3"
        , std .I [12, 4, 1, 3] "paragraph 1, sentence 3"
        , std .III [2, 1] "Verifiability, the sentence on a boxed thisType" ]
      summary := "§II.13.3 says that \"The callvirt instruction shall not be used with \
        unboxed value types (see Partition I), but it can be used on boxed value types.\" \
        §III.2.1 says that \"Normally the callvirt instruction is not valid on value \
        types.\" Yet the description of callvirt itself has the note \"For calls to methods \
        on value types, the this pointer may be a managed pointer, not an instance \
        reference\". That passage is a note, and so informative. But Table II.2, in \
        §II.13.3 itself, gives \"managed pointer to value type\" as the type of this for \
        callvirt on an instance method of a value type, boxed or unboxed. And §III.1.8.1.2.2 lists \
        callvirt and constrained. callvirt separately, among the instructions that can take a \
        controlled-mutability managed pointer \"As the object parameter\". The informative \
        §I.12.1.6.2.4 has callvirt for a boxed instance where the method is one \"inherited from a \
        base class\" or \"on interfaces implemented by the value type\". For a method introduced on \
        the value type itself it says: \"unbox the instance and call the method directly using the \
        value type as the class of the method\". So Partition II \
        does not say plainly what it is for callvirt to be used with an unboxed value type: \
        that the method belongs to a value type, or that obj is a managed pointer to one. If it is \
        the first, the question reaches constrained. callvirt too. What is compared after \
        constrained. is finding F-013. Its working choice, in the clause callvirt.subclass, accepts \
        both constrained. S callvirt S::ToString() and constrained. S callvirt S::NonVirtual(), \
        for a value type S."
      workingChoice := "The rule for callvirt does not forbid a method that a value type \
        declares, with constrained. or without it. Without the prefix it accepts \
        a call whose obj is verifier-assignable-to the type of the this pointer that the method's \
        signature gives; what is compared after constrained. is finding F-013. What that type is for a method of a value type is finding F-268: a \
        managed pointer to the value type, under its working choice. What the body of such a method \
        is coded to expect is a separate matter. §II.13.3 says that it is a managed pointer to the \
        unboxed value type, and that the CLI converts a boxed value type to such a pointer when it \
        is passed as this to a virtual method that the value type implements."
      alternatives :=
        [ { reading := "obj decides. An unboxed receiver, which is a managed pointer to a value type \
              S, is forbidden on a callvirt without a prefix, and such a callvirt is invalid. This \
              follows §II.13.3, paragraph 1, and the sentence of §III.2.1 that begins with \
              \"Normally\". The reading says nothing against constrained. S callvirt, which is the \
              way that §III.2.1 gives for such a receiver."
            effect := .rejectsMore }
        , { reading := "The method decides. A callvirt is invalid wherever the type that declares the \
              method of the token is a value type S: with a boxed S as obj, and after constrained. S \
              alike. §I.12.4.1.3 asks for a method on \"a class that is a direct ancestor of the \
              class of the first argument\". By §I.8.9.7, item 3, \"A value type does not inherit; \
              rather the base type specified in the class definition defines the base type of the \
              boxed type\", so S is no ancestor of boxed S. §II.13.3 allows callvirt on boxed value \
              types only, and Table II.2 gives a managed pointer as this for every instance \
              method that a value type declares. §III.2.1 asks that boxed thisType be a \"subclass of the class \
              which method belongs to\", and boxed S is no subclass of S. After constrained. this \
              reading rejects what the working choice of finding F-013 accepts for a method of S, \
              virtual or not."
            effect := .rejectsMore }
        , { reading := "Author 2's: obj is always an object reference, whatever the signature gives \
              for this, an explicit type included. A method of a value type is called with the boxed \
              value, and a callvirt with a managed pointer as obj is invalid. This reading also \
              accepts the boxed value, which the working choice rejects. It does not say what it \
              asks after constrained., where the prefix leaves a managed pointer for a method that \
              the value type implements."
            effect := .rejectsMore } ] }
  | .virtualAncestor =>
    { number := 19
      kind := .conflict
      about :=
        [ std .I [12, 4, 1, 3] "paragraph 1, sentence 3"
        , std .III [4, 2] "Description, paragraph 1, sentence 3"
        , .augment "Static Interface Methods" "III.3.19, call - call a method (page 342)" .III [3, 19]
        , std .III [2, 1] "the assembly format table, the cell under Description"
        , std .III [2, 1] "Description, the sentence beginning \"This last case\", and the paragraph after it"
        , std .III [2, 1] "the rationale at the end of the section"
        , constrainedAmended
        , .augment "Default Interface Methods" "Proposed specification change" .III [2, 1]
        , .augment "ByRefLike types in generics" "III.2.1" .III [2, 1] ]
      summary := "Shall the method that callvirt names be virtual? And shall it be so after \
        constrained., even if not without the prefix? \
        The description of callvirt says that \"callvirt can be used to call both \
        virtual and instance methods\", and sends the reader to §I.12.4.1.3 for how the \
        method is found. That section says: \"The method token shall refer to a virtual \
        method on a class that is a direct ancestor of the class of the first argument.\" \
        Read alone, it forbids callvirt on a method that is not virtual, and on a method of \
        an interface, which is no ancestor of a class. The augments document, in its edit of the \
        second paragraph of the Description of call (§III.3.19), contrasts call with callvirt \"for \
        calling virtual instance methods\". For constrained. callvirt, §III.2.1 has words in \
        four places that suggest a virtual method. The table of the assembly format says \"Call a virtual method on a \
        type constrained to be type T\". The Description speaks of \"a call to a virtual function\", \
        and says that its last case \"can only occur when method was defined on System.Object, \
        System.ValueType, or System.Enum and not overridden by thisType\". The rationale speaks of \
        \"calling virtual functions\". The augments document gives the section a title that speaks \
        of invoking \"an instance or static method\", and of loading a method pointer. It amends the \
        sentence on the last case for default interface methods and byref-like types, and does not \
        amend the other three places. No passage says in so many words that the method shall be \
        virtual after the prefix."
      workingChoice := "§III.4.2 is followed: the method need not be virtual, with constrained. or \
        without it. Whether the \
        method belongs to a type that the first argument's type derives from or implements \
        is left to the condition on the type of obj, and after constrained. to the comparison \
        of finding F-013."
      alternatives :=
        [ { reading := "§I.12.4.1.3 governs: the method must be a virtual method of a class \
              that is a direct ancestor of the class of obj. A callvirt on a method that is not \
              virtual, or on a method of an interface, is then invalid."
            effect := .rejectsMore }
        , { reading := "After constrained. the method shall be virtual, though without the prefix it \
              need not be: §III.2.1 gives the prefix a meaning for a call of a virtual method only. \
              constrained. callvirt of a method that is not virtual is then invalid, whether \
              thisType is a value type or a reference type."
            effect := .rejectsMore } ] }
  | .byrefReturn =>
    { number := 23
      kind := .conflict
      about :=
        [ std .III [1, 8, 1, 2, 1] "paragraph after the table, sentences 1 and 2"
        , std .III [2, 3] "Description, item 2"
        , std .II [14, 2] "the item on the Address method" ]
      summary := "The standard says that \"A method can be defined as returning a managed \
        pointer, but calls upon such methods are not verifiable.\" The next sentence says \
        that \"When returning byrefs, verification is done at the return site, not at the \
        call site.\" If verification is done at the return site and not at the call site, it \
        is not clear what makes the call unverifiable. The Address method of an array returns a \
        managed pointer, and §III.2.3 says of a call of it after readonly. that \"The verifier \
        treats the result of the address-of operation as a controlled-mutability managed pointer\". \
        Is that call an exception? The two authors answered differently."
      workingChoice := "The first sentence after the table in §III.1.8.1.2.1 governs: a \
        call to a method that returns a managed pointer is unverifiable. It has no exception, and \
        the Address method of an array falls under it, with readonly. or without. This is author 1's \
        answer."
      alternatives :=
        [ { reading := "The second sentence governs: nothing is checked at the call site, so \
              the call is not rejected on this ground, and the returned pointer is checked \
              where the called method returns it."
            effect := .acceptsMore }
        , { reading := "Author 2's: a call of the Address method of an array is excepted, with \
              readonly. or without, since §III.2.3 says what the verifier does with its result."
            effect := .acceptsMore }
        , { reading := "Only a call of the Address method after readonly. is excepted, which is the \
              one case that §III.2.3 speaks of."
            effect := .acceptsMore } ] }
  | .pointerTo =>
    { number := 24
      kind := .ambiguous
      about :=
        [ std .III [2, 1] "Verifiability, sentence 1"
        , std .III [2, 1] "Description, sentence 2"
        , std .I [8, 7, 2] "the definition of pointer-element-compatible-with"
        , std .I [8, 7] "the definition of verification type" ]
      summary := "The standard asks that ptr be \"a managed pointer (&) to thisType\". It \
        does not say whether the type ptr points to must be the same type as thisType, or \
        whether the type of ptr need only be related to the type managed pointer to \
        thisType by the standard's relation between managed pointer types, \
        pointer-element-compatible-with (§I.8.7.2). Both authors answered alike, against the third \
        draft."
      workingChoice := "The type of ptr need only be pointer-element-compatible-with the type \
        managed pointer to thisType. §I.8.7.2 defines that relation between the two pointer types: \
        they have the same verification type. By the definition of verification type in §I.8.7, that \
        is so when the type ptr points to and thisType have the same verification type, as int32 and \
        unsigned int32 have."
      alternatives :=
        [ { reading := "The type ptr points to must be the same type as thisType. This was the \
              working choice of this finding before the batch that wrote these rules."
            effect := .rejectsMore } ] }
  | .notAPointer =>
    { number := 25
      kind := .ambiguous
      about :=
        [ std .III [2, 1] "Description, sentence 2"
        , std .III [2, 1] "Verifiability, sentence 1" ]
      summary := "The Description says that \"The type of ptr must be a managed pointer (&) to \
        thisType.\" The Verifiability paragraph says nearly the same. The standard does not \
        say whether a ptr that is not a managed pointer at all makes the instruction invalid \
        or only unverifiable."
      workingChoice := "A ptr that is not a managed pointer makes the instruction invalid: the \
        Description names the type, among those tracked by the CLI, that the operand must \
        have. A managed pointer to another type makes it unverifiable."
      convention := some .C1
      alternatives :=
        [ { reading := "Both conditions are conditions of verification only. A ptr that is \
              not a managed pointer makes the instruction unverifiable, and not invalid."
            effect := .verdictOnly } ] }
  | .thisSignature =>
    { number := 268
      kind := .conflict
      about :=
        [ std .I [8, 6, 1, 5] "the item on the type of the this pointer, sub-items 1 to 4"
        , std .I [8, 6, 1, 5] "the note on a method that satisfies both a type's and an interface's method definition"
        , std .I [8, 9, 7] "item 1, paragraphs 1 and 2"
        , std .I [12, 1, 6, 2, 4] "paragraph 1, and the two items after it, informative"
        , std .I [12, 4, 1, 4] "item 1"
        , std .II [13, 3] "paragraphs 1 and 2, Table II.2 and the example after it"
        , std .II [15, 2] "the paragraph beginning \"Instance methods are associated\", items 1 to 3"
        , std .III [2, 1] "Description, the case \"If thisType is a value type and thisType implements method\""
        , std .III [3, 19] "Description, special case 1, the note, and Verifiability, item (b)" ]
      summary := "What type shall the this pointer have, in a call of a virtual method through a \
        reference that names a value type S as its class? For boxed S speak: §I.8.6.1.5, by which the \
        type is \"inferred as “boxed” T, if T is a value type and the method definition is virtual\"; \
        §I.8.9.7, by which virtual methods \"receive an instance of the boxed type\"; and the phrase \
        of §III.3.19, \"a non-final virtual method on an instance other than a boxed value type\", \
        which supposes that call can have one. For a managed pointer to S speak: the note in \
        §I.8.6.1.5 itself (\"the this pointer in the method signature for the type’s own method \
        definition is a managed pointer &T\"); the note in §III.3.19 (\"for calls to methods on value \
        types, the this pointer is a managed pointer, not an instance reference\"); the first \
        paragraph of §I.8.9.7, item 1 (\"When a non-static method (i.e., an instance or virtual \
        method) is called on the value type, its this pointer is a managed reference to the \
        instance\"); the informative §I.12.1.6.2.4 (\"The metadata token used with the call instruction shall specify \
        the value type itself as the class of the method\", and for a boxed instance \"unbox the \
        instance and call the method directly using the value type as the class of the method\"); \
        §I.12.4.1.4 (\"For methods on value types, the this pointer is provided as a byref \
        parameter\"); §II.13.3 (\"instance and virtual methods of value types shall be coded to expect \
        a managed pointer\"), with Table II.2 and the example that calls System.Int32::ToString on \
        the address of a local; and §III.2.1 (\"ptr is passed unmodified as the ‘this’ pointer to a \
        call of method implemented by thisType\"). Both are allowed by §II.13.3 where it says \"both \
        instance and virtual methods of a boxed or unboxed value type can be called using the call \
        instruction\", and that \"The CLI shall convert a boxed value type into a managed pointer to \
        the unboxed value type when a boxed value type is passed as the this pointer to a virtual \
        method whose implementation is provided by the unboxed value type\". The authors answered \
        differently. Finding F-102 asks the same of argument 0 inside the method."
      workingChoice := "The class that the reference names decides. If it is a value type S, the this \
        pointer is a managed pointer to S, virtual or not. A boxed value is passed where the \
        reference names a base class or an interface, and then that is the type. A boxed S for a \
        method reference that names S is invalid. For call this is author 2's answer."
      alternatives :=
        [ { reading := "§I.8.6.1.5 as its sub-item is printed: boxed S for a virtual method, and a \
              managed pointer to S for any other. This is author 1's answer. It rejects the managed \
              pointer, and with it the standard's own example in §II.13.3, and accepts the boxed \
              value, which the working choice rejects."
            effect := .rejectsMore }
        , { reading := "Each passage names one permitted way: for a virtual method of S both the \
              managed pointer and the boxed value are accepted."
            effect := .acceptsMore }
        , { reading := "§II.13.3, paragraph 1, governs for call: \"As with classes, both instance and \
              virtual methods of a boxed or unboxed value type can be called using the call \
              instruction.\" So call accepts a boxed S as well as a managed pointer to S, both for \
              an instance method of S that is not virtual and for a virtual one. Against the first \
              of these, paragraph 2 has the CLI convert a boxed value to a managed pointer only for \
              \"a virtual method whose implementation is provided by the unboxed value type\". The \
              reading says nothing of callvirt."
            effect := .acceptsMore } ] }
  | .argument0 =>
    { number := 269
      kind := .ambiguous
      about :=
        [ std .III [3, 19] "Verifiability, the paragraph beginning \"When using the call opcode to call a non-final virtual method\", and the rationale after it"
        , std .III [3, 19] "Description, special case 1, the note"
        , std .II [10, 1, 4] "the paragraph on sealed (\"All value types shall be sealed.\")" ]
      summary := "A call of a non-final virtual method \"on an instance other than a boxed value \
        type\" is verifiable only if \"the instance reference to the method being called is the \
        result of ldarg.s 0, ldarg 0 or ldarg.0\", in a body that does not store to argument 0 or \
        take its address. Does it bind a managed pointer to a value type, as in the example of \
        §II.13.3? Does it bind a method that is not marked final but whose class is sealed, so that \
        nothing can override it? And how exactly is it to be followed? Author 2 raised the last \
        question. Both authors of the judgment method-marks bind a managed pointer too. They \
        differ on a boxed generic parameter: author 1's draft binds it, and author 2's exempts it. \
        What counts as the result of ldarg.0 is in findings F-330 (a static method) and F-331 \
        (copies); what the caller's body is taken to contain is in finding F-339."
      workingChoice := "It binds a this pointer that is an object reference, since it speaks of \"the \
        instance reference\". A note in the same section says that for a value type the this pointer \
        is \"a managed pointer, not an instance reference\", and a value type is sealed, so that no \
        override exists for the rule to protect. A boxed value type is exempt by the words of the \
        text; a boxed generic parameter is not known to be one, and is bound. Whether a class is \
        sealed is not asked, nor whether the caller belongs to a subclass."
      alternatives :=
        [ { reading := "The words \"an instance other than a boxed value type\" are taken literally, \
              and a managed pointer to a value type is bound as well. The example of §II.13.3 is \
              then unverifiable, unless the method is final. Both drafts read it so."
            effect := .rejectsMore }
        , { reading := "A method of any sealed class counts as final, since nothing can override it."
            effect := .acceptsMore }
        , { reading := "As the rationale describes the use, the caller shall also be an instance \
              method of a subclass of the class that the method belongs to."
            effect := .rejectsMore }
        , { reading := "A boxed generic parameter is exempt too, and a this pointer that is known to \
              be the caller's own in some other way counts as the result of ldarg.0."
            effect := .acceptsMore } ] }
  | .controlledThis =>
    { number := 270
      kind := .conflict
      about :=
        [ std .III [1, 8, 1, 2, 2] "paragraph 2, item 1 (\"As the object parameter for an ldfld, ldflda, stfld, call, callvirt, or constrained. callvirt instruction.\")"
        , std .III [1, 8, 1, 2, 2] "paragraph 1, sentence 2 (\"a controlled-mutability managed pointer is not verifier-assignable-to (§III.1.8.1.2.3) ordinary managed pointers\")"
        , std .III [3, 19] "Verifiability, item (b)"
        , std .III [4, 2] "Verifiability, item (b)"
        , std .III [2, 3] "the rationale (\"Since we explicitly allow read-only pointers to be passed as the object of instance method calls\")" ]
      summary := "A controlled-mutability managed pointer may be the object parameter of call and \
        callvirt. But item (b) of their Verifiability paragraphs asks that the this pointer be \
        verifier-assignable-to the type that the signature gives, which for a method of a value type \
        is an ordinary managed pointer, and a controlled-mutability one is not. Both authors raised \
        this and answered alike."
      workingChoice := "As the this pointer it is judged as the ordinary managed pointer to the same \
        type would be. As any other argument it is invalid, by the sentence after the list in \
        §III.1.8.1.2.2."
      alternatives :=
        [ { reading := "Item (b) as written: no signature gives a type that such a pointer is \
              verifier-assignable-to, so the call is never verifiable with one."
            effect := .rejectsMore } ] }
  | .interfaceCall =>
    { number := 271
      kind := .conflict
      about :=
        [ std .II [13, 3] "Table II.2, the row for call, column Interface (\"invalid\")"
        , .augment "Default Interface Methods" "Proposed specification change" .II [12]
        , std .II [15, 2] "the paragraph beginning \"Instance methods are associated\", sentence 2" ]
      summary := "May call name an instance method of an interface that has a body? Table II.2 has \
        \"invalid\" for call and a method of an interface. In the standard of 2012 the instance \
        methods of an interface are all abstract. The augments document says that \"Interfaces are \
        now allowed to have instance methods (both virtual and non-virtual)\". It amends neither the \
        table nor §III.3.19, and says of its list of changes that it \"doesn't attempt to be an \
        exhaustive list\". The two authors answered differently, author 1 without a finding."
      workingChoice := "No: the table stands, and the call is invalid. The method can still be called \
        with callvirt, which need not name a virtual method (finding F-019). This is author 2's \
        answer."
      alternatives :=
        [ { reading := "The table goes with the sentence that an interface has no such methods, and \
              the augments document has changed that. call may name a method of an interface that is \
              not abstract. This is what author 1's draft does."
            effect := .acceptsMore } ] }
  | .byrefLike =>
    { number := 272
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 2, 1] "the paragraph after the informative table, sentence 1"
        , std .I [8, 2, 1, 1] "the paragraph on the typed reference (\"Typed references have the same restrictions as byrefs.\")"
        , byrefLikeAmended
        , std .I [12, 4, 1, 5, 3] "the paragraph beginning \"Like a regular byref parameter\" (\"verification imposes the same restrictions on the use of typed reference parameters as it does on byref parameters\")"
        , std .III [2, 4] "Verifiability"
        , .augment "ByRefLike types in generics" "II.10.1.7" .II [10, 1, 7] ]
      summary := "Two conditions name managed pointers only: a call of a method that returns one is \
        not verifiable, and none is passed after tail. in verifiable code. Do they bind a typed \
        reference, and a value of another byref-like type? The augments document says that \
        \"Byref-like types have the same restrictions as byrefs\", and that a typed reference is a \
        byref-like type. The two authors answered differently."
      workingChoice := "Yes, both, and a generic parameter that allows byref-like types counts as \
        one. This is author 2's answer. Whether a type that is declared is a byref-like type other \
        than the typed reference is an input: the types of the library do not say it. The rule for \
        ret reads the return type in the same way (finding F-210)."
      alternatives :=
        [ { reading := "Author 1's: the two sentences bind managed pointers only. The restrictions of \
              §I.8.2.1.1 are on where a type may be declared, and not on a call."
            effect := .acceptsMore } ] }
  | .tailThis =>
    { number := 273
      kind := .ambiguous
      about :=
        [ std .III [2, 4] "Verifiability (\"Verification requires that no managed pointers are passed to the method being called, since it does not track pointers into the current frame.\")"
        , std .III [3, 19] "Description, special case 1, the note"
        , std .I [12, 4, 1, 2] "the paragraph beginning \"In addition, each of these instructions can be immediately preceded by a tail. instruction prefix.\"" ]
      summary := "After tail. no managed pointer is passed in verifiable code. Is the this pointer, \
        which is one for a method of a value type, among the values passed? Both authors raised this \
        and answered alike."
      workingChoice := "Yes. Every value that the call takes from the stack is passed, and the frame \
        that is removed may be the one that the this pointer points into."
      alternatives :=
        [ { reading := "Only the arguments for the parameters count. A tail. call of a method of a \
              value type can then be verifiable."
            effect := .acceptsMore } ] }
  | .framePointers =>
    { number := 274
      kind := .ambiguous
      about :=
        [ std .III [2, 4] "Correctness, sentence 2 (\"In addition, no managed pointers can be passed to the method being called if they point into the stack frame that is about to be removed.\")"
        , std .I [12, 4, 1, 5, 3] "the paragraph beginning \"Like a regular byref parameter\"" ]
      summary := "After tail. it is not correct to pass a managed pointer into the frame that is \
        removed. The state does not say where a pointer points. How is the condition stated? The \
        two authors answered differently. The two authors of the judgment method-marks differ in \
        the same way; finding F-340 has what author 2's draft keeps for it."
      workingChoice := "It is not. A call that passes any managed pointer after tail. is unverifiable \
        by the Verifiability paragraph, and is not told apart as invalid. This is author 1's answer."
      alternatives :=
        [ { reading := "Author 2's: which values on the stack point into the frame is an input of the \
              rule, and a call that passes one is invalid."
            effect := .verdictOnly } ] }
  | .tailFault =>
    { number := 275
      kind := .conflict
      about :=
        [ std .III [2, 4] "Description, the sentence \"The tail. call (or calli or callvirt) instruction cannot be used to transfer control out of a try, filter, catch, or finally block.\""
        , std .I [12, 4, 2, 8, 2, 3] "the second note (\"tail calls are not allowed from within protected blocks, filters, or handlers\")" ]
      summary := "The section on tail. names try, filter, catch and finally, and sends the reader to \
        Partition I, whose note names \"handlers\". May a tail. call stand in a fault handler? Author \
        1 raised this. Author 2's draft answers alike, without a finding."
      workingChoice := "No. It stands in no protected block, filter or handler of any kind, as the \
        library's definition for the source of a tail. call has it."
      alternatives :=
        [ { reading := "The list of §III.2.4 is complete, and this condition does not bind a fault \
              handler. The ret that follows the call is then still invalid there, by its own rule."
            effect := .acceptsMore } ] }
  | .tailCrossReference =>
    { number := 276
      kind := .ambiguous
      about :=
        [ std .III [4, 2] "Verifiability, last sentence (\"A callvirt annotated by tail. has additional considerations – see §III.1.8.\")"
        , std .III [3, 19] "Verifiability, the paragraph beginning \"The call instruction can also be used\" (\"A call annotated by tail. is also a special case.\")"
        , std .III [1, 8] "the whole section, which says nothing of tail." ]
      summary := "Is anything asked of a call after tail. beyond §III.2.4? The two sections speak of a \
        \"special case\" and of \"additional considerations\" in §III.1.8, which has none. Author 1 \
        raised this. Author 2's draft answers alike, without a finding."
      workingChoice := "No. The considerations are those of §III.2.4."
      alternatives :=
        [ { reading := "They are not stated, so that a call after tail. is never known to be \
              verifiable."
            effect := .rejectsMore } ] }
  | .tailFallsThrough =>
    { number := 277
      kind := .conflict
      about :=
        [ std .III [1, 8, 1, 1] "the paragraph beginning \"With the exception of the unconditional branch instructions\", sentence 1"
        , std .I [12, 4] "the list of restrictions, item 6 (\"All paths shall terminate with one of these instructions: ret, throw, jmp, or (tail. followed by call, calli, or callvirt).\")"
        , std .III [2, 4] "Description, paragraph 2, and the sentence \"Security checks can therefore cause the tail. to be ignored, leaving a standard call instruction.\"" ]
      summary := "Is there a path from a call after tail. to the ret that follows it? §III.1.8.1.1 \
        does not except it from falling through, and the prefix can be ignored. §I.12.4 lists it \
        among the instructions with which a path ends. Both authors raised this and answered alike."
      workingChoice := "Yes. It falls through to the ret as any call does, with the value returned on \
        the stack."
      alternatives :=
        [ { reading := "No: the path ends at the call, and the ret is checked only for the paths that \
              reach it by a branch."
            effect := .acceptsMore } ] }
  | .voidResult =>
    { number := 278
      kind := .ambiguous
      about :=
        [ std .III [2, 4] "Correctness, last sentence (\"The return type of the method being called shall be assignable-to (§I.8.7.3)the return type of the current method.\")"
        , std .I [8, 7] "paragraph 1" ]
      summary := "assignable-to relates types of locations, and void is none. May a method that \
        returns void call one that returns void after tail.? Author 2 raised this. Author 1's draft \
        answers alike, without a finding."
      workingChoice := "Yes. void is the same type on both sides, and the relation holds of a type \
        and itself. A method that returns a value and one that returns void do not match, either way \
        round."
      alternatives :=
        [ { reading := "Two types of locations are asked for, and a method that returns void has no \
              tail call."
            effect := .rejectsMore } ] }
  | .uninitThis =>
    { number := 279
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 4] "paragraph 2"
        , std .III [3, 19] "Verifiability, the paragraph beginning \"The call instruction can also be used\""
        , std .II [10, 5, 1] "paragraph 1" ]
      summary := "What may a call do with an uninitialized this? §III.1.8.1.4 says that \"No \
        operations can be performed on an uninitialized this except for storing into and loading \
        from the object’s fields\". §III.3.19 says that call \"can also be used to call an object’s \
        base class constructor\", a special case of verification that it does not describe. Author 2 \
        raised this. Author 1's draft accepts every such call and names the special case as left \
        out. Findings F-103, F-104, F-108, F-110 and F-117 ask the same of the loads and stores. \
        Under the working choice a constructor may call itself on the uninitialized this: it is a \
        constructor of the same class. Both authors of the judgment method-marks refuse that call, \
        since §III.1.8.1.4 asks for a different constructor of the class. By finding F-332 such a \
        call does not end the uninitialized state, so a constructor that makes no other call of a \
        constructor is refused at its ret."
      workingChoice := "It may be the this pointer of a call that names a constructor of the same \
        class or of the base class, and of no other call; callvirt is never such a call. As an \
        argument it is unverifiable. This follows the working choice that the maintainer let stand \
        for the loads and stores."
      alternatives :=
        [ { reading := "Passing the reference on does nothing to the object, and calling a method of \
              it is for the method to answer for. The rules of author 1's draft accept both."
            effect := .acceptsMore }
        , { reading := "callvirt may call the constructor too, since its section says nothing against \
              it."
            effect := .acceptsMore }
        , { reading := "Only a constructor of the base class may be called, since §III.3.19 names no \
              other. One of the same class is then unverifiable."
            effect := .rejectsMore }
        , { reading := "Only a constructor of the base class, or a different constructor of the \
              same class, may be called: a call of the method itself on the uninitialized this is \
              unverifiable. Both authors of the judgment method-marks read it so."
            effect := .rejectsMore }
        , { reading := "The prohibition has no exception for a call at all: no call may take the \
              uninitialized this, and the usual call of the base constructor is unverifiable. \
              Author 2 of the judgment method-marks records this reading, and does not take it."
            effect := .rejectsMore }
        , { reading := "The prohibition is a condition of correct CIL: the call is invalid."
            effect := .verdictOnly } ] }
  | .callvirtStatic =>
    { number := 280
      kind := .silent
      about :=
        [ std .III [4, 2] "Description, paragraph 1, sentence 3"
        , std .III [4, 2] "Description, the paragraph beginning \"The arguments are placed on the stack\" (\"The this pointer (always required for callvirt) shall be pushed first.\")"
        , staticAmended ]
      summary := "May callvirt name a static method? The section says that it calls virtual and \
        instance methods and that it always has a this pointer, and does not say what it does with a \
        static one. Author 1 raised this. Author 2's draft answers alike, without this finding."
      workingChoice := "No. The use is not defined, and is invalid."
      convention := some .C2
      alternatives :=
        [ { reading := "It may, and then takes no this pointer, as call does."
            effect := .acceptsMore } ] }
  | .callvirtConstructor =>
    { number := 281
      kind := .silent
      about :=
        [ std .II [10, 5, 1] "paragraph 1 (\"An instance constructor initializes an instance of a type, and is called when an instance of a type is created by the newobj instruction (see Partition III).\")"
        , std .III [3, 19] "Verifiability, the paragraph beginning \"The call instruction can also be used\""
        , std .III [4, 2] "the whole section, which says nothing of constructors" ]
      summary := "May callvirt name an instance constructor? The standard names newobj and call as \
        the ways to call one, and says nothing of callvirt. Author 1 raised this. Author 2's draft \
        answers alike for an object that is initialized."
      workingChoice := "Its section puts no condition on it, and the constructor is treated as any \
        instance method."
      alternatives :=
        [ { reading := "Only newobj and call may call a constructor, and a callvirt that names one is \
              invalid."
            effect := .rejectsMore } ] }
  | .constrainedCall =>
    { number := 282
      kind := .ambiguous
      about :=
        [ constrainedAmended
        , .augment "Static Interface Methods" "III.3.19, call - call a method (page 342)" .III [3, 19]
        , staticAmended
        , std .III [3, 19] "Verifiability, item (e)"
        , std .II [15, 2] "the sentence beginning \"Abstract virtual methods\"" ]
      summary := "The augments document lets constrained. stand on call, to call the method of \
        implementorType that implements a virtual static method of an interface. It leaves open: the \
        verdict where the method named is of another sort, since the Description and the \
        Verifiability paragraph both say so; whether the method named may be abstract, as such a \
        method commonly is; what is asked of the method that is found on implementorType; and \
        whether a virtual static method that has a body can be called without the prefix. Both \
        authors raised the first two and answered alike."
      workingChoice := "Another sort of method is invalid, since the Description gives the prefix a \
        meaning only for this one. The method named may be abstract. That implementorType implements \
        the interface is a condition of verification, and an input. Nothing is asked of the method \
        found there. A virtual static method with a body can be called without the prefix."
      alternatives :=
        [ { reading := "Another sort of method makes the call unverifiable only, as the \
              Verifiability paragraph states it."
            effect := .verdictOnly }
        , { reading := "The condition that the method is not abstract holds of the method that the \
              token names, with the prefix too."
            effect := .rejectsMore }
        , { reading := "Author 2's: the condition holds of the method that is found on \
              implementorType, which is an input. A call for which that method is abstract is \
              invalid."
            effect := .rejectsMore }
        , { reading := "The prefix is needed for every call of a virtual static method of an \
              interface."
            effect := .rejectsMore } ] }
  | .constrainedDomain =>
    { number := 283
      kind := .ambiguous
      about :=
        [ std .III [2, 1] "Description, the three cases of thisType"
        , std .III [2, 1] "Verifiability, sentence 3"
        , .augment "ByRefLike types in generics" "III.2.1" .III [2, 1]
        , byrefLikeAmended
        , std .I [8, 2, 4] "the list of boxable types"
        , std .II [23, 2, 14] "the grammar of TypeSpecBlob" ]
      summary := "The section says what constrained. callvirt does where thisType is a reference type \
        and where it is a value type. Two sorts of type raise two different questions. First, a token \
        can name an unmanaged pointer type or a method pointer type (§II.23.2.14). Under the \
        working choice of finding F-036, neither is a reference type or a value type, so §III.2.1 gives \
        neither a case, and the sources are silent on what the prefix then does. Second, a typed reference is a value \
        type that has no boxed form (ruling R-002 on finding F-033). Here the sources are not silent. \
        For a value type that implements the method the section says that \"ptr is passed unmodified as \
        the ‘this’ pointer to a call of method implemented by thisType\". The augments document, by \
        which typed references \"are byref-like types\", adds a case: an exception is thrown where \
        thisType is byref-like and does not implement the method. It limits that case: it \"can only \
        occur when method was defined on System.Object or is a Default Interface Method\". The question \
        is about the condition of verification, that \"a boxed thisType must be a subclass of the class \
        which method belongs to\", which cannot be stated of a type with no boxed form. Author 2 raised \
        this, and makes every such use invalid. Author 1's draft has no condition."
      workingChoice := "On the first question: thisType is a reference type, a value type or a generic \
        parameter. The use of any other type is not defined, and is invalid: convention C-2 is applied \
        to these types only. Which types count as reference types is finding F-036. On the second: a \
        typed reference is unverifiable. This rests on the condition of verification, which is not met, \
        and on ruling R-002, and on no convention. Another byref-like type is not rejected: what the \
        augments document describes is an exception when the program runs."
      convention := some .C2
      alternatives :=
        [ { reading := "A typed reference is accepted for a method that is declared on the typed \
              reference type itself. Nothing is boxed then, and the type itself is compared with the \
              class that the method belongs to: the two are the same. The reading goes no further. A \
              method of an interface or of System.Object that the type implements would need the \
              boxed form to be compared, and there is none."
            effect := .acceptsMore }
        , { reading := "The use of a typed reference is not defined either, and is invalid. This is \
              author 2's verdict, and was the working choice when these rules were first reconciled."
            effect := .verdictOnly }
        , { reading := "A byref-like type is rejected where the exception is possible."
            effect := .rejectsMore } ] }
  | .beginInvoke =>
    { number := 284
      kind := .ambiguous
      about :=
        [ std .II [14, 6, 3, 1] "paragraph 1, sentence 1 (\"An asynchronous call to a delegate shall begin by making a virtual call to the BeginInvoke method.\")"
        , std .II [15, 2] "the paragraph beginning \"Virtual methods are associated\""
        , std .III [3, 19] "Description, special case 3" ]
      summary := "May call name the BeginInvoke method of a delegate? The sentence asks for \"a \
        virtual call\", and §II.15.2 calls so a call \"invoked via the callvirt instruction\". \
        §III.3.19 allows either instruction for Invoke, and does not name BeginInvoke. Author 2 \
        raised this. Author 1's draft leaves delegates out."
      workingChoice := "No. It is called with callvirt, and a call is invalid."
      alternatives :=
        [ { reading := "The method is virtual, and any call of it is a virtual call. The ordinary \
              conditions of call hold."
            effect := .acceptsMore } ] }
  | .endInvoke =>
    { number := 285
      kind := .ambiguous
      about :=
        [ std .II [14, 6, 3, 2] "whole section"
        , std .III [1, 8, 1, 1] "the paragraph on data values" ]
      summary := "EndInvoke takes what BeginInvoke returned, and the same addresses. Is a call with \
        others, of the right types, correct? Author 2 raised this. Author 1's draft leaves delegates \
        out."
      workingChoice := "It is for the method to answer for when it runs. Only the types are compared."
      alternatives :=
        [ { reading := "It is a condition on the call, and one with values from elsewhere is \
              invalid."
            effect := .rejectsMore } ] }
  | .genericConstraints =>
    { number := 286
      kind := .ambiguous
      about :=
        [ std .II [9, 9] "the last note (\"When a method is invoked, it’s the constraints associated with the metadata token in the call or callvirt instruction that are enforced.\")"
        , std .III [1, 8, 1, 1] "the sentence \"The VES ensures that both special constraints and type constraints are satisfied.\""
        , .augment "Static Interface Methods" "II.9.11, Constraints on Generic Parameters" .II [9, 11] ]
      summary := "A method token may instantiate a generic method, or a method of a generic type, with \
        arguments that do not meet the constraints declared. Is that a condition on the call? Author 2 \
        raised this and has a clause. Author 1's draft does not mention it."
      workingChoice := "It is a condition on what the token names, as the well-formedness of its \
        signature is. The rule takes the method that the token names as input, and does not test it."
      alternatives :=
        [ { reading := "Author 2's: a call whose instantiation does not meet its constraints is \
              invalid, and whether it does is an input of the rule."
            effect := .rejectsMore }
        , { reading := "It is a condition of verification, and such a call is unverifiable."
            effect := .rejectsMore } ] }
  | .access =>
    { number := 287
      kind := .ambiguous
      about :=
        [ std .I [8, 5, 3] "whole section"
        , std .I [8, 5, 3, 2] "the item on family access"
        , familyAmended
        , std .I [8, 5, 3, 4] "sentence 5"
        , std .III [3, 19] "Verifiability, item (d), and Exceptions"
        , std .III [4, 2] "Verifiability, item (d)" ]
      summary := "Is \"the method is accessible from the call site\" a condition on visibility and \
        accessibility alone, or also on the permissions of the caller? And is a call that breaks it \
        invalid? For family access §I.8.5.3.2 has \"an additional requirement\" for verifiable code, \
        \"that can require a runtime check: the reference shall be made through an item whose exact \
        type supports the exact type of the referent\". Author 2 raised this. Author 1's draft answers alike, without a finding."
      workingChoice := "On visibility and accessibility alone, which can be read from the metadata. \
        §I.8.5.3.2 gives family access to \"referents that support the same type (i.e., an exact type \
        and all of the types that inherit from it)\". So the type that declares the member has it, and \
        so has a type that inherits from that type. The augments document adds the types that \
        \"implement it as an interface (either explicitly or implicitly)\". A nested type has more: \
        its methods \"have access to all members of its enclosing type, as well as family access to \
        members of the type from which it inherits\" (§I.8.5.3.4). The augments document gives an \
        example in which a type nested in a class that implements an interface \"can access protected \
        members\" of the interface, and the nested type does not itself implement it. A call \
        that breaks the condition is unverifiable, as its place in the two lists says. The additional \
        requirement on the item is not part of the input, and no clause states it. It needs the \
        type that the calling method belongs to, and no judgment of the library states it."
      alternatives :=
        [ { reading := "The security demands of §I.8.5.3 are part of it, and a call is verifiable only \
              if the caller is known to have the permissions."
            effect := .rejectsMore }
        , { reading := "A call of a method that is not accessible is invalid."
            effect := .verdictOnly } ] }
  | .explicitThis =>
    { number := 288
      kind := .conflict
      about :=
        [ std .I [8, 6, 1, 5] "the item on the type of the this pointer, sub-item 1"
        , std .II [15, 2] "the paragraph beginning \"Instance methods are associated\", item 3"
        , std .II [22, 26] "the informative list, items 31 and 32"
        , std .III [3, 19] "Description, special case 1" ]
      summary := "May the method that a token names have an explicit this? The sections on signatures \
        and on call provide for it. The informative list of §II.22.26 says of the bit that it \"can be \
        set only in signatures for function pointers\", and that \"if EXPLICITTHIS is set, then the \
        code is not verifiable\". Author 2 raised this. Author 1's draft answers alike, without a \
        finding."
      workingChoice := "Yes, and the first parameter of the signature is then the type of this. The \
        list is informative."
      alternatives :=
        [ { reading := "The list governs, and a call of a method so declared is invalid."
            effect := .rejectsMore }
        , { reading := "The method may be declared so, and the call is not verifiable."
            effect := .rejectsMore } ] }
  | .globalMethod =>
    { number := 289
      kind := .ambiguous
      about :=
        [ std .III [3, 19] "Verifiability, the sentence \"If the target method is global (defined outside of any type), then the method shall be static.\""
        , std .II [15, 2] "the paragraph beginning \"Instance methods are associated\", sentence 2" ]
      summary := "Is a call of an instance method that belongs to no type invalid, or only \
        unverifiable? The sentence stands in the Verifiability paragraph of call. Both authors raised \
        this and answered alike."
      workingChoice := "Invalid: the sentence says \"shall\", and §II.15.2 says that instance methods \
        shall not be defined outside of a type. For callvirt, whose section does not have the \
        sentence, §II.15.2 is enough."
      alternatives :=
        [ { reading := "It is a condition of verification, as its place says, and the call is \
              unverifiable."
            effect := .verdictOnly } ] }
  | .constructorAgain =>
    { number := 290
      kind := .silent
      about :=
        [ std .III [3, 19] "Verifiability, the paragraph beginning \"The call instruction can also be used\""
        , std .II [10, 5, 1] "paragraph 1" ]
      summary := "May call name a constructor where the this pointer is an object that is already \
        initialized? Author 2 raised this. Author 1's draft answers alike, without a finding. The \
        two authors of the judgment method-marks answered differently: author 2's draft states no \
        condition, and author 1's allows a call of a constructor of the base class or of the own \
        class only while this is uninitialized, and on a this pointer that is the result of \
        ldarg.0 on every path."
      workingChoice := "Yes. The standard states no condition against it, and the ordinary conditions \
        hold."
      alternatives :=
        [ { reading := "A constructor of a class is called only by newobj and in a chain of \
              constructors. Any other call of one is unverifiable. Author 1's draft of the \
              judgment method-marks reads it so. Its condition gets easier to meet as paths meet: \
              where two paths meet, this is uninitialized if it is on either. So the order in \
              which a method is followed can decide. In `ldarg.1; brfalse Q; ldarg.0; call \
              B::.ctor; br L; Q: nop; L: ldarg.0; call B::.ctor; ret`, the second call is refused \
              if it is visited before what the path through Q brings has reached it, and allowed \
              if it is visited after (finding F-328)."
            effect := .rejectsMore } ] }

instance : Findings FindingId where
  info := FindingId.info
  all :=
    [ .argumentTypes, .badToken, .subclass, .abstractCall, .unboxedValueType, .virtualAncestor
    , .byrefReturn, .pointerTo, .notAPointer, .thisSignature, .argument0, .controlledThis
    , .interfaceCall, .byrefLike, .tailThis, .framePointers, .tailFault, .tailCrossReference
    , .tailFallsThrough, .voidResult, .uninitThis, .callvirtStatic, .callvirtConstructor
    , .constrainedCall, .constrainedDomain, .beginInvoke, .endInvoke, .genericConstraints, .access
    , .explicitThis, .globalMethod, .constructorAgain ]

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

/-- A finding that a clause of `call` or `callvirt` may cite. -/
inductive Cited where
  /-- A finding of this module. -/
  | own (f : FindingId)
  /-- A finding that the rules on objects may cite. -/
  | objects (f : Objects.Cited)
  deriving DecidableEq, Repr

instance : Findings Cited where
  info
    | .own f => Findings.info f
    | .objects f => Findings.info f
  all :=
    (Findings.all (F := FindingId)).map .own ++ (Findings.all (F := Objects.Cited)).map .objects

/-- The findings that a test of verifier-assignable-to depends on. -/
def relationFindings : List Cited := Objects.relationFindings.map .objects

/-! ## The input -/

/-- What the rules read of the method that the token names. All of it is input. -/
structure Callee where
  /-- The type that the method reference names as its class; none for a method outside any type. -/
  owner : Option Ty
  /-- The method takes a `this` pointer: it is an instance method, virtual or not. -/
  takesThis : Bool
  /-- The type of `this` that the signature gives, if its calling convention is `instance explicit`. -/
  explicitThis : Option Ty := none
  /-- The types of the parameters, in order, without `this`. For a call with a variable argument list
  they include those that the call site gives. -/
  params : List Ty
  /-- The return type; `void` for none. -/
  ret : Ty
  isVirtual : Bool := false
  isFinal : Bool := false
  isAbstract : Bool := false
  /-- Its visibility and accessibility allow a use from the site of the instruction (§I.8.5.3). For family
  access the additional requirement of §I.8.5.3.2 on the item it is called through is not included. -/
  accessible : Bool := true
  /-- The return type is a byref-like type other than the typed reference, or a generic parameter that
  allows byref-like types. -/
  returnsByrefLike : Bool := false
  /-- The type of some parameter is such a type. -/
  takesByrefLike : Bool := false
  /-- It is the `Address` method of an array type (§II.14.2). -/
  isArrayAddress : Bool := false
  /-- It is the `BeginInvoke` method of a delegate type (§II.14.6.3.1). -/
  isBeginInvoke : Bool := false
  /-- It is an instance constructor of the class of the calling method, or of its base class. -/
  isChainConstructor : Bool := false
  deriving DecidableEq

/-- What the rules read of the method that holds the instruction, and of the instructions around it.
All of it is input. -/
structure Caller (Tok : Type) where
  /-- The exception table of the method. -/
  table : Exceptions.Table Tok
  /-- The address of the instruction, which is that of its first prefix (§III.1.7.1). -/
  address : Nat
  /-- The declared return type of the method; `void` for none. -/
  returns : Ty
  /-- The instruction that follows is `ret`. -/
  nextIsRet : Bool
  /-- The `this` pointer on the stack is the result of `ldarg.s 0`, `ldarg 0` or `ldarg.0`. -/
  thisIsArgument0 : Bool
  /-- The body contains `starg.s 0`, `starg 0`, `ldarga.s 0` or `ldarga 0`. -/
  writesArgument0 : Bool

/-! ## The type of `this` -/

/-- `ThisSig m t`: `t` is the type of `this` in the signature of the method named (finding F-268). It is
the type that an explicit signature gives; for a method reference that names a value type as its class,
a managed pointer to that; and otherwise the class. -/
inductive ThisSig (m : Callee) : Ty → Prop where
  | explicit {t : Ty} : m.takesThis = true → m.explicitThis = some t → ThisSig m t
  | value {t : Ty} : m.takesThis = true → m.explicitThis = none → m.owner = some t → ValueType t →
      ThisSig m (.byref t)
  | other {t : Ty} : m.takesThis = true → m.explicitThis = none → m.owner = some t → ¬ ValueType t →
      ThisSig m t

/-- The executable form of `ThisSig`. -/
def thisSig (m : Callee) : Option Ty :=
  if m.takesThis then
    match m.explicitThis with
    | some t => some t
    | none => m.owner.map fun t => if valueType t then .byref t else t
  else none

theorem thisSig_iff (m : Callee) (t : Ty) : ThisSig m t ↔ thisSig m = some t := by
  constructor
  · intro h
    cases h with
    | explicit a b => simp [thisSig, a, b]
    | value a b c v => simp [thisSig, a, b, c, (valueType_iff _).1 v]
    | other a b c v =>
      rw [valueType_iff] at v
      simp [thisSig, a, b, c, v]
  · intro h
    unfold thisSig at h
    split at h
    · rename_i a
      cases b : m.explicitThis with
      | some u => simp only [b, Option.some.injEq] at h; subst h; exact .explicit a b
      | none =>
        cases c : m.owner with
        | none => simp [b, c] at h
        | some u =>
          simp only [b, c, Option.map_some, Option.some.injEq] at h
          by_cases v : valueType u = true
          · simp only [v, ite_true] at h; subst h; exact .value a b c ((valueType_iff u).2 v)
          · simp only [v, Bool.false_eq_true, ite_false] at h; subst h
            exact .other a b c fun w => v ((valueType_iff u).1 w)
    · cases h

/-! ## The values taken from the stack -/

/-- What a call takes from the stack: `this`, if the method takes one, and the arguments in the order
they were pushed; and what it leaves beneath them. -/
structure Popped where
  this : Option Ty
  args : List Ty
  rest : List Ty
  deriving DecidableEq

/-- The values taken, in the order they were pushed. -/
def Popped.taken (q : Popped) : List Ty := q.this.toList ++ q.args

/-- `Pops m stack q`: a call of `m` takes `q` from the stack: "The this pointer (always required for
callvirt) shall be pushed first" (§III.4.2), and the arguments after it "in left-to-right order". -/
def Pops (m : Callee) (stack : List Ty) (q : Popped) : Prop :=
  stack = q.taken.reverse ++ q.rest ∧ q.this.isSome = m.takesThis ∧ q.args.length = m.params.length

/-- The executable form of `Pops`. -/
def pop (m : Callee) (stack : List Ty) : Option Popped :=
  if m.takesThis then
    (popCall m.params.length stack).map fun (this, args, rest) => ⟨some this, args, rest⟩
  else (popN m.params.length stack).map fun (args, rest) => ⟨none, args, rest⟩

theorem pop_iff (m : Callee) (stack : List Ty) (q : Popped) :
    Pops m stack q ↔ pop m stack = some q := by
  obtain ⟨this, args, rest⟩ := q
  unfold pop Pops Popped.taken
  cases h : m.takesThis
  · simp only [Bool.false_eq_true, ite_false, Option.map_eq_some_iff, Prod.exists, popN_iff, PopsN]
    constructor
    · rintro ⟨rfl, h1, h2⟩
      cases this with
      | some => cases h1
      | none => exact ⟨args, rest, ⟨h2, rfl⟩, rfl⟩
    · rintro ⟨a, r, ⟨h1, h2⟩, e⟩
      cases e
      exact ⟨h2, rfl, h1⟩
  · simp only [ite_true, Option.map_eq_some_iff, Prod.exists, popCall_iff, PopsCall, PopsN]
    constructor
    · rintro ⟨rfl, h1, h2⟩
      cases this with
      | none => cases h1
      | some t => exact ⟨t, args, rest, ⟨by simp [h2], rfl⟩, rfl⟩
    · rintro ⟨t, a, r, ⟨h1, h2⟩, e⟩
      cases e
      exact ⟨h2, rfl, by simpa using h1⟩

/-- The arguments that a call of `m` takes from a stack, if it holds enough. -/
def taken (m : Callee) (stack : List Ty) : List Ty := (stack.take m.params.length).reverse

/-- The `this` that a call of `m` takes from a stack, if it holds enough. -/
def receiver (m : Callee) (stack : List Ty) : Option Ty :=
  if m.takesThis then stack[m.params.length]? else none

theorem popped_split (q : Popped) :
    q.taken.reverse ++ q.rest = q.args.reverse ++ (q.this.toList.reverse ++ q.rest) := by
  simp [Popped.taken]

theorem pop_args {m : Callee} {stack : List Ty} {q : Popped} (h : q ∈ pop m stack) :
    taken m stack = q.args := by
  obtain ⟨e, _, n⟩ := (pop_iff m stack q).2 h
  rw [taken, e, popped_split, List.take_left' (by rw [List.length_reverse, n]), List.reverse_reverse]

theorem pop_this {m : Callee} {stack : List Ty} {q : Popped} (h : q ∈ pop m stack) :
    receiver m stack = q.this := by
  obtain ⟨e, t, n⟩ := (pop_iff m stack q).2 h
  rw [receiver, ← t, e, popped_split,
    List.getElem?_append_right (by rw [List.length_reverse, n]; exact Nat.le_refl _),
    List.length_reverse, n, Nat.sub_self]
  cases q.this <;> rfl

/-! ## Conditions on `this` and on the arguments -/

/-- A controlled-mutability managed pointer as `this` is judged as the ordinary managed pointer to the
same type (finding F-270). -/
def seen : Ty → Ty
  | .controlled v => .byref v
  | t => t

/-- `this` is correct for the type that the signature gives (findings F-001 and F-270). For an argument
the condition is `Newobj.ArgumentCorrect`: verifier-assignable-to, or a native int for a managed
pointer. -/
def ThisCorrect (p : Program) (rd : Reading) (a t : Ty) : Prop :=
  Newobj.ArgumentCorrect p rd (seen a) t

/-- `v` is a managed pointer of either sort, or a typed reference, which holds one. -/
def Pointer (v : Ty) : Prop := (∃ t, v = .byref t) ∨ (∃ t, v = .controlled t) ∨ v = .typedref

/-- The executable form of `Pointer`. -/
def pointer : Ty → Bool
  | .byref _ | .controlled _ | .typedref => true
  | _ => false

theorem pointer_iff (v : Ty) : Pointer v ↔ pointer v = true := by
  cases v <;> simp [Pointer, pointer]

/-! ## The value pushed -/

/-- `Pushed rd readonly r u`: a call of a method that returns `r` pushes `u`, or nothing. "If the call
returns a value then verification also tracks that the type of the value returned as the intermediate
type of the called method’s return type" (§III.3.19). After `readonly.`, "The verifier treats the result
of the address-of operation as a controlled-mutability managed pointer" (§III.2.3). -/
inductive Pushed (rd : Reading) : Bool → Ty → Option Ty → Prop where
  | nothing {b : Bool} : Pushed rd b .void none
  | controlled {v : Ty} : Pushed rd true (.byref v) (some (intermediateIn rd (.controlled v)))
  | value {b : Bool} {r : Ty} : r ≠ .void → (b = true → ∀ v, r ≠ .byref v) →
      Pushed rd b r (some (intermediateIn rd r))

/-- The executable form of `Pushed`. -/
def pushed (rd : Reading) (readonly : Bool) (r : Ty) : Option Ty :=
  match r, readonly with
  | .void, _ => none
  | .byref v, true => some (intermediateIn rd (.controlled v))
  | r, _ => some (intermediateIn rd r)

theorem pushed_iff (rd : Reading) (readonly : Bool) (r : Ty) (u : Option Ty) :
    Pushed rd readonly r u ↔ u = pushed rd readonly r := by
  constructor
  · intro h
    cases h with
    | nothing => rfl
    | controlled => rfl
    | value a b =>
      cases readonly <;> cases r <;>
        first
          | rfl
          | exact absurd rfl a
          | exact absurd rfl (b rfl _)
  · rintro rfl
    unfold pushed
    split
    · exact .nothing
    · exact .controlled
    · rename_i a b
      exact .value a fun e v h => b v h e

/-- The successor of a call that takes `q` from the stack and pushes `u`. -/
def after (s : State Ty) (q : Popped) (u : Option Ty) : Succ Ty :=
  .fallThrough (s.withStack (u.toList ++ q.rest))

/-! ## Clauses -/

inductive Clause where
  | tailRet | tailOutside | tailElse | delegates
  | method | global | accessible | address | byrefReturn | tailResult
  | stack | initialized | thisCorrect | thisVerifiable | correct | verifiable | tailStack
  | tailPointers | result
  deriving DecidableEq, Repr

private def call (para : String) : Source Cited := .text (std .III [3, 19] para)
private def callvirt (para : String) : Source Cited := .text (std .III [4, 2] para)

/-- The sources of the type of `this`. -/
def thisSources : List (Source Cited) :=
  [ .text (std .I [8, 6, 1, 5] "the item on the type of the this pointer")
  , .text (std .II [13, 3] "paragraphs 1 and 2, and Table II.2")
  , .text (std .I [12, 1, 6, 2, 4] "paragraph 1, and the first item after it, informative")
  , .text (std .I [12, 4, 1, 4] "item 1")
  , .finding (.own .thisSignature)
  , .finding (.own .controlledThis) ]

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .tailRet =>
    { kind := requires invalid
      text := "after tail., the instruction that follows is ret"
      sources :=
        [ .text (std .III [2, 4] "Description, paragraph 2, sentence 2 (\"The instruction following the call instruction shall be a ret.\")")
        , .text (std .III [2, 4] "Correctness, sentence 1 (\"Correct CIL obeys the control transfer constraints listed above.\")") ]
      leftOut := some "That no branch goes to the call, between the prefix and the instruction, is a \
        condition on the branches of the method (§III.1.7.2)." }
  | .tailOutside =>
    { kind := requires invalid
      text := "after tail., the instruction is within no protected block, filter or handler"
      sources :=
        [ .text (std .III [2, 4] "Description, the sentence \"The tail. call (or calli or callvirt) instruction cannot be used to transfer control out of a try, filter, catch, or finally block.\"")
        , .text (std .I [12, 4, 2, 8, 2, 3] "the second note (\"tail calls are not allowed from within protected blocks, filters, or handlers\")")
        , .text (std .III [2, 4] "Correctness, sentence 1")
        , .finding (.own .tailFault) ] }
  | .tailElse =>
    { kind := allows
      text := "after tail., nothing is asked beyond the conditions of §III.2.4"
      sources :=
        [ call "Verifiability, the paragraph beginning \"The call instruction can also be used\" (\"A call annotated by tail. is also a special case.\")"
        , callvirt "Verifiability, last sentence (\"A callvirt annotated by tail. has additional considerations – see §III.1.8.\")"
        , .finding (.own .tailCrossReference) ] }
  | .delegates =>
    { kind := allows
      text := "the Invoke method of a delegate is called as any other method, and which values are \
        passed to its EndInvoke method is not asked"
      sources :=
        [ call "Description, special case 3 (\"Note that a delegate’s Invoke method can be called with either the call or callvirt instruction.\")"
        , .text (std .II [14, 6, 3, 2] "whole section")
        , .finding (.own .endInvoke) ]
      leftOut := some "That EndInvoke is given what BeginInvoke returned depends on the values when \
        the program runs." }
  | .method =>
    { kind := requires invalid
      text := "method is a methodref, methoddef or methodspec token that names a method, and what it \
        says of the call site matches the definition of the method"
      sources :=
        [ call "Description, paragraph 1, and Verifiability, item (a) (\"method refers to a valid methodref, methoddef, or methodspec token\")"
        , callvirt "Description, the paragraph beginning \"method is a metadata token\", and Correctness, sentence 1"
        , .text (std .III [1, 9] "paragraph 1")
        , .text (std .II [15, 1, 3] "paragraph 1")
        , .text (std .II [15, 4, 5] "the sentence \"At each call site, a method reference shall be used to describe the types of the fixed and variable arguments that are passed.\"")
        , .finding (.own .badToken)
        , .finding (.own .explicitThis)
        , .finding (.own .genericConstraints) ]
      leftOut := some "What the token names is input. That its signature, its calling convention and \
        its variable arguments match the definition is part of what it is for the token to name the \
        method, and has no test of its own. Nor has the condition that an instantiation meets the \
        constraints on the generic parameters. Finding a method of an object when the program runs \
        is left out." }
  | .global =>
    { kind := requires invalid
      text := "a method that belongs to no type takes no this pointer"
      sources :=
        [ call "Verifiability, the sentence \"If the target method is global (defined outside of any type), then the method shall be static.\""
        , .text (std .II [15, 2] "the paragraph beginning \"Instance methods are associated\", sentence 2 (\"instance methods shall only be defined in classes or value types, but not in interfaces or outside of a type (i.e., globally)\")")
        , .finding (.own .globalMethod) ] }
  | .accessible =>
    { kind := requires unverifiable
      text := "the method is accessible from the call site"
      sources :=
        [ call "Verifiability, item (d)"
        , callvirt "Verifiability, item (d)"
        , .text (std .I [8, 5, 3] "whole section")
        , .text (std .I [8, 5, 3, 2] "the item on family access")
        , .text familyAmended
        , .finding (.own .access) ]
      leftOut := some "Whether visibility and accessibility allow the call is input. For family access \
        §I.8.5.3.2 asks more of verifiable code: \"the reference shall be made through an item whose \
        exact type supports the exact type of the referent\". That is not part of the input, and \
        is not tested. No judgment of the library states it." }
  | .address =>
    { kind := requires invalid
      text := "after readonly., the method is the Address method of an array type"
      sources :=
        [ .text (std .III [2, 3] "Description, sentence 1 (\"This prefix can only appear only immediately preceding the ldelema instruction and calls to the special Address method on arrays.\")")
        , .text (std .II [14, 2] "the item on the Address method") ] }
  | .byrefReturn =>
    { kind := requires unverifiable
      text := "the method does not return a managed pointer, a typed reference or a value of another \
        byref-like type; a generic parameter that allows byref-like types counts as one"
      sources :=
        [ .text (std .III [1, 8, 1, 2, 1] "paragraph after the table, sentence 1 (\"A method can be defined as returning a managed pointer, but calls upon such methods are not verifiable.\")")
        , .text (std .I [8, 2, 1, 1] "paragraph 1, last sentence, and the paragraph on the typed reference")
        , .text byrefLikeAmended
        , .finding (.own .byrefReturn)
        , .finding (.own .byrefLike) ]
      leftOut := some "Whether the type is a byref-like type other than the typed reference is input." }
  | .tailResult =>
    { kind := requires invalid
      text := "after tail., the return type of the method is assignable-to the return type of the \
        method that holds the call; void is assignable-to void only"
      sources :=
        [ .text (std .III [2, 4] "Correctness, last sentence (\"The return type of the method being called shall be assignable-to (§I.8.7.3)the return type of the current method.\")")
        , .text (std .I [8, 7, 3] "rules 1-5")
        , .finding (.own .voidResult) ]
        ++ assignFindings.map fun f => .finding (.objects f) }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds the this pointer, if the method takes one, and above it one item for \
        each parameter"
      sources :=
        [ call "Stack Transition, and Correctness, sentence 1"
        , call "Description, the paragraph beginning \"The arguments are placed on the stack in left-to-right order.\", and special case 1"
        , callvirt "Stack Transition, and Correctness, sentence 1"
        , .text (std .III [2, 1] "Stack Transition")
        , .text constrainedAmended
        , .text LoadsStores.diagram
        , .text LoadsStores.stackHolds ] }
  | .initialized =>
    { kind := requires unverifiable
      text := "no argument is an uninitialized this"
      sources := [ .text LoadsStores.uninitThis, .finding (.own .uninitThis) ]
      leftOut := some Numeric.marksLeftOut }
  | .thisCorrect =>
    { kind := requires invalid
      text := "without constrained., the this pointer is verifier-assignable-to the type that the \
        signature gives for it, or is a native int and that type is a managed pointer; a \
        controlled-mutability managed pointer counts as an ordinary one"
      sources :=
        [ call "Correctness, sentences 1 and 2"
        , callvirt "Correctness, sentences 1 and 2"
        , .text (std .III [1, 8, 1, 2, 2] "paragraph 2, item 1")
        , .text (std .III [1, 8, 1, 2, 1] "paragraph 3 (\"a value of null type is also permitted\")")
        , .finding (.own .argumentTypes) ]
        ++ thisSources ++ nativeSources.map (Source.map Cited.objects) ++ relationFindings.map .finding }
  | .thisVerifiable =>
    { kind := requires unverifiable
      text := "without constrained., the this pointer is verifier-assignable-to the type that the \
        signature gives for it; a controlled-mutability managed pointer counts as an ordinary one"
      sources :=
        [ call "Verifiability, item (b) (\"its verification type is verifier-assignable-to (§III.1.8.1.2.3) the this signature of the method’s signature\")"
        , callvirt "Verifiability, item (b)"
        , .text (std .III [1, 8, 1, 2, 2] "paragraph 2, item 1")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9") ]
        ++ thisSources ++ relationFindings.map .finding }
  | .correct =>
    { kind := requires invalid
      text := "each argument is verifier-assignable-to its parameter, or is a native int and the \
        parameter is a managed pointer"
      sources :=
        [ call "Correctness, sentences 1 and 2"
        , callvirt "Correctness, sentences 1 and 2 (\"Correct CIL also allows a native int to be passed as a byref (&)\")"
        , callvirt "Description, the paragraph beginning \"The arguments are passed as though by implicit starg (§III.3.61) instructions\""
        , .text (std .III [1, 6] "paragraph 2")
        , .text (std .III [1, 1, 5, 1] "the item \"Unverified code can pass an unmanaged pointer to a method that expects a managed pointer.\"")
        , .text LoadsStores.controlledUses
        , .finding (.own .argumentTypes) ]
        ++ nativeSources.map (Source.map Cited.objects) ++ relationFindings.map .finding }
  | .verifiable =>
    { kind := requires unverifiable
      text := "each argument is verifier-assignable-to its parameter"
      sources :=
        [ call "Verifiability, item (c)"
        , callvirt "Verifiability, item (c)"
        , .text (std .III [1, 6] "paragraph 2")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9") ]
        ++ relationFindings.map .finding }
  | .tailStack =>
    { kind := requires invalid
      text := "after tail., nothing is on the stack beneath the values that the call takes"
      sources :=
        [ .text (std .III [2, 4] "Description, paragraph 2, sentence 1 (\"The evaluation stack shall be empty except for the arguments being transferred by the following call.\")")
        , .text (std .III [2, 4] "Correctness, sentence 1") ] }
  | .tailPointers =>
    { kind := requires unverifiable
      text := "after tail., no value that the call takes, the this pointer included, is a managed \
        pointer, a typed reference or a value of another byref-like type"
      sources :=
        [ .text (std .III [2, 4] "Verifiability (\"Verification requires that no managed pointers are passed to the method being called, since it does not track pointers into the current frame.\")")
        , .text (std .I [12, 4, 1, 5, 3] "the paragraph beginning \"Like a regular byref parameter\"")
        , .text (std .III [2, 4] "Correctness, sentence 2 (\"In addition, no managed pointers can be passed to the method being called if they point into the stack frame that is about to be removed.\")")
        , .text byrefLikeAmended
        , .finding (.own .tailThis)
        , .finding (.own .byrefLike)
        , .finding (.own .framePointers) ]
      leftOut := some "To pass a pointer into the frame that is removed is not correct (Correctness, \
        sentence 2). Where a pointer points is not in the state, so that such a call is reported as \
        unverifiable, and not as invalid. Whether a type is a byref-like type other than the typed \
        reference is input." }
  | .result =>
    { kind := defines
      text := "the this pointer and the arguments are popped, and control falls through; unless the \
        method returns void, the intermediate type of its return type is pushed, and after readonly. \
        a managed pointer is pushed as a controlled-mutability one"
      sources :=
        [ call "Stack Transition, and Verifiability, the sentence after the list (\"If the call returns a value then verification also tracks that the type of the value returned as the intermediate type of the called method’s return type.\")"
        , callvirt "Stack Transition, and Verifiability, the sentence after the list"
        , .text (std .III [2, 3] "Description, item 2 (\"The verifier treats the result of the address-of operation as a controlled-mutability managed pointer (§III.1.8.1.2.2).\")")
        , .text LoadsStores.fallsThrough
        , .finding (.own .tailFallsThrough)
        , .finding (.objects (.types .controlledPointers)) ]
        ++ pushedFindings.map fun f => .finding (.objects f)
      leftOut := some "What a constructor that is called does to the mark of an uninitialized this. \
        How the element of a controlled-mutability managed pointer is reduced is finding F-032 of the \
        shared definitions: under its working choice it is not." }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .tailRet, .tailOutside, .tailElse, .delegates, .method, .global, .accessible, .address
    , .byrefReturn, .tailResult, .stack, .initialized, .thisCorrect, .thisVerifiable, .correct
    , .verifiable, .tailStack, .tailPointers, .result ]

/-! ## The decisions -/

/-- The decisions that the shared lines need, for the method found: assignable-to for the return types,
if `tail.` is there; verifier-assignable-to for `this`, unless `constrained.` is there, whatever its
operand names, and for each argument. -/
structure Decisions (p : Program) (rd : Reading) (pre : Prefixed) (m : Callee) (returns : Ty)
    (stack : List Ty) where
  result : pre.tail = true → Decidable (Holds p rd (.assign m.ret returns))
  this : pre.constrained = none →
    Decides p rd (verifies rd) ((receiver m stack).map seen) (thisSig m)
  arguments : Newobj.EachDecision (VerifierIn p rd) (taken m stack) m.params

/-- A condition on `this`, decided from verifier-assignable-to. -/
@[instance_reducible] def decideThis {p : Program} {rd : Reading} {a sig : Option Ty}
    {R : Ty → Ty → Prop} (d : Decides p rd (verifies rd) (a.map seen) sig)
    (r : ∀ x t, Decidable (VerifierIn p rd (seen x) t) → Decidable (R x t)) :
    Decidable (∀ x ∈ a, ∀ t ∈ sig, R x t) :=
  onFound a fun ⟨x, hx⟩ => onFound sig fun ⟨t, ht⟩ => r x t (d ⟨seen x, mapped hx⟩ ⟨t, ht⟩)

/-! ## The lines that state these clauses

A family places these lines in its rule, naming each clause with its own name for it through `emb`. -/

section
variable {D σ Tok : Type}

/-- The shape of `beforeLines`. -/
def beforeShape (emb : Clause → D) (rest : Shape D) : Shape D :=
  .test (emb .tailRet) <|
  .test (emb .tailOutside) <|
  .note (emb .tailElse) <|
  .note (emb .delegates) <|
  rest

/-- The lines that read neither the method named nor the stack. -/
def beforeLines (emb : Clause → D) (pre : Prefixed) (c : Caller Tok) {rest : Shape D}
    (next : Rule D σ rest) : Rule D σ (beforeShape emb rest) :=
  .test (emb .tailRet) (pre.tail = true → c.nextIsRet = true) <|
  .test (emb .tailOutside)
    (pre.tail = true → Exceptions.tailCallSource c.table c.address = true) <|
  .note (emb .tailElse) <|
  .note (emb .delegates) <|
  next

/-- The shape of `methodLines`. -/
def methodShape (emb : Clause → D) (rest : Shape D) : Shape D :=
  .bind (emb .method) <|
  .test (emb .global) <|
  .test (emb .accessible) <|
  .test (emb .address) <|
  .test (emb .byrefReturn) <|
  .test (emb .tailResult) <|
  rest

/-- The lines on the method named. The lines below may use it. -/
def methodLines (emb : Clause → D) (p : Program) (rd : Reading) (pre : Prefixed)
    (callee : Option Callee) (returns : Ty)
    (d : ∀ m : {m // m ∈ callee}, pre.tail = true → Decidable (Holds p rd (.assign m.val.ret returns)))
    {rest : Shape D} (next : {m // m ∈ callee} → Rule D σ rest) : Rule D σ (methodShape emb rest) :=
  .bind (emb .method) callee.attach fun m =>
  letI : ∀ _ : pre.tail = true, Decidable (Holds p rd (.assign m.val.ret returns)) := d m
  .test (emb .global) (m.val.owner = none → m.val.takesThis = false) <|
  .test (emb .accessible) (m.val.accessible = true) <|
  .test (emb .address) (pre.readonly = true → m.val.isArrayAddress = true) <|
  .test (emb .byrefReturn) (Ret.holdsAddress m.val.ret m.val.returnsByrefLike = false) <|
  .test (emb .tailResult) (pre.tail = true → Holds p rd (.assign m.val.ret returns)) <|
  next m

/-- The shape of `stackLines`. -/
def stackShape (emb : Clause → D) (rest : Shape D) : Shape D :=
  .bind (emb .stack) <|
  .test (emb .initialized) <|
  .test (emb .thisCorrect) <|
  .test (emb .thisVerifiable) <|
  .test (emb .correct) <|
  .test (emb .verifiable) <|
  .test (emb .tailStack) <|
  .test (emb .tailPointers) <|
  rest

/-- The lines on the values that a call of `m` takes from the stack. The lines below may use them.
`argumentIsUninitThis`: some argument is an uninitialized `this`. -/
def stackLines (emb : Clause → D) (p : Program) (rd : Reading) (pre : Prefixed) (m : Callee)
    (stack : List Ty) (argumentIsUninitThis : Bool) {returns : Ty}
    (d : Decisions p rd pre m returns stack) {rest : Shape D} (next : Popped → Rule D σ rest) :
    Rule D σ (stackShape emb rest) :=
  .bind (emb .stack) (pop m stack).attach fun ⟨q, hq⟩ =>
  letI : ∀ _ : pre.constrained = none,
      Decidable (∀ a ∈ q.this, ∀ t ∈ thisSig m, ThisCorrect p rd a t) := fun h =>
    decideThis (R := ThisCorrect p rd) (a := q.this) (pop_this hq ▸ d.this h) fun _ _ e =>
      @instDecidableOr _ _ e inferInstance
  letI : ∀ _ : pre.constrained = none,
      Decidable (∀ a ∈ q.this, ∀ t ∈ thisSig m, VerifierIn p rd (seen a) t) := fun h =>
    decideThis (R := fun a t => VerifierIn p rd (seen a) t) (a := q.this) (pop_this hq ▸ d.this h)
      fun _ _ e => e
  letI : Decidable (Newobj.Each (Newobj.ArgumentCorrect p rd) q.args m.params) :=
    Newobj.decideEach _ _ (Newobj.eachCorrect _ _ (pop_args hq ▸ d.arguments))
  letI : Decidable (Newobj.Each (VerifierIn p rd) q.args m.params) :=
    Newobj.decideEach _ _ (pop_args hq ▸ d.arguments)
  .test (emb .initialized) (argumentIsUninitThis = false) <|
  .test (emb .thisCorrect)
    (pre.constrained = none → ∀ a ∈ q.this, ∀ t ∈ thisSig m, ThisCorrect p rd a t) <|
  .test (emb .thisVerifiable)
    (pre.constrained = none → ∀ a ∈ q.this, ∀ t ∈ thisSig m, VerifierIn p rd (seen a) t) <|
  .test (emb .correct) (Newobj.Each (Newobj.ArgumentCorrect p rd) q.args m.params) <|
  .test (emb .verifiable) (Newobj.Each (VerifierIn p rd) q.args m.params) <|
  .test (emb .tailStack) (pre.tail = true → q.rest = []) <|
  .test (emb .tailPointers)
    (pre.tail = true → m.takesByrefLike = false ∧ q.taken.all (fun v => !pointer v) = true) <|
  next q

/-- The last line. -/
def resultLine (emb : Clause → D) (rd : Reading) (pre : Prefixed) (m : Callee) (s : State Ty)
    (q : Popped) : Rule D (Succ Ty) (.done (emb .result)) :=
  .done (emb .result) (after s q (pushed rd pre.readonly m.ret))

end

/-! ## What the shared definitions rest on -/

def callsStated : List (Stated FindingId) :=
  [ { declarations :=
        [ "Codicil.Calls.ThisSig", "Codicil.Calls.thisSig", "Codicil.Calls.thisSig_iff" ]
      defines := "the type of this in the signature of the method that a call names"
      cites :=
        [ std .I [8, 6, 1, 5] "the item on the type of the this pointer, and the first note after the list of the uses of a signature"
        , std .I [8, 9, 7] "item 1"
        , std .I [12, 1, 6, 2, 4] "paragraph 1, and the two items after it, informative"
        , std .I [12, 4, 1, 4] "item 1"
        , std .II [13, 3] "paragraphs 1 and 2, Table II.2 and the example"
        , std .II [15, 2] "the paragraph beginning \"Instance methods are associated\", items 1 to 3"
        , std .III [3, 19] "Description, special case 1, and Verifiability, item (b)" ]
      findings := [ .thisSignature, .explicitThis ] }
  , { declarations :=
        [ "Codicil.Calls.Pops", "Codicil.Calls.pop", "Codicil.Calls.pop_iff", "Codicil.Calls.Popped"
        , "Codicil.Calls.Popped.taken", "Codicil.Calls.taken", "Codicil.Calls.receiver"
        , "Codicil.Calls.popped_split", "Codicil.Calls.pop_args", "Codicil.Calls.pop_this" ]
      defines := "the values that a call takes from the stack"
      cites :=
        [ std .III [3, 19] "Stack Transition, and Description, the paragraph beginning \"The arguments are placed on the stack in left-to-right order.\""
        , std .III [4, 2] "Stack Transition, and Description, the paragraph beginning \"The arguments are placed on the stack in left-to-right order.\""
        , std .I [12, 4, 1, 4] "items 1 and 2" ] }
  , { declarations :=
        [ "Codicil.Calls.ThisCorrect", "Codicil.Calls.seen", "Codicil.Calls.Pointer"
        , "Codicil.Calls.pointer", "Codicil.Calls.pointer_iff" ]
      defines := "which this pointer is correct for a signature, and which value holds a managed pointer"
      cites :=
        [ std .III [3, 19] "Correctness"
        , std .III [4, 2] "Correctness"
        , std .III [1, 8, 1, 2, 2] "paragraph 2, item 1"
        , std .I [8, 2, 1, 1] "the paragraph on the typed reference"
        , byrefLikeAmended ]
      findings := [ .argumentTypes, .controlledThis, .byrefLike ] }
  , { declarations :=
        [ "Codicil.Calls.Pushed", "Codicil.Calls.pushed", "Codicil.Calls.pushed_iff"
        , "Codicil.Calls.after" ]
      defines := "what a call leaves on the stack"
      cites :=
        [ std .III [3, 19] "Stack Transition, and Verifiability, the sentence after the list"
        , std .III [4, 2] "Stack Transition, and Verifiability, the sentence after the list"
        , std .III [2, 3] "Description, item 2" ]
      findings := [ .tailFallsThrough ]
      elsewhere := [11, 32, 37] } ]

theorem statedSourced : Stated.allSourced callsStated = true := by decide

end Codicil.Calls
