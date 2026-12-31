import Codicil.Augments
import Codicil.Unowned
import Codicil.Families.Branches
import Codicil.Groups.Calls

/-!
# Findings on control flow and the evaluation stack in a whole method

The places where the texts do not settle what `Codicil/Method/Flow.lean` states. The judgment
was reconciled from the drafts of two authors, each of whom worked from the sources without
seeing the other's draft. Each finding says what each author's draft did where the two differ,
or where only one of them raised the question.

F-305 to F-309 are about the method as a whole, F-310 and F-311 about every instruction,
F-312 to F-320 about an instruction that control reaches, F-321 to F-326 about control arriving
at an instruction, and F-327 and F-328 about how a method is followed.

Questions on this ground that the library already records are not repeated. `Cited` lists the
findings that a clause of the judgment may cite: those of this module; those of the branches,
the numeric instructions, the loads and stores, the types and exception handling, through
`Branches.Cited`; those of the calls; and the two on misprinted references, F-008 and F-014.
-/

namespace Codicil.Method.Flow

open Codicil

/-- A place in the standard. -/
def std (p : Partition) (sect : List Nat) (para : String) : Place := .standard p sect para

/-! ## Places that several findings and clauses cite -/

/-- Restriction 4 of §I.12.4. -/
def restriction4 : Place :=
  std .I [12, 4] "restriction 4 (“Regardless of the control flow that allows execution to arrive \
    there, each slot on the stack shall have the same data type at any given point within the \
    method body.”)"

/-- Restriction 5 of §I.12.4. -/
def restriction5 : Place :=
  std .I [12, 4] "restriction 5 (“the stack shall normally be empty at the instruction following \
    an unconditional control transfer instruction (br, br.s, ret, jmp, throw, endfilter, \
    endfault, or endfinally). The stack shall be non-empty at such an instruction only if at \
    some earlier location within the method there has been a forward branch to that \
    instruction.”)"

/-- Restriction 6 of §I.12.4. -/
def restriction6 : Place :=
  std .I [12, 4] "restriction 6 (“Control is not permitted to simply “fall through” the end of a \
    method. All paths shall terminate with one of these instructions: ret, throw, jmp, or (tail. \
    followed by call, calli, or callvirt).”)"

/-- That the type state of the stack is the same on every path. -/
def typeState : Place :=
  std .I [12, 3, 2, 1] "paragraph 2, sentence 2 (“The type state of the stack (the stack depth and \
    types of each element on the stack) at any given point in a program shall be identical for all \
    possible control flow paths.”)"

/-- That every path is simulated. -/
def allPaths : Place :=
  std .III [1, 8, 1, 1] "the paragraph beginning “The verification algorithm shall simulate all \
    possible control flow paths” (“ensure that a valid stack state exists for every reachable CIL \
    instruction”)"

/-- What the exception object is. -/
def exceptionObjects : Place :=
  std .I [12, 4, 2] "paragraph 1 (“All exception objects are instances of some class (i.e., they \
    can be boxed value types, but not pointers, unboxed value types, etc.).”)"

/-- What is on the stack where a filter or a handler is entered. -/
def objectPushed : Place :=
  std .I [12, 4, 2, 5] "“Some things to notice”, bullets 2 and 3 (“any intermediate results on the \
    evaluation stack at the time the exception was thrown are lost”; “An exception object \
    describing the exception is automatically created by the CLI and pushed onto the evaluation \
    stack as the first item upon entry of a filter or catch clause.”)"

/-- The search for a handler. -/
def handlerSearch : Place :=
  std .I [12, 4, 2, 5] "paragraph 2 (“the CLI searches the array for the first protected block”) \
    and its three bullets"

/-! ## The findings -/

inductive FindingId where
  -- the method
  | emptyBlock | generalVerdict | catchTokenVerdict | catchType | localsInitScope
  -- every instruction
  | unreached | tailTarget
  -- an instruction that control reaches
  | pathEnds | exceptionPaths | catchStack | filterStack | cleanupStack | filteredEntry
  | finallyPaths | resumption | searchKinds
  -- an arrival
  | maxStackScope | handlerStartsExempt | transferList | pathsMeet | methodPointerKind
  | combineVerdict
  -- how a method is followed
  | arrivesAgain | pathOrder
  deriving DecidableEq, Repr

/-- Why no clause cites a finding on how a method is followed. -/
private def following : Option String :=
  some "No clause cites this finding. It is about how the four trees are put together to follow a \
    method. `Codicil/Method/Whole.lean` puts them together, by definitions and not by clauses."

def FindingId.info : FindingId → Finding
  | .emptyBlock =>
    { number := 305
      kind := .silent
      about :=
        [ std .III [1, 7, 1] "paragraph 1, sentence 3 (“The first instruction is at the first byte \
            (lowest address) of the instruction block.”)"
        , restriction6
        , std .II [25, 4, 2] "the table (a size of the method body, in 6 bits, which may be 0)" ]
      summary := "May the instruction block of a method be empty? No text says so. The format can \
        encode a body of size 0, and §III.1.7.1 speaks of “the first instruction” of every block. \
        Both authors raised this and answered alike."
      workingChoice := "No: a method without an instruction is invalid. Control enters a method at \
        its first instruction, and no text says what a method without one means."
      convention := some .C2
      alternatives :=
        [ { reading := "An empty instruction block is allowed: there is no instruction to verify."
            effect := .acceptsMore } ] }
  | .generalVerdict =>
    { number := 306
      kind := .silent
      about :=
        [ std .I [12, 4] "the sentence before the list (“there are several restrictions that shall \
            be observed”), restrictions 4, 5 and 6"
        , typeState
        , std .III [1, 7] "paragraph 1 (“This subclause specifies the general restrictions that \
            apply in addition to this listed for individual instructions.”)"
        , std .III [1, 8, 1, 3] "paragraph 2, sentences 1 and 2 (“If they differ, the merge shall \
            fail.”)"
        , std .III [1, 8, 1] "last paragraph (“Validity conditions are specified on a per-CIL \
            instruction basis (see §III.3), and on the overall file format in Partition II.”)" ]
      summary := "Restrictions 4, 5 and 6 of §I.12.4, and the sentence of §I.12.3.2.1 on the type \
        state of the stack, say “shall” and do not say whether breaking them makes a method invalid \
        or only unverifiable. §III.1.8.1 places validity conditions in §III.3 and in the file format \
        of Partition II, and names neither §I.12.4 nor §III.1.7. Both authors raised this and \
        answered alike. The same question on the targets of a branch is finding F-200, and on the \
        restrictions on fall through finding F-071."
      workingChoice := "Invalid. These are restrictions on any CIL, not conditions of the verifiable \
        subset, and the sections of §III.1.7 that name a consequence (§III.1.7.1, §III.1.7.3, \
        §III.1.7.4) say “invalid”."
      alternatives :=
        [ { reading := "Unverifiable, all of them or those on the stack alone: §III.1.8.1 lists the \
              places where validity conditions are stated, and these are not among them; and of two \
              stacks of different depths §III.1.8.1.3 says only that the merge fails."
            effect := .verdictOnly } ] }
  | .catchTokenVerdict =>
    { number := 307
      kind := .ambiguous
      about :=
        [ std .II [19, 3] "paragraph 1 (“This specifies the type of exception object the clause is \
            designed to handle”)"
        , std .II [25, 4, 6] "the tables of clauses, row ClassToken (“Meta data token for a \
            type-based exception handler”)"
        , std .III [1, 8, 1] "last paragraph (validity conditions “on the overall file format in \
            Partition II”)"
        , std .I [12, 4, 2, 1] "the paragraph beginning “There are no exceptions for things like \
            ‘MetaDataTokenNotFound.’” (“CIL verification (see Partition III) will detect this \
            inconsistency before the instruction is executed, leading to a verification \
            violation.”)" ]
      summary := "The class token of a catch handler names no type. Is the method invalid, or only \
        unverifiable? The sentence of §I.12.4.2.1 is about instructions, but it calls a token that \
        is not found a verification violation. Author 2 raised this; author 1 took the same side \
        without a finding."
      workingChoice := "Invalid: the token is part of the exception table, whose form Partition II \
        gives, and conditions on the file format are conditions of validity."
      alternatives :=
        [ { reading := "Only unverifiable, as §I.12.4.2.1 says of such an inconsistency."
            effect := .verdictOnly } ] }
  | .catchType =>
    { number := 308
      kind := .ambiguous
      about :=
        [ exceptionObjects
        , std .I [12, 4, 2] "paragraph 2, bullet 3 (“A catch handler that handles any exception of a \
            specified class or any of its sub-classes.”)"
        , std .II [19, 3] "paragraph 1 and the production “catch TypeReference HandlerBlock”"
        , std .I [8, 9] "the note after the list of explicit type definers, informative (“Array types, \
            explicitly defined object types, and boxed types are object types. Pointer types, \
            function pointer types, and value types are not object types.”)" ]
      summary := "What type may the class token of a catch handler name? The text speaks of “a \
        specified class”, and says that an exception object may be a boxed value type. The two \
        authors answered differently."
      workingChoice := "Author 2's: an object type, or a value type that can be boxed, which names \
        its boxed form; any other type makes the method invalid. An interface, a generic parameter, \
        a pointer type, a typed reference and void are other types."
      alternatives :=
        [ { reading := "Author 1's draft: any type at all; the kind of type is not a condition. A \
              handler whose token names an interface is then accepted, and so is one whose token \
              names a pointer type, which catches nothing."
            effect := .acceptsMore }
        , { reading := "An interface may be named too: the handler catches the objects whose class \
              implements it."
            effect := .acceptsMore }
        , { reading := "A generic parameter may be named too: the handler catches the objects of the \
              type that the parameter stands for. It would then receive the boxed form of the \
              parameter, as it receives the boxed form of a value type (finding F-314). Author 2's \
              clause rejects this without saying so."
            effect := .acceptsMore }
        , { reading := "Only a named class may be named: neither a value type nor an array type."
            effect := .rejectsMore }
        , { reading := "Only a type that a TypeDef or TypeRef token names, as the word TypeReference \
              of the assembly grammar suggests: no instantiated generic class."
            effect := .rejectsMore } ] }
  | .localsInitScope =>
    { number := 309
      kind := .ambiguous
      about :=
        [ std .III [1, 8, 1, 1] "paragraph 2, sentences 3 and 4 (“Furthermore, verifiable methods \
            shall have the localsinit bit set, see Partition II (Flags for Method Headers). If this \
            bit is not set, then a CLI might throw a Verification exception at any point where a \
            local variable is accessed, and where the assembly containing that method has not been \
            granted SecurityPermission.SkipVerification.”), and the rationale after it, informative"
        , std .II [25, 4, 4] "sentence 1 (“valid only for the Fat format”) and the row \
            CorILMethod_InitLocals of the table"
        , std .II [25, 4, 2] "the list (“No local variables are allowed”)" ]
      summary := "Which methods does the requirement of localsinit bind? A tiny header carries no \
        flags, so a method with a tiny header cannot set the bit; such a method has no local \
        variables. The sentence after the requirement places the consequence where a local variable \
        is accessed, not on the method. Both authors raised this and answered alike. Whether a load \
        in a method without the bit can be verifiable is finding F-006, and whether the bit is \
        enough for a local variable of value type is finding F-114. Both authors of the judgment \
        method-marks stated the condition again, with the same working choice."
      workingChoice := "Every method: a method whose header does not set the bit is unverifiable, \
        whether or not it has local variables. As both authors say, no method with a tiny header is \
        then verifiable, since a tiny header has no flags."
      alternatives :=
        [ { reading := "Only a method that has local variables, or that allocates from the local \
              memory pool, is bound."
            effect := .acceptsMore }
        , { reading := "A method with a tiny header is exempt, since the bit has no place in it."
            effect := .acceptsMore }
        , { reading := "The method as a whole is not bound: only an instruction that accesses a local \
              variable, in a method without the bit, is unverifiable."
            effect := .acceptsMore }
        , { reading := "A proof that every local variable is assigned before it is read may stand in \
              for the bit, as the rationale says a CLI may allow."
            effect := .acceptsMore }
        , { reading := "For a local variable of value type the bit is not enough: the entry code of the \
              method shall also call an initializer for it, as §I.12.4.1 says that verified code does. \
              Finding F-114 has the same doubt for a load of the variable or of its address. Author 2 of \
              the judgment method-marks records this reading, and does not take it."
            effect := .rejectsMore } ] }
  | .unreached =>
    { number := 310
      kind := .ambiguous
      about :=
        [ std .III [1, 7, 1] "the note, informative (“Only instructions can appear in the instruction \
            stream, even if unreachable.”; “Unreachable code can appear as the result of \
            machine-generated code and is allowed, but it shall always be in the form of properly \
            formed instruction sequences.”)"
        , std .I [12, 4, 2, 8, 1] "the third note, informative (“The determination of validity with \
            respect to fall through can be done lexically; no control-flow or data-flow analysis is \
            required.”), and the paragraph after it (“filters and handlers cannot appear at the \
            beginning of a method, or immediately following any instruction that can cause control \
            flow to fall through”)"
        , std .III [1, 7, 6] "the sentence of the section (“The target of all branch instruction \
            shall be a valid branch target”)"
        , std .I [12, 4, 2, 8, 2, 5] "the first note, informative (“The endfilter is required even \
            if no control-flow path reaches it.”)"
        , allPaths
        , restriction6 ]
      summary := "Does an instruction that no path reaches have to obey the conditions that can be \
        read off the instructions and the exception table alone: on the targets of its operand, on \
        the tail. prefix, on the end of the method, and on fall through into a handler or out of a \
        block? Verification asks for a valid stack state “for every reachable CIL instruction”, and \
        restriction 6 of §I.12.4 speaks of paths. But the conditions on fall through “can be done \
        lexically”, §III.1.7.6 speaks of “all branch instruction”, and unreachable code “shall \
        always be in the form of properly formed instruction sequences”. The two authors answered \
        differently. That the instructions fill the block, and the conditions on the exception table, \
        bind every method in both drafts."
      workingChoice := "Author 2's: yes. The six conditions that read no frame are checked at every \
        instruction of the method, reached or not (the tree `lexical`). A condition that reads a \
        frame is checked only where control arrives."
      alternatives :=
        [ { reading := "Author 1's: no. All six bind only an instruction that some path reaches. A \
              method that ends in a ret and an unreached nop is then accepted."
            effect := .acceptsMore }
        , { reading := "The three conditions on fall through (into a filter or handler, out of a \
              block, and off the end of the method) bind every instruction, since the text calls \
              them lexical; the other three bind only an instruction that some path reaches."
            effect := .acceptsMore }
        , { reading := "Unreached code is simulated too, from an empty stack, and obeys every \
              condition."
            effect := .rejectsMore } ] }
  | .tailTarget =>
    { number := 311
      kind := .conflict
      about :=
        [ std .III [2, 4] "Description (“Correct CIL shall not branch to the call instruction, but it \
            is permitted to branch to the ret.”)"
        , std .III [2] "paragraph 1 (“It is not valid CIL to branch to the instruction following the \
            prefix, but the prefix itself is a valid branch target.”)"
        , std .III [1, 7, 1] "the paragraph beginning “Instruction prefixes extend the length” \
            (“begins at the first byte of the first instruction prefix”)" ]
      summary := "§III.2 makes a prefix a valid branch target; §III.2.4 says that correct CIL shall \
        not branch to a call after tail. May control be transferred to the tail. prefix of a call, \
        and does “branch” cover leave? Both authors raised this and answered alike."
      workingChoice := "No, and yes: §III.2.4 is the particular rule. No instruction whose operand \
        names targets (a branch, a conditional branch, a switch or a leave) may name an instruction \
        that carries the tail. prefix. The ret after the call may be a target."
      alternatives :=
        [ { reading := "§III.2 governs: the prefix is a valid target, and §III.2.4 forbids only a \
              branch to the opcode of the call after the prefix, where no instruction begins."
            effect := .acceptsMore }
        , { reading := "“Branch” does not cover leave: a leave may name a tail. call."
            effect := .acceptsMore } ] }
  | .pathEnds =>
    { number := 312
      kind := .conflict
      about :=
        [ restriction6
        , std .I [12, 4, 2, 8, 1] "the second note, informative (“only unconditional branches, ret, \
            jmp, leave(.s), endfinally, endfault, endfilter, throw, and rethrow do not”)"
        , std .III [3, 34] "Description (“After executing the endfilter instruction, control \
            logically flows back to the CLI exception handling mechanism.”)"
        , std .III [3, 35] "Description (“The endfinally or endfault instruction transfers control \
            back to the CLI exception mechanism.”)"
        , std .I [12, 4, 2, 7] "paragraph 3, sentence 3 (“The lexically last instruction in the \
            filter must be endfilter.”)" ]
      summary := "Restriction 6 of §I.12.4 says that all paths shall terminate with ret, throw, jmp \
        or a tail. call. A path through a filter ends at an endfilter, which every filter has, and a \
        path through a finally or fault handler may end at an endfinally. Neither is in the list. Is \
        the list complete, and must every path end? Both authors raised this and answered alike. \
        Whether a path may end at a rethrow, which the list leaves out too, is finding F-222."
      workingChoice := "The list is not complete: a path may also end at an endfilter or an \
        endfinally, whose sections give control back to the exception mechanism, and at a rethrow, by \
        the working choice of F-222. No other instruction ends a path. A path need not end: a \
        loop without an exit is allowed."
      alternatives :=
        [ { reading := "The list is complete: a method in which a path reaches an endfilter or an \
              endfinally is invalid."
            effect := .rejectsMore }
        , { reading := "“All paths shall terminate” is a condition: a method with a loop that no \
              path leaves is invalid."
            effect := .rejectsMore } ] }
  | .exceptionPaths =>
    { number := 313
      kind := .silent
      about :=
        [ std .III [1, 8, 1, 1] "the paragraph beginning “Verification simulates” (“for conditional \
            branches or instructions within a try block there might be more than one such address”)"
        , std .II [19] "paragraph 1, sentence 3 (“If an exception occurs during execution anywhere \
            within the try block, an exception object is created that describes the problem.”)"
        , handlerSearch
        , std .I [12, 4, 2, 1] "the paragraph on System.ExecutionEngineException (“It can be thrown \
            by any instruction and indicates an unexpected inconsistency in the CLI.”)"
        , std .III [3, 34] "Description (“If an exception is thrown inside the filter block, it is \
            intercepted and a value of exception_continue_search is returned.”)"
        , allPaths ]
      summary := "From which instructions does control arrive at which filters and handlers through \
        the exception mechanism, and from which frame? §III.1.8.1.1 says only that an instruction \
        within a try block may have more than one next address. Both authors raised this and \
        answered alike but for an instruction within a filter that lies in the protected block of \
        another entry."
      workingChoice := "Every instruction that control reaches within a protected block, and not \
        within a filter, causes an arrival from the frame before it: at the filter of every filtered \
        entry, and at the handler of every other entry, whose protected block encloses it. It does \
        so whether or not its section lists an exception, and whether or not an earlier entry would \
        catch first. An instruction within a filter causes none, which is author 1's answer: an \
        exception there is intercepted."
      alternatives :=
        [ { reading := "Only an instruction that can throw causes such arrivals: one whose section \
              lists an exception, or throw and rethrow."
            effect := .acceptsMore }
        , { reading := "A handler that an earlier entry with the same protected block always takes \
              before it, as a catch of System.Object does, is not reached."
            effect := .acceptsMore }
        , { reading := "The frame after the instruction arrives as well, since an exception may be \
              thrown once the instruction has had an effect. The stack at the handler is the same, so \
              the reading can change a verdict only through the open component of the frame: one more \
              component has to be combined with the one kept."
            effect := .rejectsMore }
        , { reading := "Author 2's: an instruction within a filter causes arrivals too, at the \
              entries whose protected block encloses the filter. With the stack alone no method \
              separates this reading from the working choice. That is argued, and not proved: a \
              filter is reached only from its own protected block, whose instructions lie in the \
              outer protected block as well, so the outer handler already has an arrival with the \
              same stack. The reading can change a verdict only through the open component of the \
              frame, which has to be combined once more."
            effect := .rejectsMore }
        , { reading := "Every filter and handler of the table is entered, even one whose protected \
              block no path reaches."
            effect := .rejectsMore } ] }
  | .catchStack =>
    { number := 314
      kind := .ambiguous
      about :=
        [ exceptionObjects
        , objectPushed
        , std .II [19, 3] "paragraph 1 (“This specifies the type of exception object the clause is \
            designed to handle”)" ]
      summary := "With what type on the stack is a catch handler entered? The text says that an \
        exception object is pushed, and not which type verification gives it. Where the class token \
        names a value type, the object is that value boxed. Both authors raised the question; they \
        answered differently for a value type."
      workingChoice := "One slot. Where the token names a value type that can be boxed, it holds the \
        boxed form of that type, which is author 2's answer: an exception object cannot be an unboxed \
        value type (§I.12.4.2). Otherwise it holds the type that the token names."
      alternatives :=
        [ { reading := "Author 1's draft: the type that the token names, unboxed where it is a value \
              type. The reading rejects some handlers that the working choice accepts, and accepts \
              some that it rejects. A handler for int32 that throws the object it is given is \
              accepted under the working choice and invalid here, where the operand of throw is an \
              int32. A handler that stores what it is given in a local variable of type int32 is \
              rejected under the working choice and accepted here."
            effect := .rejectsMore }
        , { reading := "System.Object, whatever the token names, the type of the object not being \
              known before it is caught. A handler that uses the object as the class it names is then \
              rejected. The reading also accepts a handler that the working choice rejects: one in \
              which the object meets, on another path, a value of an interface type that the class \
              does not implement. With System.Object the two merge, and with the class they do not."
            effect := .rejectsMore } ] }
  | .filterStack =>
    { number := 315
      kind := .ambiguous
      about :=
        [ objectPushed
        , exceptionObjects
        , std .II [19, 4] "the example, informative (“pop exception object” in the filter, “pop the \
            exception object” in the handler)" ]
      summary := "With what stack are a filter and a filtered handler entered? The text says that an \
        exception object is pushed on entry of “a filter or catch clause”. It does not say which type \
        the object has, and does not name the filtered handler. Both authors raised this and answered \
        alike."
      workingChoice := "Each with one slot that holds System.Object, the class of which every \
        exception object is an instance. The filtered handler has it too, as in the example of \
        §II.19.4, whose handler pops the object."
      alternatives :=
        [ { reading := "A filtered handler is entered with an empty stack: the text names only a \
              filter and a catch clause, and the example is informative. The reading rejects a handler \
              that begins with a pop, which the working choice accepts. It accepts one that begins \
              with ldnull and throw in a method whose maximum stack is 1, which the working choice \
              rejects."
            effect := .rejectsMore }
        , { reading := "The object has a more exact type, such as System.Exception, at a filter, at a \
              filtered handler, or at both. The reading accepts a handler that uses the object as \
              that class, which the working choice rejects. It rejects a handler in which the object \
              meets, on another path, a value of an interface type that the class does not implement: \
              with System.Object the two merge, and with the class they do not."
            effect := .rejectsMore } ] }
  | .cleanupStack =>
    { number := 316
      kind := .silent
      about :=
        [ objectPushed
        , std .III [3, 46] "Description (“The leave instruction empties the evaluation stack and \
            ensures that the appropriate surrounding finally blocks are executed.”)"
        , std .III [3, 35] "Description, last sentence (“endfinally empties the evaluation stack as a \
            side-effect.”)" ]
      summary := "With what stack is a finally or a fault handler entered? The sentence on the \
        exception object names a filter and a catch clause only. Author 2 raised this; author 1 took \
        the same side and gave no other reading."
      workingChoice := "With an empty stack: what was on the stack is lost, and no text says that \
        anything is pushed."
      alternatives :=
        [ { reading := "A fault handler, which runs only for an exception, is entered with the \
              exception object. The reading accepts a fault handler that begins with a pop, which the \
              working choice rejects. It rejects a method in which control reaches a fault handler \
              and whose maximum stack is 0, which the working choice may accept."
            effect := .rejectsMore } ] }
  | .filteredEntry =>
    { number := 317
      kind := .silent
      about :=
        [ std .III [3, 34] "Description (“exception_execute_handler (1) to start the second phase of \
            exception handling where finally blocks are run until the handler associated with this \
            filter clause is located. Then the handler is executed.”)"
        , std .I [12, 4, 2, 7] "paragraph 2, bullet 3 (“A filtered handler is the code that runs if \
            the filter evaluates to true.”)"
        , std .III [1, 8, 1, 1] "the paragraph beginning “The verification algorithm shall simulate” \
            (“does not take advantage of any data values during its simulation”)" ]
      summary := "From where does control arrive at a filtered handler? Its filter is entered when an \
        exception occurs in the protected block, and the handler runs after the filter has ended with \
        endfilter. Both authors raised this and answered alike."
      workingChoice := "From the endfilter of its filter, whatever value the endfilter takes, with the \
        component of the frame before the endfilter. Where no path reaches the endfilter, the handler \
        is not reached."
      alternatives :=
        [ { reading := "Also from each instruction of the protected block, as a catch handler is: the \
              handler is then checked even where the filter always throws."
            effect := .rejectsMore } ] }
  | .finallyPaths =>
    { number := 318
      kind := .silent
      about :=
        [ std .I [12, 4, 2, 6] "bullet 2 (“Leave a protected block and execute the appropriate finally \
            clauses within a method, without throwing an exception.”)"
        , std .III [3, 46] "Description (“The leave instruction empties the evaluation stack and \
            ensures that the appropriate surrounding finally blocks are executed.”)"
        , std .III [3, 35] "Description (“This then searches for the next finally clause in the chain, \
            if the protected block was exited with a leave instruction. If the protected block was \
            exited with an exception, the CLI will search for the next finally or fault, or enter the \
            exception handler chosen during the first pass of exception handling.”)" ]
      summary := "Which arrivals do a leave and an endfinally cause beyond what their rules give? The \
        rule of a leave gives its target. The finally handlers that it runs, and the place where an \
        endfinally passes control, are left to the exception mechanism. Both authors raised this. \
        Author 1's draft has an arrival from a leave at each finally handler that it runs; author 2's \
        has none."
      workingChoice := "A leave causes an arrival at the handler of every finally entry whose \
        protected block encloses the leave and not its target, with an empty stack, from the frame \
        that the leave gives its target. That is author 1's answer. It also arrives at its target \
        directly. An endfinally causes no arrival of its own: the places where it passes control are \
        reached by the arrivals that the leave and the instructions of the protected blocks cause. \
        Where it lies in a protected block itself, it causes the arrivals of finding F-313, as every \
        instruction there does."
      alternatives :=
        [ { reading := "Author 2's: a leave causes no arrival at a finally handler, which is reached \
              only as it is for an exception, from the instructions of its protected block. With the \
              stack alone no method separates this reading from the working choice. That is argued, \
              and not proved: the leave lies in the protected block, so the handler has an arrival \
              with an empty stack in any case. The reading can change a verdict only through the open \
              component of the frame: there is one arrival less to combine."
            effect := .acceptsMore }
        , { reading := "An endfinally also causes arrivals, from its own frame, at each place where \
              the mechanism may pass control. As for the first reading, this can change a verdict \
              only through the open component of the frame. With what the judgment method-marks \
              keeps, it does change a verdict: in a constructor, `.try { ldarg.0; call B::.ctor; \
              leave L } finally { endfinally } L: ret` is accepted under the working choice, and \
              under this reading the endfinally brings to L a frame in which a constructor is \
              still owed, so that the ret is refused."
            effect := .rejectsMore }
        , { reading := "The target of a leave is reached only if each finally handler between can \
              complete: code after a finally handler that always throws is not reached, and is not \
              checked."
            effect := .acceptsMore } ] }
  | .resumption =>
    { number := 319
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 2, 5] "“Some things to notice”, bullet 4 (“Execution cannot be resumed at the \
            location of the exception, except with a filter handler.”)"
        , std .III [3, 34] "Description, the list of the two values and the sentence after it" ]
      summary := "The bullet of §I.12.4.2.5 says that with a filter handler execution can be resumed \
        where the exception occurred. Does an endfilter cause an arrival there? Author 2 raised this; \
        author 1 found the sentence to have no consequence for the trees."
      workingChoice := "No. Neither value that §III.3.34 gives an endfilter resumes execution: one \
        continues the search, the other runs the handler."
      alternatives :=
        [ { reading := "An endfilter also causes an arrival at each instruction of the protected \
              block, with an empty stack: an instruction that needs an operand then has none."
            effect := .rejectsMore } ] }
  | .searchKinds =>
    { number := 320
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 2, 5] "paragraph 2, the three bullets (“Protects a region including the \
            current instruction pointer and”; “Is a catch handler block and”; “Whose filter wishes to \
            handle the exception”)"
        , std .I [12, 4, 2] "paragraph 2 (the four kinds of handlers)" ]
      summary := "The search looks for an entry that is a catch handler block and whose filter wishes \
        to handle the exception. Must one entry be both a catch handler and filtered? Author 2 raised \
        this; author 1 took the same side without a finding."
      workingChoice := "No: a catch handler is chosen by the type that its token names, and a filtered \
        handler by its filter. Each is entered on its own condition."
      alternatives :=
        [ { reading := "Both bullets hold of one entry. No entry of the table is both a catch entry \
              and a filtered entry, so the search then chooses no entry, and neither kind of handler \
              is checked."
            effect := .acceptsMore } ] }
  | .maxStackScope =>
    { number := 321
      kind := .ambiguous
      about :=
        [ std .III [1, 7, 4] "paragraph 1 (“A method that specifies a maximum number of items less \
            than the amount required by a static analysis of the method (using a traditional control \
            flow graph without analysis of the data) is invalid (hence also unverifiable)”), and the \
            note, informative (“the number of items that shall be tracked by an analysis tool”)" ]
      summary := "Which static analysis gives “the amount required”? The text names “a traditional \
        control flow graph” and no more: not whether instructions that no path reaches count, nor \
        whether the edges into handlers, and the exception object at their entry, are part of it. \
        Author 1 raised this; author 2 took the same side without a finding."
      workingChoice := "The depth of the stack on every arrival that the judgment makes: from the \
        entry of the method, from each instruction to those that follow it, and through the exception \
        mechanism, with the exception object at the entry of a catch handler, a filter or a filtered \
        handler. An instruction that no arrival reaches does not count."
      alternatives :=
        [ { reading := "The graph also has the instructions that no path from the entry reaches, with \
              the depths that its edges give them."
            effect := .rejectsMore }
        , { reading := "A traditional control flow graph has no edges into handlers and filters, so \
              the depths at their entry, and within them, do not count."
            effect := .acceptsMore } ] }
  | .handlerStartsExempt =>
    { number := 322
      kind := .conflict
      about :=
        [ restriction5
        , objectPushed
        , std .I [12, 4, 2, 7] "paragraph 3, sentences 2 and 3 (the handler begins where the filter \
            ends, and the last instruction of the filter is endfilter)"
        , std .III [1, 7, 5] "the note, informative, in the section that the augments document deletes \
            (“because X marks the start of an exception handler, etc.”)" ]
      summary := "Does restriction 5 of §I.12.4 bind the first instruction of a filter or a handler? \
        Its words make no exception. But a filtered handler always follows an endfilter, one of the \
        instructions the restriction names, and is entered with the exception object on the stack \
        (finding F-315). Author 2 raised this. Author 1's draft does not state the restriction."
      workingChoice := "No: the first instruction of a filter or a handler is exempt, since the \
        exception mechanism gives its stack. The support in the text is a note of §III.1.7.5, which \
        gives the start of an exception handler as a case in which the stack is known. The augments \
        document deletes that section."
      alternatives :=
        [ { reading := "The restriction holds there too: every filtered handler that takes the \
              exception object is invalid, and so is a catch handler that follows a throw or an \
              endfinally."
            effect := .rejectsMore } ] }
  | .transferList =>
    { number := 323
      kind := .ambiguous
      about :=
        [ restriction5
        , std .I [12, 4, 2, 8, 1] "the second note, informative (“only unconditional branches, ret, \
            jmp, leave(.s), endfinally, endfault, endfilter, throw, and rethrow do not”)"
        , std .III [3, 46] "Description, paragraph 1, sentence 1 (“The leave instruction \
            unconditionally transfers control to target.”)" ]
      summary := "Restriction 5 of §I.12.4 lists the unconditional control transfer instructions, and \
        names neither leave nor rethrow. Is the list complete? And what counts as the earlier \
        “forward branch” that allows a stack that is not empty: must a path reach it, and may it be a \
        leave? Author 2 raised this. Author 1's draft does not state the restriction."
      workingChoice := "The list is complete: only the instructions it names count. Any instruction at \
        a lower address whose operand names the instruction counts as the earlier branch, whether or \
        not a path reaches it, a conditional branch, a switch and a leave included."
      alternatives :=
        [ { reading := "leave and rethrow are unconditional transfers too, and the instruction after \
              one is bound."
            effect := .rejectsMore }
        , { reading := "A leave is no branch, so an earlier leave does not count. It empties the \
              stack, and so says nothing of a stack that is not empty."
            effect := .rejectsMore }
        , { reading := "The earlier branch counts only if a path reaches it."
            effect := .rejectsMore } ] }
  | .pathsMeet =>
    { number := 324
      kind := .conflict
      about :=
        [ typeState
        , std .I [12, 3, 2, 1] "paragraph 3 (“the CLI only requires that values be one of”) and its \
            list, in which int64, int32 and native int stand apart"
        , restriction4
        , std .III [1, 8, 1, 3] "paragraphs 1 and 2 (“if S := T then U=S”; “If the merge fails, the \
            verification algorithm shall fail.”)"
        , std .I [8, 7, 3] "rule 4 (“T has intermediate type native int and U has intermediate type \
            int32, or vice-versa.”)"
        , std .III [1, 8] "the paragraph beginning “Correct CIL contains a verifiable subset” \
            (“Verification tracks the types of values in much finer detail than is required for the \
            basic functioning of the CLI”)" ]
      summary := "Where two paths meet, §I.12.3.2.1 asks that the type state of the stack be \
        identical, and restriction 4 of §I.12.4 that each slot have the same data type. \
        §III.1.8.1.3 merges two stack states whose slot types differ, and says only that if the \
        merge fails the verification algorithm fails. What is asked where paths meet, and what does \
        a failure make the method? The two authors answered differently. They agree that a \
        difference of depth makes the method invalid (finding F-306)."
      workingChoice := "Author 2's. The passages of Partition I speak of the kinds of value that the \
        CLI tracks: int32, int64, native int, F, a managed pointer, an object reference, or a value \
        of one value type; a typed reference and an unboxed value of one generic parameter are kinds \
        of their own too (finding F-129). Slot by slot the two stacks have the same kinds, or the \
        method is \
        invalid. The slots also merge as §III.1.8.1.3 says, or the method is unverifiable, since it \
        is the verification algorithm that fails. So an int32 that meets a native int is invalid, \
        although the merge would join the two; an int32 that meets an int64 is invalid; and two \
        unrelated interfaces, which have one kind, are unverifiable. The kind is that of the \
        intermediate type, so that no two slots differ only in the storage form of one kind."
      alternatives :=
        [ { reading := "Author 1's: depth alone is a condition of validity, and the slots are asked \
              only to merge. The passages of Partition I say for the kinds of value what §III.1.8.1.3 \
              makes exact for verification. An int32 may then meet a native int, and what is kept is \
              whichever arrived first. Slots of two kinds that do not merge, such as an int32 and an \
              int64, are then unverifiable and not invalid."
            effect := .acceptsMore }
        , { reading := "§I.12.3.2.1 to the letter: the two slots have the same type, and a merge that \
              changes a type is not allowed. Two classes with a common base class may then not meet."
            effect := .rejectsMore }
        , { reading := "A failure of the merge makes the method invalid too, by restriction 4."
            effect := .verdictOnly } ] }
  | .methodPointerKind =>
    { number := 325
      kind := .ambiguous
      about :=
        [ std .I [12, 3, 2, 1] "paragraph 3, the list of what the evaluation stack holds"
        , std .III [1, 1] "the list of basic CLI types (“without distinction as to the type pointed \
            to”)"
        , std .II [14, 5] "the note, informative (“The preferred usage, however, is unsigned native \
            int, which works on both 32- and 64-bit architectures.”)"
        , std .III [1, 8, 1, 2, 1] "the informative table, row “Method pointer”" ]
      summary := "Which kind has a method pointer, where the kinds of two slots that meet are \
        compared? The list of what the evaluation stack holds names no method pointer. Finding F-121 \
        asks the same of the operand of an instruction, and answers that a method pointer is none of \
        the six types that the operand tables are for. That answer says what an instruction may do \
        with the value, and not whether two such values may meet. Author 2 raised this. The question \
        does not arise in author 1's draft."
      workingChoice := "Author 2's: the kind of a native int, whatever its signature. Two method \
        pointers whose signatures do not merge, and a method pointer and a native int, then make the \
        method unverifiable and not invalid. An unboxed value of a generic parameter has a kind of \
        its own, one for each parameter, by the working choice of finding F-129."
      alternatives :=
        [ { reading := "Each method signature is a kind of its own. Two method pointers whose \
              signatures differ but merge are then invalid, and so are the pairs that the working \
              choice makes unverifiable."
            effect := .rejectsMore }
        , { reading := "A method pointer has a kind of its own, one for all signatures: a method \
              pointer that meets a native int is invalid and not unverifiable."
            effect := .verdictOnly } ] }
  | .combineVerdict =>
    { number := 326
      kind := .silent
      about :=
        [ std .III [1, 8, 1, 1] "the list of the ways the algorithm terminates, items 2 and 3 \
            (“Unsuccessfully when it is not possible to compute a valid stack state for a particular \
            CIL instruction.”; “Unsuccessfully when additional tests specified in this clause \
            fail.”)" ]
      summary := "Where control arrives again at an instruction, the open component of the frame kept \
        there is combined with the one that arrives (`Carry.combine`). What the component holds is \
        not settled here, and so neither is what the text says of it. What does a failure to \
        combine make the method? Both authors raised this and answered alike. With what the \
        judgment method-marks keeps, the combination never fails, so the question does not arise \
        for it."
      workingChoice := "Unverifiable: the verification algorithm terminates unsuccessfully, as it does \
        when no valid stack state can be computed."
      alternatives :=
        [ { reading := "Invalid, for a component whose condition the text states as one of correct \
              CIL."
            effect := .verdictOnly } ] }
  | .arrivesAgain =>
    { number := 327
      kind := .silent
      about :=
        [ std .III [1, 8, 1, 3] "paragraph 1 (“stored to replace the existing stack state for the CIL \
            instruction”)"
        , allPaths
        , std .III [1, 8, 1, 1] "the list of the ways the algorithm terminates, item 1 (“Successfully, \
            when all control paths have been simulated.”)" ]
      summary := "Control arrives again at an instruction that has been checked, and the merge \
        replaces the stored state with a different one. Is the instruction checked again with the new \
        state, and are its arrivals made again? The text says that the merge is stored, and not what \
        follows from it. Both authors raised this and answered alike."
      workingChoice := "Yes: the instruction is checked again with the frame that is now kept, and the \
        arrivals it then causes are made, until no kept frame changes. Otherwise a use that is allowed \
        for the first type to arrive, and not for the type then kept, would pass. Neither author \
        claims that following a method always ends."
      alternatives :=
        [ { reading := "No: an instruction is checked once, with the first state that reaches it, and a \
              later merge changes only what is stored."
            effect := .acceptsMore } ]
      pending := following }
  | .pathOrder =>
    { number := 328
      kind := .failedLaw
      about :=
        [ allPaths
        , std .III [1, 8, 1, 3] "paragraph 2, rules 1 to 4"
        , std .III [1, 8, 1] "paragraph 2 (“The algorithm specified here creates a minimum level for \
            all compliant implementations of the CLI”)" ]
      summary := "In which order are the paths followed, and does the order matter? The text names \
        none. It would not matter if the merge gave one result for every order in which three states \
        arrive. That law fails, by rules 3 and 4 of the merge. The order can decide whether the merge \
        succeeds (`Codicil.Method.Orders.order_decides_success`), and, where two orders both succeed, \
        which state is stored (`Codicil.Method.Orders.order_decides_result`), and so whether a later \
        use of it is accepted. For class types, under the conditions of \
        `Codicil.Method.classes_orders_agree`, exchanging the last two of three arrivals decides \
        less: if the merges succeed in one order they succeed in the other, and each slot of either \
        result is verifier-assignable-to the same slot of the other. The other orders of three \
        arrivals are not treated. That the kinds of two slots that meet must be the same \
        (finding F-324) does not remove the question: the types of those counterexamples are all \
        object references, which have one kind. Both authors raised this and answered alike."
      workingChoice := "A method is accepted only if following it succeeds in every order in which its \
        arrivals can be taken. The text names no order, and says that the algorithm “creates a \
        minimum level for all compliant implementations of the CLI”; a method that is accepted \
        in every order is within that minimum whichever order is followed."
      alternatives :=
        [ { reading := "A method is accepted if following it succeeds in some order."
            effect := .acceptsMore }
        , { reading := "A method is accepted if a state can be given to each instruction that control \
              reaches such that every arrival leaves the states as they are, whatever the algorithm \
              does: “ensure that a valid stack state exists for every reachable CIL instruction”. \
              This accepts more where arrivals settle, in the sense of \
              `Codicil.Method.Settles`: an arrival that has been taken in changes nothing if \
              it comes again, and still changes nothing after another arrival has been taken in. \
              Following a method that succeeds then leaves such states \
              (`Codicil.Method.runs_stable`). The arrivals of this judgment settle under \
              the conditions of `Codicil.Method.Whole.steps_settle`; for the open component of a \
              frame that is a condition on what it holds, and what the judgment method-marks keeps \
              meets it (`Codicil.Method.Marks.carry_settles`). Where arrivals do not \
              settle, a method can be followed in every order and have no such states."
            effect := .acceptsMore }
        , { reading := "The order is a fixed one, such as the lowest address first. The text gives \
              none."
            effect := .acceptsMore } ]
      pending := following }

def FindingId.all : List FindingId :=
  [ .emptyBlock, .generalVerdict, .catchTokenVerdict, .catchType, .localsInitScope
  , .unreached, .tailTarget
  , .pathEnds, .exceptionPaths, .catchStack, .filterStack, .cleanupStack, .filteredEntry
  , .finallyPaths, .resumption, .searchKinds
  , .maxStackScope, .handlerStartsExempt, .transferList, .pathsMeet, .methodPointerKind
  , .combineVerdict
  , .arrivesAgain, .pathOrder ]

instance : Findings FindingId where
  info := FindingId.info
  all := FindingId.all

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

/-- Every finding's effects are established. -/
theorem effectsEstablished :
    FindingId.all.all (fun f => (FindingId.info f).effectsEstablished) = true := by decide

/-- The findings are numbered 305 to 328, in order. -/
theorem numbered :
    FindingId.all.map (fun f => (FindingId.info f).number) = (List.range 24).map (· + 305) := by
  decide

/-- The findings that no clause cites: the two on how a method is followed. -/
theorem findingsPending :
    FindingId.all.filter (fun f => (FindingId.info f).pending.isSome) =
      [.arrivesAgain, .pathOrder] := by decide

/-! ## The findings that a clause may cite -/

/-- The findings that a clause of the judgment may cite. -/
inductive Cited where
  /-- A finding of this module. -/
  | own (f : FindingId)
  /-- A finding that a branch or another transfer of control may cite: one of those families, of
  the numeric instructions, of the loads and stores, of the types, or on exception handling. -/
  | branches (f : Branches.Cited)
  /-- A finding of the calls: F-277, on the path from a call after `tail.` to the ret. -/
  | calls (f : Calls.FindingId)
  /-- A finding that no family owns: F-008, on the reference in the rules of the merge. -/
  | unowned (f : Unowned.FindingId)
  /-- A finding on the augments document: F-014, on the section that it deletes. -/
  | augments (f : Augments.FindingId)
  deriving DecidableEq, Repr

instance : Findings Cited where
  info
    | .own f => Findings.info f
    | .branches f => Findings.info f
    | .calls f => Findings.info f
    | .unowned f => Findings.info f
    | .augments f => Findings.info f
  all :=
    (Findings.all (F := FindingId)).map .own
      ++ (Findings.all (F := Branches.Cited)).map .branches
      ++ (Findings.all (F := Calls.FindingId)).map .calls
      ++ (Findings.all (F := Unowned.FindingId)).map .unowned
      ++ (Findings.all (F := Augments.FindingId)).map .augments

/-- A finding of this module, as a source of a clause. -/
def own (f : FindingId) : Source Cited := .finding (.own f)
/-- A finding on exception handling, as a source of a clause. -/
def onTable (f : Exceptions.FindingId) : Source Cited := .finding (.branches (.exceptions f))
/-- A finding of the types, the relations and the merge, as a source of a clause. -/
def onTypes (f : Types.FindingId) : Source Cited := .finding (.branches (.shared (.types f)))

end Codicil.Method.Flow
