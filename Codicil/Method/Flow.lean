import Codicil.Method.Flow.Definitions

/-!
# Control flow and the evaluation stack in a whole method

What the standard asks of a method beyond the rule of each of its instructions, as far as it
concerns the flow of control and the evaluation stack. It is reconciled from the drafts of two
authors, neither of whom saw the other's. It is stated in four trees over one type of clauses:

* `method`, checked once: the instruction block, the exception table, localsinit, and the arrival
  with which the method is entered;
* `lexical`, checked at every instruction, whether or not a path reaches it: what can be read off
  the instructions and the exception table alone (F-310);
* `instruction`, checked at an instruction for which a frame is kept, when its rule has accepted at
  that frame: the conditions that read the frame or the flow, and the arrivals that the instruction
  causes, those through the exception mechanism included;
* `arrival`, checked for each arrival: the depth of the stack, what may be on it there, and what is
  kept where control arrives again (§III.1.8.1.3).

How the four are put together to follow a method is not stated here: `Codicil/Method/Whole.lean`
does that. Two findings on it, F-327 and F-328, are recorded here, and no clause cites them.

**What is given.** The method is taken as decoded (`Given`): its instructions, its exception table,
its maximum stack, its localsinit flag. The encoding of the method header and of the sections after
the body (§II.25.4) is not part of the judgment: no clause reads an address in the file, a flag bit
or the width of a field. That the list of instruction starts has each address once is a condition on
the input too.

**What the trees are asked.** `lexical` and `instruction` take an address and an instruction. They
are for an address `pc` that is among the instruction starts, with `i` the instruction that
`Given.decoded` gives there; nothing checks that the two belong together. What `Given.decoded` gives
at an address where no instruction starts is the input's. Two clauses look an instruction up at
another address: `noTailTarget` at the targets of the operand, which are starts where the clause
`targetsBegin` holds, and `tailThenRet` at the address after the instruction. Where the clause
`codeComplete` holds, that address is a start or the end of the block. That `Given.decoded` gives no
instruction at the end of the block is a condition on the input; a call there is rejected in any
case, by the clause `insideMethod`, since a call can fall through. Whether a prefix may stand before an
instruction is a condition of the rule of that instruction, so it is not asked of an instruction
that no path reaches (F-310).

**The order of the lines.** Only `arrival` has `bind` lines, the merge and the combination, and they
are its last two conditions. So no condition of validity is hidden by a failure of verification
(`crossVerdict`), and every condition that fails is reported, but for a failure to combine that a
failed merge hides.

**The open component of a frame** (`more`) is not read. It comes from `Carry` or from a frame.

The findings are in `Codicil/Method/Flow/Findings.lean`, the named definitions in
`Codicil/Method/Flow/Definitions.lean`, and the examples in `Codicil/Method/Flow/Examples.lean`.
-/

namespace Codicil.Method.Flow

open Codicil Codicil.Types
open Codicil.Exceptions (Entry Table CapableOfFallThrough beginsOnInstruction endsOnBoundary
  NonEmpty filterPrecedesHandler filterEndsWithEndfilter singleEndfilter pairwiseDisjoint
  everyPairAllowed innerTryBlocksFirst handlerStartsDistinct noFilterOrHandlerAtMethodStart
  noFallThroughIntoFilterOrHandler noFallThroughExit handlerEndsNormally)

/-! ## Clauses -/

inductive Clause where
  -- the method
  | codeComplete | firstInstruction
  | beginsOnInstruction | endsOnBoundary | nonEmpty | filterPrecedesHandler
  | filterEndsWithEndfilter | singleEndfilter | regionsOfEntryDisjoint | pairAllowed
  | innerTryBlocksFirst | handlerStartsDistinct
  | noHandlerAtStart | catchTokenNamed | catchTypeSuits | localsInit | entry
  -- every instruction
  | targetsBegin | tailThenRet | noTailTarget | insideMethod | noFallIntoHandler
  | noFallOutOfBlock | lexicalDone
  -- an instruction that control reaches
  | fallsIntoTryEmpty | handlerEnds | pathEnds | throughExceptions | fromEndfilter | fromLeave
  | arrivals
  -- an arrival
  | maxStack | emptyAfterTransfer | sameDepth | sameKinds | merge | combine | keep
  deriving DecidableEq, Repr

/-- The paragraphs of §I.12.4.2.8.1. -/
private def fallThrough (s : String) : Source Cited := .text (std .I [12, 4, 2, 8, 1] s)

/-- Which instructions are capable of fall through. -/
private def capable : Source Cited :=
  fallThrough "paragraph 1, its three bullets, and the first two notes, informative (“the ability of \
    an instruction to fall through can be determined purely by the type of the instruction”)"

/-- That fall through is judged lexically. -/
private def lexically : Source Cited :=
  fallThrough "the third note, informative (“The determination of validity with respect to fall \
    through can be done lexically; no control-flow or data-flow analysis is required.”)"

/-- That unreachable code is made of instruction sequences too. -/
private def unreachable : Source Cited :=
  .text (std .III [1, 7, 1] "the note, informative (“Unreachable code can appear as the result of \
    machine-generated code and is allowed, but it shall always be in the form of properly formed \
    instruction sequences.”)")

/-- What is stored where control arrives. -/
private def stored : Source Cited :=
  .text (std .III [1, 8, 1, 3] "paragraph 1 (“If there is no existing stack state, the simulated \
    stack state is stored for future use. Otherwise the merge shall be computed as follows and \
    stored to replace the existing stack state for the CIL instruction. If the merge fails, the \
    verification algorithm shall fail.”)")

/-- The sentence on the kinds of value that the evaluation stack holds, and its amendment. -/
private def stackKinds : List (Source Cited) :=
  [ .text typeState
  , .text (std .I [12, 3, 2, 1] "paragraph 3 (“the CLI only requires that values be one of”) and \
      its list")
  , .text (.augment "Transient pointers" "Transient pointers" .I [12, 3, 2, 1]) ]

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  -- the method
  | .codeComplete =>
    { kind := requires invalid
      text := "every instruction begins at 0 or where another ends, and ends where another begins \
        or at the end of the instruction block"
      sources :=
        [ .text (std .III [1, 7, 1] "paragraph 3 (“Each instruction occupies an exact number of \
            bytes, and until the end of the instruction block, the next instruction begins \
            immediately at the next byte. It is invalid for the instruction block (as specified by \
            the block’s length) to end without forming a complete last instruction.”)")
        , .text (std .III [1, 7, 1] "the paragraph beginning “Instruction prefixes extend the \
            length” (“begins at the first byte of the first instruction prefix”)")
        , .text (std .III [1, 7, 1] "the note, informative (“Only instructions can appear in the \
            instruction stream, even if unreachable.”)") ]
      leftOut := some "How the bytes of the block are decoded is given: the clause checks that the \
        instructions given fill the block. That no address is listed twice among the instruction \
        starts is a condition on the input, and is not checked." }
  | .firstInstruction =>
    { kind := requires invalid
      text := "an instruction begins at address 0, so the instruction block is not empty"
      sources :=
        [ .text (std .III [1, 7, 1] "paragraph 1, sentence 3 (“The first instruction is at the first \
            byte (lowest address) of the instruction block.”)")
        , own .emptyBlock ] }
  | .beginsOnInstruction =>
    { kind := requires invalid
      text := "each region of each entry of the exception table begins at the address of an \
        instruction"
      sources :=
        [ .text (std .I [12, 4, 2, 7] "paragraph 5 (“Each region must begin and end on an \
            instruction boundary.”)")
        , .text (std .III [1, 7, 3] "sentence 2 (“The starting address of a protected block, filter \
            clause, or handler shall be a valid branch target as specified in §III.1.7.2.”)")
        , .text (std .III [1, 7, 2] "paragraph 1, sentences 1 and 2")
        , onTable .tableVerdict ] }
  | .endsOnBoundary =>
    { kind := requires invalid
      text := "each region of each entry ends at the address of an instruction or at the end of the \
        instruction block"
      sources :=
        [ .text (std .I [12, 4, 2, 7] "paragraph 5")
        , .text (std .III [1, 7, 3] "sentence 3 (“It is invalid for a protected block, filter \
            clause, or handler to end without forming a complete last instruction.”)")
        , onTable .boundaryAtEnd ] }
  | .nonEmpty =>
    { kind := requires invalid
      text := "the protected block and the handler of each entry are not empty"
      sources :=
        [ .text (std .I [12, 4, 2, 7] "paragraph 1 (“the trystart is the address of the first \
            instruction to be protected”)")
        , .text (std .III [1, 7, 3] "sentence 3")
        , onTable .emptyRegions, onTable .tableVerdict ] }
  | .filterPrecedesHandler =>
    { kind := requires invalid
      text := "the filter of each entry that has one starts before its handler"
      sources :=
        [ .text (std .I [12, 4, 2, 7] "paragraph 3, sentence 1 (“If an exception entry contains a \
            filterstart, then filterstart strictly precedes handlerstart.”)")
        , .text (std .II [19, 4] "the paragraph after the grammar (“the filter block shall \
            immediately precede, within the CIL stream, its corresponding handler block”)")
        , onTable .tableVerdict ] }
  | .filterEndsWithEndfilter =>
    { kind := requires invalid
      text := "the last instruction of each filter is endfilter"
      sources :=
        [ .text (std .I [12, 4, 2, 7] "paragraph 3, sentence 3 (“The lexically last instruction in \
            the filter must be endfilter.”)")
        , .text (std .I [12, 4, 2, 8, 2, 5] "the first note, informative (“The endfilter is \
            required even if no control-flow path reaches it.”)")
        , .text (std .III [3, 34] "Description (“The endfilter shall be the (lexically) last \
            instruction in the filter’s code block”) and Correctness")
        , onTable .tableVerdict ] }
  | .singleEndfilter =>
    { kind := requires invalid
      text := "each filter has only one endfilter"
      sources :=
        [ .text (std .III [3, 34] "Description (“hence there can only be one endfilter for any \
            single filter block”) and Correctness")
        , onTable .tableVerdict ] }
  | .regionsOfEntryDisjoint =>
    { kind := requires invalid
      text := "no two regions of one entry overlap"
      sources :=
        [ .text (std .I [12, 4, 2, 7] "paragraph 4 (“No two regions (protected block, filter, \
            handler region) of a single exception entry may overlap with one another.”)")
        , onTable .tableVerdict ] }
  | .pairAllowed =>
    { kind := requires invalid
      text := "every two entries nest, are disjoint, or mutually protect"
      sources :=
        [ .text (std .I [12, 4, 2, 7] "paragraph 6 and its three bullets")
        , .text (std .III [3, 34] "Description (“It is not valid to embed a try block within a \
            filter block.”)")
        , onTable .handlersPerBlock, onTable .sharedEnds, onTable .absentFilterNesting
        , onTable .tableVerdict ] }
  | .innerTryBlocksFirst =>
    { kind := requires invalid
      text := "a protected block nested in another comes before it in the exception table"
      sources :=
        [ .text (std .I [12, 4, 2, 5] "“Some things to notice”, bullet 1 (“If handlers are nested, \
            the most deeply nested try blocks shall come before the try blocks that enclose \
            them.”)")
        , onTable .orderingScope, onTable .sharedEnds, onTable .tableVerdict ] }
  | .handlerStartsDistinct =>
    { kind := requires invalid
      text := "no two handlers have the same starting address"
      sources :=
        [ .text (std .II [19] "paragraph 2, sentence 1 (“No two handlers (fault, filter, catch, or \
            finally) can have the same starting address.”)")
        , onTable .handlerStarts, onTable .tableVerdict ] }
  | .noHandlerAtStart =>
    { kind := requires invalid
      text := "the first instruction of the method is in no filter and in no handler"
      sources :=
        [ fallThrough "the paragraph beginning “Entry to filters or handlers can only be \
            accomplished through the CLI exception system” (“This means filters and handlers cannot \
            appear at the beginning of a method”)"
        , .text (std .III [1, 7, 1] "paragraph 1, sentence 3") ] }
  | .catchTokenNamed =>
    { kind := requires invalid
      text := "the class token of every catch handler names a type"
      sources :=
        [ .text (std .II [19, 3] "paragraph 1 (“This specifies the type of exception object the \
            clause is designed to handle”)")
        , .text (std .II [25, 4, 6] "the tables of clauses, row ClassToken (“Meta data token for a \
            type-based exception handler”)")
        , .text (std .I [12, 4, 2, 7] "paragraph 2, bullet 1 (“the type of exception to be \
            handled”)")
        , .text (std .I [12, 4, 2, 1] "the paragraph beginning “There are no exceptions for things \
            like ‘MetaDataTokenNotFound.’” (“CIL verification (see Partition III) will detect this \
            inconsistency before the instruction is executed, leading to a verification \
            violation.”)")
        , own .catchTokenVerdict ]
      leftOut := some "Which tokens name a type is given (`Given.typeOf`)." }
  | .catchTypeSuits =>
    { kind := requires invalid
      text := "the type that the class token of a catch handler names is an object type, or a value \
        type that can be boxed"
      sources :=
        [ .text exceptionObjects
        , .text (std .I [12, 4, 2] "paragraph 2, bullet 3 (“A catch handler that handles any \
            exception of a specified class or any of its sub-classes.”)")
        , .text (std .II [19, 3] "paragraph 1")
        , .text (std .I [8, 9] "the note after the list of explicit type definers, informative \
            (“Array types, explicitly defined object types, and boxed types are object types.”)")
        , own .catchType, onTypes .boxedForm ] }
  | .localsInit =>
    { kind := requires unverifiable
      text := "the method header sets the localsinit flag"
      sources :=
        [ .text (std .III [1, 8, 1, 1] "paragraph 2, sentence 3 (“Furthermore, verifiable methods \
            shall have the localsinit bit set, see Partition II (Flags for Method Headers).”)")
        , .text (std .II [25, 4, 4] "sentence 1 (“valid only for the Fat format”) and the table, row \
            CorILMethod_InitLocals")
        , own .localsInitScope ]
      leftOut := some "The flag of a method with a tiny header is given as not set: such a header has \
        no flags. So no method with a tiny header is verifiable. Whether a load is verifiable \
        without the flag where the local variable has been assigned (finding F-006), and what the \
        flag does for a local variable of value type (finding F-114), are questions of the rules \
        that read a local variable. No reading of either changes this clause: that a proof of \
        assignment may stand in for the flag of the method is a reading of finding F-309." }
  | .entry =>
    { kind := defines
      text := "control enters the method at address 0, with an empty stack, and nowhere else"
      sources :=
        [ .text (std .III [1, 8, 1, 1] "paragraph 1, sentence 3 (“The initial stack state is empty \
            (there are no items on the stack).”)")
        , .text (std .I [12, 4, 1] "the list, item 3 (“The evaluation stack is empty.”)")
        , .text (std .III [1, 7, 1] "paragraph 1, sentence 3")
        , own .exceptionPaths ]
      leftOut := some "Finding F-313 is cited because one of its readings enters every filter and \
        handler of the exception table here as well, whether or not a path reaches its protected \
        block." }
  -- every instruction
  | .targetsBegin =>
    { kind := requires invalid
      text := "every address that the operand names is the start of an instruction of the method"
      sources :=
        [ .text (std .III [1, 7, 6] "the sentence of the section (“The target of all branch \
            instruction shall be a valid branch target”)")
        , .text (std .III [1, 7, 2] "paragraph 1, sentence 1 (“The set of addresses composed of the \
            first byte of each instruction identified in the instruction stream defines the only \
            valid instruction targets.”)")
        , .text (std .III [2] "paragraph 1 (“It is not valid CIL to branch to the instruction \
            following the prefix, but the prefix itself is a valid branch target.”)")
        , .text (std .III [3, 46] "Description (“If an instruction has one or more prefix codes, \
            control can only be transferred to the first of these prefixes.”) and Correctness \
            (“Correct CIL requires the computed destination lie within the current method.”)")
        , unreachable
        , own .unreached, .finding (.branches (.own .targetVerdict)) ]
      leftOut := some "That a target is not within a sequence of instructions that creates a delegate \
        is a condition of the rules of the branches." }
  | .tailThenRet =>
    { kind := requires invalid
      text := "the instruction after one that carries the tail. prefix is ret"
      sources :=
        [ .text (std .III [2, 4] "Description (“The instruction following the call instruction shall \
            be a ret.”) and Correctness (“Correct CIL obeys the control transfer constraints listed \
            above.”)")
        , .text (std .I [12, 4, 2, 8, 2, 3] "the second note, informative (“the tail. prefix on an \
            instruction requires that that instruction be followed by ret”)")
        , unreachable
        , own .unreached ]
      leftOut := some "What the stack holds at the call, and what the types of its result and its \
        arguments may be, are conditions of the rules of the calls." }
  | .noTailTarget =>
    { kind := requires invalid
      text := "no address that the operand names is that of an instruction that carries the tail. \
        prefix"
      sources :=
        [ .text (std .III [2, 4] "Description (“Correct CIL shall not branch to the call instruction, \
            but it is permitted to branch to the ret.”) and Correctness")
        , unreachable
        , own .unreached, own .tailTarget ] }
  | .insideMethod =>
    { kind := requires invalid
      text := "an instruction that can fall through does not end the instruction block"
      sources :=
        [ .text restriction6
        , capable, lexically
        , own .unreached, own .generalVerdict, .finding (.branches (.own .noPathAfter)) ] }
  | .noFallIntoHandler =>
    { kind := requires invalid
      text := "an instruction that can fall through is not followed by a filter or a handler that it \
        is not in itself"
      sources :=
        [ fallThrough "the paragraph beginning “Entry to filters or handlers can only be \
            accomplished through the CLI exception system” (“it is not valid for control to fall \
            through into such blocks”; “or immediately following any instruction that can cause \
            control flow to fall through”)"
        , .text (std .I [12, 4, 2, 8, 2, 7] "the second note, informative (“they shall also obey the \
            rules for fall through”)")
        , capable, lexically
        , own .unreached, .finding (.branches (.own .noPathAfter)) ] }
  | .noFallOutOfBlock =>
    { kind := requires invalid
      text := "an instruction that can fall through is not the last of a protected block, a filter or \
        a handler"
      sources :=
        [ fallThrough "the paragraph “Exit from protected blocks, filters, or handlers cannot be \
            accomplished via fall through.”"
        , .text (std .III [3, 35] "Description (“it is not valid to “fall out” of a finally (or \
            fault) block”)")
        , capable, lexically
        , own .unreached, onTable .fallThroughVerdict, .finding (.branches (.own .noPathAfter)) ] }
  | .lexicalDone =>
    { kind := defines
      text := "an instruction that obeys these conditions causes no arrival by it: where no path \
        reaches an instruction, no stack is given to it"
      sources :=
        [ .text allPaths
        , unreachable
        , own .unreached ] }
  -- an instruction that control reaches
  | .fallsIntoTryEmpty =>
    { kind := requires invalid
      text := "where control falls through into a protected block, the stack is empty"
      sources :=
        [ fallThrough "the paragraph “Entry to protected blocks can be accomplished by fall-through, \
            at which time the evaluation stack shall be empty.”"
        , onTable .fallThroughVerdict ]
      leftOut := some "Nothing is asked of the stack where a branch enters a protected block: that is \
        finding F-072, which the rules of the branches cite." }
  | .handlerEnds =>
    { kind := requires invalid
      text := "where a finally or fault handler returns control to the exception mechanism, the \
        instruction is endfinally"
      sources :=
        [ .text (std .II [19, 5] "the sentence after the grammar (“The last possible CIL instruction \
            that can be executed in a finally handler shall be endfinally.”)")
        , .text (std .II [19, 6] "the sentence after the grammar (“The last possible CIL instruction \
            that can be executed in a fault handler shall be endfault.”)")
        , .text (std .III [3, 35] "Description (“Control cannot be transferred out of a finally (or \
            fault) block except through the use of a throw instruction or executing the endfinally \
            (or endfault) instruction.”)")
        , .text (std .I [12, 4, 2, 8, 2, 6] "source, rule 1, and the second note, informative")
        , onTable .finallyLastInstruction, onTable .innermost, onTable .sharedEnds ]
      leftOut := some "Where a handler returns control is read from the flow: at an instruction whose \
        innermost block is the handler, which has no successor, and which is not throw or rethrow." }
  | .pathEnds =>
    { kind := requires invalid
      text := "an instruction from which control goes to no instruction of the method is ret, throw, \
        rethrow, endfilter or endfinally, or carries the tail. prefix"
      sources :=
        [ .text restriction6
        , .text (std .III [3, 34] "Description (“After executing the endfilter instruction, control \
            logically flows back to the CLI exception handling mechanism.”)")
        , .text (std .III [3, 35] "Description (“The endfinally or endfault instruction transfers \
            control back to the CLI exception mechanism.”)")
        , own .pathEnds, own .generalVerdict, .finding (.branches (.own .endsWithRethrow)) ]
      leftOut := some "No flow that a rule of the library gives fails this: every other instruction \
        falls through or names a target. Which exits a filter and a handler allow is a condition of \
        the rules of those instructions." }
  | .throughExceptions =>
    { kind := defines
      text := "an instruction in a protected block and not in a filter causes an arrival at the \
        filter or handler of each entry whose protected block it is in, from the frame before it: \
        with the type that a catch handler names, boxed if it is a value type; with System.Object, \
        for a filter; with an empty stack, for a finally or fault handler"
      sources :=
        [ .text (std .III [1, 8, 1, 1] "the paragraph beginning “Verification simulates” (“for \
            conditional branches or instructions within a try block there might be more than one \
            such address”)")
        , .text (std .II [19] "paragraph 1, sentences 3 and 4 (“If an exception occurs during \
            execution anywhere within the try block, an exception object is created that describes \
            the problem.”)")
        , .text handlerSearch, .text objectPushed, .text exceptionObjects
        , .text (std .II [19, 3] "paragraph 1 (“This specifies the type of exception object the \
            clause is designed to handle”)")
        , .text (std .III [3, 34] "Description (“If an exception is thrown inside the filter block, \
            it is intercepted and a value of exception_continue_search is returned.”)")
        , own .exceptionPaths, own .catchStack, own .filterStack, own .cleanupStack, own .searchKinds
        , own .filteredEntry
        , onTypes .boxedForm ]
      leftOut := some "A catch handler whose class token names no type receives no arrival; the \
        clause `catchTokenNamed` rejects the method. For a filtered entry the arrival is at the \
        filter and not at the handler, which is the working choice of finding F-317." }
  | .fromEndfilter =>
    { kind := defines
      text := "an endfilter causes an arrival at the handler of its filter, from the frame before it, \
        with System.Object on the stack"
      sources :=
        [ .text (std .III [3, 34] "Description (“exception_execute_handler (1) to start the second \
            phase of exception handling where finally blocks are run until the handler associated \
            with this filter clause is located. Then the handler is executed.”)")
        , .text (std .I [12, 4, 2, 7] "paragraph 2, bullet 3 (“A filtered handler is the code that \
            runs if the filter evaluates to true.”)")
        , .text (std .II [19, 4] "the example, informative (“pop the exception object” in the \
            handler)")
        , own .filteredEntry, own .filterStack, own .resumption ] }
  | .fromLeave =>
    { kind := defines
      text := "a leave causes an arrival at the handler of each finally entry whose protected block \
        it is in and its target is not, from the frame that it gives its target, with an empty stack"
      sources :=
        [ .text (std .I [12, 4, 2, 6] "bullet 2 (“Leave a protected block and execute the \
            appropriate finally clauses within a method, without throwing an exception.”)")
        , .text (std .III [3, 46] "Description (“The leave instruction empties the evaluation stack \
            and ensures that the appropriate surrounding finally blocks are executed.”)")
        , .text (std .III [3, 35] "Description (“This then searches for the next finally clause in \
            the chain, if the protected block was exited with a leave instruction.”)")
        , own .finallyPaths, own .cleanupStack ] }
  | .arrivals =>
    { kind := defines
      text := "the arrivals are the one at the next instruction, if control falls through, those at \
        the targets of the flow, and those of the three clauses above"
      sources :=
        [ .text (std .III [1, 8, 1, 1] "the paragraph beginning “With the exception of the \
            unconditional branch instructions” (“There is also a control flow path from each branch \
            instruction (conditional or unconditional) to the branch target (or targets, in the case \
            of the switch instruction).”)")
        , .text allPaths
        , .finding (.calls .tailFallsThrough), .finding (.branches (.own .noPathAfter))
        , own .finallyPaths ]
      leftOut := some "The flow is the result of the rule of the instruction. The ret after a call \
        that carries the tail. prefix is reached because the rule of the call gives a flow that falls \
        through. An endfinally causes no arrival of its own (F-318)." }
  -- an arrival
  | .maxStack =>
    { kind := requires invalid
      text := "the stack that arrives is no deeper than the maximum stack of the method"
      sources :=
        [ .text (std .III [1, 7, 4] "paragraph 1 (“A method that specifies a maximum number of items \
            less than the amount required by a static analysis of the method (using a traditional \
            control flow graph without analysis of the data) is invalid (hence also \
            unverifiable)”)")
        , .text (std .II [25, 4, 3] "the table, row MaxStack (“Maximum number of items on the operand \
            stack”)")
        , .text objectPushed
        , own .maxStackScope ]
      leftOut := some "Depths reached within an instruction, between what it takes and what it pushes, \
        are not counted." }
  | .emptyAfterTransfer =>
    { kind := requires invalid
      text := "the stack that arrives at an instruction that follows a br, ret, throw, endfilter or \
        endfinally is empty, unless an earlier instruction names it as a target or it is the first \
        of a filter or a handler"
      sources :=
        [ .text restriction5
        , .text (std .III [1, 7, 5] "paragraphs 1 to 3 and the note, which the augments document \
            deletes")
        , .text (.augment "Backward branch constraints" "Backward branch constraints" .III [1, 7, 5])
        , .finding (.branches (.own .emptyAfterTransfer)), .finding (.augments .branchSection)
        , own .handlerStartsExempt, own .transferList, own .generalVerdict ]
      leftOut := some "§III.1.7.5, on what a single pass over the instructions can infer, is deleted \
        by the augments document, and nothing of it is stated." }
  | .sameDepth =>
    { kind := requires invalid
      text := "where a frame is kept, the stack that arrives has as many slots as the one kept"
      sources :=
        [ .text typeState
        , .text (.augment "Transient pointers" "Transient pointers" .I [12, 3, 2, 1])
        , .text restriction4
        , .text (std .III [1, 8, 1, 3] "paragraph 2, sentences 1 and 2 (“The merge shall be computed \
            by comparing the number of slots in each stack state. If they differ, the merge shall \
            fail.”)")
        , own .generalVerdict ] }
  | .sameKinds =>
    { kind := requires invalid
      text := "where a frame of the same depth is kept, each slot that arrives has the kind of the \
        one kept: int32, int64, native int, F, a managed pointer, an object reference, or a kind of \
        its own, which each value type, the typed reference and each generic parameter is"
      sources :=
        stackKinds ++
        [ .text restriction4
        , .text (std .III [1, 5] "paragraph 1 (“The types tracked by the CLI are: int32, int64, \
            native int, F, O, and &.”)")
        , .text (std .III [1, 1] "the list of basic CLI types (“without distinction as to the type \
            pointed to”; “without distinction between the type of object referenced”)")
        , own .pathsMeet, own .methodPointerKind, own .generalVerdict
        , .finding (.branches (.shared (.ldind .unmanagedPointer))), onTypes .reducedItself
        , .finding (.branches (.numeric .genericOperand)) ] }
  | .merge =>
    { kind := requires unverifiable
      text := "the stack kept and the one that arrives merge, slot by slot"
      sources :=
        [ stored
        , .text (std .III [1, 8, 1, 3] "paragraph 2, rules 1 to 4, and the paragraph after them")
        , .text (std .III [1, 8, 1, 1] "the paragraph beginning “Verification simulates” (“The \
            algorithm shall also fail if there is an existing stack state at the next instruction \
            address”)")
        , .text restriction4
        , own .pathsMeet, .finding (.unowned .compatibilityReference)
        , onTypes .closestSupertype, onTypes .mergeNotLeast, onTypes .mergeNotComplete
        , onTypes .pointerElementAssignable ]
        ++ LoadsStores.relationFindings.map fun f => .finding (.branches (.shared f))
      leftOut := some "The test for verifier-assignable-to is given. Whether the boxed form of a \
        generic parameter is an object type for rule 3 is finding F-029. Under the working choice of \
        finding F-028 its other reading gives the same merges, as F-029 says, and it is not cited." }
  | .combine =>
    { kind := requires unverifiable
      text := "where a frame is kept, its open component combines with the one that arrives"
      sources :=
        [ .text (std .III [1, 8, 1, 1] "the list of the ways the algorithm terminates, items 2 and \
            3")
        , own .combineVerdict ]
      leftOut := some "What the component holds, and when two can be combined, is given \
        (`Carry.combine`)." }
  | .keep =>
    { kind := defines
      text := "the frame kept is the one that arrives, where none was kept, and otherwise the merged \
        stack with the combined component"
      sources := [ stored ] }

/-- The clauses of each tree. -/
def methodClauses : List Clause :=
  [ .codeComplete, .firstInstruction
  , .beginsOnInstruction, .endsOnBoundary, .nonEmpty, .filterPrecedesHandler
  , .filterEndsWithEndfilter, .singleEndfilter, .regionsOfEntryDisjoint, .pairAllowed
  , .innerTryBlocksFirst, .handlerStartsDistinct
  , .noHandlerAtStart, .catchTokenNamed, .catchTypeSuits, .localsInit, .entry ]

def lexicalClauses : List Clause :=
  [ .targetsBegin, .tailThenRet, .noTailTarget, .insideMethod, .noFallIntoHandler
  , .noFallOutOfBlock, .lexicalDone ]

def instructionClauses : List Clause :=
  [ .fallsIntoTryEmpty, .handlerEnds, .pathEnds, .throughExceptions, .fromEndfilter, .fromLeave
  , .arrivals ]

def arrivalClauses : List Clause :=
  [.maxStack, .emptyAfterTransfer, .sameDepth, .sameKinds, .merge, .combine, .keep]

instance : Clauses Clause Cited where
  info := Clause.info
  all := methodClauses ++ lexicalClauses ++ instructionClauses ++ arrivalClauses

/-! ## The four shapes -/

def methodShape : Shape Clause :=
  .test .codeComplete <|
  .test .firstInstruction <|
  .test .beginsOnInstruction <|
  .test .endsOnBoundary <|
  .test .nonEmpty <|
  .test .filterPrecedesHandler <|
  .test .filterEndsWithEndfilter <|
  .test .singleEndfilter <|
  .test .regionsOfEntryDisjoint <|
  .test .pairAllowed <|
  .test .innerTryBlocksFirst <|
  .test .handlerStartsDistinct <|
  .test .noHandlerAtStart <|
  .test .catchTokenNamed <|
  .test .catchTypeSuits <|
  .test .localsInit <|
  .done .entry

def lexicalShape : Shape Clause :=
  .test .targetsBegin <|
  .test .tailThenRet <|
  .test .noTailTarget <|
  .test .insideMethod <|
  .test .noFallIntoHandler <|
  .test .noFallOutOfBlock <|
  .done .lexicalDone

def instructionShape : Shape Clause :=
  .test .fallsIntoTryEmpty <|
  .test .handlerEnds <|
  .test .pathEnds <|
  .note .throughExceptions <|
  .note .fromEndfilter <|
  .note .fromLeave <|
  .done .arrivals

def arrivalShape : Shape Clause :=
  .test .maxStack <|
  .test .emptyAfterTransfer <|
  .test .sameDepth <|
  .test .sameKinds <|
  .bind .merge <|
  .bind .combine <|
  .done .keep

/-! ## The four trees -/

section Trees

variable {X : Type}

/-- The method, checked once. `g`: the method as given; `k`: the operations on the open component. The
conditions on the exception table are those of `Codicil/Exceptions/WellFormed.lean`, one clause
each; which instructions are endfilter is read from the method. -/
def method (g : Given Ty) (k : Carry X) : Rule Clause (List (Arrival Ty X)) methodShape :=
  .test Clause.codeComplete (codeComplete g = true) <|
  .test Clause.firstInstruction (0 ∈ g.code.starts) <|
  .test Clause.beginsOnInstruction (g.table.all (beginsOnInstruction g.code) = true) <|
  .test Clause.endsOnBoundary (g.table.all (endsOnBoundary g.code) = true) <|
  .test Clause.nonEmpty (∀ e ∈ g.table, NonEmpty e) <|
  .test Clause.filterPrecedesHandler (g.table.all filterPrecedesHandler = true) <|
  .test Clause.filterEndsWithEndfilter
    (g.table.all (filterEndsWithEndfilter g.code (isEndfilterAt g)) = true) <|
  .test Clause.singleEndfilter (g.table.all (singleEndfilter g.code (isEndfilterAt g)) = true) <|
  .test Clause.regionsOfEntryDisjoint
    ((g.table.all fun e => pairwiseDisjoint e.regions) = true) <|
  .test Clause.pairAllowed (everyPairAllowed g.table = true) <|
  .test Clause.innerTryBlocksFirst (innerTryBlocksFirst g.table = true) <|
  .test Clause.handlerStartsDistinct (handlerStartsDistinct g.table = true) <|
  .test Clause.noHandlerAtStart (noFilterOrHandlerAtMethodStart g.table = true) <|
  .test Clause.catchTokenNamed (catchTokensNamed g = true) <|
  .test Clause.catchTypeSuits (catchTypesSuit g = true) <|
  .test Clause.localsInit (g.localsInit = true) <|
  .done Clause.entry [(0, { state := { stack := [] }, more := k.atEntry })]

/-- Every instruction of the method, reached or not. `pc`: its address; `i`: the instruction as
decoded there. The tree reads no frame and gives no arrival. -/
def lexical (g : Given Ty) (pc : Nat) (i : Decoded) : Rule Clause Unit lexicalShape :=
  .test Clause.targetsBegin (∀ a ∈ i.targets, a ∈ g.code.starts) <|
  .test Clause.tailThenRet (Slice.Prefix.tail ∈ i.prefixes → nameAt g i.next = some .ret) <|
  .test Clause.noTailTarget (∀ a ∈ i.targets, tailAt g a = false) <|
  .test Clause.insideMethod
    (CapableOfFallThrough (fallClass i.name) → i.next < g.code.size) <|
  .test Clause.noFallIntoHandler
    (CapableOfFallThrough (fallClass i.name) →
      noFallThroughIntoFilterOrHandler g.table pc i.next = true) <|
  .test Clause.noFallOutOfBlock
    (CapableOfFallThrough (fallClass i.name) → noFallThroughExit g.table pc i.next = true) <|
  .done Clause.lexicalDone ()

/-- An instruction for which a frame is kept, after its rule has accepted at that frame. `p`: the
program, for the name of System.Object; `pc`: the address of the instruction; `i`: the instruction as
decoded; `before`: the frame kept for it; `after`: the flow that its rule gives. -/
def instruction (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (after : Flow Ty X) :
    Rule Clause (List (Arrival Ty X)) instructionShape :=
  .test Clause.fallsIntoTryEmpty (fallsIntoTryEmpty g.table pc i.next after = true) <|
  .test Clause.handlerEnds
    (handlerEndsNormally g.table pc (completes g.table pc i after) (i.name == .endfinally)
      = true) <|
  .test Clause.pathEnds (endsPath i after = true) <|
  .note Clause.throughExceptions <|
  .note Clause.fromEndfilter <|
  .note Clause.fromLeave <|
  .done Clause.arrivals (arrivalsFrom g k p pc i before after)

/-- An arrival. `target`: the address at which control arrives; `arriving`: the frame with which it
arrives; `kept`: the frame already kept there, if there is one. The merge is the executable one of
`Codicil/Types/Merge.lean`: `h` bounds the chains of base classes, and `test` is to decide
verifier-assignable-to under the working choices. -/
def arrival {p : Program} (g : Given Ty) (k : Carry X) (h : Height p) (test : Ty → Ty → Bool)
    (target : Nat) (arriving : Frame Ty X) (kept : Option (Frame Ty X)) :
    Rule Clause (Frame Ty X) arrivalShape :=
  .test Clause.maxStack (arriving.state.stack.length ≤ g.maxStack) <|
  .test Clause.emptyAfterTransfer (emptyAfterTransfer g target arriving.state.stack = true) <|
  .test Clause.sameDepth
    (∀ f ∈ kept, f.state.stack.length = arriving.state.stack.length) <|
  .test Clause.sameKinds (∀ f ∈ kept, sameKinds f.state.stack arriving.state.stack = true) <|
  .bind Clause.merge (store h test (kept.map (·.state.stack)) arriving.state.stack) fun stack =>
  .bind Clause.combine (combineMore k kept arriving) fun more =>
  .done Clause.keep (Frame.withStack stack { state := arriving.state, more := more })

end Trees

/-! ## The judgment, and the checks on its form -/

def judgment : Judgment Clause where
  name := "method-flow"
  parts :=
    [ { site := "method"
        about := "the method as given, once: its instructions, its exception table, its localsinit \
          flag, and its entry"
        shape := methodShape }
    , { site := "lexical"
        about := "every instruction of the method, whether or not a path reaches it"
        shape := lexicalShape }
    , { site := "instruction"
        about := "an instruction for which a frame is kept, after its rule has accepted at that frame"
        shape := instructionShape }
    , { site := "arrival"
        about := "control arriving at an instruction with a frame, given the frame already kept \
          there, if any"
        shape := arrivalShape } ]
  authorship := .blind

theorem eachClauseOnce : judgment.eachClauseOnce = true := by decide
theorem noStrayClause : judgment.noStrayClause = true := by decide
theorem sourced : judgment.sourced = true := by decide
theorem wellKinded : judgment.wellKinded = true := by decide

/-- What a failure of each condition makes the method. Three conditions are of verification only; a
failure of any other makes the method invalid. -/
theorem verdicts :
    ((Clauses.all (C := Clause)).filter fun c =>
      decide ((Clauses.info c).kind = .requires .unverifiable)) = [.localsInit, .merge, .combine] ∧
    ((Clauses.all (C := Clause)).filter fun c =>
      decide ((Clauses.info c).kind = .defines ∨ (Clauses.info c).kind = .allows)) =
        [ .entry, .lexicalDone, .throughExceptions, .fromEndfilter, .fromLeave, .arrivals
        , .keep ] := by decide

/-- Every finding of `Codicil/Method/Flow/Findings.lean` is cited by a clause or says why none cites
it, and every finding of another module that a clause depends on is cited: on exception handling,
F-062, F-064 to F-071, F-075 and F-079; on the branches, F-200, F-217, F-219 and F-222; F-008, F-014
and F-277; and those on types and on the loads and stores. -/
theorem findingsCited :
    judgment.findingsCited
      (FindingId.all.map .own
        ++ [ .branches (.exceptions .handlersPerBlock), .branches (.exceptions .boundaryAtEnd)
           , .branches (.exceptions .emptyRegions), .branches (.exceptions .sharedEnds)
           , .branches (.exceptions .absentFilterNesting), .branches (.exceptions .tableVerdict)
           , .branches (.exceptions .orderingScope), .branches (.exceptions .handlerStarts)
           , .branches (.exceptions .fallThroughVerdict), .branches (.exceptions .innermost)
           , .branches (.exceptions .finallyLastInstruction)
           , .branches (.own .targetVerdict), .branches (.own .noPathAfter)
           , .branches (.own .emptyAfterTransfer), .branches (.own .endsWithRethrow)
           , .branches (.shared (.types .boxedForm)), .branches (.shared (.types .closestSupertype))
           , .branches (.shared (.types .mergeNotLeast))
           , .branches (.shared (.types .mergeNotComplete))
           , .branches (.shared (.types .pointerElementAssignable))
           , .branches (.numeric .genericOperand)
           , .calls .tailFallsThrough, .unowned .compatibilityReference
           , .augments .branchSection ]) = true := by decide

/-- A clause that cites a finding of this module does not cite a finding that says no clause does. -/
theorem pendingNotCited :
    ((Clauses.all (C := Clause)).all fun c => (Clauses.findingsOf c).all fun f =>
      match f with
      | .own x => (Findings.info x).pending.isNone
      | _ => true) = true := by decide

/-- No clause cites a finding with a reading whose effect is not established. -/
theorem citedEffectsEstablished :
    ((Clauses.all (C := Clause)).all fun c => (Clauses.findingsOf c).all fun f =>
      (Findings.info f).effectsEstablished) = true := by decide

/-- No validity clause needs a verifiability clause. The only `bind` lines are the merge and the
combination, in `arrival`, both conditions of verifiability; no condition stands below them but the
second of the two, and every condition of validity is a `test` above them. -/
theorem crossVerdict : judgment.crossVerdict = [] := by decide

end Codicil.Method.Flow
