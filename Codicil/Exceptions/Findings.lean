import Codicil.Family

/-!
# Findings on the exception table and the rules of control flow

The places where the texts do not settle what the definitions of
`Codicil/Exceptions/` say. These definitions were reconciled from the drafts of two
authors, each of whom worked from the sources without seeing the other's draft.
Each finding below was raised by one author or both, except F-080, which was
raised when the drafts were reconciled; where only one author raised a finding, it
says so, and the other author's draft took the same side without a finding unless
the finding says otherwise.

The rules that use these definitions cite these findings; a finding that no clause
cites says why in `pending`.

Three questions on this ground are findings the library already has, and are not
repeated here:

* F-020, in `Codicil/Families/Leave.lean`: may a `leave` stay within a filter, a
  fault handler or a finally handler? (§I.12.4.2.8.2.8 source rule 1 against
  §III.3.34 and §III.3.35.) The definitions here follow its working choice:
  `LeaveAllowed` is the rules of Partition I alone, and the sentences of
  Partition III are the separate predicate `LeaveNotInFilterFinallyOrFault`, added
  in `LeaveAllowedWithIII`. `Codicil/Exceptions/Flow.lean` records, at
  `LeaveNotInFilterFinallyOrFault`, an argument that bears on it.
* F-010, in the same module: may a `leave` exit a filter, as §III.3.46 says it
  "can be used to exit a try, filter, or catch block"? `LeaveSource1` follows its
  working choice: it may not.
* F-005, in the same module: what is "a disjoint protected block" in leave source
  rules 2 and 3 disjoint from? `DisjointProtected` follows its working choice:
  from the block that encloses the source.

The library's F-004 (the Verifiability paragraph of `leave` says only "See
§III.1.8 for details") bears on the verdict of the leave rules here as it does on
the rule for `leave`.

Beside its definitions, each module of `Codicil/Exceptions/` lists what each rests
on, as records of type `Codicil.Stated`: the places in the sources, the findings
its statement depends on and, for a condition, what a failure makes the code.
-/

namespace Codicil.Exceptions

open Codicil

/-- A place in the standard. -/
def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## The findings -/

inductive FindingId where
  | rethrowEmbeddedHandler
  | rethrowFilterInCatch
  | handlersPerBlock
  | payloadPerKind
  | boundaryAtEnd
  | emptyRegions
  | sharedEnds
  | absentFilterNesting
  | tableVerdict
  | orderingScope
  | handlerStarts
  | fallThroughVerdict
  | branchToTryStartStack
  | branchIntoTry
  | rethrowFilteredHandler
  | innermost
  | enclosingProtectedBlock
  | associatedHandler
  | associatedTryPermission
  | finallyLastInstruction
  | undefinedResults
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .rethrowEmbeddedHandler =>
    { number := 60
      kind := .conflict
      about :=
        [ std .I [12, 4, 2, 8, 2, 2] "source, rule 1, and the note after it (“The catch handler \
            need not be the innermost enclosing exception-handling block. For example, the \
            rethrow may be within a finally that is within a catch.”)"
        , std .III [4, 24] "Correctness (“Correct CIL uses this instruction only within the body \
            of a catch handler (not of any exception handlers embedded within that catch \
            handler).”)"
        , std .I [12, 4, 2, 8, 2] "paragraph 2, the sentence in parentheses (“Obviously, the \
            instruction shall still follow all other validity rules.”)"
        , std .I [4, 2] "the list of markers of informative text (“[Note: … end note]”) and the \
            last sentence (“Unless text is identified as being informative, it is normative.”)" ]
      summary := "Partition I allows a rethrow within a finally handler that is within a catch \
        handler: its rule asks only that the rethrow be enclosed in a catch handler, and its note \
        gives this case as an example. §III.4.24 says that correct CIL uses rethrow only within \
        the body of a catch handler, “not of any exception handlers embedded within that catch \
        handler”. May a rethrow stand in a handler that is nested within a catch handler? \
        Author 1 allowed it; author 2 did not."
      workingChoice := "§III.4.24 applies as well: such a rethrow is not allowed. The rethrow is \
        in the body of a catch handler and in no other handler embedded within that catch handler \
        (`RethrowNotInEmbeddedHandler`, part of `RethrowAllowed`). The rule of Partition I says \
        only “Shall be enclosed in a catch handler”; what allows the embedded case is a note, and \
        notes are informative (§I.4.2), while the Correctness paragraph of §III.4.24 is \
        normative. A rethrow within a protected block nested in the catch handler stays allowed: \
        a protected block is not a handler."
      alternatives :=
        [ { reading := "Partition I alone: a rethrow is allowed when some catch handler encloses \
              it, whatever lies between, as the note of §I.12.4.2.8.2.2 says \
              (`RethrowAllowedPartitionI`)."
            effect := .acceptsMore }
        , { reading := "The innermost block enclosing the rethrow, of any kind, shall be a catch \
              handler, so that a protected block between the catch handler and the rethrow is \
              not allowed either."
            effect := .rejectsMore } ] }
  | .rethrowFilterInCatch =>
    { number := 61
      kind := .conflict
      about :=
        [ std .I [12, 4, 2, 8, 2, 2] "source, rule 1 (“Shall be enclosed in a catch handler”)"
        , std .III [4, 24] "Description, sentence 1, and Correctness"
        , std .III [3, 34] "Description, the paragraph beginning “Control cannot be \
            transferred into a filter block” (“Control cannot be transferred out of a filter \
            block except through the use of a throw instruction or executing the final \
            endfilter instruction.”)"
        , std .I [12, 4, 2, 7] "paragraph 6, bullet 1 (“the enclosing region shall not be a \
            filter”), and paragraph 8 (a filter and a handler are distinct kinds of \
            exception-handling block)"
        , std .II [19] "paragraph 2, sentence 1 (“No two handlers (fault, filter, catch, or \
            finally) can have the same starting address.”)" ]
      summary := "An exception entry may nest within the handler of another, so a filter may lie \
        within a catch handler. A rethrow in that filter is enclosed in the catch handler, as the \
        rule of Partition I asks. May it stand there? No text decides it, and the question has \
        two layers. First: is a filter one of the “exception handlers embedded within that catch \
        handler” of §III.4.24? §II.19 lists “handlers (fault, filter, catch, or finally)”, while \
        §I.12.4.2.7 distinguishes a filter from a handler region. Second: is rethrow among the \
        exits §III.3.34 allows from a filter, “except through the use of a throw instruction or \
        executing the final endfilter instruction”? Its later sentence speaks of an exception \
        “thrown inside the filter block” being intercepted. Author 2 raised this; author 1 \
        allowed it without a finding."
      workingChoice := "Not allowed: the rethrow is not within a filter that lies within the catch \
        handler (`RethrowNotInFilterWithinCatch`, part of `RethrowAllowed`). This is taken under \
        convention C-3: the text gives no ground to choose between the readings, the other \
        reading accepts everything this one accepts and more, and the project's advisor, \
        reading the passages independently, agrees that the text gives no ground."
      convention := some .C3
      alternatives :=
        [ { reading := "The rethrow is allowed, since the catch handler encloses it and a filter is \
              not a handler embedded in it, and rethrow throws (`RethrowAllowedNoEmbedded`, or \
              `RethrowAllowedPartitionI` if F-060 is ruled the other way too)."
            effect := .acceptsMore } ] }
  | .handlersPerBlock =>
    { number := 62
      kind := .conflict
      about :=
        [ std .I [12, 4, 2] "paragraph 2, sentence 2 (“A single protected block shall have \
            exactly one handler associated with it”)"
        , std .II [19] "paragraph 1, sentence 3 (“It can then associate one or more handlers \
            with that try block.”)"
        , std .I [12, 4, 2, 7] "paragraph 6, bullet 3 (“They mutually protect”)" ]
      summary := "§I.12.4.2 says a single protected block shall have exactly one handler. \
        §II.19 says one or more handlers can be associated with a try block, and §I.12.4.2.7 \
        allows two entries to “mutually protect”: “the protected blocks are the same”. Is a \
        method whose exception table has two entries with the same protected block allowed? \
        Both authors raised this and answered alike."
      workingChoice := "Yes. The sentence of §I.12.4.2 is read as saying that each exception \
        entry has exactly one handler; this holds by the form of an entry. Two entries may share \
        a protected block when they mutually protect, as §I.12.4.2.7 states."
      alternatives :=
        [ { reading := "No two entries may have the same protected block: the condition \
              “mutually protect” of §I.12.4.2.7 can then never be met."
            effect := .rejectsMore } ]
      pending := some "No clause cites this finding. It bears on when a method's exception table is allowed, which is a condition on a whole \
        method. The judgment on a whole method is not written yet." }
  | .payloadPerKind =>
    { number := 63
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 2, 7] "paragraph 2, bullet 1 (“Optional: a type token (the type of \
            exception to be handled) or filterstart”)"
        , std .I [12, 4, 2, 7] "paragraph 7 (“only a filtered handler … can have a filter”)"
        , std .II [19, 3] "the production for catch (“catch TypeReference HandlerBlock”)"
        , std .II [19, 4] "the productions for filter" ]
      summary := "§I.12.4.2.7 lists the type token or the filterstart of an entry as optional. Is \
        each optional for every kind of handler, or does a catch handler always have a type \
        token and a filtered handler always a filterstart? Author 2 raised this; author 1 \
        required the datum by the form of a handler without a finding."
      workingChoice := "A catch handler has a type token and a filtered handler a filterstart; a \
        finally or fault handler has neither. “Optional” covers the union of the kinds. The form \
        of `Handler` builds this in."
      alternatives :=
        [ { reading := "A catch handler without a type token, or a filtered handler without a \
              filter, is allowed."
            effect := .acceptsMore } ]
      pending := some "No clause cites this finding. It bears on what an entry of an exception table holds, which the form of `Handler` fixes \
        before any instruction is looked at." }
  | .boundaryAtEnd =>
    { number := 64
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 2, 7] "paragraph 5 (“Each region must begin and end on an instruction \
            boundary.”)"
        , std .III [1, 7, 3] "sentences 2 and 3"
        , std .II [19, 1] "the paragraph after the TryBlock table (“the second label is the \
            instruction just beyond the last one to be protected”)" ]
      summary := "“Instruction boundary” is not defined. Is the address just past the last \
        instruction of the method (the end of the instruction block) a boundary on which a \
        region may end? Both authors raised this and answered alike."
      workingChoice := "Yes. A region ends on a boundary when its end is the address of an \
        instruction or the end of the instruction block. A region begins only at the address of \
        an instruction, since §III.1.7.3 requires its start to be a valid branch target."
      alternatives :=
        [ { reading := "Only the address of an instruction is a boundary, as for a branch target, \
              so no region may end at the end of the method."
            effect := .rejectsMore } ]
      pending := some "No clause cites this finding. It bears on when a method's exception table is allowed, which is a condition on a whole \
        method. The judgment on a whole method is not written yet." }
  | .emptyRegions =>
    { number := 65
      kind := .silent
      about :=
        [ std .I [12, 4, 2, 7] "paragraph 1, sentences 1 and 3"
        , std .III [1, 7, 3] "sentence 3 (“It is invalid for a protected block, filter clause, \
            or handler to end without forming a complete last instruction.”)" ]
      summary := "The texts describe a protected region and a handler region by their first and \
        last instructions, and speak of a region's “complete last instruction”, but no text says \
        whether a region of length 0 is allowed. Both authors raised this and answered alike."
      workingChoice := "A protected block and a handler region shall each contain at least one \
        instruction; one of length 0 makes the method invalid. A filter, when present, is never \
        empty, since filterstart strictly precedes handlerstart."
      convention := some .C2
      alternatives :=
        [ { reading := "A region of length 0 is allowed; it contains no address."
            effect := .acceptsMore } ]
      pending := some "No clause cites this finding. It bears on when a method's exception table is allowed, which is a condition on a whole \
        method. The judgment on a whole method is not written yet." }
  | .sharedEnds =>
    { number := 66
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 2, 7] "paragraph 1 (the tryend and handlerend follow the last \
            instruction) and paragraph 6, bullet 1 (“within a single region of the other entry”)"
        , std .I [12, 4, 2, 8, 2] "paragraph 2, sentence 3 (“An instruction is considered to be \
            within a block even if the source of the instruction is at the very start of that \
            block.”)"
        , std .I [12, 4, 2, 8, 2, 9] "Example 1 (two protected blocks that start at the same \
            instruction, and a handler that ends where the protected block around it ends)" ]
      summary := "The standard uses “within” and “encloses” without defining them. Is an \
        address at the end of a region within it, and may a region within another share its \
        start or its end? Author 2 raised this; author 1 answered alike in its text without a \
        finding."
      workingChoice := "An address is within a region from the region's start, inclusive, up to \
        its end, exclusive. A region is within another when every address within the first is \
        within the second, so the two may share their start, as the two protected blocks of \
        Example 1 do, or their end, as the inner handler and the outer protected block of \
        that example do."
      alternatives :=
        [ { reading := "A region within another shall leave a margin at both ends, which makes \
              the table of Example 1 not well formed."
            effect := .rejectsMore } ] }
  | .absentFilterNesting =>
    { number := 67
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 2, 7] "paragraph 3, sentence 4 (“If there is no filterstart then the \
            filter is empty (hence it does not overlap with any region).”)"
        , std .I [12, 4, 2, 7] "paragraph 6, bullet 1 (“all three regions of one entry shall be \
            within a single region of the other entry”)" ]
      summary := "Two entries nest when “all three regions” of one are within a single region \
        of the other. How does an entry without a filter take part in this test? Author 2 \
        raised this; author 1 answered alike without a finding."
      workingChoice := "An absent filter is the empty region and contributes no address: an entry \
        without a filter nests when its protected block and its handler region are within a \
        single region of the other entry."
      alternatives :=
        [ { reading := "The test needs three actual regions in the inner entry, so that an entry \
              without a filter can never nest within another."
            effect := .rejectsMore } ]
      pending := some "No clause cites this finding. It bears on when a method's exception table is allowed, which is a condition on a whole \
        method. The judgment on a whole method is not written yet." }
  | .tableVerdict =>
    { number := 68
      kind := .silent
      about :=
        [ std .I [12, 4, 2, 7] "paragraphs 3 to 6"
        , std .I [12, 4, 2, 5] "the bullet list after “Some things to notice are”, bullet 1"
        , std .II [19] "paragraph 2, sentence 1"
        , std .III [1, 8, 1] "the last paragraph (“Validity conditions are specified on a \
            per-CIL instruction basis (see §III.3), and on the overall file format in Partition \
            II.”)" ]
      summary := "The conditions on an exception table in §I.12.4.2.7, §I.12.4.2.5, §II.19 and \
        §III.3.34 say “must”, “shall”, “can” and “hence there can only be”. For some a text \
        names the consequence: §III.1.7.3 says “It is invalid …”, §III.3.34 says “It is not \
        valid to embed a try block within a filter block”, and its Correctness paragraph says \
        that “Correct CIL guarantees the control transfer restrictions specified above”. For \
        the conditions stated only in §I.12.4.2.7, §I.12.4.2.5 and §II.19, no text says \
        whether a table that breaks them makes the method invalid or only unverifiable. Both authors raised this and \
        answered alike."
      workingChoice := "Invalid: they are conditions on the form of the method, and those of \
        them for which a text names the consequence (§III.1.7.3, §III.3.34) are conditions of \
        validity."
      alternatives :=
        [ { reading := "Unverifiable: the method is correct CIL outside the verifiable subset."
            effect := .verdictOnly } ]
      pending := some "No clause cites this finding. It bears on when a method's exception table is allowed, which is a condition on a whole \
        method. The judgment on a whole method is not written yet." }
  | .orderingScope =>
    { number := 69
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 2, 5] "the bullet list after “Some things to notice are”, bullet 1 \
            (“If handlers are nested, the most deeply nested try blocks shall come before the \
            try blocks that enclose them.”)" ]
      summary := "Which pairs of entries does the ordering condition bind, and is it a condition \
        at all? It speaks of nested handlers, but of try blocks that enclose try blocks; and it \
        stands in a list of “things to notice”. Both authors raised this and answered alike."
      workingChoice := "It is a condition. It binds a pair of entries when the protected block of \
        one lies within the protected block of the other and the two are not the same: that \
        entry shall come first. An entry nested only within a handler of another is not bound."
      alternatives :=
        [ { reading := "It binds every pair of entries that nest in the sense of §I.12.4.2.7: an \
              entry nested within any region of another entry (for example within its handler) \
              shall come before it."
            effect := .rejectsMore }
        , { reading := "It binds only the most deeply nested try blocks of all, and leaves the \
              order of the intermediate ones free."
            effect := .acceptsMore }
        , { reading := "It is a remark on how the search of §I.12.4.2.5 works and puts no \
              condition on the table."
            effect := .acceptsMore } ]
      pending := some "No clause cites this finding. It bears on when a method's exception table is allowed, which is a condition on a whole \
        method. The judgment on a whole method is not written yet." }
  | .handlerStarts =>
    { number := 70
      kind := .ambiguous
      about :=
        [ std .II [19] "paragraph 2, sentence 1 (“No two handlers (fault, filter, catch, or \
            finally) can have the same starting address.”)"
        , std .I [12, 4, 2, 7] "paragraph 6" ]
      summary := "§II.19 says: “No two handlers (fault, filter, catch, or finally) can have the \
        same starting address.” §I.12.4.2.7 does not forbid it: an entry nested within the \
        handler of another may have its handler start where the enclosing handler starts. Is the \
        sentence of §II.19, in the chapter on assembler syntax, a condition on the exception \
        table; and does “filter” in it, named among the handlers, mean a filtered handler, or a \
        filter? Both authors raised this and answered alike, comparing the starts of handler \
        regions only."
      workingChoice := "It is a condition on the table: the handler regions of two distinct \
        entries do not start at the same address. “filter” names the kind of handler (a \
        filtered handler); the start of a filter is not a handler's starting address."
      alternatives :=
        [ { reading := "The start of a filter also counts as a handler's starting address, so no \
              filter may start where another filter or a handler starts."
            effect := .rejectsMore }
        , { reading := "The sentence binds only assembler source (ilasm), and puts no condition \
              on the exception table."
            effect := .acceptsMore } ]
      pending := some "No clause cites this finding. It bears on when a method's exception table is allowed, which is a condition on a whole \
        method. The judgment on a whole method is not written yet." }
  | .fallThroughVerdict =>
    { number := 71
      kind := .silent
      about :=
        [ std .I [12, 4, 2, 8, 1] "the paragraph “Entry to protected blocks can be accomplished \
            by fall-through, at which time the evaluation stack shall be empty.”"
        , std .I [12, 4, 2, 8, 1] "the paragraph “Exit from protected blocks, filters, or \
            handlers cannot be accomplished via fall through.”"
        , std .III [3, 35] "Description (“it is not valid to “fall out” of a finally (or fault) \
            block”)"
        , std .III [3, 34] "Description (“Control cannot be transferred out of a filter block \
            except through the use of a throw instruction or executing the final endfilter \
            instruction.”) and Correctness" ]
      summary := "Of the restrictions on fall through in §I.12.4.2.8.1, only the one on \
        entering a filter or handler says what breaking it makes the code (“it is not valid”). \
        Partition III settles two more cases. §III.3.35 says that “it is not valid to “fall \
        out” of a finally (or fault) block”. §III.3.34 says that control cannot be transferred \
        out of a filter except by a throw or by the final endfilter, and its Correctness \
        paragraph makes that a condition of correct CIL. Is code that enters a protected block \
        by fall through with a non-empty stack, or leaves a protected block, a catch handler or \
        a filtered handler by fall through, invalid or only unverifiable? Author 1 raised \
        this; author 2 made both invalid without a finding."
      workingChoice := "Invalid, like the restriction beside them, and like every rule of \
        §I.12.4.2.8.2 (“valid with respect to exception-handling”)."
      alternatives :=
        [ { reading := "Unverifiable, in the cases the question names; falling out of a \
              filter, or of a finally or fault handler, is invalid under both readings."
            effect := .verdictOnly } ]
      pending := some "No clause cites this finding. It bears on the restrictions on fall through, which are about an instruction, the one after \
        it and the blocks around the two, and so on a whole method. The judgment on a whole \
        method is not written yet." }
  | .branchToTryStartStack =>
    { number := 72
      kind := .silent
      about :=
        [ std .I [12, 4, 2, 8, 1] "the paragraph “Entry to protected blocks can be accomplished \
            by fall-through, at which time the evaluation stack shall be empty.”"
        , std .I [12, 4, 2, 8, 2, 7] "target, rule 1" ]
      summary := "A protected block may be entered by fall through only with an empty evaluation \
        stack. A branch to its first instruction is also allowed; no text says whether the stack \
        must then be empty. Both authors raised this and answered alike."
      workingChoice := "The rules for branches put no condition on the stack; the text states the \
        condition for fall through only. (Convention C-2 does not apply: the use is defined, and \
        the text is silent only about a further condition.)"
      alternatives :=
        [ { reading := "Entry to a protected block by a branch also requires an empty evaluation \
              stack."
            effect := .rejectsMore } ] }
  | .branchIntoTry =>
    { number := 73
      kind := .conflict
      about :=
        [ std .I [12, 4, 2, 8, 2, 7] "target, rule 1 and the note after rule 2 (“Code can branch \
            to the first instruction of a protected block, but not into the middle of one.”)"
        , std .I [12, 4, 2, 8, 2, 9] "Examples 1 and 2"
        , std .III [3, 15] "Description (“Control transfers into and out of try, catch, filter, \
            and finally blocks cannot be performed by this instruction.”); the same sentence is \
            in §III.3.5 to §III.3.14, §III.3.17, §III.3.18 and §III.3.66" ]
      summary := "Partition I allows a branch from outside a protected block to its first \
        instruction. The pages of Partition III for br, the conditional branches and switch say \
        that “control transfers into … try … blocks cannot be performed by this instruction”, \
        with no exception for the first instruction, and their Correctness paragraphs make this a \
        condition of correct CIL. Both authors raised this and answered alike."
      workingChoice := "Partition I: a branch may target the first instruction of a protected \
        block from outside it. The rule of Partition I is the detailed one, the pages of \
        Partition III refer to it (“see Partition I for details”), and its Examples 1 and 2 \
        apply it."
      alternatives :=
        [ { reading := "Partition III: no branch may enter a protected block, even at its first \
              instruction (`BranchNoEntryIII`)."
            effect := .rejectsMore } ] }
  | .rethrowFilteredHandler =>
    { number := 74
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 2, 8, 2, 2] "source, rule 1 (“Shall be enclosed in a catch handler”)"
        , std .III [4, 24] "Description, sentence 1, and Correctness"
        , std .I [12, 4, 2, 7] "paragraph 2, bullet 3 (“There are four kinds of handler \
            regions: catch handlers, filtered handlers, finally handlers, and fault handlers.”)"
        , std .I [12, 4, 2, 5] "paragraph 2, the second item of the search (“Is a catch handler \
            block and”)" ]
      summary := "Does “catch handler” in the rule for rethrow include a filtered handler? \
        §I.12.4.2.7 counts catch handlers and filtered handlers as distinct kinds, and the rules \
        for leave name both where they mean both; but §I.12.4.2.5 calls every handler that the \
        search may choose a “catch handler block”. Both authors raised this and answered alike."
      workingChoice := "No: only a catch handler (a typed handler) satisfies the rule; a rethrow \
        within a filtered handler and no catch handler is invalid."
      alternatives :=
        [ { reading := "A filtered handler is a catch handler for this rule."
            effect := .acceptsMore } ] }
  | .innermost =>
    { number := 75
      kind := .silent
      about :=
        [ std .I [12, 4, 2, 8, 2, 6] "source, rule 1 (“The innermost enclosing protected block, \
            filter, or handler shall be a finally or fault handler”)"
        , std .I [12, 4, 2, 8, 2, 5] "the second note (“the innermost exception-handling block \
            enclosing an endfilter instruction shall be a filter”)" ]
      summary := "“Innermost enclosing” block is not defined. Author 1 raised this; author 2 \
        took the same reading under its finding on shared ends. By author 1's argument, not \
        proved, the readings differ only on tables that break the nesting rules of §I.12.4.2.7, \
        and whether such a table is valid is finding F-068."
      workingChoice := "A block that encloses the address and whose region lies within the region \
        of every block that encloses the address (a least block under inclusion of regions). \
        Where no such block exists, there is no innermost block and the rule fails."
      alternatives :=
        [ { reading := "A block that encloses the address such that no other block that encloses \
              it lies strictly within it (a minimal block). By author 1's argument, not proved, \
              it differs from the working choice only for tables in which two enclosing blocks \
              overlap without one lying within the other, which the conditions on the table \
              reject."
            effect := .acceptsMore } ] }
  | .enclosingProtectedBlock =>
    { number := 76
      kind := .silent
      about :=
        [ std .I [12, 4, 2, 8, 2, 8] "source, rule 2 (“within an enclosing protected block”)"
        , std .I [12, 4, 2, 8, 2, 8] "source, rule 3 (“within a protected block that encloses \
            the catch handler or filtered handler”)" ]
      summary := "In leave source rule 2, an “enclosing protected block” is not said to enclose \
        anything in particular: the protected block under consideration, or the source of the \
        leave? Author 1 raised this; author 2 took the same side without a finding. By author 1's \
        argument, not proved, the readings differ only on tables that break the nesting rules of \
        §I.12.4.2.7, and whether such a table is valid is finding F-068."
      workingChoice := "A protected block whose region contains the region of the protected block \
        under consideration (the one that encloses the source), as rule 3 says outright for a \
        catch handler (“a protected block that encloses the catch handler”)."
      alternatives :=
        [ { reading := "Any protected block that encloses the source of the leave. By author 1's \
              argument, not proved, it differs from the working choice only for tables in which \
              two protected blocks overlap without one lying within the other, which the \
              conditions on the table reject."
            effect := .acceptsMore } ] }
  | .associatedHandler =>
    { number := 77
      kind := .ambiguous
      about :=
        [ std .I [12, 4, 2, 8, 2, 8] "source, rule 3 (“within the associated protected block”) \
            and target, rule 2 (“within the associated catch handler or filtered handler”)"
        , std .I [12, 4, 2, 7] "paragraph 6, bullet 3 (“They mutually protect: the protected \
            blocks are the same”)"
        , std .III [3, 46] "Description, the sentence “To ease code generation for exception \
            handlers it is valid from within a catch block to use a leave instruction to transfer \
            control to any instruction within the associated try block.”" ]
      summary := "When entries mutually protect, they have the same protected block and several \
        handlers. Is each of those handlers “the associated catch handler or filtered handler” of \
        the shared protected block, or only the handler of the same entry? Both authors raised \
        this and answered alike; the earlier worked rule for leave read it the same way."
      workingChoice := "Each of them: a handler is associated with every protected block whose \
        region is the protected region of the handler's entry. A protected block is identified \
        by its region."
      alternatives :=
        [ { reading := "Only the handler of the same entry. Since the target rules are applied \
              for every enclosing protected block, and the shared block appears once per entry, \
              a leave from one of the handlers into the middle of the shared protected block then \
              fails for the other entries."
            effect := .rejectsMore } ] }
  | .associatedTryPermission =>
    { number := 78
      kind := .ambiguous
      about :=
        [ std .III [3, 46] "Description, the sentence “To ease code generation for exception \
            handlers it is valid from within a catch block to use a leave instruction to transfer \
            control to any instruction within the associated try block.”"
        , std .I [12, 4, 2, 8, 2, 8] "source, rule 3"
        , std .I [12, 4, 2, 8, 2, 9] "Example 3" ]
      summary := "§III.3.46 says that it is valid to leave from a catch block to any instruction \
        within the associated try block. Does that permission override the rules for the other \
        blocks that enclose the source or the target? Author 2 raised this; author 1 took the \
        same side without a finding."
      workingChoice := "No. Every rule holds for every block that encloses the source or the \
        target, as Example 3 applies them: the leave at EX4 is invalid although its target is \
        within the protected block associated with the outer catch handler."
      alternatives :=
        [ { reading := "The permission has priority: a leave from a catch handler to any \
              instruction of its associated protected block is valid, which admits the leave at \
              EX4 of Example 3 and a leave into the middle of a nested protected block. Read to \
              the letter, it also admits a leave to a handler nested in that protected block, and \
              a leave out of a finally handler that is nested in the catch handler, although the \
              sentence before the permission in §III.3.46 says “It is not valid to use a leave \
              instruction to exit a finally block.”"
            effect := .acceptsMore } ] }
  | .finallyLastInstruction =>
    { number := 79
      kind := .conflict
      about :=
        [ std .II [19, 5] "the sentence after the grammar (“The last possible CIL instruction \
            that can be executed in a finally handler shall be endfinally.”)"
        , std .II [19, 6] "the sentence after the grammar (“The last possible CIL instruction \
            that can be executed in a fault handler shall be endfault.”)"
        , std .I [12, 4, 2, 8, 2, 6] "the second note (“a finally or fault handler might not \
            require an endfinally/endfault at all if all control-flow paths terminate through \
            other means. This can happen if, for example, the finally or fault handler \
            throws.”)"
        , std .III [3, 35] "Description (“Control cannot be transferred out of a finally (or \
            fault) block except through the use of a throw instruction or executing the \
            endfinally (or endfault) instruction.”)" ]
      summary := "§II.19.5 and §II.19.6 say the last instruction that can be executed in a \
        finally (fault) handler shall be endfinally (endfault). Partition I and §III.3.35 allow \
        a finally or fault handler to be left by throw. Both authors raised this and answered \
        alike; author 2 also stated the requirement as a predicate."
      workingChoice := "The requirement binds each normal completion of a finally or fault \
        handler: where the handler returns control to the exception mechanism, the instruction \
        is endfinally or endfault (`HandlerEndsNormally`). A path that ends by throw needs no \
        endfinally, and a handler may contain none."
      alternatives :=
        [ { reading := "§II.19.5 read as a rule on every path: every path through a finally or \
              fault handler shall end in endfinally, so a throw that leaves the handler is \
              invalid."
            effect := .rejectsMore }
        , { reading := "§II.19.5 read lexically: the last instruction of a finally or fault \
              handler shall be endfinally, even where no path reaches it."
            effect := .rejectsMore } ] }
  | .undefinedResults =>
    { number := 80
      kind := .ambiguous
      about :=
        [ std .III [4, 24] "Correctness (“If a rethrow occurs elsewhere, an exception will be \
            thrown, but precisely which exception, is undefined”)"
        , std .III [3, 37] "Description (“The jmp instruction cannot be used to transferred \
            control out of a try, filter, catch, fault or finally block; or out of a synchronized \
            region. If this is done, results are undefined.”), Correctness and Verifiability"
        , std .III [1, 8] "the paragraph beginning “The verifiability section of each operation \
            description” (“The operation of CIL sequences that do not meet the CIL correctness \
            requirements is unspecified.”)" ]
      summary := "Both authors made a rethrow outside a catch handler, and a jmp out of a \
        protected block, filter or handler, invalid, and neither recorded a finding. But the texts \
        say what happens then: for rethrow “an exception will be thrown, but precisely which \
        exception, is undefined”; for jmp “results are undefined”. Do these sentences make the \
        code invalid, or do they describe correct code whose effect is left open?"
      workingChoice := "Invalid. Each sentence stands beside a Correctness paragraph that asks \
        correct CIL to obey the restriction, and the operation of a sequence that does not meet \
        the correctness requirements is unspecified (§III.1.8); “undefined” says no more than \
        that."
      alternatives :=
        [ { reading := "A rethrow outside a catch handler is correct CIL that throws some \
              exception: the rule for rethrow rejects nothing."
            effect := .acceptsMore }
        , { reading := "A jmp out of a protected block, filter or handler is correct CIL with an \
              unspecified result. Since jmp “is never verifiable” (§III.3.37, Verifiability), \
              this changes only the verdict, from invalid to unverifiable."
            effect := .verdictOnly } ] }

def FindingId.all : List FindingId :=
  [ .rethrowEmbeddedHandler, .rethrowFilterInCatch, .handlersPerBlock, .payloadPerKind
  , .boundaryAtEnd, .emptyRegions, .sharedEnds, .absentFilterNesting, .tableVerdict
  , .orderingScope, .handlerStarts, .fallThroughVerdict, .branchToTryStartStack
  , .branchIntoTry, .rethrowFilteredHandler, .innermost, .enclosingProtectedBlock
  , .associatedHandler, .associatedTryPermission, .finallyLastInstruction, .undefinedResults ]

instance : Findings FindingId where
  info := FindingId.info
  all := FindingId.all

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

/-- Every finding's effects are established. -/
theorem effectsEstablished :
    FindingId.all.all (fun f => (FindingId.info f).effectsEstablished) = true := by decide

/-- The findings are numbered 60 to 80, in order. -/
theorem numbered :
    FindingId.all.map (fun f => (FindingId.info f).number) = (List.range 21).map (· + 60) := by
  decide

end Codicil.Exceptions
