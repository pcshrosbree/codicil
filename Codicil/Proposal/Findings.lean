import Codicil.Proposal.Rules

/-!
# Format proposal: findings met while writing the worked rules

A finding is a place where the admitted sources are silent, ambiguous or in
conflict. Findings are data, like sources, so that the list in the documentation
is generated and cannot drift from the rules.

Each finding names the clauses that carry its working choice, so an accepted
instruction can report every open choice it rests on.

These are first observations by one reader, recorded to show the form; each is a
question until it is ruled on.
-/

namespace Codicil.Proposal

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Source :=
  .standard p sect para

/-- The findings met while writing the worked rules. -/
def findings : List (Finding ClauseId) :=
  [ { id := "F-001"
      kind := .ambiguous
      about :=
        [ std .III [1, 8] "paragraph 5"
        , std .III [3, 63] "Description, sentence 2"
        , std .III [3, 19] "Correctness"
        , std .III [4, 2] "Correctness"
        , std .III [3, 42] "Correctness, sentence 1"
        , std .I [12, 4, 1, 4] "item 1"
        , std .I [12, 3, 2, 1] "the item beginning \"When a method is called\""
        , std .III [1, 6] "Table III.9 (informative)"
        , .augment "Implict argument coercion rules" "Implict argument coercion rules"
            .III [1, 6] ]
      summary := "The standard does not say, in general, when a wrong operand type makes an \
        instruction invalid and when it makes it only unverifiable. Paragraph 5 of §III.1.8 \
        requires the stack to \"correspond to the types shown in the stack transition \
        diagram\". But most diagrams name items without giving types. The description of \
        stloc says the type of value \"shall match\" the local's type. The Correctness \
        paragraph of call asks for \"the correct number and type of arguments\", that of \
        callvirt that \"the values on the stack correspond to the types of the parameters \
        of the method being called\", and that of ldind that the instruction be used \"in a \
        manner consistent with the type of the pointer\". None says at which level of type \
        it is stated, or by what relation. The two paragraphs on calls add that correct CIL \
        \"also allows a native int to be passed as a byref (&)\", which can be read as \
        saying that correct CIL allows the argument types that verified CIL allows and that \
        one more. Two places in Partition I do name a kind of type: §I.12.4.1.4 says that \
        \"For methods on objects (including boxed value types), the this pointer is of type \
        O (object reference)\", and §I.12.3.2.1 says that an unmanaged pointer may match a \
        parameter that requires a managed pointer, and that \"The reverse, however, is not \
        permitted\". The worked rules state neither. Table III.9, in §III.1.6, \
        would settle the matter for call, but it is informative. The augments document \
        casts doubt on that section as a whole: \"Implicit argument coercion as defined in section III.1.6 \
        does not match with existing practice in CLR runtimes.\" It then gives one example, \
        introduced by \"Notably\", and no replacement wording. So it gives nothing that can \
        be applied, and it does not make the table normative."
      workingChoice := "An instruction that fails a verifier-assignable-to condition is \
        unverifiable. An instruction is invalid if a stack item it needs is missing, if an \
        operand has a type that an operand type table marks ✗, or if an operand is not of \
        the kind the Description names. The requirements on type that the Correctness \
        paragraphs of call, callvirt and ldind state in general words have no clause of \
        their own. So an argument that is not verifier-assignable-to its parameter is \
        reported as unverifiable, also where the other reading of those paragraphs would \
        make it invalid."
      clauses :=
        [ .stloc_assignable, .add_valid, .call_this, .call_args, .callvirt_this, .callvirt_args
        , .ldind_address, .ldind_assignable, .constrained_ptr_byref, .constrained_ptr_type
        , .constrained_args ] }
  , { id := "F-002"
      kind := .conflict
      about :=
        [ std .III [2, 6] "Description, paragraph 2"
        , std .III [2, 6] "Correctness and Verifiability"
        , std .III [2, 5] "Correctness and Verifiability"
        , std .III [2] "paragraph 1" ]
      summary := "For volatile., the Description says the prefix \"shall\" immediately precede \
        one of the listed instructions, while the Correctness and Verifiability paragraph says \
        it \"should\" be followed by one. The corresponding paragraph for unaligned. says \
        \"shall\"."
      workingChoice := "Read \"should\" as \"shall\": volatile. before an instruction that is \
        not in the list is invalid, as §III.2, paragraph 1, says of every prefix."
      clauses := [.volatile_follows] }
  , { id := "F-003"
      kind := .ambiguous
      about :=
        [ std .III [2] "paragraph 1"
        , std .III [2, 6] "Description, paragraph 2"
        , std .III [1, 7, 1] "paragraph 4" ]
      summary := "The standard never says whether the same prefix may appear twice on one \
        instruction (volatile. volatile. ldind.i4). Two places lean towards forbidding it: \
        §III.2 says a prefix must be immediately followed \"by one of the instructions it is \
        permitted to precede\", and §III.2.6 names only unaligned. as a prefix that volatile. \
        may be combined with. One place leaves room for it: §III.1.7.1 treats an instruction \
        and its prefixes as one instruction. Nothing forbids the repetition in so many words."
      workingChoice := "A repeated volatile. prefix is invalid, by convention C-2 of \
        [the conventions](../conventions.md): where the admitted sources do not say what a \
        use means or whether it is allowed, it is invalid."
      clauses := [.volatile_repeat] }
  , { id := "F-004"
      kind := .silent
      about := [ std .III [3, 46] "Verifiability", std .III [1, 8] "whole section" ]
      summary := "The Verifiability paragraph of leave says only \"See §III.1.8 for details\", \
        and §III.1.8 does not mention leave. The conditions on leave are in §I.12.4.2.8.2.8, \
        which states them as conditions of validity."
      workingChoice := "Every condition of §I.12.4.2.8.2.8 is a validity condition; leave has \
        no further verifiability condition."
      clauses :=
        [ .leave_target, .leave_src_handler, .leave_src_protected, .leave_src_catch
        , .leave_tgt_handler, .leave_tgt_protected ] }
  , { id := "F-005"
      kind := .ambiguous
      about := [ std .I [12, 4, 2, 8, 2, 8] "source, rules 2 and 3" ]
      summary := "The phrase \"the first instruction of a disjoint protected block\" does not \
        say what the \
        block is disjoint from. In source rule 2 of §I.12.4.2.8.2.8, the block is presumably \
        disjoint from the protected block that contains the source, the leave instruction. In \
        source rule 3 the source is in a handler, and the candidates are that handler, its \
        associated protected block, or the whole exception entry. §I.12.4.2.7 defines \
        \"disjoint\" for pairs of exception entries, not for pairs of blocks."
      workingChoice := "The protected block in that phrase is disjoint from the block that \
        contains the source: in rule 2 the protected block that contains it, and in rule 3 the \
        handler that contains it. Two blocks are disjoint when they share no address."
      clauses := [.leave_src_protected, .leave_src_catch] }
  , { id := "F-006"
      kind := .ambiguous
      about :=
        [ std .III [3, 43] "Verifiability, sentence 1"
        , std .III [1, 8, 1, 1] "paragraph 2 and the rationale after it" ]
      summary := "A verifiable method \"shall have the localsinit bit set\", yet a CLI may \
        accept a method without the bit by performing definite-assignment analysis, which the \
        standard does not define. Whether a load from a local in a method without localsinit is verifiable \
        therefore depends on an analysis left to the implementation."
      workingChoice := "No definite-assignment analysis: without localsinit, ldloc is \
        unverifiable."
      clauses := [.ldloc_init] }
  , { id := "F-007"
      kind := .silent
      about :=
        [ std .III [1, 5] "paragraph 1 and Table III.2"
        , std .I [12, 1] "the sentence beginning \"User-defined value types can appear\"" ]
      summary := "The operand type tables have rows and columns for six types. Neither a \
        user-defined value type nor a typed reference on the stack has a row or column. \
        §I.12.1 says of user-defined value types that \"the only built-in operations on them \
        are those that compute their address and copy them between the stack and memory\", \
        which leaves arithmetic out. But no place says whether an arithmetic instruction \
        applied to such an operand is invalid or only unverifiable, and for a typed \
        reference the standard says nothing."
      workingChoice := "Such an instruction is invalid, as if its cell were marked ✗."
      clauses := [.add_tracked] }
  , { id := "F-008"
      kind := .conflict
      about :=
        [ std .III [1, 8, 1, 3] "paragraph 2 (\"the compatibility function defined in \
            §III.1.8.1.2.2\")"
        , std .III [1, 8, 1, 2, 3] "whole section"
        , std .III [1, 8, 1, 2] "paragraph 1" ]
      summary := "The merge rules, and the introduction to the verification type system, cite \
        §III.1.8.1.2.2 for the type compatibility rules. That subclause is about \
        controlled-mutability managed pointers; the relation is defined in §III.1.8.1.2.3."
      workingChoice := "Read both citations as §III.1.8.1.2.3."
      clauses := []
      pending := some "The merge of stack states where control-flow paths meet is not yet \
        written, and none of the rules written so far uses it." }
  , { id := "F-009"
      kind := .ambiguous
      about :=
        [ std .III [1, 8] "paragraph 5, sentence 1"
        , std .III [3, 19] "Verifiability, item (a)"
        , std .III [3, 19] "Description, paragraph 1"
        , std .III [4, 2] "Correctness, sentence 1" ]
      summary := "Under Verifiability, call lists \"method refers to a valid methodref, \
        methoddef, or methodspec token\" among the things verification checks. Read alone, \
        that makes a bad token only unverifiable. But §III.1.8 says that \"The verifiability \
        section of each operation description specifies requirements both for correct CIL \
        generation and for verification\", and item (a) does not say which of the two it is. \
        And the Description defines call only for a \
        token that names a method, so it gives no meaning to a call whose token names none. \
        For callvirt the standard differs. Its \
        Correctness paragraph says that correct CIL \"ensures that the destination method \
        exists\", so for callvirt a bad token is plainly invalid, and the callvirt token \
        raises no finding."
      workingChoice := "A token that does not refer to a method makes the call invalid."
      clauses := [.call_token] }
  , { id := "F-010"
      kind := .conflict
      about :=
        [ std .III [3, 46] "Description, paragraph 2"
        , std .I [12, 4, 2, 8, 2, 8] "source, rule 1, and the note after it" ]
      summary := "According to its description, leave \"can be used to exit a try, filter, or \
        catch block\". Partition I disagrees. Its §I.12.4.2.8.2.8 says that if the source is \
        within a filter the target shall be within the same filter. The note that follows \
        says control \"cannot be transferred out of a filter, fault handler, or finally \
        handler via the leave(.s) instruction\"."
      workingChoice := "Follow §I.12.4.2.8.2.8, which states the rule: leave cannot exit a \
        filter."
      clauses := [.leave_src_handler] }
  , { id := "F-011"
      kind := .ambiguous
      about :=
        [ std .III [3, 42] "Description, paragraph 1"
        , std .III [3, 62] "Description, paragraph 1" ]
      summary := "The description of ldind gives addr as \"an unmanaged pointer, native int, or \
        managed pointer, &\", as if an unmanaged pointer and a native int were different stack \
        types. The description of stind gives its address as \"an unmanaged pointer, type \
        native int, or managed pointer, type &\"."
      workingChoice := "An unmanaged pointer on the stack has type native int, as stind says. \
        ldind accepts as an address a managed pointer or a native int."
      clauses := [.ldind_address] }
  , { id := "F-012"
      kind := .conflict
      about :=
        [ std .III [2, 6] "Stack Transition"
        , std .III [2, 6] "Description, paragraph 2, last sentence" ]
      summary := "The stack transition of volatile. is \"…, addr → …, addr\". The Description \
        also allows the prefix on ldsfld and stsfld, which take no address from the stack."
      workingChoice := "The diagram is read as saying that the prefix itself leaves the stack \
        unchanged, whatever the instruction that follows takes from it."
      clauses := [.volatile_transparent] }
  , { id := "F-013"
      kind := .ambiguous
      about :=
        [ std .III [2, 1] "Verifiability, sentences 2 and 3"
        , std .III [1, 8, 1, 2, 3] "rules 6 and 7" ]
      summary := "For constrained. callvirt the standard says the rules of callvirt \"apply \
        after the ptr transformation\". It adds that this \"is equivalent to requiring that \
        a boxed thisType must be a subclass of the class which method belongs to\". \"Subclass\" is \
        not one of the standard's type relations, and read literally it leaves out a method \
        that belongs to an interface thisType implements."
      workingChoice := "\"Subclass of\" is read as verifier-assignable-to. Under that relation \
        a boxed type is verifier-assignable-to its base class and to the interfaces it \
        implements."
      clauses := [.constrained_this] }
  , { id := "F-014"
      kind := .conflict
      about :=
        [ .augment "Backward branch constraints" "Backward branch constraints" .III [1, 7, 5]
        , std .III [1, 7, 5] "whole section" ]
      summary := "The augments document says that “Section \"II.1.7.5 Backward branch \
        constraints\" is deleted”. The section with that title is §III.1.7.5, not a section \
        of Partition II."
      workingChoice := "Read as §III.1.7.5: that section is deleted."
      clauses := []
      pending := some "§III.1.7.5 bears on the verification of a method as a whole. The rule \
        for that is not yet written, and none of the rules written so far cites the \
        section." }
  , { id := "F-015"
      kind := .conflict
      about :=
        [ .augment "Unsigned data conversion with overflow detection"
            "III.3.19, conv.ovf.to type.un (page 354)" .III [3, 29]
        , std .III [3, 29] "whole section"
        , std .III [3, 19] "whole section" ]
      summary := "A heading of the augments document reads \"III.3.19, conv.ovf.to type.un \
        (page 354)\". §III.3.19 is call. Both the instruction the heading names and the page \
        it gives are those of §III.3.29, `conv.ovf.<to type>.un`."
      workingChoice := "Read as §III.3.29. The text under the heading does not amend call."
      clauses := []
      pending := some "No rule for `conv.ovf.<to type>.un` is written yet." }
  , { id := "F-016"
      kind := .conflict
      about :=
        [ .augment "Signatures" "5. TypeSpecs can encode more than specified" .II [23, 2, 14]
        , std .II [23, 2, 12] "whole section" ]
      summary := "Under \"Signatures\", items 3 and 5 of the augments document refer to \
        \"II.23.21.12\" for the grammar of Type. The grammar of Type is §II.23.2.12."
      workingChoice := "Read as §II.23.2.12."
      clauses := []
      pending := some "The signature grammars define metadata, which the checker takes as \
        given. No rule cites them." }
  , { id := "F-017"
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
        Partition and in Partition III\". Read together, a call instruction whose method is \
        abstract is not valid CIL. §III.3.19 lists \"the method is not abstract\" among \
        the things verification checks. That does not settle the verdict by itself: §III.1.8 \
        says that \"The verifiability section of each operation description specifies \
        requirements both for correct CIL generation and for verification\", and item (e) \
        does not say which of the two it is. The augments document amends the first paragraph of §II.15.2 for \
        static methods of interfaces; the rule written so far covers no such method."
      workingChoice := "A call instruction whose method is abstract is invalid."
      clauses := [.call_not_abstract] }
  , { id := "F-018"
      kind := .conflict
      about :=
        [ std .II [13, 3] "paragraph 1, last sentence"
        , std .II [13, 3] "Table II.2, the row for callvirt"
        , std .III [2, 1] "Description, the sentence \"Normally the callvirt instruction is \
            not valid on value types.\""
        , std .III [4, 2] "Description, the note on calls to methods on value types"
        , std .I [4, 2] "the sentence \"Unless text is identified as being informative, it is \
            normative.\"" ]
      summary := "§II.13.3 says that \"The callvirt instruction shall not be used with \
        unboxed value types (see Partition I), but it can be used on boxed value types.\" \
        §III.2.1 says that \"Normally the callvirt instruction is not valid on value \
        types.\" Yet the description of callvirt itself has the note \"For calls to methods \
        on value types, the this pointer may be a managed pointer, not an instance \
        reference\". That passage is a note, and so informative. But Table II.2, in \
        §II.13.3 itself, gives \"managed pointer to value type\" as the type of this for \
        callvirt on an instance method of a value type, boxed or unboxed. So Partition II \
        does not say plainly what it is for callvirt to be used with an unboxed value type: \
        that the method belongs to a value type, or that obj is a managed pointer to one."
      workingChoice := "The rule for callvirt has no condition about value types. It accepts \
        a call whose obj is verifier-assignable-to the this type of the method's signature, \
        and for a method of a value type that this type is a managed pointer to the value \
        type."
      clauses := [.callvirt_this] }
  , { id := "F-019"
      kind := .conflict
      about :=
        [ std .I [12, 4, 1, 3] "paragraph 1, sentence 3"
        , std .III [4, 2] "Description, paragraph 1, sentence 3" ]
      summary := "The description of callvirt says that \"callvirt can be used to call both \
        virtual and instance methods\", and sends the reader to §I.12.4.1.3 for how the \
        method is found. That section says: \"The method token shall refer to a virtual \
        method on a class that is a direct ancestor of the class of the first argument.\" \
        Read alone, it forbids callvirt on a method that is not virtual, and on a method of \
        an interface, which is no ancestor of a class."
      workingChoice := "§III.4.2 is followed: the method need not be virtual. That the method \
        belongs to a type the first argument's type derives from or implements is left to \
        the condition on the type of obj."
      clauses := [.callvirt_token, .constrained_method] }
  , { id := "F-020"
      kind := .conflict
      about :=
        [ std .III [3, 34] "Description, the sentence beginning \"In particular\""
        , std .III [3, 35] "Description, the sentence beginning \"In particular\""
        , std .I [12, 4, 2, 8, 2, 8] "source, rule 1"
        , std .I [12, 4, 2, 8, 2] "the sentence in parentheses beginning \"Obviously\"" ]
      summary := "The description of endfilter says that \"it is not valid to execute a ret or \
        leave instruction within a filter block\", and that of endfinally that it is not \
        valid \"to execute a ret or leave instruction within a finally (or fault) block\". \
        Yet source rule 1 of §I.12.4.2.8.2.8 allows a leave whose source is within a filter, \
        fault handler or finally handler, if its target is within the same one. \
        §I.12.4.2.8.2 says that an instruction its rules allow \"shall still follow all other \
        validity rules\". Read together, no leave within such a region is valid, and source \
        rule 1 never allows one."
      workingChoice := "The rule written so far follows source rule 1 alone: it accepts a \
        leave within a filter, fault handler or finally handler whose target is within the \
        same one. That accepts what the descriptions of endfilter and endfinally call not \
        valid, and it is listed as an open point against the rule."
      clauses := [.leave_src_handler] }
  ]

/-- The open choices an instruction rests on when it is accepted: the clauses of
its rule that rest on a convention, or that carry the working choice of a
finding. -/
def Instr.restsOn (i : Instr) : List ClauseId :=
  i.shape.clauses.filter fun c =>
    c.isConvention || findings.any (fun f => f.clauses.contains c)

/-- The findings whose working choices an accepted instruction rests on. -/
def Instr.openFindings (i : Instr) : List String :=
  (findings.filter fun f => f.clauses.any fun c => i.shape.clauses.contains c).map (·.id)

/-- Every convention is recorded by a finding. -/
theorem every_convention_has_a_finding :
    ∀ c ∈ ClauseId.all, c.isConvention = true → findings.any (fun f => f.clauses.contains c) = true := by
  decide

/-- Every finding names a clause, or says why it names none yet. -/
theorem every_finding_has_a_clause :
    ∀ f ∈ findings, f.clauses ≠ [] ∨ f.pending.isSome = true := by
  decide

/-- Every citation of the augments document by a finding names a heading that is
in the table, under its area, for a section that heading amends. -/
theorem finding_augments_known :
    ∀ f ∈ findings, f.about.all Source.augmentKnown = true := by
  decide

/-- Every finding the table of augment headings names is recorded. -/
theorem augment_findings_recorded :
    augments.all (fun a =>
      a.amends.all fun x =>
        match x.finding with
        | some id => findings.any fun f => f.id == id
        | none => true) = true := by
  decide

end Codicil.Proposal
