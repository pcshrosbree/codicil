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
        , std .III [3, 19] "Correctness, sentence 1"
        , std .III [1, 6] "Table III.9 (informative)"
        , .augment "Implict argument coercion rules" "Implict argument coercion rules"
            .III [1, 6] ]
      summary := "The standard does not say, in general, when a wrong operand type makes an \
        instruction invalid and when it makes it only unverifiable. Paragraph 5 of §III.1.8 \
        requires the stack to \"correspond to the types shown in the stack transition \
        diagram\". But most diagrams name items without giving types. The description of \
        stloc says the type of value \"shall match\" the local's type. The description of \
        call asks for \"the correct number and type of arguments\". Table III.9, which would \
        settle the matter for call, is informative. The augments document \
        says of §III.1.6 only that one of its conversions does not match practice; it does \
        not make the table normative."
      workingChoice := "A failed verifier-assignable-to condition is unverifiable. A missing \
        stack item, an operand type that an operand type table marks ✗, or an operand that is \
        not of the kind the Description names, is invalid."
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
        it \"should\" be followed by one. The same paragraph for unaligned. says \"shall\"."
      workingChoice := "Read as \"shall\": volatile. before any other instruction is invalid, \
        as §III.2 paragraph 1 says of every prefix."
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
        may be combined with. One leaves room for it: §III.1.7.1 treats an instruction with its \
        prefixes as one instruction, and nothing forbids the repetition in so many words."
      workingChoice := "Convention C-2 is applied: a repeated volatile. prefix is invalid."
      clauses := [.volatile_repeat] }
  , { id := "F-004"
      kind := .silent
      about := [ std .III [3, 46] "Verifiability", std .III [1, 8] "whole clause" ]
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
      summary := "\"The first instruction of a disjoint protected block\" does not say what the \
        block is disjoint from. In rule 2 it is presumably the source's protected block. In \
        rule 3 the source is in a handler, and the candidates are the handler, its associated \
        protected block, or the whole exception entry. §I.12.4.2.7 defines \"disjoint\" for \
        pairs of exception entries, not for pairs of blocks."
      workingChoice := "Disjoint from the block the rule is being applied to: the source's \
        protected block in rule 2, the source's handler in rule 3. Two blocks are disjoint when \
        they share no address."
      clauses := [.leave_src_protected, .leave_src_catch] }
  , { id := "F-006"
      kind := .ambiguous
      about :=
        [ std .III [3, 43] "Verifiability, sentence 1"
        , std .III [1, 8, 1, 1] "paragraph 2 and the rationale after it" ]
      summary := "A verifiable method \"shall have the localsinit bit set\", yet a CLI may \
        accept a method without it by definite-assignment analysis, which the standard does \
        not define. Whether a load from a local in a method without localsinit is verifiable \
        therefore depends on an analysis left to the implementation."
      workingChoice := "No definite-assignment analysis: without localsinit, ldloc is \
        unverifiable."
      clauses := [.ldloc_init] }
  , { id := "F-007"
      kind := .silent
      about := [ std .III [1, 5] "paragraph 1 and Table III.2" ]
      summary := "The operand type tables have rows and columns for six types. A value type or \
        a typed reference on the stack has none, and the standard does not say what an \
        arithmetic instruction applied to one is."
      workingChoice := "Invalid, like a cell marked ✗."
      clauses := [.add_tracked] }
  , { id := "F-008"
      kind := .conflict
      about :=
        [ std .III [1, 8, 1, 3] "paragraph 2 (\"the compatibility function defined in \
            §III.1.8.1.2.2\")"
        , std .III [1, 8, 1, 2, 3] "whole subclause"
        , std .III [1, 8, 1, 2] "paragraph 1" ]
      summary := "The merge rules, and the introduction to the verification type system, cite \
        §III.1.8.1.2.2 for the type compatibility rules. That subclause is about \
        controlled-mutability managed pointers; the relation is defined in §III.1.8.1.2.3."
      workingChoice := "Read both citations as §III.1.8.1.2.3."
      clauses := []
      pending := some "The merge of stack states is not written yet. None of the worked rules \
        uses it." }
  , { id := "F-009"
      kind := .ambiguous
      about :=
        [ std .III [3, 19] "Verifiability, item (a)"
        , std .III [3, 19] "Description, paragraph 1"
        , std .III [4, 2] "Correctness, sentence 1" ]
      summary := "call lists \"method refers to a valid methodref, methoddef, or methodspec \
        token\" among the things verification checks. Read alone, that makes a bad token only \
        unverifiable. But an instruction whose token names no method is not an instruction \
        the Description defines. For callvirt the standard differs. Its Correctness paragraph \
        says that correct CIL \"ensures that the destination method exists\", so there a bad \
        token is plainly invalid, and callvirt carries no finding."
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
        types. The description of stind gives it as \"an unmanaged pointer, type native int, or \
        managed pointer, type &\"."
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
      workingChoice := "The diagram is read as saying that the prefix leaves the stack as it \
        is, whatever the instruction that follows takes from it."
      clauses := [.volatile_transparent] }
  , { id := "F-013"
      kind := .ambiguous
      about :=
        [ std .III [2, 1] "Verifiability, sentences 2 and 3"
        , std .III [1, 8, 1, 2, 3] "rules 6 and 7" ]
      summary := "For constrained. callvirt the standard says the rules of callvirt \"apply \
        after the ptr transformation\", and that this \"is equivalent to requiring that a boxed \
        thisType must be a subclass of the class which method belongs to\". \"Subclass\" is \
        not one of the standard's type relations, and read literally it leaves out a method \
        that belongs to an interface thisType implements."
      workingChoice := "\"Subclass of\" is read as verifier-assignable-to, which takes a boxed \
        type to its base class and to the interfaces it implements."
      clauses := [.constrained_this] }
  , { id := "F-014"
      kind := .conflict
      about :=
        [ .augment "Backward branch constraints" "Backward branch constraints" .III [1, 7, 5]
        , std .III [1, 7, 5] "whole section" ]
      summary := "The augments document says that \"Section \"II.1.7.5 Backward branch \
        constraints\" is deleted\". The section with that title is §III.1.7.5, not a section \
        of Partition II."
      workingChoice := "Read as §III.1.7.5: that section is deleted."
      clauses := []
      pending := some "§III.1.7.5 bears on the whole-method judgment, which is not written \
        yet. No worked rule cites it." }
  , { id := "F-015"
      kind := .conflict
      about :=
        [ .augment "Unsigned data conversion with overflow detection"
            "III.3.19, conv.ovf.to type.un (page 354)" .III [3, 29]
        , std .III [3, 29] "whole section"
        , std .III [3, 19] "whole section" ]
      summary := "A heading of the augments document reads \"III.3.19, conv.ovf.to type.un \
        (page 354)\". §III.3.19 is call. The instruction the heading names, and the page it \
        gives, are those of §III.3.29, conv.ovf.<to type>.un."
      workingChoice := "Read as §III.3.29. The text under the heading does not amend call."
      clauses := []
      pending := some "No rule for conv.ovf.<to type>.un is written yet." }
  , { id := "F-016"
      kind := .conflict
      about :=
        [ .augment "Signatures" "5. TypeSpecs can encode more than specified" .II [23, 2, 14]
        , std .II [23, 2, 12] "whole section" ]
      summary := "Under \"Signatures\", items 3 and 5 of the augments document refer to \
        \"II.23.21.12\" for the grammar of Type. The grammar of Type is §II.23.2.12."
      workingChoice := "Read as §II.23.2.12."
      clauses := []
      pending := some "Signature grammars are metadata, which the checker takes as given. \
        No rule cites them." }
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
