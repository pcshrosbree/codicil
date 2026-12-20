import Codicil.Source

/-!
# Format proposal: findings met while writing the six worked rules

A finding is a place where the admitted sources are silent, ambiguous or in
conflict. Findings are data, like sources, so that the list in the documentation
is generated and cannot drift from the rules.

These are the findings met so far. They are first observations by one reader,
recorded to show the form; each is a question until it is ruled on.
-/

namespace Codicil.Proposal

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Source :=
  .standard p sect para

/-- The findings met while writing the worked rules. -/
def findings : List Finding :=
  [ { id := "F-001"
      kind := .ambiguous
      about :=
        [ std .III [1, 8] "paragraph 5"
        , std .III [3, 63] "Description, sentence 2"
        , std .III [3, 19] "Correctness, sentence 1"
        , std .III [1, 6] "Table III.9 (informative)" ]
      summary := "The standard does not say, in general, when a wrong operand type makes an \
        instruction invalid and when it makes it only unverifiable. §III.1.8 requires the stack \
        to \"correspond to the types shown in the stack transition diagram\", but most diagrams \
        name items without giving types. stloc says the type of value \"shall match\" the \
        local's type; call asks for \"the correct number and type of arguments\"; the table \
        that would settle it for call, Table III.9, is informative."
      workingChoice := "A failed verifier-assignable-to condition is unverifiable. A missing \
        stack item, or an operand type that an operand type table marks ✗, is invalid."
      clauses := ["stloc_assignable", "call_this", "call_args", "ldind_assignable", "add_valid"] }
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
      clauses := ["volatile_follows"] }
  , { id := "F-003"
      kind := .silent
      about :=
        [ std .III [2, 6] "Description, paragraph 2"
        , std .III [1, 7, 1] "paragraph 4" ]
      summary := "The standard does not say whether the same prefix may appear twice on one \
        instruction (volatile. volatile. ldind.i4)."
      workingChoice := "The worked rule accepts a repeated volatile. prefix."
      clauses := ["volatile_repeat"] }
  , { id := "F-004"
      kind := .silent
      about := [ std .III [3, 46] "Verifiability", std .III [1, 8] "whole clause" ]
      summary := "The Verifiability paragraph of leave says only \"See §III.1.8 for details\", \
        and §III.1.8 does not mention leave. The conditions on leave are in §I.12.4.2.8.2.8, \
        which states them as conditions of validity."
      workingChoice := "Every condition of §I.12.4.2.8.2.8 is a validity condition; leave has \
        no further verifiability condition."
      clauses := ["leave_target", "leave_src_handler", "leave_src_protected", "leave_src_catch", "leave_tgt_handler", "leave_tgt_protected"] }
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
      clauses := ["leave_src_protected", "leave_src_catch"] }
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
      clauses := ["ldloc_init"] }
  , { id := "F-007"
      kind := .silent
      about := [ std .III [1, 5] "paragraph 1 and Table III.2" ]
      summary := "The operand type tables have rows and columns for six types. A value type or \
        a typed reference on the stack has none, and the standard does not say what an \
        arithmetic instruction applied to one is."
      workingChoice := "Invalid, like a cell marked ✗."
      clauses := ["add_tracked"] }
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
      pending := some "The merge of stack states is not written yet. None of the six worked rules uses it." }
  , { id := "F-009"
      kind := .ambiguous
      about :=
        [ std .III [3, 19] "Verifiability, item (a)"
        , std .III [3, 19] "Description, paragraph 1" ]
      summary := "call lists \"method refers to a valid methodref, methoddef, or methodspec \
        token\" among the things verification checks. Read alone, a bad token would make the \
        call unverifiable; but an instruction whose token names no method is not an \
        instruction the Description defines."
      workingChoice := "A token that does not refer to a method makes the call invalid."
      clauses := ["call_token"] }
  , { id := "F-010"
      kind := .conflict
      about :=
        [ std .III [3, 46] "Description, paragraph 2"
        , std .I [12, 4, 2, 8, 2, 8] "source, rule 1, and the note after it" ]
      summary := "The description of leave says it \"can be used to exit a try, filter, or \
        catch block\". §I.12.4.2.8.2.8 says that if the source is within a filter the target \
        shall be within the same filter, and its note says control \"cannot be transferred out \
        of a filter, fault handler, or finally handler via the leave(.s) instruction\"."
      workingChoice := "Follow §I.12.4.2.8.2.8, which states the rule: leave cannot exit a \
        filter."
      clauses := ["leave_src_handler"] }
  ]

end Codicil.Proposal
