import Codicil.Family

/-!
# The finding that the rule for ldloc states

F-006 stands in a module of its own because the rule for `ldloca` cites it, through
`Codicil/Families/LoadsStores.lean`, and the rule for `ldloc` (`Codicil/Families/Ldloc.lean`)
takes its other findings from that module. The lead's earlier rule for `ldloc` raised the
finding, and it keeps its number. Its text was rewritten from the drafts of two authors, both
of whom raised the question.
-/

namespace Codicil.Ldloc

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | definiteAssignment
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .definiteAssignment =>
    { number := 6
      kind := .conflict
      about :=
        [ std .III [3, 43] "Verifiability, sentence 1"
        , std .III [3, 43] "Exceptions"
        , std .III [3, 44] "Verifiability, sentence 2"
        , std .III [1, 8, 1, 1] "paragraph 2, sentence 3 (\"Furthermore, verifiable methods shall have the localsinit bit set\"), and the rationale after it"
        , std .III [1, 8, 1] "paragraph 2 (\"creates a minimum level for all compliant implementations of the CLI\"), paragraph 3, and the note after it"
        , std .II [15, 4, 1, 3] "the note after the paragraph beginning \"If init is specified\" (\"Verifiable methods shall include the init keyword.\")" ]
      summary := "Is a load from a local variable verifiable when the method's localsinit flag \
        is not set, but the variable has been assigned on every path to the load? The \
        Verifiability paragraph of ldloc says: \"For verifiable code, this instruction shall \
        guarantee that it is not loading an uninitialized value – whether that initialization \
        is done explicitly by having set thelocalsinit bit for the method, or by previous \
        instructions (where the CLI performs definite-assignment analysis).\" That of ldloca \
        says the same of loading the address of an uninitialized value. §III.1.8.1.1 says \
        without condition that \"verifiable methods shall have the localsinit bit set\", and a \
        note of §II.15.4.1.3 that \"Verifiable methods shall include the init keyword.\" The \
        rationale in §III.1.8.1.1 adds that \"a CLI might optionally choose to perform \
        definite-assignment analysis – in such a case, it might confirm that a method, even \
        without the localsinit bit set, might in fact be verifiable\". The standard does not \
        define the analysis. The two authors of the rule for ldloc both raised the question, \
        and they answer it differently: author 1 asks for the flag at every load, and author 2 \
        accepts a proof of assignment in its place at the load. Author 2 still asks for the \
        flag on the method as a whole. Whether a proof may replace it there too is about the \
        judgment on a whole method, which is not written yet. The question is question S of \
        docs/differences/ldloc.md."
      workingChoice := "The flag must be set. Without localsinit, ldloc and ldloca are \
        unverifiable, and no definite-assignment analysis is made. §III.1.8.1 says that the \
        algorithm it specifies \"creates a minimum level for all compliant implementations of \
        the CLI\", and that an implementation \"might also run other programs provided it is \
        able to show they do not violate memory safety\". The words \"(where the CLI performs \
        definite-assignment analysis)\" are read as naming an extension of that kind, which a \
        CLI may make and which is not part of the portable rule."
      alternatives :=
        [ { reading := "Definite-assignment analysis is made. At a load, the flag or a proof \
              that the local variable was assigned on every path to the load is enough, as the \
              Verifiability paragraph of ldloc says when read alone. The reading accepts a \
              load in a method without localsinit where there is such a proof. The state would \
              then have to carry which local variables have been assigned, and stloc would \
              change it."
            effect := .acceptsMore } ] }

instance : Findings FindingId where
  info := FindingId.info
  all := [.definiteAssignment]

theorem findingsHaveReadings : Codicil.findingsHaveReadings FindingId = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading FindingId = true := by decide

end Codicil.Ldloc
