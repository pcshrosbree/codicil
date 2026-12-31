import Codicil.Source

/-!
# Findings that no module owns yet

A finding is stated in the module whose clauses or definitions it bears on. A
finding that was met before any such module was written is stated here. A clause can
cite it from here, and while none does the finding says why. The one finding here now,
F-008, is cited by the clause `merge` of `Codicil/Method/Flow.lean`.
-/

namespace Codicil.Unowned

open Codicil

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

inductive FindingId where
  /-- The merge rules cite the wrong subclause for the compatibility of types. -/
  | compatibilityReference
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .compatibilityReference =>
    { number := 8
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
      alternatives :=
        [ { reading := "Read as printed: the merge uses what §III.1.8.1.2.2 defines. That \
              subclause defines no compatibility function. On merging it says only: “At \
              control flow points, a controlled-mutability managed pointer can be merged \
              with a managed pointer of the same type to yield a controlled-mutability \
              managed pointer.” Rules 1 and 2 of the merge would then have no defined meaning. \
              The merges the text defines would be that one and rule 3, which merges two \
              object types to their closest common supertype."
            effect := .rejectsMore } ] }

instance : Findings FindingId where
  info := FindingId.info
  all := [.compatibilityReference]

end Codicil.Unowned
