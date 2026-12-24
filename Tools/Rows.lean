import Codicil
import Tools.Height

/-!
# What the rows of a program's tables show of it, and which procedure to ask

The library has two procedures for verifier-assignable-to (`Codicil/Types/Decide/Apart.lean`).
`verifierApart` is `Codicil.Types.Decide.verifier`, which the rules of the instructions rest on.
`verifierMore` answers `doesNotHold` more often, and that answer is right for a program that meets the
conditions `Rows`. A program holds functions, so the conditions cannot be computed from it. Where its
functions are given by tables with finitely many rows, they can be checked row by row.

* `rowsOf` checks the rows, and gives the proof that the program meets `Rows`, or nothing.
* `compare` asks `verifierMore` where there is such a proof, and `verifierApart`, whose "no" needs
  nothing, where there is none. `compare_holds` and `compare_doesNotHold`: its "yes" and its "no" are
  right for every program.

Every row counts, whether or not anything uses it. Where `rowsOf` gives nothing, the program may meet the
conditions all the same; no more is lost by that than some answers.

This file is part of the tools, not part of the specification. It states no condition of the
standard. `scripts/audit.sh` checks this file as it checks those of the library.
-/

namespace Codicil.Tools

open Codicil.Types
open Codicil.Types.Decide (Outcome verifierApart verifierMore)
open Codicil.Types.Decide.Apart

variable {p : Program}

/-- What is known of the tables of a program: a proof that it meets the conditions, or nothing. -/
abbrev Known (p : Program) : Type := Option (PLift (Rows p))

/-- Is every type in the table of base classes a class, delegate or interface type, every one in the table
of interfaces an interface type, and no constraint of a generic parameter an array or the null type? -/
def rowsMeet (bases : List ((Nat × Args) × Ty)) (ifaces : List (Ty × List Ty))
    (bounds : List (Nat × List Ty)) : Bool :=
  bases.all (refNamed ·.2) && ifaces.all (·.2.all isIface) &&
    bounds.all (·.2.all fun u => !isArray u && u != .null)

/-- What a table of lists gives for an argument, where a missing row is the empty list, is in a row. -/
theorem mem_row {κ ν : Type} [BEq κ] {rows : List (κ × List ν)} {k : κ} {v : ν}
    (h : v ∈ (rows.lookup k).getD []) : ∃ r ∈ rows, v ∈ r.2 := by
  cases e : rows.lookup k with
  | none => simp [e] at h
  | some l =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_of_lookup e)
    exact ⟨r, hr, by simpa [e] using h⟩

/-- **The conditions follow from the check of the rows**, for a program whose tables are those rows. -/
theorem rows_of_meet {bases : List ((Nat × Args) × Ty)} {ifaces : List (Ty × List Ty)}
    {bounds : List (Nat × List Ty)} (hb : ∀ n a, p.extendsAt n a = bases.lookup (n, a))
    (hi : ∀ t, p.implementsAt t = (ifaces.lookup t).getD [])
    (hc : ∀ n, p.constraints n = (bounds.lookup n).getD [])
    (h : rowsMeet bases ifaces bounds = true) : Rows p := by
  simp only [rowsMeet, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨cb, ci⟩, cc⟩ := h
  have only : InterfacesOnly p := fun t u m => by
    obtain ⟨r, hr, hu⟩ := mem_row (hi t ▸ m)
    exact ci r hr u hu
  refine ⟨⟨fun n a u e => ?_, fun t u m => ?_, fun n u m => ?_⟩, only⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_of_lookup ((hb n a).symm.trans e))
    exact cb r hr
  · have := only t u m
    cases u with
    | named k _ _ => cases k <;> first | rfl | cases this
    | _ => cases this
  · obtain ⟨r, hr, hu⟩ := mem_row (hc n ▸ m)
    simpa using cc r hr u hu

/-- The proof that the program meets the conditions, where the check of its rows succeeds. -/
def rowsOf (p : Program) (bases : List ((Nat × Args) × Ty)) (ifaces : List (Ty × List Ty))
    (bounds : List (Nat × List Ty)) (hb : ∀ n a, p.extendsAt n a = bases.lookup (n, a))
    (hi : ∀ t, p.implementsAt t = (ifaces.lookup t).getD [])
    (hc : ∀ n, p.constraints n = (bounds.lookup n).getD []) : Known p :=
  if h : rowsMeet bases ifaces bounds = true then some ⟨rows_of_meet hb hi hc h⟩ else none

/-- **The one choice of the procedure.** Is the first type verifier-assignable-to the second, under the
working choices? -/
def compare (known : Known p) (fuel : Nat) (a b : Ty) : Outcome :=
  match known with
  | some _ => verifierMore p fuel a b
  | none => verifierApart p fuel a b

/-- Its "yes" is right, whatever is known of the program. -/
theorem compare_holds {known : Known p} {fuel : Nat} {a b : Ty}
    (h : compare known fuel a b = .holds) : Verifier p a b := by
  cases known with
  | none => exact Types.Decide.verifierApart_holds h
  | some _ => exact Types.Decide.verifierMore_holds h

/-- Its "no" is right, whatever is known of the program. -/
theorem compare_doesNotHold {known : Known p} {fuel : Nat} {a b : Ty}
    (h : compare known fuel a b = .doesNotHold) : ¬ Verifier p a b := by
  cases known with
  | none => exact Types.Decide.verifierApart_doesNotHold h
  | some r => exact Types.Decide.verifierMore_doesNotHold r.down h

end Codicil.Tools
