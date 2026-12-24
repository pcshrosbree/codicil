import Codicil.Types.Decide
import Codicil.Types.Decide.Apart.Tests
import Codicil.Types.Decide.Apart.Rows

/-!
# Procedures for verifier-assignable-to that ask tests for `doesNotHold`

`verifier` (`Codicil/Types/Decide.lean`) answers whether one type is verifier-assignable-to another. It asks
the search from the goal; where that does not know, the three tests of
`Codicil/Types/Decide/Apart/Closure.lean`, which need nothing of the program; and where none of them refutes,
the search of a universe. `Codicil/Types/Decide/Apart/Rows.lean` has three more tests, which need conditions
on the program. This file has the procedure that asks those as well:

| | Tests | What its `doesNotHold` needs |
|---|---|---|
| `verifier`, and `verifierApart`, which is the same | `inert_not`, `list_not`, `pointer_not` | nothing |
| `verifierMore` | those, and `chain_not`, `null_not`, `array_iff` | `Apart.Rows` of the program |

`verifierApart` was written first, when `verifier` did not ask the tests. It is now `verifier` under another
name (`verifierApart_eq`).

All take the same steps in the same order, with the tests in the middle. The tests come before the search of
a universe because they cost much less. For a program that meets the conditions the order changes no `holds`
into a `doesNotHold`, since each step is proved right.

`verifierMore` answers what `verifier` answers, or `doesNotHold` (`verifierMore_or`). So it finds no pair that
is related and that `verifier` leaves `undecided`. On a program that meets `Apart.Rows`, where the two differ
`verifier` answers `undecided`. On a program that does not meet them, `verifierMore` can answer `doesNotHold`
where `verifier` answers `holds`, and is then wrong; `Codicil/Types/Decide/Apart/Examples.lean` ends with a
program on which it is wrong.

**`undecided` is not `doesNotHold`** here either. `Codicil/Types/Decide/Apart/Examples.lean` has pairs that both
leave `undecided`: two instances of an interface with variance, and an array with an interface.
-/

namespace Codicil.Types.Decide

namespace Apart

open Codicil.Types.Decide.Universe (closeBy)
open Codicil.Types.Decide.Local (boxedTargets)

variable {p : Program}

/-! ## The six tests, as one

`refutes` (`Codicil/Types/Decide/Apart/Tests.lean`) is the three that need nothing of the program. -/

/-- What `closedChain` asks to be in its list for a type: its direct base class and what is given for a
boxed type, but for the interfaces. -/
def chainAbove (p : Program) (t : Ty) : List Ty :=
  ((directBase p t).toList ++ boxedTargets p t).filter (!isIface ·)

/-- Does `chain_not` show it? The list starts from System.Object and from `t`, or from System.Array where
`t` is an array. -/
def chainRefutes (p : Program) (fuel : Nat) (t u : Ty) : Bool :=
  !isIface u && !isArray u &&
    (closeBy (chainAbove p) fuel ((if isArray t then [.named .classType p.arrayName .nil] else [t]) ++
        [.named .classType p.objectName .nil])).any
      fun L => (isArray t || Decidable.decide (t ∈ L)) && Decidable.decide (u ∉ L) &&
        closedChain p (isArray t) L

/-- Does `null_not` show it? -/
def nullRefutes (t u : Ty) : Bool := t == .null && u != .null && !reference u

/-- Does `array_iff` show it? -/
def arrayRefutes (p : Program) (fuel : Nat) (t : Ty) : Ty → Bool
  | .array z w => t != .null && match t with
    | .array s v => s != z || noElem p fuel v w
    | _ => true
  | _ => false

/-- Does any of the six tests show it? -/
def refutesMore (p : Program) (fuel : Nat) (t u : Ty) : Bool :=
  refutes p fuel t u || chainRefutes p fuel t u || nullRefutes t u || arrayRefutes p fuel t u

theorem refutesMore_sound (hr : Rows p) {fuel : Nat} {t u : Ty} (h : refutesMore p fuel t u = true) :
    ¬ Holds p .working (.ver t u) := by
  simp only [refutesMore, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact refutes_sound h
  · simp only [chainRefutes, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h⟩ := h
    cases e : closeBy (chainAbove p) fuel ((if isArray t then [.named .classType p.arrayName .nil]
      else [t]) ++ [.named .classType p.objectName .nil]) with
    | none => simp [e] at h
    | some L =>
      simp only [e, Option.any_some, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      exact chain_not hr.ifaces h.2 (h.1.1.elim (fun a => .inr ⟨a, a⟩) .inl) h.1.2 h1 h2
  · simp only [nullRefutes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact null_not hr.named h1 h2
  · cases u with
    | array z w =>
      simp only [arrayRefutes, Bool.and_eq_true, bne_iff_ne] at h
      intro k
      rcases (array_iff hr.named).1 k with rfl | ⟨v, rfl, e⟩
      · exact h.1 rfl
      · simp at h; exact noElem_sound hr.named h e
    | _ => simp [arrayRefutes] at h

/-! ## The steps of `decide`, with a test in the middle -/

/-- The steps that `decide` takes for the judgment that `verifier` asks, with `test` in the place of its own
tests. -/
def verifierWith (test : Ty → Ty → Bool) (p : Program) (fuel : Nat) (q r : Ty) : Outcome :=
  let t := verificationIn .working q
  let u := verificationIn .working r
  match Local.answer p .working (.ver t u) with
  | some true => .holds
  | some false => .doesNotHold
  | none =>
    if test t u = true then .doesNotHold else
      match Universe.judge p .working fuel (.ver t u) with
      | .holds => .holds
      | .noDerivation =>
        if flatChecked p .working fuel (.ver t u) = true then .doesNotHold else .undecided
      | .outOfFuel | .noUniverse => .undecided

variable {test : Ty → Ty → Bool} {fuel : Nat} {q r : Ty}

/-- With any test it is what `decide` was without its tests, or its answer is `doesNotHold`. -/
theorem verifierWith_without :
    verifierWith test p fuel q r =
        decideWithout p .working fuel (.ver (verificationIn .working q) (verificationIn .working r)) ∨
      verifierWith test p fuel q r = .doesNotHold := by
  unfold verifierWith decideWithout
  dsimp only
  cases Local.answer p .working (.ver (verificationIn .working q) (verificationIn .working r)) with
  | some b => cases b <;> exact .inl rfl
  | none =>
    dsimp only
    split
    · exact .inr rfl
    · exact .inl rfl

/-- With a test that refutes wherever those of `decide` do, it is `verifier`, or its answer is
`doesNotHold`. For another test it need not be: `verifier` can then refute what the test does not. -/
theorem verifierWith_or (ht : ∀ {t u}, refutes p fuel t u = true → test t u = true) :
    verifierWith test p fuel q r = verifier p fuel q r ∨ verifierWith test p fuel q r = .doesNotHold := by
  unfold verifierWith verifier verifierIn decide
  dsimp only
  cases Local.answer p .working (.ver (verificationIn .working q) (verificationIn .working r)) with
  | some b => cases b <;> exact .inl rfl
  | none =>
    dsimp only
    split
    · exact .inr rfl
    · rename_i n
      rw [ite_eq_right (show ¬ refutesIn p .working fuel (.ver (verificationIn .working q)
        (verificationIn .working r)) = true from fun h => n (ht h))]
      exact .inl rfl

theorem verifierWith_holds (h : verifierWith test p fuel q r = .holds) : Verifier p q r := by
  rcases verifierWith_without (test := test) (p := p) (fuel := fuel) (q := q) (r := r) with e | e
  · exact decideWithout_holds (e.symm.trans h)
  · rw [e] at h; cases h

/-- Its answer `doesNotHold` is right where the test is. -/
theorem verifierWith_doesNotHold (ht : ∀ {t u}, test t u = true → ¬ Holds p .working (.ver t u))
    (h : verifierWith test p fuel q r = .doesNotHold) : ¬ Verifier p q r := by
  unfold verifierWith at h
  dsimp only at h
  split at h
  · cases h
  · exact Local.answer_false (by assumption)
  · split at h
    · exact ht (by assumption)
    · split at h
      · cases h
      · split at h
        · exact not_holds_of_flatChecked (by assumption) (by assumption)
        · cases h
      · cases h
      · cases h

end Apart

/-! ## The two procedures -/

/-- Is the first type verifier-assignable-to the second, under the working choices? It asks the three tests
that need nothing of the program. **It is `verifier`** (`verifierApart_eq`), which did not ask them when this was
written. -/
def verifierApart (p : Program) (fuel : Nat) (q r : Ty) : Outcome :=
  Apart.verifierWith (Apart.refutes p fuel) p fuel q r

/-- The same steps with all six tests. **Its answer `doesNotHold` is proved right for a program that meets `Apart.Rows`**
(`verifierMore_doesNotHold`), and can be wrong for another: the function cannot see whether the program
does. -/
def verifierMore (p : Program) (fuel : Nat) (q r : Ty) : Outcome :=
  Apart.verifierWith (Apart.refutesMore p fuel) p fuel q r

section
variable {p : Program} {fuel : Nat} {q r : Ty}

/-- It is `verifier`, for every program, fuel and pair of types. -/
theorem verifierApart_eq : verifierApart p fuel q r = verifier p fuel q r := rfl

/-- **Soundness of `holds`**, for every program and fuel. -/
theorem verifierApart_holds (h : verifierApart p fuel q r = .holds) : Verifier p q r :=
  Apart.verifierWith_holds h

/-- **Soundness of `doesNotHold`**, for every program and fuel. -/
theorem verifierApart_doesNotHold (h : verifierApart p fuel q r = .doesNotHold) : ¬ Verifier p q r :=
  Apart.verifierWith_doesNotHold Apart.refutes_sound h

/-- It answers what `verifier` answers, or `doesNotHold`. The first always holds (`verifierApart_eq`). -/
theorem verifierApart_or :
    verifierApart p fuel q r = verifier p fuel q r ∨ verifierApart p fuel q r = .doesNotHold :=
  .inl verifierApart_eq

/-- **Soundness of `holds`**, for every program and fuel. The conditions of `Apart.Rows` are not needed. -/
theorem verifierMore_holds (h : verifierMore p fuel q r = .holds) : Verifier p q r :=
  Apart.verifierWith_holds h

/-- **Soundness of `doesNotHold`**, for every fuel and every program that meets `Apart.Rows`. -/
theorem verifierMore_doesNotHold (hr : Apart.Rows p) (h : verifierMore p fuel q r = .doesNotHold) :
    ¬ Verifier p q r :=
  Apart.verifierWith_doesNotHold (Apart.refutesMore_sound hr) h

/-- It answers what `verifier` answers, or `doesNotHold`. -/
theorem verifierMore_or :
    verifierMore p fuel q r = verifier p fuel q r ∨ verifierMore p fuel q r = .doesNotHold :=
  Apart.verifierWith_or fun h => by simp only [Apart.refutesMore, h, Bool.true_or]

end

/-! ## Sources -/

/-- What the tests and the procedures that ask them rest on. The combined answer `decide` asks the first three
tests too; its record is in `decideStated`. They are laws of the reconciled relations, proved from
the definitions, and read no passage that the relations do not cite: they cite the rules that the searches
apply, as the records of `decideStated` do. Whether the standard asks the conditions of
`Apart.Rows` is not said. That each heading of the augments document which amends a section cited here has been looked at is
recorded in `Codicil/Registry.lean`. -/
def apartStated : List (Stated FindingId) :=
  [ { declarations := [ "Codicil.Types.Decide.verifierApart", "Codicil.Types.Decide.verifierApart_holds", "Codicil.Types.Decide.verifierApart_doesNotHold", "Codicil.Types.Decide.verifierApart_or", "Codicil.Types.Decide.verifierApart_eq", "Codicil.Types.Decide.verifierMore", "Codicil.Types.Decide.verifierMore_holds", "Codicil.Types.Decide.verifierMore_doesNotHold", "Codicil.Types.Decide.verifierMore_or", "Codicil.Types.Decide.Apart.verifierWith", "Codicil.Types.Decide.Apart.refutesIn", "Codicil.Types.Decide.Apart.refutesIn_sound", "Codicil.Types.Decide.Apart.refutes", "Codicil.Types.Decide.Apart.refutesMore" ]
      defines := "two procedures for verifier-assignable-to under the working choices, which take the steps of the combined answer with tests that say no, and the tests as functions. The first asks the three tests that the combined answer asks, and is equal to it; its no is right for every program. The second asks three more, and its no is right for a program that meets Apart.Rows. Neither reads a new passage of the sources"
      cites := ruleSources
      authorship := .joined
      findings := [ .leastRelation, .vectorsInRule6, .controlledPointers ]
      elsewhere := [11]
      leftOut := some "Neither decides every judgment. The answer undecided says nothing about the judgment, which may hold." }
  , { declarations := [ "Codicil.Types.Decide.Apart.region_all", "Codicil.Types.Decide.Apart.inert_not", "Codicil.Types.Decide.Apart.inert", "Codicil.Types.Decide.Apart.list_not", "Codicil.Types.Decide.Apart.closedList", "Codicil.Types.Decide.Apart.fixed", "Codicil.Types.Decide.Apart.above", "Codicil.Types.Decide.Apart.pointer_not", "Codicil.Types.Decide.Apart.isPointer", "Codicil.Types.Decide.Apart.pointerRelated" ]
      defines := "a set of types that no rule leaves has everything that its members are related to, for every program and reading; and three tests that rest on it and show, for every program, that a type is not verifier-assignable-to another: from a type that only its representation relates to another, and from a type of a finite list that is closed under what its types extend, implement and are constrained to, under every reading; and from a managed pointer, under the working choices"
      cites := ruleSources
      authorship := .joined
      findings := [ .leastRelation, .controlledPointers ]
      elsewhere := [11] }
  , { declarations := [ "Codicil.Types.Decide.Apart.Rows", "Codicil.Types.Decide.Apart.NamedUps", "Codicil.Types.Decide.Apart.InterfacesOnly", "Codicil.Types.Decide.Apart.refNamed", "Codicil.Types.Decide.Apart.isIface", "Codicil.Types.Decide.Apart.isArray", "Codicil.Types.Decide.Apart.chain_not", "Codicil.Types.Decide.Apart.closedChain", "Codicil.Types.Decide.Apart.null_not", "Codicil.Types.Decide.Apart.array_iff", "Codicil.Types.Decide.Apart.elem_trans", "Codicil.Types.Decide.Apart.Needed.null_not_needs_base", "Codicil.Types.Decide.Apart.Needed.null_not_needs_iface", "Codicil.Types.Decide.Apart.Needed.array_iff_needs_base", "Codicil.Types.Decide.Apart.Needed.array_iff_needs_iface", "Codicil.Types.Decide.Apart.Needed.array_iff_needs_constr", "Codicil.Types.Decide.Apart.Needed.array_iff_needs_constr_null", "Codicil.Types.Decide.Apart.Needed.chain_not_needs_ifaces" ]
      defines := "conditions on what kind of type the tables of a program give for a base class, an interface and a constraint, and three tests that use them: from a class or an array to a type that is neither an interface nor an array, and from the null type, under every reading; and, under the working choices, what is verifier-assignable-to an array. For each condition a program that breaks it has a relation that a test would refute. Whether the standard asks the conditions is not said"
      cites := ruleSources
      authorship := .joined
      findings := [ .leastRelation, .vectorsInRule6 ] } ]

/-- Every record names a declaration and cites at least one place. -/
theorem apartStated_sourced : Stated.allSourced apartStated = true := by decide

end Codicil.Types.Decide
