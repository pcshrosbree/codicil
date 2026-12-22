import Codicil.Types.Decide.Universe.Instances

/-!
# The conditions under which the search of a universe is complete

Drafted by author 1.

`Program` gives the direct base class and the interfaces of every type as functions,
and nothing makes them finite, free of cycles, or consistent with one another. The
procedure needs three conditions. Each is stated as a definition, with an executable
form where it has one.

* `UniverseCloses p rd f`: the universe of the judgment closes for some fuel. Executable
  at a given fuel: `universeCloses`. Without it the procedure answers `noUniverse` at
  every fuel (`Endless`, in `Universe/Counterexamples.lean`).
* `GoalsClose p rd f`: the goals the search can reach from the judgment, with that
  universe, form a finite list. Executable at a given fuel: `goalsOf`. With it, fuel
  `G.length + 1` is enough for the search to give `holds` or `noDerivation`
  (`judgeIn_enough_fuel`).
* `Suffices p rd f`: if the judgment holds, it has a derivation whose intermediate types
  lie in the universe. This is the condition on which completeness turns. It has no
  executable form: it speaks of every derivation. Without it the procedure can answer
  `noDerivation` for a judgment that holds (`Exotic`, `Invalid`, in
  `Universe/Counterexamples.lean`).

What the standard asks of a program that bears on these conditions is recorded in
`conditionSources`, with the words quoted. In short: the standard asks for finite and
acyclic inheritance (§I.8.9.9, §II.9.1, §II.9.2), for base classes and interfaces of an
instantiated type obtained by substitution (§I.8.7, "Definitions"), and for valid
variance in inherited interfaces (§II.9.7). `Program` carries none of this: it has no
declarations, only their instantiations, taken as given. So none of the three conditions
is derived here from what the standard asks. `GoalsClose` and `Suffices` are conditions
that only this procedure needs.
-/

namespace Codicil.Types.Decide.Universe

open Codicil Codicil.Types

section
variable {p : Program} {rd : Reading}

/-! ## The universe closes -/

/-- The universe of the judgment closes, for some fuel. -/
def UniverseCloses (p : Program) (rd : Reading) (f : Fact) : Prop :=
  ∃ n U, universeOf p rd n f = some U

/-- The executable form, at a given fuel. -/
def universeCloses (p : Program) (rd : Reading) (n : Nat) (f : Fact) : Bool :=
  (universeOf p rd n f).isSome

theorem universeCloses_sound {n : Nat} {f : Fact} (h : universeCloses p rd n f = true) :
    UniverseCloses p rd f := by
  simp only [universeCloses, Option.isSome_iff_exists] at h
  obtain ⟨U, hU⟩ := h
  exact ⟨n, U, hU⟩

theorem closure_mono {n m : Nat} {l L : List Ty} (h : closure p rd n l = some L) (hle : n ≤ m) :
    closure p rd m l = some L :=
  closeBy_mono h hle

/-- Once the universe closes, more fuel gives the same universe. -/
theorem universeOf_mono {n m : Nat} {f : Fact} {U : List Ty} (h : universeOf p rd n f = some U)
    (hle : n ≤ m) : universeOf p rd m f = some U := by
  simp only [universeOf] at h ⊢
  split at h
  · cases h
  · rename_i B hB
    rw [closure_mono hB hle]
    simp only
    split at h
    · rw [ite_eq_left (by assumption)]; exact closure_mono h hle
    · rw [ite_eq_right (by assumption)]; exact h

/-- The universe is one list, whatever the fuel that closes it. -/
theorem universeOf_unique {n m : Nat} {f : Fact} {U U' : List Ty}
    (h : universeOf p rd n f = some U) (h' : universeOf p rd m f = some U') : U = U' := by
  have a := universeOf_mono h (Nat.le_max_left n m)
  have b := universeOf_mono h' (Nat.le_max_right n m)
  rw [a] at b; exact Option.some.inj b

/-! ## The goals close -/

/-- The goals the search can reach from a judgment, with a universe: the closure of the
judgment's goal under the instances, with at most `fuel` rounds. -/
def goalsOf (p : Program) (rd : Reading) (U : List Ty) (fuel : Nat) (f : Fact) :
    Option (List Goal) :=
  closeBy (premises (instances p rd U)) fuel [.fact f]

/-- For the universe of the judgment, the goals the search can reach form a finite
list. -/
def GoalsClose (p : Program) (rd : Reading) (f : Fact) : Prop :=
  ∀ n U, universeOf p rd n f = some U → ∃ k G, goalsOf p rd U k f = some G

/-- Fuel enough for the search: one more than the number of goals it can reach. -/
theorem judgeIn_more_fuel {U : List Ty} {k m : Nat} {f : Fact} {G : List Goal}
    (h : goalsOf p rd U k f = some G) (hm : G.length < m) : judgeIn p rd U m f ≠ .outOfFuel := by
  have ⟨h1, h2⟩ := closeBy_spec h
  have := search_not_cut (I := instances p rd U) h2 m (path := []) (g := .fact f)
    (h1 (.fact f) (by simp)) List.nodup_nil (by simp) (by simpa using hm)
  simp only [judgeIn]
  cases e : search (instances p rd U) m [] (.fact f) <;> simp_all [Answer.ofTri]

theorem judgeIn_enough_fuel {U : List Ty} {k : Nat} {f : Fact} {G : List Goal}
    (h : goalsOf p rd U k f = some G) : judgeIn p rd U (G.length + 1) f ≠ .outOfFuel :=
  judgeIn_more_fuel h (by omega)

/-! ## The universe suffices -/

/-- The universe of the judgment suffices: if the judgment holds, it has a derivation
whose intermediate types are in the universe. -/
def Suffices (p : Program) (rd : Reading) (f : Fact) : Prop :=
  ∀ n U, universeOf p rd n f = some U → Holds p rd f → HoldsIn p rd U f

end

/-! ## What the standard asks of a program -/

/-- What the standard asks of a program that bears on a condition. -/
structure Asked where
  /-- What is asked, in a few words. -/
  what : String
  /-- Where. -/
  place : Place
  /-- The words, quoted exactly from the standard or the augments document. -/
  quote : String

/-- A condition of this module, and what the standard asks that bears on it. -/
structure ConditionRecord where
  /-- The Lean name of the condition. -/
  name : String
  /-- Does the standard ask it of a program? -/
  askedByStandard : Bool
  /-- What the standard asks that bears on it. -/
  bearsOnIt : List Asked
  note : String

/-- The places the conditions rest on. -/
def conditionSources : List ConditionRecord :=
  [ { name := "Codicil.Types.Decide.Universe.UniverseCloses"
      askedByStandard := false
      bearsOnIt :=
        [ { what := "the inherits-relation of object types is a singly rooted tree, and every object type eventually inherits from System.Object"
            place := .standard .I [8, 9, 9] "paragraph 1, sentence 2"
            quote := "The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base; i.e., all object types eventually inherit from the type System.Object." }
        , { what := "no cycles among classes and interfaces, generic arguments ignored"
            place := .standard .II [9, 1] "the list of restrictions on generic type definitions, item 3"
            quote := "When generic parameters are ignored, there shall be no cycles in the inheritance/interface hierarchy." }
        , { what := "a finite instantiation closure"
            place := .standard .II [9, 2] "paragraph 1 after the rationale"
            quote := "Each type definition shall generate a finite instantiation closure." } ]
      note := "The standard asks that the inheritance graph be a tree in which every object type eventually reaches System.Object, without cycles, and with finite instantiation closures. For a program whose base classes and interfaces are those its declarations give by substitution, these keep finite the types reachable by rules 3 and 4 of compatible-with, which is the only part of the universe that can grow without end (the parts, underlying and verification types of a type are finitely many). `Program` does not carry the declarations, so the link is not proved here. The procedure does not need the absence of cycles: the loop check of the search handles them." }
  , { name := "Codicil.Types.Decide.Universe.GoalsClose"
      askedByStandard := false
      bearsOnIt := []
      note := "A condition of this procedure only. It bounds the fuel the search needs. For a finite universe the goals are made from finitely many types (the parts, underlying and verification types of the judgment's types and of the universe, and managed pointers to them) and finitely many lists of variances, so it is expected to hold whenever the universe closes; that is not proved here." }
  , { name := "Codicil.Types.Decide.Universe.Suffices"
      askedByStandard := false
      bearsOnIt :=
        [ { what := "the direct base class of an instantiated type is its declared base class, with the arguments substituted"
            place := .standard .I [8, 7] "Definitions, \"The direct base class of a type T\", rule 3"
            quote := "If T is of the form N<{Xi ← Ti}>, and N is declared to extend a type U of the form M<{Yj ← Sj}>, then the direct base class of T is U with any occurrence of X1,...,Xn in S1,...,Sm replaced by the corresponding T1,...,Tn." }
        , { what := "the interfaces of an instantiated type are its declared interfaces, with the arguments substituted"
            place := .standard .I [8, 7] "Definitions, \"The interfaces directly implemented by a type T\", rule 1"
            quote := "then the interfaces directly implemented by T are U1, …,Um with any occurrence of Xi in Sj,k replaced by the corresponding Ti." }
        , { what := "a variant interface or delegate inherits only interfaces valid for its variance"
            place := .standard .II [9, 7] "\"Generic type definition\", the list, item 2"
            quote := "Every inherited interface declaration is valid with respect to S" }
        , { what := "the augments document keeps that item"
            place := .augment "Static Interface Methods" "II.9.7, Validity of member signatures" .II [9, 7]
            quote := "Every inherited interface declaration is valid with respect to S" } ]
      note := "A condition of this procedure only; the standard asks nothing of this form. The two counterexamples show what it excludes: a program whose base class of an instantiated delegate is not obtained by substitution (`Exotic`), and a program that is obtained by substitution but whose covariant interface inherits an interface in which its parameter is not valid (`Invalid`), against §II.9.7. Whether substitution and valid variance together make the universe suffice is not settled here: `Program` has no declarations to substitute into, so the claim cannot even be stated without a model of declarations." } ]

end Codicil.Types.Decide.Universe
