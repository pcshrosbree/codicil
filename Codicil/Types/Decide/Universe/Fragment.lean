import Codicil.Types.Decide.Universe.Agreement

/-!
# A condition that can be checked, for three of the relations

Drafted by author 1.

`Suffices` (`Universe/Conditions.lean`) is the condition on which completeness turns, and it
speaks of every derivation. This module gives, for compatible-with,
compatible-with on location types and assignable-to, a condition that implies it and
that can be checked on the universe the procedure computes:

* the first type of the judgment is *flat*: not an array, not a method signature type,
  and, if it is a named type, without generic arguments (`Flat`);
* every flat type of the universe has, as direct base class and as directly implemented
  interfaces, named classes and interfaces without generic arguments (`UpsFlat`;
  executable: `upsFlat`).

Under it, `Suffices` holds for `.sig t u`, `.loc t u` and `.assign t u`
(`flat_sig_suffices`, `flat_loc_suffices`, `flat_assign_suffices`), so the procedure
decides these judgments (`Agreement.lean`, `judge_noDerivation_iff`) when the universe
closes and `GoalsClose` holds; the condition does not give `GoalsClose`, which remains a
hypothesis of the three decision theorems. The proof shows
what a derivation from a flat type can do (`Good`, `good_of_holds`): compatible-with
follows rules 3 and 4 only (`Reach`), and assignable-to is one rule of 1, 3 or 4 (equal
`key`), or rule 5 on such a chain. No intermediate type outside the chain of base
classes and interfaces is ever needed.

The condition is this procedure's, not the standard's: the standard does not ask that
base classes and interfaces be non-generic. Verifier-assignable-to is not covered.
The completeness theorems are stated for `Reading.working`; `flat_*_suffices` hold for every
reading.
-/

namespace Codicil.Types.Decide.Universe

open Codicil Codicil.Types

/-- Not an array, not a method signature type, and without generic arguments if named. -/
def Flat : Ty → Prop
  | .named _ _ a => a = .nil
  | .array .. | .method .. => False
  | _ => True

/-- A non-generic named class or interface (not a value type). -/
def FlatRef (t : Ty) : Prop := ∃ k n, t = .named k n .nil ∧ k ≠ .value

/-- The executable form of `FlatRef`. -/
def flatRef : Ty → Bool
  | .named k _ .nil => k != .value
  | _ => false

theorem flatRef_iff (t : Ty) : FlatRef t ↔ flatRef t = true := by
  constructor
  · rintro ⟨k, n, rfl, hk⟩; simp [flatRef, hk]
  · intro h
    cases t with
    | named k n a => cases a with
      | nil => exact ⟨k, n, rfl, by simpa [flatRef] using h⟩
      | cons => simp [flatRef] at h
    | _ => simp [flatRef] at h

/-- The executable form of `Flat`. -/
def flat : Ty → Bool
  | .named _ _ .nil => true
  | .named _ _ (.cons ..) | .array .. | .method .. => false
  | _ => true

theorem flat_iff (t : Ty) : Flat t ↔ flat t = true := by
  cases t with
  | named k n a => cases a <;> simp [Flat, flat]
  | _ => simp [Flat, flat]

theorem FlatRef.flat {t : Ty} (h : FlatRef t) : Flat t := by
  obtain ⟨k, n, rfl, -⟩ := h; rfl

theorem FlatRef.reference {t : Ty} (h : FlatRef t) : reference t = true := by
  obtain ⟨k, n, rfl, hk⟩ := h; exact decide_eq_true hk

/-- The direct base classes and interfaces of the flat types of the universe are
non-generic classes and interfaces. -/
def UpsFlat (p : Program) (U : List Ty) : Prop :=
  ∀ x ∈ U, Flat x → ∀ y ∈ ups p x, FlatRef y

/-- The executable form of `UpsFlat`. -/
def upsFlat (p : Program) (U : List Ty) : Bool :=
  U.all fun x => !flat x || (ups p x).all flatRef

theorem upsFlat_sound {p : Program} {U : List Ty} (h : upsFlat p U = true) : UpsFlat p U := by
  intro x hx hf y hy
  have := List.all_eq_true.1 h x hx
  rw [(flat_iff x).1 hf] at this
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at this
  exact (flatRef_iff y).2 (this y hy)

/-- What the universe of a judgment holds: the judgment's types, and the neighbours of
each of its types. -/
theorem universeOf_spec {p : Program} {rd : Reading} {n : Nat} {f : Fact} {U : List Ty}
    (h : universeOf p rd n f = some U) :
    (∀ x ∈ factTypes f, x ∈ U) ∧ (∀ x ∈ U, ∀ y ∈ neighbors p rd x, y ∈ U) := by
  simp only [universeOf] at h
  split at h
  · cases h
  · rename_i B hB
    have ⟨b1, _⟩ := closeBy_spec hB
    have hstart : ∀ x ∈ factTypes f, x ∈ B := fun x hx =>
      b1 x (by
        clear b1 hB h
        generalize factTypes f = l at hx
        induction l generalizing x with
        | nil => simp at hx
        | cons y ys _ => exact mem_addNew_right_aux hx)
    split at h
    · have ⟨u1, u2⟩ := closeBy_spec h
      exact ⟨fun x hx => u1 x (mem_addNew_left (hstart x hx)), u2⟩
    · cases h
      exact ⟨hstart, (closeBy_spec hB).2⟩
where
  mem_addNew_right_aux {acc l : List Ty} {x : Ty} (hx : x ∈ l) : x ∈ addNew acc l := by
    induction l generalizing acc with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.mem_cons] at hx
      simp only [addNew]
      rcases hx with rfl | hx
      · split
        · exact mem_addNew_left (by assumption)
        · exact mem_addNew_left (by simp)
      · split
        · exact ih hx
        · exact ih hx

section
variable {p : Program} {rd : Reading} {U : List Ty}

/-- A chain of rules 3 and 4 of compatible-with. -/
inductive Reach (p : Program) : Ty → Ty → Prop where
  | refl {t : Ty} : Reach p t t
  | step {t y u : Ty} : y ∈ ups p t → Reach p y u → Reach p t u

theorem Reach.trans {t v u : Ty} (h1 : Reach p t v) (h2 : Reach p v u) : Reach p t u := by
  induction h1 with
  | refl => exact h2
  | step hy _ ih => exact .step hy (ih h2)

theorem mem_ups {t y : Ty} (h : y ∈ ups p t) :
    reference t = true ∧ (directBase p t = some y ∨ y ∈ interfaces p t) := by
  simp only [ups] at h
  split at h
  · rename_i hr
    refine ⟨hr, ?_⟩
    simpa [List.mem_append, Option.mem_toList, Option.mem_def, eq_comm] using h
  · simp at h

theorem ups_neighbors {t y : Ty} (h : y ∈ ups p t) : y ∈ neighbors p rd t := by
  simp only [neighbors, List.mem_append]
  exact .inl (.inl (.inr h))

/-- Along a chain of rules 3 and 4 from a flat type, the types stay flat, and those that
are reference types stay in the universe. -/
theorem Reach.inU (closed : ∀ x ∈ U, ∀ y ∈ neighbors p rd x, y ∈ U) (uf : UpsFlat p U)
    {t v : Ty} (h : Reach p t v) (ft : Flat t) (ut : reference t = true → t ∈ U) :
    Flat v ∧ (reference v = true → v ∈ U) := by
  induction h with
  | refl => exact ⟨ft, ut⟩
  | @step t y u hy _ ih =>
    have tU := ut (mem_ups hy).1
    have hyU : y ∈ U := closed t tU y (ups_neighbors hy)
    exact ih (uf t tU ft y hy).flat (fun _ => hyU)

/-- The end of a chain of rules 3 and 4 that moves is a non-generic class or interface. -/
theorem Reach.endFlatRef (uf : UpsFlat p U) (closed : ∀ x ∈ U, ∀ y ∈ neighbors p rd x, y ∈ U)
    {t v : Ty} (h : Reach p t v) (ft : Flat t) (ut : reference t = true → t ∈ U) :
    t = v ∨ FlatRef v := by
  induction h with
  | refl => exact .inl rfl
  | @step t y u hy r ih =>
    have tU := ut (mem_ups hy).1
    have fy := uf t tU ft y hy
    have hyU : y ∈ U := closed t tU y (ups_neighbors hy)
    rcases ih fy.flat (fun _ => hyU) with rfl | h
    · exact .inr fy
    · exact .inr h

/-- A derivation by the instances, from a chain of rules 3 and 4. -/
theorem Reach.derives (closed : ∀ x ∈ U, ∀ y ∈ neighbors p rd x, y ∈ U) {t u : Ty}
    (h : Reach p t u) (ut : reference t = true → t ∈ U) : D p rd U (.fact (.sig t u)) := by
  induction h with
  | refl => exact D.byAxiom (by simp [stepInst])
  | @step t y u hy r ih =>
    obtain ⟨hr, hb⟩ := mem_ups hy
    have tU := ut hr
    have hyU : y ∈ U := closed t tU y (ups_neighbors hy)
    have yref : reference y = true → y ∈ U := fun _ => hyU
    have d1 : D p rd U (.step (.sig t y)) := by
      refine .mk (inst := []) ?_ (by simp)
      rcases hb with hb | hb <;> simp [instances, stepInst, hr, hb]
    exact .mk (inst := [.step (.sig t y), .fact (.sig y u)])
      (List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hyU, rfl⟩))
      (by simpa using ⟨d1, ih yref⟩)

/-- A named type, an array or a method signature type: the types that are their own
verification, intermediate and class. -/
def isStruct : Ty → Bool
  | .named .. | .array .. | .method .. => true
  | _ => false

theorem vt_struct {t : Ty} (h : isStruct (verificationIn rd t) = true) : verificationIn rd t = t := by
  obtain ⟨r6, c, d⟩ := rd
  cases c <;> cases d <;> cases t <;>
    simp_all [verificationIn, isStruct, scalar, reduced, underlying]

/-- The class of a type for rules 1, 3 and 4 of assignable-to: its intermediate type,
with int32 taken as native int. Two types are related by one of those rules exactly when
their classes agree (`keyEq_cases`). -/
def key (rd : Reading) (t : Ty) : Ty :=
  match intermediateIn rd t with
  | .integer .w32 false => .integer .native false
  | x => x

theorem key_struct_self {t : Ty} (h : isStruct (key rd t) = true) : key rd t = t := by
  obtain ⟨r6, c, d⟩ := rd
  cases c <;> cases d <;> cases t <;>
    simp_all [key, isStruct, intermediateIn, verificationIn, scalar, reduced, underlying] <;>
    (try split at h) <;> (try split) <;> simp_all

theorem key_of_struct {v : Ty} (h : isStruct v = true) : key rd v = v := by
  obtain ⟨r6, c, d⟩ := rd
  cases c <;> cases d <;> cases v <;>
    simp_all [isStruct, key, intermediateIn, verificationIn, scalar, reduced, underlying]

/-- If two types share a class and one of them is a named type, an array or a method
signature type, they are the same type. -/
theorem key_struct {t v : Ty} (h : key rd t = key rd v) (hv : isStruct v = true) : t = v := by
  rw [key_of_struct hv] at h
  have hs : isStruct (key rd t) = true := by rw [h]; exact hv
  rw [key_struct_self hs] at h
  exact h

theorem FlatRef.struct {t : Ty} (h : FlatRef t) : isStruct t = true := by
  obtain ⟨k, n, rfl, -⟩ := h; rfl

theorem reference_struct {t : Ty} (h : reference t = true) : isStruct t = true := by
  cases t <;> simp_all [reference, isStruct]

theorem Reach.moves {t u : Ty} (h : Reach p t u) : t = u ∨ reference t = true := by
  cases h with
  | refl => exact .inl rfl
  | step hy _ => exact .inr (mem_ups hy).1

theorem keyEq_cases {t u : Ty} (h : key rd t = key rd u) :
    intermediateIn rd t = intermediateIn rd u ∨
    (intermediateIn rd t = .integer .native false ∧ intermediateIn rd u = .integer .w32 false) ∨
    (intermediateIn rd t = .integer .w32 false ∧ intermediateIn rd u = .integer .native false) := by
  unfold key at h
  generalize intermediateIn rd t = x at h ⊢
  generalize intermediateIn rd u = y at h ⊢
  split at h <;> split at h <;> simp_all

/-- One of rules 1, 3 and 4 of assignable-to applies exactly when the classes agree. -/
theorem keyEq_derives {t u : Ty} (h : key rd t = key rd u) : D p rd U (.fact (.assign t u)) := by
  apply D.byAxiom
  rcases keyEq_cases h with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · simp [stepInst, e]
  · simp [stepInst, e1, e2]
  · simp [stepInst, e1, e2]

/-- What a derivation from a flat type can show. -/
def Good (p : Program) (rd : Reading) (U : List Ty) : Fact → Prop
  | .sig t u => Flat t → (reference t = true → t ∈ U) → Reach p t u
  | .args _ a b => a = .nil → b = .nil
  | .method t _ => Flat t → False
  | .pointer t u => ∃ v w, t = .byref v ∧ u = .byref w ∧
      verificationIn rd (.byref v) = verificationIn rd (.byref w)
  | .loc t u => Flat t → (reference t = true → t ∈ U) →
      (managed rd t = false ∧ managed rd u = false ∧ Reach p t u) ∨ key rd t = key rd u
  | .assign t u => Flat t → (reference t = true → t ∈ U) →
      (managed rd t = false ∧ managed rd u = false ∧ Reach p t u) ∨ key rd t = key rd u
  | _ => True

theorem byref_key {v w : Ty} (h : verificationIn rd (.byref v) = verificationIn rd (.byref w)) :
    key rd (.byref v) = key rd (.byref w) := by
  simp only [key, intermediateIn, h]

/-- A type of the same class as a flat type is flat, and is that type if it is a
reference type. -/
theorem key_flat {t v : Ty} (k1 : key rd t = key rd v) (ft : Flat t) :
    Flat v ∧ (isStruct v = true → t = v) := by
  refine ⟨?_, fun hv => key_struct k1 hv⟩
  cases v with
  | named k n a => have := key_struct k1 rfl; subst this; exact ft
  | array s e => have := key_struct k1 rfl; subst this; exact ft
  | method c i a r => have := key_struct k1 rfl; subst this; exact ft
  | _ => trivial

/-- Two steps of assignable-to from a flat type compose into one. -/
theorem ar_trans (closed : ∀ x ∈ U, ∀ y ∈ neighbors p rd x, y ∈ U) (uf : UpsFlat p U)
    {t v u : Ty} (ft : Flat t) (ut : reference t = true → t ∈ U)
    (h1 : (managed rd t = false ∧ managed rd v = false ∧ Reach p t v) ∨ key rd t = key rd v)
    (h2 : Flat v → (reference v = true → v ∈ U) →
      (managed rd v = false ∧ managed rd u = false ∧ Reach p v u) ∨ key rd v = key rd u) :
    (managed rd t = false ∧ managed rd u = false ∧ Reach p t u) ∨ key rd t = key rd u := by
  rcases h1 with ⟨mt, mv, r1⟩ | k1
  · have ⟨fv, uv⟩ := r1.inU closed uf ft ut
    rcases h2 fv uv with ⟨-, mu, r2⟩ | k2
    · exact .inl ⟨mt, mu, r1.trans r2⟩
    · rcases r1.endFlatRef uf closed ft ut with rfl | fr
      · exact .inr k2
      · have := key_struct k2.symm fr.struct
        subst this
        exact .inl ⟨mt, mv, r1⟩
  · have ⟨fv, sv⟩ := key_flat k1 ft
    have uv : reference v = true → v ∈ U := fun hr => by
      have := sv (reference_struct hr); subst this; exact ut hr
    rcases h2 fv uv with ⟨mv, mu, r2⟩ | k2
    · rcases r2.moves with rfl | hr
      · exact .inr k1
      · have := sv (reference_struct hr); subst this
        exact .inl ⟨mv, mu, r2⟩
    · exact .inr (k1.trans k2)

/-- Every derivation shows what `Good` says. -/
theorem good_of_holds (closed : ∀ x ∈ U, ∀ y ∈ neighbors p rd x, y ∈ U) (uf : UpsFlat p U)
    {f : Fact} (h : Holds p rd f) : Good p rd U f := by
  induction h with
  | same => exact fun _ _ => .refl
  | @through t v u _ _ ih1 ih2 =>
    intro ft ut
    have r1 := ih1 ft ut
    have ⟨fv, uv⟩ := r1.inU closed uf ft ut
    exact r1.trans (ih2 fv uv)
  | parent hr hb =>
    exact fun _ _ => .step (by simp [ups, hr, hb]) .refl
  | implements hr hm =>
    exact fun _ _ => .step (by simp [ups, hr, hm]) .refl
  | vectors => exact fun ft => ft.elim
  | arrays => exact fun ft => ft.elim
  | list => exact fun ft => ft.elim
  | variant _ _ ih =>
    intro ft _
    have := ih ft
    subst ft; subst this; exact .refl
  | empty => exact fun _ => rfl
  | invariant => exact fun h => by cases h
  | covariant => exact fun h => by cases h
  | contravariant => exact fun h => by cases h
  | methods _ ih => exact fun ft _ => (ih ft).elim
  | elements => trivial
  | bits => trivial
  | signature => exact fun ft => ft.elim
  | noParams => trivial
  | nextParam => trivial
  | ordinary h1 h2 _ ih => exact fun ft ut => .inl ⟨h1, h2, ih ft ut⟩
  | pointers _ ih =>
    obtain ⟨v, w, e1, e2, e⟩ := ih
    cases e1; cases e2
    exact fun _ _ => .inr (byref_key e)
  | pointerEq e => exact ⟨_, _, rfl, rfl, e⟩
  | identity => exact fun _ _ => .inr rfl
  | chain _ _ ih1 ih2 => exact fun ft ut => ar_trans closed uf ft ut (ih1 ft ut) ih2
  | representation e => exact fun _ _ => .inr (by simp [key, e])
  | native32 e1 e2 => exact fun _ _ => .inr (by simp [key, e1, e2])
  | toNative e1 e2 => exact fun _ _ => .inr (by simp [key, e1, e2])
  | compatible _ ih => exact ih
  | _ => trivial

/-- From a chain of rules 3 and 4, or one of rules 1, 3, 4: a derivation of assignable-to
by the instances. -/
theorem ar_derives (closed : ∀ x ∈ U, ∀ y ∈ neighbors p rd x, y ∈ U) {t u : Ty}
    (ut : reference t = true → t ∈ U)
    (h : (managed rd t = false ∧ managed rd u = false ∧ Reach p t u) ∨ key rd t = key rd u) :
    D p rd U (.fact (.assign t u)) := by
  rcases h with ⟨mt, mu, r⟩ | k
  · have ds := r.derives closed ut
    have dl : D p rd U (.fact (.loc t u)) := D.byStep1 (by simp [stepInst, mt, mu]) ds
    exact D.byStep1 (by simp [stepInst]) dl
  · exact keyEq_derives k

end

/-! ## The three theorems -/

section
variable {p : Program} {rd : Reading}

/-- Compatible-with from a flat type: the universe suffices. -/
theorem flat_sig_suffices {t u : Ty} (ft : Flat t) :
    ∀ n U, universeOf p rd n (.sig t u) = some U → UpsFlat p U →
      Holds p rd (.sig t u) → HoldsIn p rd U (.sig t u) := by
  intro n U hu uf h
  have ⟨h1, closed⟩ := universeOf_spec hu
  have tU : t ∈ U := h1 t (by simp [factTypes])
  exact (good_of_holds (U := U) closed uf h ft (fun _ => tU)).derives closed (fun _ => tU)

/-- Compatible-with on location types from a flat type: the universe suffices. -/
theorem flat_loc_suffices {t u : Ty} (ft : Flat t) :
    ∀ n U, universeOf p rd n (.loc t u) = some U → UpsFlat p U →
      Holds p rd (.loc t u) → HoldsIn p rd U (.loc t u) := by
  intro n U hu uf h
  have ⟨h1, closed⟩ := universeOf_spec hu
  have tU : t ∈ U := h1 t (by simp [factTypes])
  cases h with
  | ordinary m1 m2 hs =>
    have r := good_of_holds (U := U) closed uf hs ft (fun _ => tU)
    exact D.byStep1 (by simp [stepInst, m1, m2]) (r.derives closed (fun _ => tU))
  | @pointers v w hp =>
    cases hp with
    | pointerEq e =>
      exact D.byStep1 (g := .fact (.pointer (.byref v) (.byref w)))
        (by simp [stepInst, pointersInst])
        (D.byAxiom (by simp [stepInst, pointerInst, e]))

/-- Assignable-to from a flat type: the universe suffices. -/
theorem flat_assign_suffices {t u : Ty} (ft : Flat t) :
    ∀ n U, universeOf p rd n (.assign t u) = some U → UpsFlat p U →
      Holds p rd (.assign t u) → HoldsIn p rd U (.assign t u) := by
  intro n U hu uf h
  have ⟨h1, closed⟩ := universeOf_spec hu
  have tU : t ∈ U := h1 t (by simp [factTypes])
  exact ar_derives closed (fun _ => tU) (good_of_holds (U := U) closed uf h ft (fun _ => tU))

/-- **Completeness for compatible-with from a flat type**, when the universe closes and
`upsFlat` holds of it: with enough fuel the procedure answers `holds` exactly when the
relation holds, and otherwise `noDerivation`. -/
theorem compatibleQ_decides {p : Program} {t u : Ty} (ft : Flat t) {n : Nat} {U : List Ty}
    (hu : universeOf p Reading.working n (.sig t u) = some U) (uf : upsFlat p U = true)
    (goals : GoalsClose p Reading.working (.sig t u)) :
    ∃ m, (compatibleQ p m t u = .holds ∨ compatibleQ p m t u = .noDerivation) ∧
      (compatibleQ p m t u = .holds ↔ Compatible p t u) := by
  have suff : Suffices p Reading.working (.sig t u) := fun n' U' hu' h =>
    have := universeOf_unique hu hu'
    flat_sig_suffices ft n' U' hu' (this ▸ upsFlat_sound uf) h
  exact judge_noDerivation_iff ⟨n, U, hu⟩ suff goals

/-- **Completeness for compatible-with on location types from a flat type.** -/
theorem locationQ_decides {p : Program} {t u : Ty} (ft : Flat t) {n : Nat} {U : List Ty}
    (hu : universeOf p Reading.working n (.loc t u) = some U) (uf : upsFlat p U = true)
    (goals : GoalsClose p Reading.working (.loc t u)) :
    ∃ m, (locationQ p m t u = .holds ∨ locationQ p m t u = .noDerivation) ∧
      (locationQ p m t u = .holds ↔ Location p t u) := by
  have suff : Suffices p Reading.working (.loc t u) := fun n' U' hu' h =>
    have := universeOf_unique hu hu'
    flat_loc_suffices ft n' U' hu' (this ▸ upsFlat_sound uf) h
  exact judge_noDerivation_iff ⟨n, U, hu⟩ suff goals

/-- **Completeness for assignable-to from a flat type.** -/
theorem assignableQ_decides {p : Program} {t u : Ty} (ft : Flat t) {n : Nat} {U : List Ty}
    (hu : universeOf p Reading.working n (.assign t u) = some U) (uf : upsFlat p U = true)
    (goals : GoalsClose p Reading.working (.assign t u)) :
    ∃ m, (assignableQ p m t u = .holds ∨ assignableQ p m t u = .noDerivation) ∧
      (assignableQ p m t u = .holds ↔ Assignable p t u) := by
  have suff : Suffices p Reading.working (.assign t u) := fun n' U' hu' h =>
    have := universeOf_unique hu hu'
    flat_assign_suffices ft n' U' hu' (this ▸ upsFlat_sound uf) h
  exact judge_noDerivation_iff ⟨n, U, hu⟩ suff goals

end

end Codicil.Types.Decide.Universe
