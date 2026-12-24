import Codicil.Types.Decide.Universe.Fragment
import Codicil.Types.Decide.Local.Decide

/-!
# Showing that two types are not related: one closure theorem, and three tests

`Holds` (`Codicil/Types/Relations.lean`) is the least one closed under its rules. So to show
that no rule leads from a type `t` to a type `u`, it is enough to give a set of types that has `t`,
does not have `u`, and is left by no rule. `region_all` says which rules have to be looked at, for
any set, any program and any reading.

Each test below is one such set, with a check that can be computed. The tests of this file ask
nothing of the program:

* `inert_not`: from a type that only its representation relates to another;
* `list_not`: from a type whose declared supertypes are a finite list that is found;
* `pointer_not`: from a managed pointer, under the working reading.

`Codicil/Types/Decide/Apart/Tests.lean` joins the three, and the combined answer of `Codicil/Types/Decide.lean`
asks them. `Codicil/Types/Decide/Apart/Rows.lean` has three more, which need conditions on the program.

A test that does not succeed says nothing: the two types may be related and may not.
-/

namespace Codicil.Types.Decide.Apart

open Codicil.Types.Decide.Universe (key key_struct byref_key)
open Codicil.Types.Decide.Local (boxedTargets nextTypes)

variable {p : Program} {rd : Reading}

/-! ## The closure theorem -/

/-- A type and its verification type have the same class (`Universe.key`): the class is made from the
intermediate type, which is made from the verification type. -/
theorem key_verification (t : Ty) : key rd (verificationIn rd t) = key rd t := by
  simp only [key, intermediateIn, verification_fixed]

/-- **A set of types that no rule leaves has everything that its members are related to**, for every
program and reading, and for compatible-with on signature types and on location types, method-signature
compatible-with, assignable-to and verifier-assignable-to alike.

The set is `reg`. Each hypothesis says that the set is not left in one way:

* `hkey`: by the representation of a type. `Universe.key` gives two types the same class exactly when
  rule 1, 3 or 4 of assignable-to relates them, and a type the class of its verification type;
* `hup`: from a reference type to its direct base class or to an interface that it implements;
* `hvar`: between two instances of an interface or delegate type whose arguments agree under the
  declared variances;
* `harr` and `hlist`: from an array to an array, and from a vector to the interface `IList`;
* `hmeth`: between method signature types with one calling convention;
* `hctl`: from a managed pointer of either kind to a controlled-mutability one;
* `hbox`: from a boxed type to the types that rules 6 to 8 of verifier-assignable-to give for it;
* `hnull`: from the null type to a reference type.

`region_closed` (`Codicil/Types/Laws.lean`) is the case of a set of named types under the working
reading. Such a set meets all of these but `hup` and `hvar` without more; the example below derives it.
It keeps the proof that it has. -/
theorem region_all (p : Program) (rd : Reading) (reg : Ty → Prop)
    (hkey : ∀ t u, key rd t = key rd u → reg t → reg u)
    (hup : ∀ t u, reference t = true → (directBase p t = some u ∨ u ∈ interfaces p t) → reg t → reg u)
    (hvar : ∀ k n a b, (k = .iface ∨ k = .delegate) → Holds p rd (.args (p.variance n) a b) →
      reg (.named k n a) → reg (.named k n b))
    (harr : ∀ s z v w, (s = .vector ∧ z = .vector ∨ Rule6Shapes rd s z) → Holds p rd (.elem v w) →
      reg (.array s v) → reg (.array z w))
    (hlist : ∀ v w, Holds p rd (.elem v w) → reg (.array .vector v) →
      reg (.named .iface p.listName (.cons w .nil)))
    (hmeth : ∀ c i j a b t u, reg (.method c i a t) → reg (.method c j b u))
    (hctl : ∀ v w, verificationIn rd (.byref v) = verificationIn rd (.byref w) →
      (reg (.byref v) ∨ reg (.controlled v)) → reg (.controlled w))
    (hbox : ∀ v u, u ∈ boxedTargets p (.boxed v) → reg (.boxed v) → reg u)
    (hnull : ∀ u, reference u = true → reg .null → reg u)
    {f : Fact} (h : Holds p rd f) :
    match f with
    | .sig a b | .method a b | .loc a b | .assign a b | .ver a b => reg a → reg b
    | _ => True := by
  induction h with
  | same | identity | equal => exact id
  | through _ _ a b | chain _ _ a b => exact fun r => b (a r)
  | parent hr e => exact hup _ _ hr (.inl e)
  | implements hr e => exact hup _ _ hr (.inr e)
  | vectors h _ => exact harr _ _ _ _ (.inl ⟨rfl, rfl⟩) h
  | arrays s h _ => exact harr _ _ _ _ (.inr s) h
  | list h _ => exact hlist _ _ h
  | variant hk h _ => exact hvar _ _ _ _ hk h
  | methods _ a | ordinary _ _ _ a | compatible _ a | assignment _ a => exact a
  | signature => exact hmeth _ _ _ _ _ _ _
  | pointers h _ => cases h with | pointerEq e => exact hkey _ _ (byref_key e)
  | representation e => exact hkey _ _ (by simp [key, e])
  | native32 a b | toNative a b => exact hkey _ _ (by simp [key, a, b])
  | via _ _ a b =>
    exact fun r => hkey _ _ (key_verification _) (b (a (hkey _ _ (key_verification _).symm r)))
  | controlled h _ => cases h with | pointerEq e => exact fun r => hctl _ _ e (.inr r)
  | restrict h _ => cases h with | pointerEq e => exact fun r => hctl _ _ e (.inl r)
  | @boxParent v u e =>
    refine hbox v u ?_
    cases v with
    | param => simp [directBase, boxableValue, valueType] at e
    | _ => exact List.mem_append_left _ (Option.mem_toList.2 e)
  | @boxInterface v u hb e =>
    refine hbox v u ?_
    cases v with
    | param => cases hb
    | _ => exact List.mem_append_right _ e
  | constraintType e => exact hbox _ _ (by simpa [boxedTargets] using e)
  | nullRef hr => exact hnull _ hr
  | _ => trivial

/-- The statement of `region_closed`, from `region_all`. -/
example (p : Program) (reg : Ty → Prop)
    (hnamed : ∀ t, reg t → ∃ k n a, t = .named k n a)
    (hparent : ∀ t u, reference t = true → directBase p t = some u → reg t → reg u)
    (himpl : ∀ t u, reference t = true → u ∈ interfaces p t → reg t → reg u)
    (hvar : ∀ k n a b, (k = .iface ∨ k = .delegate) → reg (.named k n a) →
      Holds p Reading.working (.args (p.variance n) a b) → reg (.named k n b))
    {f : Fact} (h : Holds p Reading.working f) :
    match f with
    | .sig a b | .method a b | .loc a b | .assign a b | .ver a b => reg a → reg b
    | _ => True := by
  have no : ∀ {t}, reg t → isNamed t = true := fun r => by
    obtain ⟨_, _, _, rfl⟩ := hnamed _ r; rfl
  have key := region_all p .working reg
    (fun t u e r => by obtain ⟨k, n, a, rfl⟩ := hnamed t r; rw [key_struct e.symm rfl]; exact r)
    (fun t u hr e => e.elim (hparent t u hr) (himpl t u hr))
    (fun k n a b hk ha r => hvar k n a b hk r ha) (fun _ _ _ _ _ _ r => nomatch no r)
    (fun _ _ _ r => nomatch no r) (fun _ _ _ _ _ _ _ r => nomatch no r)
    (fun _ _ _ r => r.elim (fun r => nomatch no r) (fun r => nomatch no r))
    (fun _ _ _ r => nomatch no r) (fun _ _ r => nomatch no r) h
  cases f <;> exact key

/-! ## From a type that only its representation relates -/

/-- Is the type one that no rule leads from, but for its representation? So are the numeric types, the
value types, the unmanaged pointer types and the generic parameters, among others. The reference types,
the method signature types, the boxed types, the null type and the managed pointers are not. -/
def inert : Ty → Bool
  | .named k _ _ => k == .value
  | .array .. | .method .. | .boxed _ | .null | .byref _ | .controlled _ => false
  | _ => true

theorem inert_key (t : Ty) : inert (key rd t) = inert t := by
  obtain ⟨a, c, d⟩ := rd
  cases t with
  | integer w s => cases w <;> cases c <;> cases d <;> rfl
  | enumeration n w s => cases w <;> cases c <;> cases d <;> rfl
  | _ => cases c <;> cases d <;> rfl

/-- **An inert type is related only to the types of its own class.** So an int32 is not
verifier-assignable-to an int64, nor to any reference type. It needs nothing of the program, and holds
under every reading. -/
theorem inert_not {t u : Ty} (ht : inert t = true) (hk : key rd t ≠ key rd u) :
    ¬ Holds p rd (.ver t u) := by
  have same : ∀ x, key rd x = key rd t → inert x = true := fun x e => by
    rw [← inert_key (rd := rd) x, e, inert_key]; exact ht
  intro h
  refine hk (region_all p rd (fun x => key rd x = key rd t) (fun _ _ e r => e.symm.trans r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h rfl).symm
  · intro x _ hr _ r
    have := same _ r
    cases x <;> simp_all [inert, reference]
  · rintro k n a b (rfl | rfl) _ r <;> exact absurd (same _ r) (by simp [inert])
  · intro _ _ _ _ _ _ r; exact absurd (same _ r) (by simp [inert])
  · intro _ _ _ r; exact absurd (same _ r) (by simp [inert])
  · intro _ _ _ _ _ _ _ r; exact absurd (same _ r) (by simp [inert])
  · rintro _ _ _ (r | r) <;> exact absurd (same _ r) (by simp [inert])
  · intro _ _ _ r; exact absurd (same _ r) (by simp [inert])
  · intro _ _ r; exact absurd (same _ r) (by simp [inert])

/-! ## From a type whose supertypes are a finite list -/

/-- May the type stand in a list of `list_not`? A boxed type may, and a named type, but for an interface
or delegate type with a parameter that is declared covariant or contravariant: rule 8 of compatible-with
can lead from such a type to other instances of it, which are not declared anywhere. -/
def fixed (p : Program) : Ty → Bool
  | .named k n _ => !(k == .iface || k == .delegate) || (p.variance n).all (· == .invariant)
  | .boxed _ => true
  | _ => false

/-- Where every parameter is invariant, rule 8 of compatible-with relates a list of arguments only to
itself. -/
theorem args_invariant {ds : List Variance} {a b : Args} (hd : ds.all (· == .invariant) = true)
    (h : Holds p rd (.args ds a b)) : b = a := by
  generalize hf : Fact.args ds a b = f at h
  induction h generalizing ds a b with
  | empty => cases hf; rfl
  | invariant _ ih => cases hf; simp at hd; rw [ih (by simpa using hd) rfl]
  | covariant => cases hf; simp at hd
  | contravariant => cases hf; simp at hd
  | _ => cases hf

theorem key_boxed {u v : Ty} (e : key rd (.boxed v) = key rd u) : u = .boxed v := by
  obtain ⟨a, c, d⟩ := rd
  cases u with
  | integer w s => cases w <;> cases c <;> cases d <;> cases e
  | enumeration n w s => cases w <;> cases c <;> cases d <;> cases e
  | _ => cases c <;> cases d <;> cases e <;> rfl

theorem key_fixed {t u : Ty} (hf : fixed p t = true) (e : key rd t = key rd u) : u = t := by
  cases t with
  | named => exact key_struct e.symm rfl
  | boxed => exact key_boxed e
  | _ => simp [fixed] at hf

/-- The types that one rule gives for a type from the tables of the program: its direct base class and
its interfaces, and for a boxed type also what rules 6 to 8 of verifier-assignable-to give. -/
def above (p : Program) (t : Ty) : List Ty := nextTypes p t ++ boxedTargets p t

/-- Has the list, for each of its types, all the types `above` it, and are all of its types `fixed`? -/
def closedList (p : Program) (L : List Ty) : Bool :=
  L.all (fixed p) && L.all fun t => (above p t).all fun u => decide (u ∈ L)

/-- **A type of a closed list is related only to types of the list.** The list has, for each of its
types, everything that the tables of the program give `above` it, and each of its types is `fixed`. So a
class in such a list is not verifier-assignable-to the null type, which no such list has, or to a class
that the list lacks. That a class is not among the base classes of another does not suffice: the tables
may lead to it in another way, and then the list has it. It needs nothing of the program, and holds under
every reading: the condition is on the list, which is finite, and can be computed. -/
theorem list_not {L : List Ty} (hc : closedList p L = true) {t u : Ty} (ht : t ∈ L) (hu : u ∉ L) :
    ¬ Holds p rd (.ver t u) := by
  simp only [closedList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hf, hc⟩ := hc
  intro h
  refine hu (region_all p rd (· ∈ L) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h ht)
  · intro x y e r; rw [key_fixed (hf _ r) e]; exact r
  · intro x y _ e r
    refine hc x r y (List.mem_append_left _ ?_)
    rcases e with e | e <;> simp [nextTypes, e]
  · intro k n a b hk ha r
    have := hf _ r
    rcases hk with rfl | rfl <;> simp only [fixed] at this <;>
      rw [args_invariant (by simpa using this) ha] <;> exact r
  · intro _ _ _ _ _ _ r; have := hf _ r; simp [fixed] at this
  · intro _ _ _ r; have := hf _ r; simp [fixed] at this
  · intro _ _ _ _ _ _ _ r; have := hf _ r; simp [fixed] at this
  · rintro _ _ _ (r | r) <;> have := hf _ r <;> simp [fixed] at this
  · intro v y e r; exact hc _ r y (List.mem_append_right _ e)
  · intro _ _ r; have := hf _ r; simp [fixed] at this

/-! ## From a managed pointer, under the working reading -/

/-- Is the type a managed pointer, ordinary or controlled-mutability? -/
def isPointer : Ty → Bool
  | .byref _ | .controlled _ => true
  | _ => false

/-- Is a managed pointer related to the other type? It is where the two point to types with the same
verification type, and the first is not a controlled-mutability pointer with the second an ordinary
one. -/
def pointerRelated : Ty → Ty → Bool
  | .byref v, .byref w | .byref v, .controlled w | .controlled v, .controlled w =>
    verification (.byref v) == verification (.byref w)
  | _, _ => false

/-- What the managed pointer `t` can be related to: the set for `pointer_not`. -/
def pointsAs (t : Ty) : Ty → Prop
  | .byref w => ∃ v, t = .byref v ∧ verification (.byref v) = verification (.byref w)
  | .controlled w =>
    ∃ v, (t = .byref v ∨ t = .controlled v) ∧ verification (.byref v) = verification (.byref w)
  | _ => False

theorem key_byref {u v : Ty} (e : key .working (.byref v) = key .working u) :
    ∃ w, u = .byref w ∧ verification (.byref v) = verification (.byref w) := by
  cases u with
  | integer w s => cases w <;> cases e
  | enumeration n w s => cases w <;> cases e
  | byref w => exact ⟨w, rfl, e⟩
  | _ => cases e

theorem key_controlled {u v : Ty} (e : key .working (.controlled v) = key .working u) :
    u = .controlled v := by
  cases u with
  | integer w s => cases w <;> cases e
  | enumeration n w s => cases w <;> cases e
  | controlled w => cases e; rfl
  | _ => cases e

/-- **A managed pointer is related only to managed pointers, as `pointerRelated` says.** So int32& is not
verifier-assignable-to int64&, nor to a class. It needs nothing of the program. It is proved under the
working reading only. -/
theorem pointer_not {t u : Ty} (ht : isPointer t = true) (hu : pointerRelated t u = false) :
    ¬ Holds p .working (.ver t u) := by
  intro h
  have key := region_all p .working (pointsAs t)
    (by
      intro x y e r
      cases x with
      | byref x =>
        obtain ⟨w, rfl, e⟩ := key_byref e
        obtain ⟨v, ht, e'⟩ := r
        exact ⟨v, ht, e'.trans e⟩
      | controlled x => rw [key_controlled e]; exact r
      | _ => cases r)
    (by intro x _ hr _ r; cases x <;> first | (cases hr; done) | (cases r; done))
    (by intro _ _ _ _ _ _ r; cases r) (by intro _ _ _ _ _ _ r; cases r) (by intro _ _ _ r; cases r)
    (by intro _ _ _ _ _ _ _ r; cases r)
    (by
      rintro x y e (⟨v, ht, e'⟩ | ⟨v, ht, e'⟩)
      · exact ⟨v, .inl ht, e'.trans e⟩
      · exact ⟨v, ht, e'.trans e⟩)
    (by intro _ _ _ r; cases r) (by intro _ _ r; cases r) h
    (by cases t <;> first | (cases ht; done) | exact ⟨_, rfl, rfl⟩ | exact ⟨_, .inr rfl, rfl⟩)
  cases u with
  | byref w => obtain ⟨v, rfl, e⟩ := key; simp [pointerRelated, e] at hu
  | controlled w => obtain ⟨v, rfl | rfl, e⟩ := key <;> simp [pointerRelated, e] at hu
  | _ => cases key

end Codicil.Types.Decide.Apart
