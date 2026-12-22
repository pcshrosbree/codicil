import Codicil.Types.Merge

/-!
# The laws, and the laws that fail

The laws asked of this batch, each settled as a theorem or as a failed law with a
proved counterexample:

1. Each of the three relations is reflexive. Compatible-with and assignable-to are
   reflexive by their own rule 1, and verifier-assignable-to by its rule 1 applied to
   verification types; these proofs say only that the definitions have those rules.
   Compatible-with on location types is reflexive on every type under the working
   choice of finding F-032 (`location_refl`), and not under author 2's reading
   (`location_not_refl_controlledAsOrdinary`).
2. Each of the three is transitive, by its rule 2; for verifier-assignable-to the proof
   needs the verification type to be idempotent (`verification_fixed`).
3. The merge is a least upper bound. The order is verifier-assignable-to, the relation
   the merge is stated with ("S := T"), taken as a preorder: it is not antisymmetric,
   since int32 and native int are each verifier-assignable-to the other. On stack
   states the order is slot by slot on states with the same number of slots, as the
   merge is computed.
   * For inputs that rules 1 or 2 merge, the result is a least upper bound, under every
     reading of rule 3 (`comparable_least`).
   * Under the working choice of finding F-028 (the nearest common base class), a
     successful merge need not give a least upper bound, for types or for stacks:
     `Siblings.typeCounterexample` and `Siblings.stackCounterexample` (finding F-034).
   * Under author 1's reading (a least upper bound, or failure), a successful merge
     gives a least upper bound, for types and for stacks (`mergeLeast_isLUB`,
     `stackMergeLeast_isLUB`). For rule 3 that holds because the reading defines the
     result as a least upper bound.
   * Under both readings, two types can have a least upper bound and not merge:
     `Interfaces.not_complete` (finding F-035).

The other results check the definitions against the text and show the inputs on which
the readings of findings F-011, F-030, F-031 and F-032 differ. The negative facts are proved
by induction over every derivation of the relations.
-/

namespace Codicil.Types

open Codicil

/-! ## 1-2. Reflexivity and transitivity -/

theorem compatible_refl (p : Program) (rd : Reading) (x : Ty) : Holds p rd (.sig x x) := .same

theorem compatible_trans {p : Program} {rd : Reading} {x y z : Ty}
    (a : Holds p rd (.sig x y)) (b : Holds p rd (.sig y z)) : Holds p rd (.sig x z) :=
  .through a b

/-- Under the working choice of finding F-032, compatible-with on location types is
reflexive on every type. -/
theorem location_refl (p : Program) (x : Ty) : Location p x x := by
  cases x with
  | byref v => exact .pointers (.pointerEq rfl)
  | _ => exact .ordinary rfl rfl .same

/-- Under author 2's reading of finding F-032 no rule relates a controlled-mutability
pointer to itself as a location type. -/
theorem location_not_refl_controlledAsOrdinary (p : Program) (v : Ty) :
    ¬ Holds p Reading.controlledAsOrdinary (.loc (.controlled v) (.controlled v)) := by
  intro h
  cases h with
  | ordinary h1 _ _ => simp [managed, Reading.controlledAsOrdinary] at h1

theorem location_trans {p : Program} {rd : Reading} {x y z : Ty}
    (a : Holds p rd (.loc x y)) (b : Holds p rd (.loc y z)) : Holds p rd (.loc x z) := by
  cases a with
  | ordinary hx hy h =>
    cases b with
    | ordinary _ hz k => exact .ordinary hx hz (.through h k)
    | pointers => simp [managed] at hy
  | pointers h =>
    cases b with
    | ordinary hy => simp [managed] at hy
    | pointers k =>
      cases h with
      | pointerEq e =>
        cases k with
        | pointerEq f => exact .pointers (.pointerEq (e.trans f))

theorem assignable_refl (p : Program) (rd : Reading) (x : Ty) : Holds p rd (.assign x x) :=
  .identity

theorem assignable_trans {p : Program} {rd : Reading} {x y z : Ty}
    (a : Holds p rd (.assign x y)) (b : Holds p rd (.assign y z)) : Holds p rd (.assign x z) :=
  .chain a b

theorem verifier_refl (p : Program) (rd : Reading) (x : Ty) : VerifierIn p rd x x := .equal

theorem verifier_trans {p : Program} {rd : Reading} {x y z : Ty}
    (a : VerifierIn p rd x y) (b : VerifierIn p rd y z) : VerifierIn p rd x z := by
  apply Holds.via (v := verificationIn rd y)
  · rw [verification_fixed, verification_fixed]; exact a
  · rw [verification_fixed, verification_fixed]; exact b

/-- The order is not antisymmetric: int32 and native int are each
verifier-assignable-to the other (assignable-to rule 4). -/
theorem int32_native_both (p : Program) :
    Verifier p (.integer .w32 false) (.integer .native false) ∧
    Verifier p (.integer .native false) (.integer .w32 false) :=
  ⟨.assignment (.toNative rfl rfl), .assignment (.native32 rfl rfl)⟩

/-- The library's finding F-011 asks where an unmanaged pointer type becomes native
int. Whether that is at the verification type (the working choice) or only at the
intermediate type, an unmanaged pointer type and native int are each
verifier-assignable-to the other, and every unmanaged pointer type is
verifier-assignable-to every other. Under the second reading that is rule 3 of
assignable-to, since the intermediate types are the same. The two readings differ in
the verification type of an unmanaged pointer type, and not in these answers. Under
both, its intermediate type is native int, and that is the type a load from an
argument or a local puts on the stack (§III.3.38 and §III.3.43, Verifiability). -/
theorem unmanaged_native_both (p : Program) (s t : Ty) :
    (Verifier p (.unmanaged s) (.integer .native false) ∧
      Verifier p (.integer .native false) (.unmanaged s) ∧
      Verifier p (.unmanaged s) (.unmanaged t)) ∧
    (VerifierIn p Reading.unmanagedNativeAtIntermediate (.unmanaged s) (.integer .native false) ∧
      VerifierIn p Reading.unmanagedNativeAtIntermediate (.integer .native false) (.unmanaged s) ∧
      VerifierIn p Reading.unmanagedNativeAtIntermediate (.unmanaged s) (.unmanaged t)) :=
  ⟨⟨.equal, .equal, .equal⟩,
   ⟨.assignment (.representation rfl), .assignment (.representation rfl),
    .assignment (.representation rfl)⟩⟩

/-- The library's finding F-011 and arithmetic. A load from an argument or a local
puts the intermediate type of the declared type on the stack (§III.3.38 and §III.3.43,
Verifiability). For an unmanaged pointer type that is native int under the working
choice, and under the reading that translates at the intermediate type; it is the
pointer type itself under the reading that keeps an unmanaged pointer apart. So under
the working choice an `add` whose operand was loaded from such a location is judged as
an `add` on a native int, which Table III.2 admits as verifiable with an int32 or a
native int; under the reading that keeps the pointer apart, a rule can tell that it is
the arithmetic on a pointer of which §III.1.1.5 says "None of these operations is
allowed in verifiable code". -/
theorem unmanaged_loaded_as (s : Ty) :
    intermediateIn Reading.working (.unmanaged s) = .integer .native false ∧
    intermediateIn Reading.unmanagedNativeAtIntermediate (.unmanaged s) = .integer .native false ∧
    intermediateIn Reading.unmanagedAsOwnType (.unmanaged s) = .unmanaged s :=
  ⟨rfl, rfl, rfl⟩

/-- The library's finding F-011 and managed pointers. The verification type of a managed
pointer to an unmanaged pointer type, under the three readings: native int& under the
working choice, by the maintainer's decision of 2026-12-21, and the pointer type itself
under each of the two others. `Verification` gives the reason. -/
theorem unmanaged_byref_verification (s : Ty) :
    verificationIn Reading.working (.byref (.unmanaged s)) = .byref (.integer .native false) ∧
    verificationIn Reading.unmanagedNativeAtIntermediate (.byref (.unmanaged s))
      = .byref (.unmanaged s) ∧
    verificationIn Reading.unmanagedAsOwnType (.byref (.unmanaged s)) = .byref (.unmanaged s) :=
  ⟨rfl, rfl, rfl⟩

/-- A consequence of the decision that `unmanaged_byref_verification` states. Under the
working choice every managed pointer to an unmanaged pointer type is
pointer-element-compatible-with every other, since they have the same verification type
(§I.8.7.2). Under each other reading of finding F-011 the two must be the same type. -/
theorem unmanaged_byref_pointer (p : Program) (s t : Ty) :
    Holds p Reading.working (.pointer (.byref (.unmanaged s)) (.byref (.unmanaged t))) ∧
    (Holds p Reading.unmanagedNativeAtIntermediate
      (.pointer (.byref (.unmanaged s)) (.byref (.unmanaged t))) ↔ s = t) ∧
    (Holds p Reading.unmanagedAsOwnType
      (.pointer (.byref (.unmanaged s)) (.byref (.unmanaged t))) ↔ s = t) := by
  refine ⟨.pointerEq rfl, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · cases h with
    | pointerEq e => cases e; rfl
  · rintro rfl; exact .pointerEq rfl
  · cases h with
    | pointerEq e => cases e; rfl
  · rintro rfl; exact .pointerEq rfl

/-- The maintainer's ruling on finding F-033 (R-002): a typed reference has no boxed
form. It is a value type and not a boxable one (§I.8.2.4); `boxed` of it has no base
class and is not an object type; and rule 7 of verifier-assignable-to does not apply to
it, whatever interfaces the class library declares for it. -/
theorem typedref_no_boxed_form (p : Program) :
    ValueType .typedref ∧ ¬ HasBoxedForm .typedref ∧ directBase p (.boxed .typedref) = none ∧
    ¬ ObjectType (.boxed .typedref) ∧
    ∀ rd u, (Certificate.boxInterface .typedref u).check p rd = none := by
  refine ⟨trivial, ?_, rfl, ?_, fun rd u => ?_⟩
  · simp [HasBoxedForm, BoxableValue]
  · simp [ObjectType, BoxableValue]
  · simp [Certificate.check, boxableValue]

/-! ## Lemmas on the functions of §I.8.7 -/

/-- The direct base class of a reference type is a named type, or what the program
declares a class or delegate to extend. -/
theorem directBase_named_or_declared {p : Program} {t u : Ty} (hr : reference t = true)
    (e : directBase p t = some u) :
    (∃ k n a, u = .named k n a) ∨ ∃ n a, p.extendsAt n a = some u := by
  cases t with
  | array s v => cases e; exact .inl ⟨_, _, _, rfl⟩
  | named k n a =>
    cases k with
    | iface => cases e; exact .inl ⟨_, _, _, rfl⟩
    | classType => exact .inr ⟨n, a, e⟩
    | delegate => exact .inr ⟨n, a, e⟩
    | value => simp [reference] at hr
  | _ => simp [reference] at hr

/-- The interfaces directly implemented by a type are among those the program declares
for it. -/
theorem mem_interfaces {p : Program} {t u : Ty} (e : u ∈ interfaces p t) : u ∈ p.implementsAt t := by
  cases t <;> first | exact e | simp [interfaces] at e

/-- Only a named type has a named type as its verification type. -/
theorem eq_of_verification_named {t : Ty} {k : TypeKind} {n : Nat} {a : Args}
    (h : verificationIn Reading.working t = .named k n a) : t = .named k n a := by
  cases t with
  | named => exact h
  | _ => cases h

/-- Under the working choice of finding F-032, only a controlled-mutability pointer has
one as its verification type. -/
theorem eq_of_verification_controlled {t z : Ty}
    (h : verificationIn Reading.working t = .controlled z) : t = .controlled z := by
  cases t with
  | controlled => exact h
  | _ => cases h

/-- Only a named type has a named type as its intermediate type. -/
theorem eq_of_intermediate_named {t : Ty} {k : TypeKind} {n : Nat} {a : Args}
    (h : intermediateIn Reading.working t = .named k n a) : t = .named k n a := by
  cases t with
  | integer w _ => cases w <;> cases h
  | enumeration _ w _ => cases w <;> cases h
  | named => exact h
  | _ => cases h

/-! ## Finding F-030: no rule leads from a vector to a general array -/

/-- In a program that declares no general array as a base type or an interface, under
the working choice of finding F-030, nothing that is not a general array is
compatible-with a general array. -/
theorem general_only_from_general (p : Program)
    (hext : ∀ n a t, p.extendsAt n a = some t → ∀ m v, t ≠ .array (.general m) v)
    (himp : ∀ t u, u ∈ p.implementsAt t → ∀ m v, u ≠ .array (.general m) v)
    {f : Fact} (h : Holds p Reading.working f) :
    match f with
    | .sig a b | .method a b =>
      (∀ m v, a ≠ .array (.general m) v) → ∀ m v, b ≠ .array (.general m) v
    | _ => True := by
  induction h with
  | same => exact id
  | through _ _ ih1 ih2 => exact fun ha => ih2 (ih1 ha)
  | @parent t u hr e =>
    intro _ m v hu
    subst hu
    rcases directBase_named_or_declared hr e with ⟨k, n, a, h⟩ | ⟨n, a, h⟩
    · cases h
    · exact hext n a _ h m v rfl
  | @implements t u _ e =>
    intro _ m v hu
    subst hu
    exact himp _ _ (mem_interfaces e) m v rfl
  | vectors => intro _ m v h; cases h
  | @arrays s z v w hs _ _ =>
    intro ha m x hz
    cases hz
    cases s with
    | vector => simp [Rule6Shapes, Reading.working] at hs
    | general n => exact ha n v rfl
  | list => intro _ m v h; cases h
  | variant => intro _ m v h; cases h
  | methods _ ih => exact ih
  | signature => intro _ m v h; cases h
  | ordinary => trivial
  | _ => trivial

/-- Under the working choice of finding F-030, a vector is not compatible-with a
general array, in a program that declares no general array as a base type or an
interface. Under author 2's reading, `int32[]` is compatible-with a general array of
rank 1 of int32 by rule 6 (the example in `Relations.lean`). -/
theorem vector_not_compatible_general (p : Program)
    (hext : ∀ n a t, p.extendsAt n a = some t → ∀ m v, t ≠ .array (.general m) v)
    (himp : ∀ t u, u ∈ p.implementsAt t → ∀ m v, u ≠ .array (.general m) v)
    (v w : Ty) (n : Nat) : ¬ Compatible p (.array .vector v) (.array (.general n) w) := by
  intro h
  exact general_only_from_general p hext himp h (fun m x e => by cases e) n w rfl

theorem vector_compatible_general_vectorsInRule6 (p : Program) (v : Ty) :
    Holds p Reading.vectorsInRule6 (.sig (.array .vector v) (.array (.general 0) v)) :=
  .arrays (by decide) (.bits rfl)

/-! ## Finding F-011: the working choice relates whatever the other readings relate -/

/-- An unmanaged pointer type, or a managed pointer to one: the types whose verification
type depends on the reading of finding F-011. -/
def UnmanagedOrByref (t : Ty) : Prop := ∃ s, t = .unmanaged s ∨ t = .byref (.unmanaged s)

/-- The working choice of finding F-011 identifies whatever the other readings identify:
the verification type may be taken first under the other reading. -/
theorem working_after_other {rd : Reading}
    (hrd : rd = .unmanagedNativeAtIntermediate ∨ rd = .unmanagedAsOwnType) (t : Ty) :
    verification (verificationIn rd t) = verification t := by
  rcases hrd with rfl | rfl <;> cases t <;>
    first | rfl | (rename_i s; cases s <;> rfl)

/-- The same for the intermediate type. -/
theorem intermediate_after_other {rd : Reading}
    (hrd : rd = .unmanagedNativeAtIntermediate ∨ rd = .unmanagedAsOwnType) (t : Ty) :
    intermediate (intermediateIn rd t) = intermediate t := by
  rcases hrd with rfl | rfl <;> cases t with
  | integer w _ => cases w <;> rfl
  | enumeration _ w _ => cases w <;> rfl
  | byref s => cases s <;> rfl
  | _ => rfl

/-- Verifier-assignable-to, on types that are their own verification types under another
reading of finding F-011, holds under the working choice where it holds under that
reading; and so do the other judgments, on every type. -/
theorem holds_working_of_other {p : Program} {rd : Reading}
    (hrd : rd = .unmanagedNativeAtIntermediate ∨ rd = .unmanagedAsOwnType)
    (hc : ∀ n u, u ∈ p.constraints n → ¬ UnmanagedOrByref u)
    (hi : ∀ t u, u ∈ p.implementsAt t → ¬ UnmanagedOrByref u)
    {f : Fact} (h : Holds p rd f) :
    match f with
    | .ver a b => verificationIn rd a = a → verificationIn rd b = b → Verifier p a b
    | g => Holds p Reading.working g := by
  have same : ∀ {t u}, intermediateIn rd t = intermediateIn rd u → intermediate t = intermediate u :=
    fun {t u} e => by rw [← intermediate_after_other hrd t, e, intermediate_after_other hrd u]
  have num : ∀ {t w}, intermediateIn rd t = .integer w false →
      intermediate t = intermediate (.integer w false) :=
    fun {t w} e => by rw [← intermediate_after_other hrd t, e]
  have own : ∀ {u}, ¬ UnmanagedOrByref u → verificationIn rd u = u → verification u = u := by
    intro u hu e
    rcases hrd with rfl | rfl <;> cases u with
    | unmanaged s => exact absurd ⟨s, .inl rfl⟩ hu
    | byref s =>
      cases s with
      | unmanaged s => exact absurd ⟨s, .inr rfl⟩ hu
      | _ => exact e
    | _ => exact e
  have toOwn : ∀ x : Ty, intermediate (verification x) = intermediate x := by
    intro x; simp only [intermediateIn, verification_fixed]
  induction h with
  | same => exact .same
  | through _ _ a b => exact .through a b
  | parent a b => exact .parent a b
  | implements a b => exact .implements a b
  | vectors _ a => exact .vectors a
  | arrays hs _ a => rcases hrd with rfl | rfl <;> exact .arrays hs a
  | list _ a => exact .list a
  | variant k _ a => exact .variant k a
  | empty => exact .empty
  | invariant _ a => exact .invariant a
  | covariant _ _ a b => exact .covariant a b
  | contravariant _ _ a b => exact .contravariant a b
  | methods _ a => exact .methods a
  | elements _ a => exact .elements a
  | bits e => exact .bits e
  | signature i j _ _ a b => exact .signature i j a b
  | noParams => exact .noParams
  | nextParam _ _ a b => exact .nextParam a b
  | ordinary ht hu _ a => rcases hrd with rfl | rfl <;> exact .ordinary ht hu a
  | pointers _ a => exact .pointers a
  | @pointerEq v w e =>
    refine .pointerEq ?_
    show verification (.byref v) = verification (.byref w)
    rw [← working_after_other hrd (.byref v), e, working_after_other hrd (.byref w)]
  | identity => exact .identity
  | chain _ _ a b => exact .chain a b
  | representation e => exact .representation (same e)
  | native32 e1 e2 => exact .native32 (num e1) (num e2)
  | toNative e1 e2 => exact .toNative (num e1) (num e2)
  | compatible _ a => exact .compatible a
  | equal => exact fun _ _ => .equal
  | @via t v u _ _ a b =>
    intro _ _
    have h1 := a (verification_fixed rd t) (verification_fixed rd v)
    have h2 := b (verification_fixed rd v) (verification_fixed rd u)
    simp only [Verifier, VerifierIn, working_after_other hrd] at h1 h2
    exact verifier_trans h1 h2
  | @assignment t u _ a =>
    intro _ _
    exact .assignment (.chain (.representation (toOwn t))
      (.chain a (.representation (toOwn u).symm)))
  | controlled _ a => exact fun _ _ => .controlled a
  | @restrict v w _ a =>
    intro _ _
    cases a with
    | pointerEq e =>
      exact .restrict (.pointerEq ((verification_fixed Reading.working (.byref v)).trans e))
  | @boxParent v u e =>
    intro _ _
    have hu : verification u = u := by
      cases v <;> simp [directBase] at e <;>
        first | (subst e; rfl) | (obtain ⟨_, rfl⟩ := e; rfl)
    show Holds p Reading.working (.ver (.boxed v) (verification u))
    rw [hu]; exact .boxParent e
  | @boxInterface v u hb hu =>
    intro _ e
    show Holds p Reading.working (.ver (.boxed v) (verification u))
    rw [own (hi _ _ (mem_interfaces hu)) e]; exact .boxInterface hb hu
  | @constraintType n u hu =>
    intro _ e
    show Holds p Reading.working (.ver (.boxed (.param n)) (verification u))
    rw [own (hc _ _ hu) e]; exact .constraintType hu
  | @nullRef u hr =>
    intro _ e
    have hu : ¬ UnmanagedOrByref u := by rintro ⟨s, rfl | rfl⟩ <;> cases hr
    show Holds p Reading.working (.ver .null (verification u))
    rw [own hu e]; exact .nullRef hr

/-- Whatever is verifier-assignable-to a type under another reading of finding F-011 is
verifier-assignable-to it under the working choice, in a program in which no generic
parameter is constrained to an unmanaged pointer type or to a managed pointer to one, and
no declared interface is such a type. `boxed_param_unmanaged_constraint` shows that the
condition on constraints is needed. -/
theorem verifier_working_of_other {p : Program} {rd : Reading}
    (hrd : rd = .unmanagedNativeAtIntermediate ∨ rd = .unmanagedAsOwnType)
    (hc : ∀ n u, u ∈ p.constraints n → ¬ UnmanagedOrByref u)
    (hi : ∀ t u, u ∈ p.implementsAt t → ¬ UnmanagedOrByref u)
    {q r : Ty} (h : VerifierIn p rd q r) : Verifier p q r := by
  have h := holds_working_of_other hrd hc hi h (verification_fixed rd q) (verification_fixed rd r)
  simp only [Verifier, VerifierIn, working_after_other hrd] at h
  exact h

/-- The type that a load puts on the stack, and the address of a slot whose type is not a
managed pointer type, have the same verification type under the working choice whichever of
the three readings of finding F-011 gives them. With `verifier_working_of_other` this says
that if such a value is verifier-assignable-to a type, with the value and the relation both
taken under another reading, then so it is with both taken under the working choice. -/
theorem pushed_alike {rd : Reading}
    (hrd : rd = .unmanagedNativeAtIntermediate ∨ rd = .unmanagedAsOwnType) (t : Ty) :
    verification (intermediateIn rd t) = verification (intermediate t) ∧
    (managed Reading.working t = false →
      verification (.byref (verificationIn rd t)) = verification (.byref (verification t))) := by
  constructor
  · rcases hrd with rfl | rfl <;> cases t with
    | integer w _ => cases w <;> rfl
    | enumeration _ w _ => cases w <;> rfl
    | byref s => cases s <;> rfl
    | _ => rfl
  · intro hm
    rcases hrd with rfl | rfl <;> cases t with
    | byref s => cases hm
    | _ => rfl

/-! ## Findings F-031 and F-032: what a boxed generic parameter and a controlled-mutability
pointer are assignable-to -/

/-- A controlled-mutability pointer or a boxed generic parameter. -/
def Stuck (t : Ty) : Prop := (∃ x, t = .controlled x) ∨ (∃ n, t = .boxed (.param n))

theorem intermediate_stuck {t : Ty} (h : Stuck t) : intermediateIn Reading.working t = t := by
  rcases h with ⟨x, rfl⟩ | ⟨n, rfl⟩ <;> rfl

theorem eq_of_intermediate_stuck {t u : Ty} (hs : Stuck t) (h : intermediateIn Reading.working u = t) :
    u = t := by
  rcases hs with ⟨x, rfl⟩ | ⟨n, rfl⟩ <;>
  cases u with
  | integer w _ => cases w <;> cases h
  | enumeration _ w _ => cases w <;> cases h
  | controlled => cases h <;> rfl
  | boxed => cases h <;> rfl
  | _ => cases h

/-- Under the working choices, a controlled-mutability pointer and a boxed generic
parameter are compatible-with, compatible-with as location types, and assignable-to
only themselves. -/
theorem stuck_only_itself {p : Program} {f : Fact} (h : Holds p Reading.working f) :
    match f with
    | .sig a b | .method a b | .loc a b | .assign a b => Stuck a → b = a
    | _ => True := by
  induction h with
  | same => exact fun _ => rfl
  | through _ _ ih1 ih2 => intro hs; have e := ih1 hs; subst e; exact ih2 hs
  | parent hr _ => intro hs; rcases hs with ⟨x, rfl⟩ | ⟨n, rfl⟩ <;> simp [reference] at hr
  | implements hr _ => intro hs; rcases hs with ⟨x, rfl⟩ | ⟨n, rfl⟩ <;> simp [reference] at hr
  | vectors => intro hs; rcases hs with ⟨x, h⟩ | ⟨n, h⟩ <;> cases h
  | arrays => intro hs; rcases hs with ⟨x, h⟩ | ⟨n, h⟩ <;> cases h
  | list => intro hs; rcases hs with ⟨x, h⟩ | ⟨n, h⟩ <;> cases h
  | variant => intro hs; rcases hs with ⟨x, h⟩ | ⟨n, h⟩ <;> cases h
  | methods _ ih => exact ih
  | signature => intro hs; rcases hs with ⟨x, h⟩ | ⟨n, h⟩ <;> cases h
  | ordinary _ _ _ ih => exact ih
  | pointers => intro hs; rcases hs with ⟨x, h⟩ | ⟨n, h⟩ <;> cases h
  | identity => exact fun _ => rfl
  | chain _ _ ih1 ih2 => intro hs; have e := ih1 hs; subst e; exact ih2 hs
  | @representation t u e =>
    intro hs
    rw [intermediate_stuck hs] at e
    exact eq_of_intermediate_stuck hs e.symm
  | @native32 t u e _ =>
    intro hs; rw [intermediate_stuck hs] at e; subst e
    rcases hs with ⟨x, h⟩ | ⟨n, h⟩ <;> cases h
  | @toNative t u e _ =>
    intro hs; rw [intermediate_stuck hs] at e; subst e
    rcases hs with ⟨x, h⟩ | ⟨n, h⟩ <;> cases h
  | compatible _ ih => exact ih
  | _ => trivial

/-- Finding F-031, working choice. Take a constraint of a generic parameter that is its own
verification type and is not the boxed parameter itself. The boxed parameter is not
assignable-to it; it is verifier-assignable-to it, by rule 8; and the rule of author 2's
reading relates the two. -/
theorem boxed_param_not_assignable (p : Program) (n : Nat) (u : Ty) (hu : u ∈ p.constraints n)
    (hv : verification u = u) (hne : u ≠ .boxed (.param n)) :
    ¬ Assignable p (.boxed (.param n)) u ∧ Verifier p (.boxed (.param n)) u ∧
      BoxedConstraintRule p (.boxed (.param n)) u := by
  refine ⟨fun h => hne (stuck_only_itself h (.inr ⟨n, rfl⟩)), ?_, ⟨n, rfl, hu⟩⟩
  show Holds p Reading.working (.ver (.boxed (.param n)) (verification u))
  rw [hv]
  exact .constraintType hu

/-- Findings F-011 and F-031. Take a generic parameter whose only constraint is an unmanaged
pointer type. Under each other reading of finding F-011 the constraint is its own
verification type, and the boxed parameter is verifier-assignable-to it, by rule 8. Under
the working choice the verification type of the constraint is native int, and the boxed
parameter is not verifier-assignable-to it. Whether a program may declare such a constraint
is not settled: finding F-031 gives the passages of §II.9.11. -/
theorem boxed_param_unmanaged_constraint (p : Program) (n : Nat) (s : Ty)
    (h : p.constraints n = [.unmanaged s]) :
    VerifierIn p Reading.unmanagedNativeAtIntermediate (.boxed (.param n)) (.unmanaged s) ∧
    VerifierIn p Reading.unmanagedAsOwnType (.boxed (.param n)) (.unmanaged s) ∧
    ¬ Verifier p (.boxed (.param n)) (.unmanaged s) := by
  refine ⟨.constraintType (u := .unmanaged s) (by simp [h]),
    .constraintType (u := .unmanaged s) (by simp [h]), fun k => ?_⟩
  have eqBoxed : ∀ {t : Ty}, verification t = .boxed (.param n) → t = .boxed (.param n) := by
    intro t e
    cases t with
    | boxed => exact e
    | _ => cases e
  have notUnmanaged : ∀ {t : Ty}, verification t ≠ .unmanaged s := by
    intro t e; cases t <;> cases e
  suffices key : ∀ {f : Fact}, Holds p Reading.working f →
      match f with
      | .ver a b => a = .boxed (.param n) → b = .boxed (.param n) ∨ b = .unmanaged s
      | _ => True by
    rcases key k rfl with e | e <;> cases e
  intro f k
  induction k with
  | equal => exact .inl
  | via _ _ ih1 ih2 =>
    rintro rfl
    rcases ih1 rfl with e | e
    · rcases ih2 e with e | e
      · exact .inl (eqBoxed e)
      · exact absurd e notUnmanaged
    · exact absurd e notUnmanaged
  | assignment k _ => rintro rfl; exact .inl (stuck_only_itself k (.inr ⟨n, rfl⟩))
  | boxParent e => intro e'; cases e'; cases e
  | boxInterface e => intro e'; cases e'; cases e
  | constraintType hu =>
    intro e; cases e
    rw [h] at hu
    exact .inr (List.mem_singleton.1 hu)
  | controlled => intro e; cases e
  | restrict => intro e; cases e
  | nullRef => intro e; cases e
  | _ => trivial

/-- Finding F-032: under the working choice a controlled-mutability pointer to unsigned
int32 is not assignable-to one to int32; under author 2's reading it is, by rule 3. -/
theorem controlled_assignable_differs (p : Program) :
    ¬ Assignable p (.controlled (.integer .w32 true)) (.controlled (.integer .w32 false)) ∧
    Holds p Reading.controlledAsOrdinary
      (.assign (.controlled (.integer .w32 true)) (.controlled (.integer .w32 false))) := by
  refine ⟨fun h => ?_, .representation rfl⟩
  have := stuck_only_itself h (.inl ⟨_, rfl⟩)
  exact absurd this (by decide)

/-! ## Controlled-mutability pointers and the merge (§III.1.8.1.2.2, §III.1.8.1.3) -/

/-- §III.1.8.1.2.2: "a controlled-mutability managed pointer is not
verifier-assignable-to (§III.1.8.1.2.3) ordinary managed pointers". -/
theorem controlled_not_verifier_byref (p : Program) (v w : Ty) :
    ¬ Verifier p (.controlled v) (.byref w) := by
  suffices key : ∀ {f : Fact}, Holds p Reading.working f →
      match f with
      | .ver a b => (∃ x, a = .controlled x) → ∃ y, b = .controlled y
      | _ => True by
    intro h
    obtain ⟨y, hy⟩ := key h ⟨v, rfl⟩
    cases hy
  intro f h
  induction h with
  | equal => exact id
  | @via t m u _ _ ih1 ih2 =>
    rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := ih1 ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := ih2 ⟨y, hy⟩
    exact ⟨z, eq_of_verification_controlled hz⟩
  | assignment h0 _ =>
    rintro ⟨x, rfl⟩
    exact ⟨x, stuck_only_itself h0 (.inl ⟨x, rfl⟩)⟩
  | controlled => intro; exact ⟨_, rfl⟩
  | restrict => rintro ⟨x, h⟩; cases h
  | boxParent => rintro ⟨x, h⟩; cases h
  | boxInterface => rintro ⟨x, h⟩; cases h
  | constraintType => rintro ⟨x, h⟩; cases h
  | nullRef => rintro ⟨x, h⟩; cases h
  | _ => trivial

/-- An ordinary managed pointer is verifier-assignable-to a controlled-mutability
pointer to the same type, by rule 5. -/
theorem byref_verifier_controlled (p : Program) (v : Ty) :
    Verifier p (.byref v) (.controlled v) :=
  .restrict (.pointerEq (verification_fixed _ (.byref v)))

/-- §III.1.8.1.3, last paragraph: "Merging a controlled-mutability managed pointer with
an ordinary (that is, non-controlled-mutability) managed pointer to the same type
results in a controlled-mutability managed pointer to that type." It follows from rules
1 and 2 of the merge, whichever of the two is stored, under either reading of rule 3. -/
theorem controlled_merge (p : Program) (obj : Ty → Prop) (c : Ty → Ty → Ty → Prop) (v : Ty) :
    MergeBy p obj c (.controlled v) (.byref v) (.controlled v) ∧
    MergeBy p obj c (.byref v) (.controlled v) (.controlled v) :=
  ⟨.inl ⟨byref_verifier_controlled p v, rfl⟩,
   .inr (.inl ⟨controlled_not_verifier_byref p v v, byref_verifier_controlled p v, rfl⟩)⟩

/-! ## 3. The merge and least upper bounds -/

/-- `u` is a least upper bound of `s` and `t` in the order `le`. -/
def LeastUpper {α : Type} (le : α → α → Prop) (s t u : α) : Prop :=
  le s u ∧ le t u ∧ ∀ v, le s v → le t v → le u v

/-- The order on stack states: the same number of slots, and each slot's type
verifier-assignable-to the type of the corresponding slot. -/
inductive StackLE (p : Program) : StackState → StackState → Prop
  | nil : StackLE p [] []
  | cons {x y xs ys} : Verifier p x y → StackLE p xs ys → StackLE p (x :: xs) (y :: ys)

def stackLE (test : Ty → Ty → Bool) : StackState → StackState → Bool
  | [], [] => true
  | x :: xs, y :: ys => test x y && stackLE test xs ys
  | _, _ => false

theorem stackLE_iff {p : Program} (test : Ty → Ty → Bool)
    (ok : ∀ a b, Verifier p a b ↔ test a b = true) (xs ys : StackState) :
    StackLE p xs ys ↔ stackLE test xs ys = true := by
  constructor
  · intro e
    induction e with
    | nil => rfl
    | cons a _ ih => simp [stackLE, (ok ..).mp a, ih]
  · induction xs generalizing ys with
    | nil => cases ys <;> simp [stackLE]; exact .nil
    | cons x xs ih =>
      cases ys with
      | nil => simp [stackLE]
      | cons y ys =>
        simp only [stackLE, Bool.and_eq_true]
        exact fun ⟨a, b⟩ => .cons ((ok ..).mpr a) (ih _ b)

/-- When merge rule 1 or rule 2 applies, the result is a least upper bound, under
every reading of rule 3. -/
theorem comparable_least {p : Program} {obj : Ty → Prop} {c : Ty → Ty → Ty → Prop} {x y z : Ty}
    (m : MergeBy p obj c x y z) (h : Verifier p y x ∨ Verifier p x y) :
    LeastUpper (Verifier p) x y z := by
  rcases m with ⟨a, rfl⟩ | ⟨_, b, rfl⟩ | ⟨a, b, _⟩
  · exact ⟨.equal, a, fun _ e _ => e⟩
  · exact ⟨b, .equal, fun _ _ e => e⟩
  · exact False.elim (h.elim a b)

/-- Under author 1's reading of finding F-028, a successful merge of two types gives a
least upper bound. -/
theorem mergeLeast_isLUB {p : Program} {obj : Ty → Prop} {s t u : Ty}
    (m : MergeBy p obj (LeastClosest p) s t u) : LeastUpper (Verifier p) s t u := by
  rcases m with ⟨a, rfl⟩ | ⟨_, b, rfl⟩ | ⟨_, _, _, _, hc⟩
  · exact ⟨.equal, a, fun _ e _ => e⟩
  · exact ⟨b, .equal, fun _ _ e => e⟩
  · exact hc

/-- Under author 1's reading of finding F-028, a successful merge of two stack states
gives a least upper bound. -/
theorem stackMergeLeast_isLUB {p : Program} {obj : Ty → Prop} {ss ts us : StackState}
    (m : StackMergeBy (MergeBy p obj (LeastClosest p)) ss ts us) :
    LeastUpper (StackLE p) ss ts us := by
  induction m with
  | empty => exact ⟨.nil, .nil, fun _ h _ => by cases h; exact .nil⟩
  | slot e _ ih =>
    have hl := mergeLeast_isLUB e
    refine ⟨.cons hl.1 ih.1, .cons hl.2.1 ih.2.1, fun ws h1 h2 => ?_⟩
    cases h1 with
    | cons a1 r1 =>
      cases h2 with
      | cons a2 r2 => exact .cons (hl.2.2 _ a1 a2) (ih.2.2 _ r1 r2)

/-! ### A tool for the counterexamples

To show that no derivation relates two types, it is enough to give a set of named types
that contains the first, does not contain the second, and is closed under every rule
that can lead from a named type: rules 3, 4 and 8 of compatible-with. -/

/-- If `reg` holds only of named types and is closed under rules 3, 4 and 8 of
compatible-with, every type a member of `reg` is related to is a member too. -/
theorem region_closed (p : Program) (reg : Ty → Prop)
    (hnamed : ∀ t, reg t → ∃ k n a, t = .named k n a)
    (hparent : ∀ t u, reference t = true → directBase p t = some u → reg t → reg u)
    (himpl : ∀ t u, reference t = true → u ∈ interfaces p t → reg t → reg u)
    (hvar : ∀ k n a b, (k = .iface ∨ k = .delegate) → reg (.named k n a) →
      Holds p Reading.working (.args (p.variance n) a b) → reg (.named k n b))
    {f : Fact} (h : Holds p Reading.working f) :
    match f with
    | .sig a b | .method a b | .loc a b | .assign a b | .ver a b => reg a → reg b
    | _ => True := by
  have no : ∀ {t : Ty}, reg t → (∀ k n a, t ≠ .named k n a) → False := fun r hn => by
    obtain ⟨k, n, a, e⟩ := hnamed _ r
    exact hn k n a e
  induction h with
  | same => exact id
  | through _ _ ih1 ih2 => exact fun r => ih2 (ih1 r)
  | parent hr e => exact hparent _ _ hr e
  | implements hr e => exact himpl _ _ hr e
  | vectors => exact fun r => (no r (fun _ _ _ e => by cases e)).elim
  | arrays => exact fun r => (no r (fun _ _ _ e => by cases e)).elim
  | list => exact fun r => (no r (fun _ _ _ e => by cases e)).elim
  | variant hk ha _ => exact fun r => hvar _ _ _ _ hk r ha
  | methods _ ih => exact ih
  | signature => exact fun r => (no r (fun _ _ _ e => by cases e)).elim
  | ordinary _ _ _ ih => exact ih
  | pointers => exact fun r => (no r (fun _ _ _ e => by cases e)).elim
  | identity => exact id
  | chain _ _ ih1 ih2 => exact fun r => ih2 (ih1 r)
  | @representation t u e =>
    intro r
    obtain ⟨k, n, a, rfl⟩ := hnamed _ r
    have := eq_of_intermediate_named e.symm
    rw [this]; exact r
  | @native32 t u e _ =>
    intro r
    obtain ⟨k, n, a, rfl⟩ := hnamed _ r
    cases e
  | @toNative t u e _ =>
    intro r
    obtain ⟨k, n, a, rfl⟩ := hnamed _ r
    cases e
  | compatible _ ih => exact ih
  | equal => exact id
  | @via t v u _ _ ih1 ih2 =>
    intro r
    obtain ⟨k, n, a, rfl⟩ := hnamed _ r
    have r2 := ih2 (ih1 r)
    obtain ⟨k', n', a', e⟩ := hnamed _ r2
    rw [eq_of_verification_named e]
    rw [e] at r2
    exact r2
  | assignment _ ih => exact ih
  | controlled => exact fun r => (no r (fun _ _ _ e => by cases e)).elim
  | restrict => exact fun r => (no r (fun _ _ _ e => by cases e)).elim
  | boxParent => exact fun r => (no r (fun _ _ _ e => by cases e)).elim
  | boxInterface => exact fun r => (no r (fun _ _ _ e => by cases e)).elim
  | constraintType => exact fun r => (no r (fun _ _ _ e => by cases e)).elim
  | nullRef => exact fun r => (no r (fun _ _ _ e => by cases e)).elim
  | _ => trivial

/-- Rule 8 of compatible-with with no declared parameter relates a type only to
itself. -/
theorem args_nil {p : Program} {b : Args} (h : Holds p Reading.working (.args [] .nil b)) :
    b = .nil := by
  cases h; rfl

/-- Is the type a named type? -/
def isNamed : Ty → Bool
  | .named .. => true
  | _ => false

/-- The condition of rule 8 that `region_closed` needs, for one type: an interface or
delegate type in the set has no declared generic parameter and no argument. -/
def variantClosed (p : Program) : Ty → Bool
  | .named k n a => !(k == .iface || k == .delegate) || (p.variance n == [] && a == .nil)
  | _ => true

/-- `region_closed` for a finite set of types, with its conditions checked by
evaluation. -/
theorem region_list (p : Program) (L : List Ty)
    (h1 : L.all isNamed = true)
    (h2 : L.all (fun t => (directBase p t).all (fun u => decide (u ∈ L))) = true)
    (h3 : L.all (fun t => (interfaces p t).all (fun u => decide (u ∈ L))) = true)
    (h4 : L.all (variantClosed p) = true)
    {q r : Ty} (h : Verifier p q r) : q ∈ L → r ∈ L := by
  have hnamed : ∀ t, t ∈ L → ∃ k n a, t = .named k n a := by
    intro t r
    have := List.all_eq_true.1 h1 t r
    cases t <;> simp [isNamed] at this
    exact ⟨_, _, _, rfl⟩
  have key := region_closed p (· ∈ L) hnamed
    (fun t u _ e r => by
      have := List.all_eq_true.1 h2 t r
      rw [e] at this
      simpa using this)
    (fun t u _ e r => by
      have := List.all_eq_true.1 h3 t r
      simpa using List.all_eq_true.1 this u e)
    (fun k n a b hk r ha => by
      have := List.all_eq_true.1 h4 _ r
      have hk' : (k == .iface || k == .delegate) = true := by
        rcases hk with rfl | rfl <;> rfl
      simp only [variantClosed, hk', Bool.not_true, Bool.false_or, Bool.and_eq_true,
        beq_iff_eq] at this
      obtain ⟨hv, rfl⟩ := this
      rw [hv] at ha
      rw [args_nil ha]
      exact r)
    h
  intro hq
  obtain ⟨k, n, a, rfl⟩ := hnamed q hq
  have r2 := key hq
  obtain ⟨k', n', a', e⟩ := hnamed _ r2
  rw [eq_of_verification_named e]
  rw [e] at r2
  exact r2

/-! ### The first counterexample: siblings that share an interface (finding F-034) -/

namespace Siblings

/-- `System.Object` (0); two classes, `Left` (5) and `Right` (6), that extend it; and an
interface `Shared` (7) that both implement. -/
def root : Ty := .named .classType 0 .nil
def left : Ty := .named .classType 5 .nil
def right : Ty := .named .classType 6 .nil
def shared : Ty := .named .iface 7 .nil

def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 0 => none
    | 3 => some (.named .classType 2 .nil)
    | _ => some root
  implementsAt
    | .named .classType 5 _ | .named .classType 6 _ => [shared]
    | _ => []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []

/-- The types `Left` can be related to: itself, `System.Object` and `Shared`. -/
def upLeft : List Ty := [left, root, shared]
/-- The types `Right` can be related to. -/
def upRight : List Ty := [right, root, shared]
/-- The types `System.Object` can be related to. -/
def upRoot : List Ty := [root]

theorem closedLeft {q r : Ty} (h : Verifier program q r) : q ∈ upLeft → r ∈ upLeft :=
  region_list program upLeft (by decide) (by decide) (by decide) (by decide) h
theorem closedRight {q r : Ty} (h : Verifier program q r) : q ∈ upRight → r ∈ upRight :=
  region_list program upRight (by decide) (by decide) (by decide) (by decide) h
theorem closedRoot {q r : Ty} (h : Verifier program q r) : q ∈ upRoot → r ∈ upRoot :=
  region_list program upRoot (by decide) (by decide) (by decide) (by decide) h

theorem incomparable : ¬ Verifier program left right ∧ ¬ Verifier program right left ∧
    ¬ Verifier program root shared := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (closedLeft h (by decide)) (by decide)
  · exact absurd (closedRight h (by decide)) (by decide)
  · exact absurd (closedRoot h (by decide)) (by decide)

theorem common : Verifier program left shared ∧ Verifier program right shared :=
  ⟨.assignment (.compatible (.ordinary rfl rfl (.implements rfl (by decide)))),
   .assignment (.compatible (.ordinary rfl rfl (.implements rfl (by decide))))⟩

theorem upper : Verifier program left root ∧ Verifier program right root :=
  ⟨.assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl))),
   .assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl)))⟩

/-- Under the working choice of finding F-028, `Left` and `Right` merge to
`System.Object`. -/
theorem merged : Merge program left right root :=
  .inr (.inr ⟨incomparable.2.1, incomparable.1, .inl rfl, .inl rfl,
    [left, root], [right, root], .step rfl (.root rfl), .step rfl (.root rfl),
    .skip (by decide) (.hit (by decide))⟩)

/-- Finding F-034, for types: under the working choice of finding F-028 a successful
merge need not give a least upper bound. `Shared` is an upper bound of `Left` and
`Right` that `System.Object` is not verifier-assignable-to. -/
theorem typeCounterexample : Merge program left right root ∧
    ¬ LeastUpper (Verifier program) left right root :=
  ⟨merged, fun h => incomparable.2.2 (h.2.2 shared common.1 common.2)⟩

/-- Finding F-034, for stack states: the same, with stacks of one slot. -/
theorem stackCounterexample : StackMerge program [left] [right] [root] ∧
    ¬ LeastUpper (StackLE program) [left] [right] [root] := by
  refine ⟨.slot merged .empty, fun h => ?_⟩
  have e := h.2.2 [shared] (.cons common.1 .nil) (.cons common.2 .nil)
  cases e with
  | cons a => exact incomparable.2.2 a

/-- Under author 1's reading of finding F-028, `Shared` is the closest common supertype
of `Left` and `Right`, and they merge to it. -/
theorem leastClosest : LeastClosest program left right shared := by
  refine ⟨common.1, common.2, fun w h1 h2 => ?_⟩
  have r1 := closedLeft h1 (by decide)
  have r2 := closedRight h2 (by decide)
  simp only [upLeft, List.mem_cons, List.not_mem_nil, or_false] at r1
  rcases r1 with rfl | rfl | rfl
  · exact absurd r2 (by decide)
  · exact .assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl)))
  · exact .equal

theorem mergedLeast : MergeLeast program left right shared :=
  .inr (.inr ⟨incomparable.2.1, incomparable.1, .inl rfl, .inl rfl, leastClosest⟩)

end Siblings

/-! ### The second counterexample: two interfaces that both require a third (finding F-035) -/

namespace Interfaces

/-- `System.Object` (0) and three interfaces: `I1` (11) and `I2` (12) both require `I0`
(10). -/
def root : Ty := .named .classType 0 .nil
def i0 : Ty := .named .iface 10 .nil
def i1 : Ty := .named .iface 11 .nil
def i2 : Ty := .named .iface 12 .nil

def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 0 => none
    | 3 => some (.named .classType 2 .nil)
    | _ => some root
  implementsAt
    | .named .iface 11 _ | .named .iface 12 _ => [i0]
    | _ => []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []

/-- The types `I1` can be related to: itself, `I0` and `System.Object`. -/
def upI1 : List Ty := [i1, i0, root]
/-- The types `I2` can be related to. -/
def upI2 : List Ty := [i2, i0, root]

theorem closedI1 {q r : Ty} (h : Verifier program q r) : q ∈ upI1 → r ∈ upI1 :=
  region_list program upI1 (by decide) (by decide) (by decide) (by decide) h
theorem closedI2 {q r : Ty} (h : Verifier program q r) : q ∈ upI2 → r ∈ upI2 :=
  region_list program upI2 (by decide) (by decide) (by decide) (by decide) h

theorem i0_least : LeastUpper (Verifier program) i1 i2 i0 := by
  refine ⟨.assignment (.compatible (.ordinary rfl rfl (.implements rfl (by decide)))),
    .assignment (.compatible (.ordinary rfl rfl (.implements rfl (by decide)))),
    fun w h1 h2 => ?_⟩
  have r1 := closedI1 h1 (by decide)
  have r2 := closedI2 h2 (by decide)
  simp only [upI1, List.mem_cons, List.not_mem_nil, or_false] at r1
  rcases r1 with rfl | rfl | rfl
  · exact absurd r2 (by decide)
  · exact .equal
  · exact .assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl)))

theorem incomparable : ¬ Verifier program i2 i1 ∧ ¬ Verifier program i1 i2 :=
  ⟨fun h => absurd (closedI2 h (by decide)) (by decide),
   fun h => absurd (closedI1 h (by decide)) (by decide)⟩

/-- Finding F-035: `I0` is a least upper bound of `I1` and `I2`, and they do not merge,
under either reading of finding F-028: neither is verifier-assignable-to the other,
and interfaces are not object types, so rule 4 makes the merge fail. -/
theorem not_complete (c : Ty → Ty → Ty → Prop) :
    LeastUpper (Verifier program) i1 i2 i0 ∧ ∀ u, ¬ MergeBy program ObjectType c i1 i2 u := by
  refine ⟨i0_least, fun u m => ?_⟩
  rcases m with ⟨a, _⟩ | ⟨_, b, _⟩ | ⟨_, _, o, _, _⟩
  · exact incomparable.1 a
  · exact incomparable.2 b
  · simp [ObjectType, i1] at o

end Interfaces

/-- The law that every two types that have a least upper bound merge, for a reading of the
closest common supertype. It fails under both (`Interfaces.not_complete`). -/
def MergeIsComplete (c : Program → Ty → Ty → Ty → Prop) : Prop :=
  ∀ (p : Program) (s t u : Ty), LeastUpper (Verifier p) s t u → ∃ v, MergeBy p ObjectType (c p) s t v

theorem merge_not_complete : ¬ MergeIsComplete Closest ∧ ¬ MergeIsComplete LeastClosest := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, m⟩ := h _ _ _ _ (Interfaces.not_complete (Closest Interfaces.program)).1
    exact (Interfaces.not_complete _).2 v m
  · obtain ⟨v, m⟩ := h _ _ _ _ (Interfaces.not_complete (LeastClosest Interfaces.program)).1
    exact (Interfaces.not_complete _).2 v m

/-! ### Vectors of sibling classes

Classes `C1` (5) and `C2` (6) extend `B` (7), which extends `System.Object`. Under the
working choice of finding F-028, the chain of base classes of a vector goes straight
to `System.Array`, so if rule 3 merges `C1[]` and `C2[]` the result is `System.Array`;
yet `B[]` is an upper bound of both that `System.Array` is not verifier-assignable-to.
That neither of `C1[]` and `C2[]` is verifier-assignable-to the other, which rule 3
needs, is not proved here. -/

namespace Vectors

def root : Ty := .named .classType 0 .nil
def arr : Ty := .named .classType 1 .nil
def b : Ty := .named .classType 7 .nil
def c1 : Ty := .named .classType 5 .nil
def c2 : Ty := .named .classType 6 .nil

def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 0 => none
    | 3 => some (.named .classType 2 .nil)
    | 5 | 6 => some b
    | _ => some root
  implementsAt _ := []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []

/-- The types `System.Array` can be related to. -/
def upArray : List Ty := [arr, root]

theorem closedArray {q r : Ty} (h : Verifier program q r) : q ∈ upArray → r ∈ upArray :=
  region_list program upArray (by decide) (by decide) (by decide) (by decide) h

theorem bUpper : Verifier program (.array .vector c1) (.array .vector b) ∧
    Verifier program (.array .vector c2) (.array .vector b) :=
  ⟨.assignment (.compatible (.ordinary rfl rfl (.vectors (.elements (.parent rfl rfl))))),
   .assignment (.compatible (.ordinary rfl rfl (.vectors (.elements (.parent rfl rfl)))))⟩

theorem arrUpper : Verifier program (.array .vector c1) arr ∧
    Verifier program (.array .vector c2) arr :=
  ⟨.assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl))),
   .assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl)))⟩

theorem arr_not_below_b : ¬ Verifier program arr (.array .vector b) :=
  fun h => absurd (closedArray h (by decide)) (by decide)

/-- The working choice's closest common supertype of `C1[]` and `C2[]` is
`System.Array`. -/
theorem closest_is_array : Closest program (.array .vector c1) (.array .vector c2) arr :=
  ⟨[.array .vector c1, arr, root], [.array .vector c2, arr, root],
    .step rfl (.step rfl (.root rfl)), .step rfl (.step rfl (.root rfl)),
    .skip (by decide) (.hit (by decide))⟩

/-- So `System.Array` is not a least upper bound of `C1[]` and `C2[]`. -/
theorem array_not_least :
    ¬ LeastUpper (Verifier program) (.array .vector c1) (.array .vector c2) arr :=
  fun h => arr_not_below_b (h.2.2 _ bUpper.1 bUpper.2)

end Vectors

/-! ## Sources -/

/-- What each law and failed law rests on. The augments document amends §I.8.7 under
"Function Pointer Type Identity" and "Ref Fields", and §I.8.7.1 under "Covariant Return
Types". None bears on these laws: the first concerns function pointer types, the second
where the byref constraint is defined, and the third a relation for overriding that is
not defined here. All three are cited with the definitions in `typesStated` and
`relationsStated`. -/
def lawsStated : List (Stated FindingId) :=
  [ { declarations := [ "Codicil.Types.compatible_refl", "Codicil.Types.compatible_trans" ]
      defines := "compatible-with on signature types is reflexive and transitive, by its rules 1 and 2"
      cites :=
        [ .standard .I [8, 7, 1] "rules 1 and 2" ] }
  , { declarations := [ "Codicil.Types.location_refl", "Codicil.Types.location_trans" ]
      defines := "under the working choices, compatible-with on location types is reflexive on every type and transitive"
      cites :=
        [ .standard .I [8, 7, 2] "rules 1 and 2"
        , .standard .III [1, 8, 1, 2, 2] "paragraph 1" ]
      findings := [ .controlledPointers ] }
  , { declarations := [ "Codicil.Types.location_not_refl_controlledAsOrdinary" ]
      defines := "under author 2's reading of finding F-032, no rule relates a controlled-mutability pointer to itself as a location type"
      cites :=
        [ .standard .I [8, 7, 2] "rules 1 and 2" ]
      findings := [ .controlledPointers ] }
  , { declarations := [ "Codicil.Types.assignable_refl", "Codicil.Types.assignable_trans" ]
      defines := "assignable-to is reflexive and transitive, by its rules 1 and 2"
      cites :=
        [ .standard .I [8, 7, 3] "rules 1 and 2" ] }
  , { declarations := [ "Codicil.Types.verifier_refl", "Codicil.Types.verifier_trans" ]
      defines := "verifier-assignable-to is reflexive and transitive, under every reading"
      cites :=
        [ .standard .III [1, 8, 1, 2, 3] "paragraph 2, rules 1 and 2"
        , .standard .I [8, 7] "Definitions, \"The verification type\"" ] }
  , { declarations := [ "Codicil.Types.int32_native_both" ]
      defines := "verifier-assignable-to is not antisymmetric: int32 and native int are each verifier-assignable-to the other"
      cites :=
        [ .standard .I [8, 7, 3] "rule 4" ] }
  , { declarations := [ "Codicil.Types.unmanaged_native_both" ]
      defines := "an unmanaged pointer type and native int are each verifier-assignable-to the other, whether the pointer type becomes native int at the verification type or only at the intermediate type"
      cites :=
        [ .standard .I [8, 7, 3] "rule 3"
        , .standard .I [12, 1, 1, 1] "last paragraph" ]
      elsewhere := [11] }
  , { declarations := [ "Codicil.Types.unmanaged_loaded_as" ]
      defines := "what a load puts on the stack for an unmanaged pointer type: native int under the working choice of finding F-011 and under the reading that translates at the intermediate type, the pointer type itself under the reading that keeps it apart"
      cites :=
        [ .standard .I [8, 7] "Definitions, \"The intermediate type of a type T\""
        , .standard .I [12, 1, 1, 1] "last paragraph"
        , .standard .III [1, 1, 5] "the sentence after the list of operations (\"None of these operations is allowed in verifiable code.\")" ]
      elsewhere := [11]
      authorship := .afterDecision }
  , { declarations := [ "Codicil.Types.unmanaged_byref_verification" ]
      defines := "the verification type of a managed pointer to an unmanaged pointer type: native int& under the working choice of finding F-011, by a decision of the maintainer of 2026-12-21, and the pointer type itself under each other reading of it"
      cites :=
        [ .standard .I [8, 7] "Definitions, \"The verification type (§III.1.8.1.2.1) of a type T\", rules 1-3"
        , .standard .I [12, 1, 1, 1] "last paragraph (\"these types are translated into type native unsigned int for use by the VES\")" ]
      elsewhere := [11]
      authorship := .afterDecision }
  , { declarations := [ "Codicil.Types.unmanaged_byref_pointer" ]
      defines := "under the working choice of finding F-011 any two managed pointers to unmanaged pointer types are pointer-element-compatible-with each other; under each other reading only two that are the same type"
      cites :=
        [ .standard .I [8, 7, 2] "paragraph 3 (pointer-element-compatible-with)" ]
      elsewhere := [11]
      authorship := .afterDecision }
  , { declarations := [ "Codicil.Types.verifier_working_of_other", "Codicil.Types.holds_working_of_other", "Codicil.Types.working_after_other", "Codicil.Types.intermediate_after_other", "Codicil.Types.pushed_alike", "Codicil.Types.UnmanagedOrByref" ]
      defines := "what is verifier-assignable-to a type under either other reading of finding F-011 is so under the working choice, in a program that constrains no generic parameter to an unmanaged pointer type, or to a managed pointer to one, and declares no such type as an interface"
      cites :=
        [ .standard .I [8, 7] "Definitions, \"The verification type (§III.1.8.1.2.1) of a type T\", rules 1-3"
        , .standard .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9" ]
      elsewhere := [11]
      authorship := .afterDecision }
  , { declarations := [ "Codicil.Types.boxed_param_unmanaged_constraint" ]
      defines := "a boxed generic parameter whose only constraint is an unmanaged pointer type is verifier-assignable-to it under each other reading of finding F-011, and not under the working choice"
      cites :=
        [ .standard .III [1, 8, 1, 2, 3] "rule 8" ]
      findings := [ .boxedParamAssignable ]
      elsewhere := [11]
      authorship := .afterDecision }
  , { declarations := [ "Codicil.Types.typedref_no_boxed_form" ]
      defines := "a typed reference has no boxed form: it is a value type that is not boxable, its `boxed` has no base class and is not an object type, and rule 7 of verifier-assignable-to does not apply to it"
      cites :=
        [ .standard .I [8, 2, 4] "the list of boxable types, item 1 (\"A value type (including instantiations of generic value types) excluding typed references\")"
        , .standard .I [8, 6, 1, 3] "paragraph 4 (\"It shall not be boxed\")"
        , .augment "Ref Fields" "I.8.6.1.3" .I [8, 6, 1, 3]
        , .standard .I [8, 6, 1, 1] "paragraph 1, to which the augments document adds the paragraphs on the typed reference"
        , .augment "Ref Fields" "I.8.6.1.1" .I [8, 6, 1, 1]
        , .standard .III [1, 8, 1, 2, 3] "rules 6 and 7" ]
      findings := [ .boxedForm ]
      authorship := .afterDecision }
  , { declarations := [ "Codicil.Types.vector_not_compatible_general", "Codicil.Types.general_only_from_general", "Codicil.Types.vector_compatible_general_vectorsInRule6" ]
      defines := "under the working choice of finding F-030 a vector is not compatible-with a general array, in a program that declares no general array as a base type or an interface; under author 2's reading a vector is compatible-with the general array of rank 1 with the same element type"
      cites :=
        [ .standard .I [8, 7, 1] "rules 5-7" ]
      findings := [ .vectorsInRule6 ] }
  , { declarations := [ "Codicil.Types.boxed_param_not_assignable", "Codicil.Types.stuck_only_itself" ]
      defines := "under the working choices a boxed generic parameter, and a controlled-mutability pointer, are assignable-to only themselves; a boxed generic parameter is verifier-assignable-to a constraint that is its own verification type"
      cites :=
        [ .standard .III [1, 8, 1, 1] "\"To accommodate generics\""
        , .standard .III [1, 8, 1, 2, 3] "rule 8" ]
      findings := [ .boxedParamAssignable, .controlledPointers ] }
  , { declarations := [ "Codicil.Types.controlled_assignable_differs" ]
      defines := "a controlled-mutability pointer to unsigned int32 is assignable-to one to int32 under author 2's reading of finding F-032 and not under the working choice"
      cites :=
        [ .standard .I [8, 7, 3] "rule 3"
        , .standard .I [8, 7] "Definitions, \"The verification type\", rule 2" ]
      findings := [ .controlledPointers ] }
  , { declarations := [ "Codicil.Types.controlled_not_verifier_byref" ]
      defines := "a controlled-mutability pointer is not verifier-assignable-to an ordinary managed pointer, as §III.1.8.1.2.2 says"
      cites :=
        [ .standard .III [1, 8, 1, 2, 2] "paragraph 1, sentence 2" ]
      findings := [ .controlledPointers ] }
  , { declarations := [ "Codicil.Types.controlled_merge", "Codicil.Types.byref_verifier_controlled" ]
      defines := "the last paragraph of §III.1.8.1.3 follows from merge rules 1 and 2, whichever pointer is stored"
      cites :=
        [ .standard .III [1, 8, 1, 3] "last paragraph"
        , .standard .III [1, 8, 1, 2, 3] "rule 5" ] }
  , { declarations := [ "Codicil.Types.comparable_least", "Codicil.Types.LeastUpper" ]
      defines := "where merge rule 1 or 2 applies, the result is a least upper bound under verifier-assignable-to, under every reading of rule 3"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, rules 1-4" ] }
  , { declarations := [ "Codicil.Types.mergeLeast_isLUB", "Codicil.Types.stackMergeLeast_isLUB", "Codicil.Types.StackLE", "Codicil.Types.stackLE", "Codicil.Types.stackLE_iff" ]
      defines := "under author 1's reading of finding F-028 a successful merge gives a least upper bound, for types and for stack states"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, rules 1-4" ]
      findings := [ .closestSupertype ] }
  , { declarations := [ "Codicil.Types.Siblings.typeCounterexample", "Codicil.Types.Siblings.stackCounterexample", "Codicil.Types.Siblings.merged", "Codicil.Types.Siblings.incomparable", "Codicil.Types.Siblings.program" ]
      defines := "refuted under the working choice of finding F-028: a successful merge need not give a least upper bound, for types or for stack states (finding F-034)"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, rules 1-4"
        , .standard .I [8, 9, 11] "paragraph 1" ]
      findings := [ .closestSupertype, .mergeNotLeast ] }
  , { declarations := [ "Codicil.Types.Siblings.mergedLeast", "Codicil.Types.Siblings.leastClosest" ]
      defines := "under author 1's reading of finding F-028 the siblings of the counterexample merge to their shared interface"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, rules 1-4" ]
      findings := [ .closestSupertype ] }
  , { declarations := [ "Codicil.Types.merge_not_complete", "Codicil.Types.Interfaces.not_complete", "Codicil.Types.MergeIsComplete", "Codicil.Types.Interfaces.i0_least", "Codicil.Types.Interfaces.program" ]
      defines := "refuted under both readings of finding F-028: two types can have a least upper bound and not merge (finding F-035)"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, rules 1-4" ]
      findings := [ .mergeNotComplete ] }
  , { declarations := [ "Codicil.Types.Vectors.array_not_least", "Codicil.Types.Vectors.closest_is_array", "Codicil.Types.Vectors.bUpper", "Codicil.Types.Vectors.arr_not_below_b" ]
      defines := "under the working choice of finding F-028 the chains of two vectors of sibling classes meet at System.Array, which is not a least upper bound of them"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, rules 1-4"
        , .standard .I [8, 7] "Definitions, \"The direct base class of a type T\", rule 1" ]
      findings := [ .closestSupertype ] }
  , { declarations := [ "Codicil.Types.region_list", "Codicil.Types.region_closed" ]
      defines := "a set of named types closed under rules 3, 4 and 8 of compatible-with is closed under every rule: the tool for the negative results"
      cites :=
        [ .standard .I [8, 7, 1] "rules 1 and 2"
        , .standard .I [8, 7, 3] "rules 1 and 2"
        , .standard .III [1, 8, 1, 2, 3] "paragraph 2, rules 1 and 2" ] } ]

/-- Every record of `Codicil/Types/`, in module order. -/
def allStated : List (Stated FindingId) :=
  typesStated ++ functionsStated ++ relationsStated ++ mergeStated ++ lawsStated

/-- Every record cites at least one place. That every place in the augments document
which a record cites, or which a finding is about, names a heading of that document is
checked in `Codicil/Registry.lean` (`augment_places_known`, `finding_places_known`), for
these records and findings with all the others. -/
theorem allStated_cite : (allStated.all fun s => !s.cites.isEmpty) = true := by decide

/-- Every record names at least one declaration. -/
theorem allStated_declare : (allStated.all fun s => !s.declarations.isEmpty) = true := by decide

end Codicil.Types
