import Codicil.Types.Decide
import Codicil.Types.Decide.Apart.Closure

/-!
# Showing that two types are not related: three tests that need conditions on the program

The tests of `Codicil/Types/Decide/Apart/Closure.lean` ask nothing of the program. Those here do. They
rest on what kind of type the tables of the program give:

* `chain_not`: from a class or an array to a type that is neither an interface nor an array;
* `null_not`: from the null type to a type that is not a reference type;
* `array_iff`: what is related to an array, exactly.

`Rows` holds the conditions together. They are conditions on the tables that these tests use, and no
more is claimed for them: whether the standard asks them of a program is not said here. The examples
after `Rows` show that `chain_not`, `null_not` and `array_iff` are false without them.
-/

namespace Codicil.Types.Decide.Apart

open Codicil.Types.Decide.Universe (key key_struct reference_struct)
open Codicil.Types.Decide.Local (boxedTargets)

variable {p : Program} {rd : Reading}

/-! ## The conditions -/

/-- Is the type an interface type? -/
def isIface : Ty → Bool
  | .named .iface .. => true
  | _ => false

/-- Is the type an array? -/
def isArray : Ty → Bool
  | .array .. => true
  | _ => false

/-- Is the type a class, delegate or interface type? -/
def refNamed : Ty → Bool
  | .named k _ _ => k != .value
  | _ => false

/-- Every type in the table of interfaces is an interface type. It is a condition on the program that is
given: `Program` holds functions and not checked declarations, so it does not say this. -/
def InterfacesOnly (p : Program) : Prop := ∀ t u, u ∈ p.implementsAt t → isIface u = true

/-- What the tables of the program give is named: every type in the table of base classes, and every one
in the table of interfaces, is a class, delegate or interface type, and no constraint of a generic
parameter is an array or the null type. It is a condition on the program that is given, as
`InterfacesOnly` is: `Program` holds functions and not checked declarations, so it does not say this. -/
structure NamedUps (p : Program) : Prop where
  /-- What a class or delegate extends is a class, delegate or interface type. -/
  base : ∀ n a u, p.extendsAt n a = some u → refNamed u = true
  /-- What a type implements is a class, delegate or interface type. -/
  iface : ∀ t u, u ∈ p.implementsAt t → refNamed u = true
  /-- What constrains a generic parameter is neither an array nor the null type. -/
  constr : ∀ n u, u ∈ p.constraints n → isArray u = false ∧ u ≠ .null

/-- The conditions on the tables of a program that `chain_not`, `null_not` and `array_iff` use. Only one
who knows the tables can show them of a program. -/
structure Rows (p : Program) : Prop where
  /-- For `null_not` and `array_iff`. -/
  named : NamedUps p
  /-- For `chain_not`. -/
  ifaces : InterfacesOnly p

/-! ### The tests are false without them

Each program below breaks the condition that its theorem names, and the relation that the test would
refute holds there. -/

namespace Needed

/-- `Codicil.Types.bare`, but that class 5 extends the type given. -/
def extending (u : Ty) : Program :=
  { bare with extendsAt := fun n _ => if n = 5 then some u else none }
/-- The same, but that class 5 implements the type given. -/
def implementing (u : Ty) : Program :=
  { bare with implementsAt := fun t => if t = .named .classType 5 .nil then [u] else [] }
/-- The same, but that every generic parameter is constrained to the type given. -/
def constraining (u : Ty) : Program := { bare with constraints := fun _ => [u] }

private def five : Ty := .named .classType 5 .nil
private def six : Ty := .named .classType 6 .nil
private def i32 : Ty := .integer .w32 false
private def i32s : Ty := .array .vector i32

/-- `null_not` needs the first part of `NamedUps`: where a class extends an int32, the null type is
verifier-assignable-to an int32, through the class. -/
theorem null_not_needs_base : ¬ NamedUps (extending i32) ∧ Verifier (extending i32) .null i32 :=
  ⟨fun h => absurd (h.base 5 .nil i32 rfl) (by decide),
    .via (v := five) (.nullRef rfl) (.assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl))))⟩

/-- `null_not` needs the second part: the same, where the class implements an int32. -/
theorem null_not_needs_iface : ¬ NamedUps (implementing i32) ∧ Verifier (implementing i32) .null i32 :=
  ⟨fun h => absurd (h.iface five i32 (by decide)) (by decide),
    .via (v := five) (.nullRef rfl)
      (.assignment (.compatible (.ordinary rfl rfl (.implements rfl (by decide)))))⟩

/-- `array_iff` needs the first part of `NamedUps`: where a class extends an array, the class is
verifier-assignable-to the array, and is neither the null type nor an array. -/
theorem array_iff_needs_base : ¬ NamedUps (extending i32s) ∧ Verifier (extending i32s) five i32s :=
  ⟨fun h => absurd (h.base 5 .nil i32s rfl) (by decide),
    .assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl)))⟩

/-- `array_iff` needs the second part: the same, where the class implements an array. -/
theorem array_iff_needs_iface :
    ¬ NamedUps (implementing i32s) ∧ Verifier (implementing i32s) five i32s :=
  ⟨fun h => absurd (h.iface five i32s (by decide)) (by decide),
    .assignment (.compatible (.ordinary rfl rfl (.implements rfl (by decide))))⟩

/-- `array_iff` needs the third part, for an array: where an array constrains a generic parameter, the
boxed parameter is verifier-assignable-to the array. -/
theorem array_iff_needs_constr :
    ¬ NamedUps (constraining i32s) ∧ Verifier (constraining i32s) (.boxed (.param 0)) i32s :=
  ⟨fun h => absurd (h.constr 0 i32s (by decide)).1 (by decide), .constraintType (by decide)⟩

/-- And for the null type: where it constrains a generic parameter, the boxed parameter is
verifier-assignable-to it, and through it to every array. -/
theorem array_iff_needs_constr_null :
    ¬ NamedUps (constraining .null) ∧ Verifier (constraining .null) (.boxed (.param 0)) i32s :=
  ⟨fun h => (h.constr 0 .null (by decide)).2 rfl,
    .via (v := .null) (.constraintType (by decide)) (.nullRef rfl)⟩

/-- `chain_not` needs `InterfacesOnly`: where class 5 implements class 6, it is verifier-assignable-to
class 6, which is not among its base classes. -/
theorem chain_not_needs_ifaces :
    ¬ InterfacesOnly (implementing six) ∧ Verifier (implementing six) five six :=
  ⟨fun h => absurd (h five six (by decide)) (by decide),
    .assignment (.compatible (.ordinary rfl rfl (.implements rfl (by decide))))⟩

end Needed

/-! ## From a class or an array to a type that is not an interface -/

/-- As `closedList`, but that only base classes, and what is given for a boxed type, have to stay in the
list, and interfaces may be anything. The list has System.Object, which every interface leads to, and, if
the first type is an array (`arr`), System.Array. -/
def closedChain (p : Program) (arr : Bool) (L : List Ty) : Bool :=
  L.all (fun t => fixed p t || isIface t) && Decidable.decide (.named .classType p.objectName .nil ∈ L) &&
  (!arr || Decidable.decide (.named .classType p.arrayName .nil ∈ L)) &&
  L.all fun t => ((directBase p t).toList ++ boxedTargets p t).all fun u => isIface u || Decidable.decide (u ∈ L)

/-- **A type is related to no type outside its chain of base classes but interfaces and arrays.** So a
class that implements an interface with variance, which `list_not` does not cover, is not
verifier-assignable-to an unrelated class, and an array is not either. It needs `InterfacesOnly`, and
holds under every reading. -/
theorem chain_not (hi : InterfacesOnly p) {arr : Bool} {L : List Ty} (hc : closedChain p arr L = true)
    {t u : Ty} (ht : t ∈ L ∨ arr = true ∧ isArray t = true)
    (hu : u ∉ L) (hu1 : isIface u = false) (hu2 : isArray u = false) : ¬ Holds p rd (.ver t u) := by
  simp only [closedChain, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hf, ho⟩, ha⟩, hc⟩ := hc
  have imp : ∀ x y, y ∈ interfaces p x → isIface y = true := fun x y e => hi _ _ (mem_interfaces e)
  have none' : ∀ x, (fixed p x || isIface x) = false → isArray x = false →
      ¬ (isIface x = true ∨ (arr = true ∧ isArray x = true) ∨ x ∈ L) := by
    rintro x h1 h2 (h | ⟨_, h⟩ | h)
    · simp [h] at h1
    · simp [h] at h2
    · have := hf x h; simp at h1; simp [h1] at this
  intro h
  have key := region_all p rd (fun x => isIface x = true ∨ (arr = true ∧ isArray x = true) ∨ x ∈ L)
    (by
      intro x y e r
      rcases r with r | r | r
      · cases x <;> first | (cases r; done) | (rw [key_struct e.symm rfl]; exact .inl r)
      · cases x <;> first | (cases r.2; done) | (rw [key_struct e.symm rfl]; exact .inr (.inl r))
      · rcases hf x r with h | h
        · rw [key_fixed h e]; exact .inr (.inr r)
        · cases x <;> first | (cases h; done) | (rw [key_struct e.symm rfl]; exact .inr (.inr r)))
    (by
      intro x y hr e r
      rcases e with e | e
      · rcases r with r | r | r
        · cases x <;> simp [isIface] at r
          rename_i k _ _; cases k <;> simp at r
          cases e; exact .inr (.inr ho)
        · cases x <;> simp [isArray] at r
          cases e; exact .inr (.inr ((ha.resolve_left (by simp [r]))))
        · exact (hc x r y (List.mem_append_left _ (by simp [e]))).imp id .inr
      · exact .inl (imp _ _ e))
    (by
      intro k n a b hk hargs r
      rcases hk with rfl | rfl
      · exact .inl rfl
      · rcases r with r | r | r
        · cases r
        · cases r.2
        · have := (hf _ r).resolve_right (by simp [isIface])
          simp only [fixed] at this
          rw [args_invariant (by simpa using this) hargs]; exact .inr (.inr r))
    (by
      intro s z v w _ _ r
      rcases r with r | r | r
      · cases r
      · exact .inr (.inl ⟨r.1, rfl⟩)
      · have := hf _ r; simp [fixed, isIface] at this)
    (fun _ _ _ _ => .inl rfl)
    (fun _ _ _ _ _ _ _ r => absurd r (none' _ rfl rfl))
    (by rintro _ _ _ (r | r) <;> exact absurd r (none' _ rfl rfl))
    (by
      intro v y e r
      rcases r with r | r | r
      · cases r
      · cases r.2
      · exact (hc _ r y (List.mem_append_right _ e)).imp id .inr)
    (fun _ _ r => absurd r (none' _ rfl rfl)) h (ht.elim (.inr ∘ .inr) (.inr ∘ .inl))
  rcases key with h | h | h
  · simp [h] at hu1
  · simp [h.2] at hu2
  · exact hu h

/-! ## From the null type -/

/-- What a reference type extends or implements is a class, delegate or interface type, where the tables
give no other. -/
theorem ups_named (hp : NamedUps p) {t u : Ty} (hr : reference t = true)
    (e : directBase p t = some u ∨ u ∈ interfaces p t) : refNamed u = true := by
  rcases e with e | e
  · cases t with
    | array => cases e; rfl
    | named k n a =>
      cases k with
      | iface => cases e; rfl
      | value => cases e
      | _ => exact hp.base _ _ _ e
    | _ => cases hr
  · exact hp.iface _ _ (mem_interfaces e)

theorem key_null {u : Ty} (e : key rd .null = key rd u) : u = .null := by
  obtain ⟨a, c, d⟩ := rd
  cases u with
  | integer w s => cases w <;> cases c <;> cases d <;> cases e
  | enumeration n w s => cases w <;> cases c <;> cases d <;> cases e
  | null => rfl
  | _ => cases c <;> cases d <;> cases e

/-- **The null type is related only to itself and to reference types.** So it is not
verifier-assignable-to an int32, to a managed pointer or to a boxed type. It needs `NamedUps`, and holds
under every reading. -/
theorem null_not (hp : NamedUps p) {u : Ty} (h1 : u ≠ .null) (h2 : reference u = false) :
    ¬ Holds p rd (.ver .null u) := by
  intro h
  have key := region_all p rd (fun x => x = .null ∨ reference x = true)
    (by
      rintro x y e (rfl | r)
      · exact .inl (key_null e)
      · rw [key_struct e.symm (reference_struct r)]; exact .inr r)
    (fun x y hr e _ => .inr (by
      have := ups_named hp hr e
      cases y <;> simp_all [refNamed, reference]))
    (by rintro k n a b (rfl | rfl) _ _ <;> exact .inr rfl)
    (fun _ _ _ _ _ _ _ => .inr rfl) (fun _ _ _ _ => .inr rfl)
    (by rintro _ _ _ _ _ _ _ (r | r) <;> cases r)
    (by rintro _ _ _ ((r | r) | (r | r)) <;> cases r)
    (by rintro _ _ _ (r | r) <;> cases r)
    (fun _ hr _ => .inr hr) h (.inl rfl)
  rcases key with h | h
  · exact h1 h
  · simp [h] at h2

/-! ## To an array -/

/-- Is the type a method signature type? -/
def isMethod : Ty → Bool
  | .method .. => true
  | _ => false

/-- Compatible-with on signature types, from a type that is neither a reference type nor a method
signature type, is identity, in every program. -/
theorem sig_from_plain {t u : Ty} (h1 : reference t = false) (h2 : isMethod t = false)
    (h : Holds p rd (.sig t u)) : u = t := by
  suffices key : ∀ {f : Fact}, Holds p rd f → match f with
      | .sig a b | .method a b => a = t → b = t
      | _ => True from key h rfl
  intro f h
  induction h with
  | same => exact id
  | through _ _ a b => exact fun e => b (a e)
  | parent hr | implements hr => rintro rfl; simp [hr] at h1
  | vectors | arrays | list => rintro rfl; simp [reference] at h1
  | variant hk => rintro rfl; rcases hk with rfl | rfl <;> simp [reference] at h1
  | methods _ a => exact a
  | signature => rintro rfl; simp [isMethod] at h2
  | _ => trivial

/-- Compatible-with on signature types leads to an integer type only from that type, where the tables
give no other than named types. -/
theorem sig_to_integer (hp : NamedUps p) {t : Ty} {w : Width} {s : Bool}
    (h : Holds p rd (.sig t (.integer w s))) : t = .integer w s := by
  suffices key : ∀ {f : Fact}, Holds p rd f → match f with
      | .sig a b | .method a b => b = .integer w s → a = .integer w s
      | _ => True from key h rfl
  intro f h
  induction h with
  | same => exact id
  | through _ _ a b => exact fun e => a (b e)
  | parent hr e => rintro rfl; cases ups_named hp hr (.inl e)
  | implements hr e => rintro rfl; cases ups_named hp hr (.inr e)
  | vectors | arrays | list | variant | signature => intro e; cases e
  | methods _ a => exact a
  | _ => trivial

theorem reduced_cases {a b : Ty} (h : reduced (underlying a) = reduced (underlying b)) :
    underlying a = underlying b ∨
      ∃ w s s', underlying a = .integer w s ∧ underlying b = .integer w s' := by
  cases a <;> cases b <;> simp_all [reduced, underlying]

/-- Array-element-compatible-with is transitive, where the tables give no other than named types. No rule
of the relation says so. -/
theorem elem_trans (hp : NamedUps p) {t v u : Ty} (h1 : Holds p rd (.elem t v))
    (h2 : Holds p rd (.elem v u)) : Holds p rd (.elem t u) := by
  cases h1 with
  | elements a =>
    cases h2 with
    | elements b => exact .elements (.through a b)
    | bits b =>
      rcases reduced_cases b with e | ⟨w, s, s', e1, e2⟩
      · exact .elements (e ▸ a)
      · rw [e1] at a; have := sig_to_integer hp a
        exact .bits (by rw [this, e2]; rfl)
  | bits a =>
    cases h2 with
    | bits b => exact .bits (a.trans b)
    | elements b =>
      rcases reduced_cases a with e | ⟨w, s, s', e1, e2⟩
      · exact .elements (e ▸ b)
      · rw [e2] at b; have := sig_from_plain rfl rfl b
        exact .bits (by rw [this, e1]; rfl)

/-- What `array_iff` says of a type `t` and the array of shape `z` and element type `w`: `t` is the null
type, or an array of the same shape whose element type is array-element-compatible-with `w`. -/
def Into (p : Program) (z : ArrayShape) (w t : Ty) : Prop :=
  t = .null ∨ ∃ v, t = .array z v ∧ Holds p .working (.elem v w)

/-- Whatever is related to a type that `Into` holds of is such a type. -/
theorem into_all (hp : NamedUps p) {z : ArrayShape} {w : Ty} {f : Fact} (h : Holds p .working f) :
    match f with
    | .sig a b | .method a b | .loc a b | .assign a b | .ver a b => Into p z w b → Into p z w a
    | _ => True := by
  have named : ∀ {x}, refNamed x = true → ¬ Into p z w x := by
    rintro x h (rfl | ⟨v, rfl, _⟩) <;> cases h
  have key := region_all p .working (fun x => ¬ Into p z w x)
    (by
      intro x y e r
      rintro (rfl | ⟨v, rfl, hv⟩)
      · exact r (.inl (key_null e.symm))
      · exact r (.inr ⟨v, key_struct e rfl, hv⟩))
    (fun x y hr e _ => named (ups_named hp hr e))
    (by rintro k n a b (rfl | rfl) _ _ <;> exact named rfl)
    (by
      rintro s z' v w' hs hv r (e | ⟨x, e, hx⟩)
      · cases e
      · cases e
        have : s = z := by
          rcases hs with ⟨rfl, rfl⟩ | hs
          · rfl
          · obtain ⟨e, h⟩ := hs
            rcases h with h | ⟨h1, h2⟩
            · cases h
            · cases s <;> cases z <;> simp_all [rank]
        subst this
        exact r (.inr ⟨v, rfl, elem_trans hp hv hx⟩))
    (fun _ _ _ _ => named rfl)
    (by rintro _ _ _ _ _ _ _ _ (e | ⟨_, e, _⟩) <;> cases e)
    (by rintro _ _ _ _ (e | ⟨_, e, _⟩) <;> cases e)
    (by
      rintro v y hy _ hr
      have : refNamed y = true ∨ (isArray y = false ∧ y ≠ .null) := by
        cases v <;> simp [boxedTargets, directBase, boxableValue, valueType] at hy
        case param => exact .inr (hp.constr _ _ hy)
        all_goals first
          | (rcases hy with rfl | hy
             · exact .inl rfl
             · exact .inl (hp.iface _ _ (mem_interfaces hy)))
          | (rcases hy with ⟨_, rfl⟩ | hy
             · exact .inl rfl
             · exact .inl (hp.iface _ _ (mem_interfaces hy)))
          | exact .inl (hp.iface _ _ (mem_interfaces hy))
          | (simp [interfaces] at hy; try (subst hy; exact .inl rfl))
      rcases this with h | ⟨h1, h2⟩
      · exact named h hr
      · rcases hr with rfl | ⟨_, rfl, _⟩
        · exact h2 rfl
        · cases h1)
    (fun _ _ r => absurd (.inl rfl) r) h
  cases f <;> first
    | trivial
    | exact fun r => Classical.byContradiction fun n => key n r

/-- **What is related to an array**: the null type, and an array of the same shape whose element type is
array-element-compatible-with that of the first. So a class is not verifier-assignable-to an array, and
of two arrays the question goes down to their element types. It needs `NamedUps`, and is proved under the
working reading only. -/
theorem array_iff (hp : NamedUps p) {t w : Ty} {z : ArrayShape} :
    Holds p .working (.ver t (.array z w)) ↔
      t = .null ∨ ∃ v, t = .array z v ∧ Holds p .working (.elem v w) := by
  constructor
  · exact fun h => into_all hp h (.inr ⟨w, rfl, .elements .same⟩)
  · rintro (rfl | ⟨v, rfl, h⟩)
    · exact .nullRef rfl
    · refine .assignment (.compatible (.ordinary rfl rfl ?_))
      cases z with
      | vector => exact .vectors h
      | general n => exact .arrays ⟨rfl, .inr ⟨by simp, by simp⟩⟩ h

/-- The same for compatible-with on signature types, between two arrays. -/
theorem sig_array (hp : NamedUps p) {s z : ArrayShape} {v w : Ty}
    (h : Holds p .working (.sig (.array s v) (.array z w))) :
    s = z ∧ Holds p .working (.elem v w) := by
  rcases into_all hp h (.inr ⟨w, rfl, .elements .same⟩) with e | ⟨x, e, hx⟩
  · cases e
  · cases e; exact ⟨rfl, hx⟩

/-- Is it shown that the first type is not array-element-compatible-with the second? Two arrays are
compared by their shapes and then by their element types. For any other two types the reduced types have
to differ, and `decide` has to answer that the underlying types are not compatible. -/
def noElem (p : Program) (fuel : Nat) : Ty → Ty → Bool
  | .array s v, .array z w => s != z || noElem p fuel v w
  | v, w => reduced (underlying v) != reduced (underlying w) &&
      Decide.decide p .working fuel (.sig (underlying v) (underlying w)) == .doesNotHold

theorem noElem_sound (hp : NamedUps p) {fuel : Nat} {v w : Ty} (h : noElem p fuel v w = true) :
    ¬ Holds p .working (.elem v w) := by
  have base : ∀ {v w : Ty}, (reduced (underlying v) != reduced (underlying w) &&
      Decide.decide p .working fuel (.sig (underlying v) (underlying w)) == .doesNotHold) = true →
      ¬ Holds p .working (.elem v w) := by
    intro v w h e
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    cases e with
    | elements e => exact Decide.decide_doesNotHold h.2 e
    | bits e => exact h.1 e
  revert h
  fun_induction noElem p fuel v w with
  | case1 s v z w ih =>
    intro h e
    simp only [Bool.or_eq_true, bne_iff_ne] at h
    have := (show s = z ∧ Holds p .working (.elem v w) by
      cases e with
      | elements e => exact sig_array hp e
      | bits e => cases e; exact ⟨rfl, .elements .same⟩)
    rcases h with h | h
    · exact h this.1
    · exact ih h this.2
  | case2 v w _ => exact base

end Codicil.Types.Decide.Apart
