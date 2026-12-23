import Codicil.Types.Laws

/-!
# What the merge does to a stored state

§III.1.8.1.3 keeps a stack state for each instruction. Where control arrives again, the
arriving state is merged with the stored one, and the result is "stored to replace the
existing stack state for the CIL instruction". This module proves what that does to the
stored state, from the definitions of `Codicil/Types/Merge.lean`. It adds no reading of
the standard. The merge is the one under the working choices (`Merge`), unless a statement
says otherwise, and the order on types is verifier-assignable-to, which is a preorder.

1. The merge gives back the stored type exactly when the arriving type is
   verifier-assignable-to it, in every program (`merge_keeps_iff`); and so for stack
   states (`stackMerge_keeps_iff`, `store_keeps_iff`).
2. The merge is an upper bound of the stored type and the arriving one, in a program in
   which no class or delegate is declared to extend a managed pointer (`merge_upper`,
   `stackMerge_upper`, `store_upper`). Without that condition the law fails
   (`managed_base_breaks_upper`, `ManagedBase.counterexample`).
3. Merging a state with itself changes nothing (`stackMerge_self`).
4. Which of two states is stored first can decide which type is stored
   (`merge_int32_native`).
5. In a program in which no class or delegate is declared to extend a managed pointer,
   the state stored after a list of arrivals is above
   each of them (`storeAll_upper`), and a list of arrivals ends with the state that was
   stored before it exactly when every arrival is below that state
   (`storeAll_keeps_iff`). That arrivals below the stored state leave it as it is needs no
   condition (`storeAll_keeps`).

What the order of three arrivals can decide is in `Codicil/Method/Orders.lean`.
-/

namespace Codicil.Method

open Codicil Codicil.Types

variable {p : Program}

/-! ## The chain of base classes and verifier-assignable-to -/

/-- A type is verifier-assignable-to its direct base class, unless that is a managed
pointer. -/
theorem verifier_directBase {t b : Ty} (e : directBase p t = some b)
    (hb : managed Reading.working b = false) : Verifier p t b := by
  have own : intermediate b = intermediate (verification b) := by
    simp only [intermediateIn, verification_fixed]
  have up (hr : reference t = true) (hm : managed Reading.working t = false) :
      Holds p Reading.working (.ver t (verification b)) :=
    .assignment (.chain (.compatible (.ordinary hm hb (.parent hr e))) (.representation own))
  cases t with
  | array => exact up rfl rfl
  | named k n a =>
    cases k with
    | value => cases e
    | _ => exact up rfl rfl
  | boxed v =>
    have hu : verification b = b := by
      cases v <;> simp [directBase] at e <;>
        first | (subst e; rfl) | (obtain ⟨_, rfl⟩ := e; rfl)
    show Holds p Reading.working (.ver (.boxed v) (verification b))
    rw [hu]
    exact .boxParent e
  | _ => cases e

/-- A type is verifier-assignable-to every type on its chain of base classes that is not a
managed pointer. -/
theorem verifier_line {t u : Ty} {ts : List Ty} (l : Line p t ts) (hu : u ∈ ts)
    (hm : managed Reading.working u = false) : Verifier p t u := by
  induction l with
  | root => rw [List.mem_singleton.1 hu]; exact .equal
  | @step t b bs e l ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · exact .equal
    · cases hb : managed Reading.working b with
      | false => exact verifier_trans (verifier_directBase e hb) (ih hu)
      | true =>
        have hn : directBase p b = none := by cases b <;> first | rfl | cases hb
        cases l with
        | root => rw [List.mem_singleton.1 hu, hb] at hm; cases hm
        | step e' => rw [hn] at e'; cases e'

theorem firstCommon_mem {xs ys : List Ty} {u : Ty} (f : FirstCommon ys xs u) :
    u ∈ xs ∧ u ∈ ys := by
  induction f with
  | hit h => exact ⟨List.mem_cons_self, h⟩
  | skip _ _ ih => exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩

/-- An object type is not a managed pointer. -/
theorem objectType_not_managed {t : Ty} (h : ObjectType t) : managed Reading.working t = false := by
  cases t <;> first | rfl | cases h

/-- Both types are verifier-assignable-to their closest common supertype, unless that is a
managed pointer. -/
theorem closest_upper {s t u : Ty} (c : Closest p s t u) (hm : managed Reading.working u = false) :
    Verifier p s u ∧ Verifier p t u := by
  obtain ⟨xs, ys, lx, ly, f⟩ := c
  have h := firstCommon_mem f
  exact ⟨verifier_line lx h.1 hm, verifier_line ly h.2 hm⟩

/-! ## Keeping the stored state -/

/-- The merge gives back the stored type exactly when the arriving type is
verifier-assignable-to it. "1. if S := T then U=S" (§III.1.8.1.3, paragraph 2) is one
direction; the other says that rules 2 and 3 never give the stored type back where rule 1
does not apply. It holds in every program. -/
theorem merge_keeps_iff (p : Program) (s t : Ty) : Merge p s t s ↔ Verifier p t s := by
  refine ⟨fun m => ?_, fun h => .inl ⟨h, rfl⟩⟩
  rcases m with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, o, _, c⟩
  · exact h
  · exact .equal
  · exact (closest_upper c (objectType_not_managed o)).2

/-- The merge of two stack states gives back the stored one exactly when the arriving one
is below it, slot by slot. "If they match, then the overall merge shall be computed by
merging the states slot-by-slot" (§III.1.8.1.3, paragraph 2). -/
theorem stackMerge_keeps_iff (p : Program) (ss ts : StackState) :
    StackMerge p ss ts ss ↔ StackLE p ts ss := by
  constructor
  · intro m
    induction ss generalizing ts with
    | nil => cases m; exact .nil
    | cons s ss ih =>
      cases m with
      | slot e r => exact .cons ((merge_keeps_iff ..).1 e) (ih _ r)
  · intro h
    induction h with
    | nil => exact .empty
    | cons a _ ih => exact .slot ((merge_keeps_iff ..).2 a) ih

/-- An arrival leaves the stored state unchanged exactly when the arriving state is below
it, slot by slot. -/
theorem store_keeps_iff (p : Program) (ss ts : StackState) :
    Store p (some ss) ts ss ↔ StackLE p ts ss := stackMerge_keeps_iff p ss ts

/-! ## The merge is an upper bound -/

/-- No class or delegate is declared to extend a managed pointer. `Program` holds functions
and not checked declarations, so it does not say this. In a valid program "The graph of the
inherits-relation shall form a singly rooted tree with System.Object at the base"
(§I.8.9.9), and a managed pointer has no base class. What counts as a managed pointer is
what `managed` says under the working choices: under that of finding F-032, a
controlled-mutability managed pointer does not. -/
def NoManagedBase (p : Program) : Prop :=
  ∀ n a u, p.extendsAt n a = some u → managed Reading.working u = false

/-- No direct base class is a managed pointer, in a program that declares none. -/
theorem directBase_not_managed (hp : NoManagedBase p) {t u : Ty} (e : directBase p t = some u) :
    managed Reading.working u = false := by
  cases t with
  | array => cases e; rfl
  | named k n a =>
    cases k with
    | value => cases e
    | iface => cases e; rfl
    | _ => exact hp n a u e
  | boxed v =>
    cases v <;> simp [directBase] at e <;> first | (subst e; rfl) | (obtain ⟨_, rfl⟩ := e; rfl)
  | _ => cases e

/-- In a program in which no class or delegate is declared to extend a managed pointer, the
closest common supertype of two object types is not a managed pointer. -/
theorem closest_not_managed (hp : NoManagedBase p) {s t u : Ty} (o : ObjectType s)
    (c : Closest p s t u) : managed Reading.working u = false := by
  obtain ⟨xs, ys, lx, _, f⟩ := c
  have hu := (firstCommon_mem f).1
  have ho := objectType_not_managed o
  clear f o
  induction lx with
  | root => rw [List.mem_singleton.1 hu]; exact ho
  | step e _ ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ho
    · exact ih hu (directBase_not_managed hp e)

/-- A merge whose result is one of the two types, or is not a managed pointer, is an upper
bound of the two, in every program. -/
theorem merge_upper_of_result {s t u : Ty} (m : Merge p s t u)
    (h : u = s ∨ u = t ∨ managed Reading.working u = false) : Verifier p s u ∧ Verifier p t u := by
  rcases m with ⟨a, rfl⟩ | ⟨_, a, rfl⟩ | ⟨_, _, o, o', c⟩
  · exact ⟨.equal, a⟩
  · exact ⟨a, .equal⟩
  · refine closest_upper c ?_
    rcases h with rfl | rfl | h
    · exact objectType_not_managed o
    · exact objectType_not_managed o'
    · exact h

/-- The stored type and the arriving one are each verifier-assignable-to the merged type, in
a program in which no class or delegate is declared to extend a managed pointer. For rule 3
("let V be the closest common supertype of S and T then U=V", §III.1.8.1.3, paragraph 2)
this says that the closest common supertype is above both. -/
theorem merge_upper (hp : NoManagedBase p) {s t u : Ty} (m : Merge p s t u) :
    Verifier p s u ∧ Verifier p t u := by
  refine merge_upper_of_result m ?_
  rcases m with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, o, _, c⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (closest_not_managed hp o c))

/-- The stored stack state and the arriving one are each below the merged one, slot by slot,
in a program in which no class or delegate is declared to extend a managed pointer. -/
theorem stackMerge_upper (hp : NoManagedBase p) {ss ts us : StackState}
    (m : StackMerge p ss ts us) : StackLE p ss us ∧ StackLE p ts us := by
  induction m with
  | empty => exact ⟨.nil, .nil⟩
  | slot e _ ih =>
    have h := merge_upper hp e
    exact ⟨.cons h.1 ih.1, .cons h.2 ih.2⟩

/-- An arrival keeps the stored state or widens it: the state stored before and the arriving
one are each below the state "stored to replace the existing stack state for the CIL
instruction" (§III.1.8.1.3), in a program in which no class or delegate is declared to
extend a managed pointer. -/
theorem store_upper (hp : NoManagedBase p) {ss ts us : StackState}
    (m : Store p (some ss) ts us) : StackLE p ss us ∧ StackLE p ts us := stackMerge_upper hp m

/-! ### The condition is needed -/

/-- A class that is declared to extend a managed pointer and to implement no interface is
verifier-assignable-to itself only. Compatible-with on signature types relates it to the
managed pointer, by rule 3; compatible-with on location types does not (§I.8.7.2, rule 1). -/
theorem managed_base_only_itself {n : Nat} {a : Args} {z q : Ty}
    (he : p.extendsAt n a = some (.byref z)) (hi : p.implementsAt (.named .classType n a) = [])
    (h : Verifier p (.named .classType n a) q) : q = .named .classType n a := by
  suffices key : ∀ {f : Fact}, Holds p Reading.working f →
      match f with
      | .sig x y | .method x y =>
        x = .named .classType n a ∨ x = .byref z → y = .named .classType n a ∨ y = .byref z
      | .loc x y | .assign x y | .ver x y => x = .named .classType n a → y = .named .classType n a
      | _ => True from eq_of_verification_named (key h rfl)
  intro f k
  induction k with
  | same => exact id
  | through _ _ ih1 ih2 => exact fun e => ih2 (ih1 e)
  | parent hr e =>
    rintro (rfl | rfl)
    · exact .inr (Option.some.inj (e.symm.trans he))
    · cases hr
  | implements hr e =>
    rintro (rfl | rfl)
    · simp [interfaces, hi] at e
    · cases hr
  | vectors => rintro (e | e) <;> cases e
  | arrays => rintro (e | e) <;> cases e
  | list => rintro (e | e) <;> cases e
  | variant hk => rintro (e | e) <;> cases e; rcases hk with hk | hk <;> cases hk
  | methods _ ih => exact ih
  | signature => rintro (e | e) <;> cases e
  | ordinary _ hu _ ih =>
    intro e
    rcases ih (.inl e) with e | rfl
    · exact e
    · cases hu
  | pointers => intro e; cases e
  | identity => exact id
  | chain _ _ ih1 ih2 => exact fun e => ih2 (ih1 e)
  | representation e => rintro rfl; exact eq_of_intermediate_named e.symm
  | native32 e => rintro rfl; cases e
  | toNative e => rintro rfl; cases e
  | compatible _ ih => exact ih
  | equal => exact id
  | via _ _ ih1 ih2 => rintro rfl; exact eq_of_verification_named (ih2 (ih1 rfl))
  | assignment _ ih => exact ih
  | controlled => intro e; cases e
  | restrict => intro e; cases e
  | boxParent => intro e; cases e
  | boxInterface => intro e; cases e
  | constraintType => intro e; cases e
  | nullRef => intro e; cases e
  | _ => trivial

/-- In any program, two different classes that are declared to extend one managed pointer
and to implement no interface merge to it by rule 3, and neither is verifier-assignable-to
it: the merge is not an upper bound of either. No valid program declares such classes. -/
theorem managed_base_breaks_upper {m n : Nat} {a b : Args} {z : Ty}
    (hne : Ty.named .classType m a ≠ .named .classType n b)
    (hs : p.extendsAt m a = some (.byref z)) (ht : p.extendsAt n b = some (.byref z))
    (is : p.implementsAt (.named .classType m a) = [])
    (it : p.implementsAt (.named .classType n b) = []) :
    Merge p (.named .classType m a) (.named .classType n b) (.byref z) ∧
    ¬ Verifier p (.named .classType m a) (.byref z) ∧
    ¬ Verifier p (.named .classType n b) (.byref z) := by
  refine ⟨.inr (.inr ⟨fun h => hne (managed_base_only_itself ht it h),
      fun h => hne (managed_base_only_itself hs is h).symm, .inl rfl, .inl rfl,
      [.named .classType m a, .byref z], [.named .classType n b, .byref z],
      .step hs (.root rfl), .step ht (.root rfl), .skip ?_ (.hit (by simp))⟩),
    fun h => ?_, fun h => ?_⟩
  · simpa using hne
  · cases managed_base_only_itself hs is h
  · cases managed_base_only_itself ht it h

/-! ## Merging a state with itself -/

/-- The merge of a type with itself is that type, by rule 1. -/
theorem merge_self (p : Program) (s : Ty) : Merge p s s s := .inl ⟨.equal, rfl⟩

theorem stackLE_refl (p : Program) (ss : StackState) : StackLE p ss ss := by
  induction ss with
  | nil => exact .nil
  | cons _ _ ih => exact .cons .equal ih

theorem stackLE_trans {xs ys zs : StackState} (a : StackLE p xs ys) (b : StackLE p ys zs) :
    StackLE p xs zs := by
  induction a generalizing zs with
  | nil => exact b
  | cons h _ ih =>
    cases b with
    | cons k r => exact .cons (verifier_trans h k) (ih r)

/-- The merge of a stack state with itself is that state. -/
theorem stackMerge_self (p : Program) (ss : StackState) : StackMerge p ss ss ss :=
  (stackMerge_keeps_iff ..).2 (stackLE_refl p ss)

/-! ## Which state is stored first -/

/-- The merge depends on which of two types is stored. int32 and native int are each
verifier-assignable-to the other, so rule 1 ("if S := T then U=S") keeps whichever was
stored, in every program. -/
theorem merge_int32_native (p : Program) :
    Merge p (.integer .w32 false) (.integer .native false) (.integer .w32 false) ∧
    Merge p (.integer .native false) (.integer .w32 false) (.integer .native false) ∧
    Ty.integer .w32 false ≠ .integer .native false :=
  ⟨.inl ⟨(int32_native_both p).2, rfl⟩, .inl ⟨(int32_native_both p).1, rfl⟩, by decide⟩

/-- So two paths that arrive at one instruction, one with an int32 on the stack and the
other with a native int, leave different stored states in the two orders. -/
theorem store_int32_native (p : Program) :
    Store p (some [.integer .w32 false]) [.integer .native false] [.integer .w32 false] ∧
    Store p (some [.integer .native false]) [.integer .w32 false] [.integer .native false] ∧
    [Ty.integer .w32 false] ≠ [.integer .native false] :=
  ⟨.slot (merge_int32_native p).1 .empty, .slot (merge_int32_native p).2.1 .empty, by decide⟩

/-! ## A list of arrivals -/

/-- `StoreAll p old arrivals result`: with `old` stored at an instruction (or nothing), the
stack states `arrivals` arrive one after another, each is stored or merged, and `result` is
what is stored at the end. "As the verification algorithm simulates all control flow paths
it shall merge the simulated stack state with any existing stack state at the next CIL
instruction in the flow" (§III.1.8.1.3). Where one of the merges fails there is no
result. -/
inductive StoreAll (p : Program) : Option StackState → List StackState → Option StackState → Prop
  | done {old} : StoreAll p old [] old
  | arrive {old new stored rest result} : Store p old new stored →
      StoreAll p (some stored) rest result → StoreAll p old (new :: rest) result

section Executable

variable (h : Height p) (test : Ty → Ty → Bool)

/-- The executable form of `StoreAll`: `none` where a merge fails. -/
def storeAll : Option StackState → List StackState → Option (Option StackState)
  | old, [] => some old
  | old, new :: rest =>
    match store h test old new with
    | some stored => storeAll (some stored) rest
    | none => none

variable (ok : ∀ x y, Verifier p x y ↔ test x y = true)

include ok in
theorem storeAll_iff (old : Option StackState) (arrivals : List StackState)
    (result : Option StackState) :
    StoreAll p old arrivals result ↔ storeAll h test old arrivals = some result := by
  constructor
  · intro s
    induction s with
    | done => rfl
    | arrive e _ ih => simp [storeAll, (store_iff h test ok ..).1 e, ih]
  · induction arrivals generalizing old with
    | nil => simp only [storeAll, Option.some.injEq]; rintro rfl; exact .done
    | cons new rest ih =>
      cases e : store h test old new with
      | none => simp [storeAll, e]
      | some stored =>
        simp only [storeAll, e]
        exact fun k => .arrive ((store_iff h test ok ..).2 e) (ih _ k)

end Executable

/-- After a list of arrivals, what was stored before and each arriving state is below the
stored state, slot by slot, in a program in which no class or delegate is declared to
extend a managed pointer. -/
theorem storeAll_upper (hp : NoManagedBase p) {old : Option StackState}
    {arrivals : List StackState} {us : StackState} (s : StoreAll p old arrivals (some us)) :
    (∀ ss, old = some ss → StackLE p ss us) ∧ ∀ ts, ts ∈ arrivals → StackLE p ts us := by
  generalize hr : some us = result at s
  induction s with
  | done =>
    subst hr
    exact ⟨fun ss e => by cases e; exact stackLE_refl p us, fun _ h => by cases h⟩
  | @arrive old new stored rest result e _ ih =>
    have ⟨above, all⟩ := ih hr
    have last := above stored rfl
    cases old with
    | none =>
      cases e
      refine ⟨fun _ e => (nomatch e), fun ts h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact last
      · exact all ts h
    | some ss =>
      have up := store_upper hp e
      refine ⟨fun _ e => by cases e; exact stackLE_trans up.1 last, fun ts h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact stackLE_trans up.2 last
      · exact all ts h

/-- Arrivals that are each below the stored state leave it unchanged, in every program. -/
theorem storeAll_keeps {arrivals : List StackState} {us : StackState}
    (h : ∀ ts, ts ∈ arrivals → StackLE p ts us) : StoreAll p (some us) arrivals (some us) := by
  induction arrivals with
  | nil => exact .done
  | cons ts rest ih =>
    exact .arrive ((store_keeps_iff ..).2 (h ts List.mem_cons_self))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A list of arrivals ends with the state that was stored before it exactly when each
arriving state is below that state, in a program in which no class or delegate is declared
to extend a managed pointer. The condition is used from left to right only. -/
theorem storeAll_keeps_iff (hp : NoManagedBase p) (arrivals : List StackState) (us : StackState) :
    StoreAll p (some us) arrivals (some us) ↔ ∀ ts, ts ∈ arrivals → StackLE p ts us :=
  ⟨fun s => (storeAll_upper hp s).2, storeAll_keeps⟩

/-! ### The counterexample to the upper bound, as a program -/

namespace ManagedBase

/-- Two classes, `Left` (5) and `Right` (6), that are declared to extend int32&. No valid
program declares them. -/
def left : Ty := .named .classType 5 .nil
def right : Ty := .named .classType 6 .nil
def pointer : Ty := .byref (.integer .w32 false)

def program : Program where
  objectName := 0
  arrayName := 1
  valueName := 2
  enumName := 3
  listName := 4
  extendsAt n _ := match n with
    | 0 => none
    | 3 => some (.named .classType 2 .nil)
    | 5 | 6 => some pointer
    | _ => some (.named .classType 0 .nil)
  implementsAt _ := []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []

/-- The merge need not be an upper bound in a `Program` that no declarations give: `Left`
and `Right` merge to int32&, and neither is verifier-assignable-to it. It fails for types,
for what is stored, and for a list of arrivals. -/
theorem counterexample :
    (Merge program left right pointer ∧
      ¬ Verifier program left pointer ∧ ¬ Verifier program right pointer) ∧
    (Store program (some [left]) [right] [pointer] ∧
      ¬ StackLE program [left] [pointer] ∧ ¬ StackLE program [right] [pointer]) ∧
    StoreAll program none [[left], [right]] (some [pointer]) := by
  have h : Merge program left right pointer ∧
      ¬ Verifier program left pointer ∧ ¬ Verifier program right pointer :=
    managed_base_breaks_upper (by decide) rfl rfl rfl rfl
  have s : Store program (some [left]) [right] [pointer] := .slot h.1 .empty
  exact ⟨h, ⟨s, fun k => by cases k with | cons a => exact h.2.1 a,
    fun k => by cases k with | cons a => exact h.2.2 a⟩, .arrive rfl (.arrive s .done)⟩

end ManagedBase

/-! ## Sources -/

/-- What each law of this module rests on. -/
def storedStated : List (Stated FindingId) :=
  [ { declarations := [ "Codicil.Method.merge_keeps_iff", "Codicil.Method.stackMerge_keeps_iff", "Codicil.Method.store_keeps_iff" ]
      defines := "the merge gives back the stored type, or the stored stack state, exactly when the arriving one is verifier-assignable-to it, slot by slot for stack states, in every program"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, rules 1-4" ]
      findings := [ .closestSupertype ]
      authorship := .joined }
  , { declarations := [ "Codicil.Method.merge_upper", "Codicil.Method.stackMerge_upper", "Codicil.Method.store_upper", "Codicil.Method.merge_upper_of_result", "Codicil.Method.NoManagedBase", "Codicil.Method.directBase_not_managed", "Codicil.Method.closest_not_managed" ]
      defines := "what was stored and what arrives are each verifier-assignable-to the merge of the two, for types, for stack states and for what is stored, in a program in which no class or delegate is declared to extend a managed pointer; for one merge, in any program, it is enough that the result is one of the two types or is not a managed pointer"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraphs 1-2"
        , .standard .I [8, 9, 9] "paragraph 1 (\"The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base\")" ]
      findings := [ .closestSupertype, .controlledPointers ]
      authorship := .joined }
  , { declarations := [ "Codicil.Method.managed_base_breaks_upper", "Codicil.Method.managed_base_only_itself", "Codicil.Method.ManagedBase.counterexample", "Codicil.Method.ManagedBase.program" ]
      defines := "refuted without the condition on the program: two different classes that are declared to extend one managed pointer and to implement no interface merge to it, and neither is verifier-assignable-to it; no valid program declares them"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, rule 3"
        , .standard .I [8, 9, 9] "paragraph 1 (\"The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base\")" ]
      findings := [ .closestSupertype, .controlledPointers ]
      authorship := .joined }
  , { declarations := [ "Codicil.Method.verifier_line", "Codicil.Method.verifier_directBase", "Codicil.Method.closest_upper", "Codicil.Method.firstCommon_mem", "Codicil.Method.objectType_not_managed" ]
      defines := "a type is verifier-assignable-to every type on its chain of base classes, and so to the closest common supertype of itself and another, unless that is a managed pointer"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, rule 3"
        , .standard .III [1, 8, 1, 2, 3] "rules 2, 3 and 6" ]
      findings := [ .closestSupertype, .controlledPointers ]
      authorship := .joined }
  , { declarations := [ "Codicil.Method.merge_self", "Codicil.Method.stackMerge_self", "Codicil.Method.stackLE_refl", "Codicil.Method.stackLE_trans" ]
      defines := "the merge of a type, or of a stack state, with itself changes nothing; the order on stack states is reflexive and transitive"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, rule 1"
        , .standard .III [1, 8, 1, 2, 3] "rules 1 and 2" ]
      authorship := .joined }
  , { declarations := [ "Codicil.Method.merge_int32_native", "Codicil.Method.store_int32_native" ]
      defines := "the merge depends on which of two states is stored: int32 and native int merge to whichever was stored first"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 2, rule 1"
        , .standard .I [8, 7, 3] "rule 4" ]
      authorship := .joined }
  , { declarations := [ "Codicil.Method.StoreAll", "Codicil.Method.storeAll", "Codicil.Method.storeAll_iff" ]
      defines := "what is stored at an instruction after a list of stack states has arrived there, one after another"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraph 1" ]
      findings := [ .closestSupertype ]
      authorship := .joined }
  , { declarations := [ "Codicil.Method.storeAll_upper", "Codicil.Method.storeAll_keeps", "Codicil.Method.storeAll_keeps_iff" ]
      defines := "in a program in which no class or delegate is declared to extend a managed pointer, every arrival is below the state stored at the end, slot by slot, and a list of arrivals ends with the state stored before it exactly when each arrival is below that state; that arrivals each below the stored state leave it as it is holds in every program"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraphs 1-2" ]
      findings := [ .closestSupertype, .controlledPointers ]
      authorship := .joined } ]

/-- Every record names a declaration and cites at least one place. -/
theorem storedStated_sourced : Stated.allSourced storedStated = true := by decide

end Codicil.Method
