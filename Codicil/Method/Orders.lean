import Codicil.Method.Stored

/-!
# The order of three arrivals

§III.1.8.1.3 merges each state that arrives at an instruction with the one stored there.
This module asks what the order of the arrivals can decide. One state is stored, and two
more arrive in one order or in the other. It adds no reading of the standard.

* The order can decide whether the merge succeeds (`Orders.order_decides_success`), under
  either reading of finding F-028 (`Orders.order_decides_success_types`). A class that
  implements an interface is stored; the interface and a class that does not implement it
  arrive. The order that fails does so because an interface type is not an object type for
  rule 3; finding F-035 records the reading under which it would be one.
* Where both orders succeed, the order can decide which state is stored, and the two need
  not each be below the other (`Orders.order_decides_result`). The types are those of
  finding F-034. Under author 1's reading of finding F-028 the two are each below the
  other (`mergeLeast_orders_agree`).
* For class types whose chains of base classes end at `System.Object`, in a program in
  which every type that a type is declared to implement is an interface type, if one order
  succeeds so does the other, and the two stored states are each below the other
  (`classes_orders_agree`). The condition on the program is needed: where two classes are
  declared to implement a third class, the order decides which state is stored
  (`DeclaredClass.needed`). No valid file declares that (§II.22.23).
-/

namespace Codicil.Method

open Codicil Codicil.Types

variable {p : Program}

/-! ## Three arrivals: the order can decide -/

namespace Orders

open Siblings

/-- A class (8) of the program of `Siblings` that extends `System.Object` and implements no
interface. `Left` (5) and `Right` (6) implement the interface `Shared` (7). -/
def other : Ty := .named .classType 8 .nil

/-- The types `Other` can be related to. -/
def upOther : List Ty := [other, root]
/-- The types `Shared` can be related to. -/
def upShared : List Ty := [shared, root]

theorem closedOther {q r : Ty} (h : Verifier program q r) : q ∈ upOther → r ∈ upOther :=
  region_list program upOther (by decide) (by decide) (by decide) (by decide) h
theorem closedShared {q r : Ty} (h : Verifier program q r) : q ∈ upShared → r ∈ upShared :=
  region_list program upShared (by decide) (by decide) (by decide) (by decide) h

theorem below_root : Verifier program left root ∧ Verifier program other root ∧
    Verifier program shared root :=
  ⟨upper.1, .assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl))),
    .assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl)))⟩

theorem apart : ¬ Verifier program left other ∧ ¬ Verifier program other left ∧
    ¬ Verifier program shared left ∧ ¬ Verifier program shared other ∧
    ¬ Verifier program other shared :=
  ⟨fun h => absurd (closedLeft h (by decide)) (by decide),
   fun h => absurd (closedOther h (by decide)) (by decide),
   fun h => absurd (closedShared h (by decide)) (by decide),
   fun h => absurd (closedShared h (by decide)) (by decide),
   fun h => absurd (closedOther h (by decide)) (by decide)⟩

theorem closest_other : Closest program left other root :=
  ⟨[left, root], [other, root], .step rfl (.root rfl), .step rfl (.root rfl),
    .skip (by decide) (.hit (by decide))⟩

theorem leastClosest_other : LeastClosest program left other root := by
  refine ⟨below_root.1, below_root.2.1, fun w h1 h2 => ?_⟩
  have r1 := closedLeft h1 (by decide)
  have r2 := closedOther h2 (by decide)
  simp only [upOther, List.mem_cons, List.not_mem_nil, or_false] at r2
  rcases r2 with rfl | rfl
  · exact absurd r1 (by decide)
  · exact .equal

/-- For types: with `Left` stored, `Other` and then `Shared` merge to `System.Object`, under
either reading of finding F-028; `Shared` and then `Other` do not merge, whatever the
closest common supertype is taken to be. The merge of `Left` with `Shared` is `Shared`, by
rule 2, and an interface is not an object type, so rule 4 applies: "Otherwise, the merge
shall fail" (§III.1.8.1.3, paragraph 2). -/
theorem order_decides_success_types :
    (Merge program left other root ∧ Merge program root shared root) ∧
    (MergeLeast program left other root ∧ MergeLeast program root shared root) ∧
    ∀ c x y, MergeBy program ObjectType c left shared x →
      ¬ MergeBy program ObjectType c x other y := by
  have keep : ∀ c, MergeBy program ObjectType c root shared root := fun _ =>
    .inl ⟨below_root.2.2, rfl⟩
  refine ⟨⟨.inr (.inr ⟨apart.2.1, apart.1, .inl rfl, .inl rfl, closest_other⟩), keep _⟩,
    ⟨.inr (.inr ⟨apart.2.1, apart.1, .inl rfl, .inl rfl, leastClosest_other⟩), keep _⟩,
    fun c x y m k => ?_⟩
  have hx : x = shared := by
    rcases m with ⟨a, _⟩ | ⟨_, _, e⟩ | ⟨_, b, _⟩
    · exact absurd a apart.2.2.1
    · exact e
    · exact absurd common.1 b
  subst hx
  rcases k with ⟨a, _⟩ | ⟨_, a, _⟩ | ⟨_, _, o, _⟩
  · exact apart.2.2.2.2 a
  · exact apart.2.2.2.1 a
  · simp [ObjectType, shared] at o

/-- The order of three arrivals can decide whether the merge succeeds. `Left`, `Other` and
`Shared` arrive in that order and `System.Object` is stored; they arrive in the order
`Left`, `Shared`, `Other` and the last merge has no result: "If the merge fails, the
verification algorithm shall fail" (§III.1.8.1.3). The program is an ordinary one: classes
that extend `System.Object`, and an interface that one of the three types implements. -/
theorem order_decides_success :
    StoreAll program none [[left], [other], [shared]] (some [root]) ∧
    ¬ ∃ result, StoreAll program none [[left], [shared], [other]] result := by
  have h := order_decides_success_types
  refine ⟨.arrive rfl (.arrive (.slot h.1.1 .empty) (.arrive (.slot h.1.2 .empty) .done)), ?_⟩
  rintro ⟨r, s⟩
  cases s with
  | arrive e s =>
    cases e
    cases s with
    | arrive e s =>
      cases s with
      | arrive e' _ =>
        cases e with
        | slot m n =>
          cases n
          cases e' with
          | slot m' _ => exact h.2.2 _ _ _ m m'

/-- Where both orders succeed, the order can decide which state is stored, and the two
stored states need not each be below the other. `Left`, `Right`, `Shared` leave
`System.Object`; `Left`, `Shared`, `Right` leave `Shared`; and `System.Object` is not
verifier-assignable-to `Shared`. These are the types of finding F-034. -/
theorem order_decides_result :
    StoreAll program none [[left], [right], [shared]] (some [root]) ∧
    StoreAll program none [[left], [shared], [right]] (some [shared]) ∧
    ¬ StackLE program [root] [shared] := by
  refine ⟨.arrive rfl (.arrive (.slot merged .empty)
      (.arrive (.slot (.inl ⟨below_root.2.2, rfl⟩) .empty) .done)),
    .arrive rfl (.arrive (.slot (.inr (.inl ⟨apart.2.2.1, common.1, rfl⟩)) .empty)
      (.arrive (.slot (.inl ⟨common.2, rfl⟩) .empty) .done)), fun k => ?_⟩
  cases k with
  | cons a => exact incomparable.2.2 a

end Orders

/-! ## Three arrivals: where the order decides nothing -/

/-- Take any preorder. If each of the four merges gives a least upper bound, the two orders
of three arrivals give results each below the other. -/
theorem least_orders_agree {α : Type} {le : α → α → Prop}
    (trans : ∀ {x y z}, le x y → le y z → le x z) {a b c x y x' y' : α}
    (h1 : LeastUpper le a b x) (h2 : LeastUpper le x c y)
    (k1 : LeastUpper le a c x') (k2 : LeastUpper le x' b y') : le y y' ∧ le y' y :=
  ⟨h2.2.2 _ (h1.2.2 _ (trans k1.1 k2.1) k2.2.1) (trans k1.2.1 k2.1),
   k2.2.2 _ (k1.2.2 _ (trans h1.1 h2.1) h2.2.1) (trans h1.2.1 h2.1)⟩

/-- Under author 1's reading of finding F-028, if the two orders of three arrivals both
succeed, the two stored states are each below the other, in every program. Whether both
succeed can still depend on the order (`Orders.order_decides_success_types`). -/
theorem mergeLeast_orders_agree {as bs cs xs ys xs' ys' : StackState}
    (h1 : StackMergeLeast p as bs xs) (h2 : StackMergeLeast p xs cs ys)
    (k1 : StackMergeLeast p as cs xs') (k2 : StackMergeLeast p xs' bs ys') :
    StackLE p ys ys' ∧ StackLE p ys' ys :=
  least_orders_agree (le := StackLE p) stackLE_trans (stackMergeLeast_isLUB h1) (stackMergeLeast_isLUB h2)
    (stackMergeLeast_isLUB k1) (stackMergeLeast_isLUB k2)

/-- `OnTree p t`: `t` is a class type whose chain of base classes consists of class types
and ends at `System.Object`. "The graph of the inherits-relation shall form a singly rooted
tree with System.Object at the base" (§I.8.9.9). -/
inductive OnTree (p : Program) : Ty → Prop
  | root : directBase p (.named .classType p.objectName .nil) = none →
      OnTree p (.named .classType p.objectName .nil)
  | step {n a b} : directBase p (.named .classType n a) = some b → OnTree p b →
      OnTree p (.named .classType n a)

theorem OnTree.isClass {t : Ty} (h : OnTree p t) : ∃ n a, t = .named .classType n a := by
  cases h <;> exact ⟨_, _, rfl⟩

/-- Such a type has a chain of base classes, every type on it is such a type, and
`System.Object` is on it. -/
theorem OnTree.line {t : Ty} (h : OnTree p t) :
    ∃ ts, Line p t ts ∧ (∀ x, x ∈ ts → OnTree p x) ∧ .named .classType p.objectName .nil ∈ ts := by
  induction h with
  | root e =>
    exact ⟨_, .root e, fun x hx => by rw [List.mem_singleton.1 hx]; exact .root e, by simp⟩
  | step e hb ih =>
    obtain ⟨ts, l, all, o⟩ := ih
    refine ⟨_, .step e l, fun x hx => ?_, List.mem_cons_of_mem _ o⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .step e hb
    · exact all x hx

/-- A type has one chain of base classes at most. -/
theorem line_unique {t : Ty} {xs ys : List Ty} (a : Line p t xs) (b : Line p t ys) : xs = ys := by
  induction a generalizing ys with
  | root e =>
    cases b with
    | root => rfl
    | step e' => rw [e] at e'; cases e'
  | step e _ ih =>
    cases b with
    | root e' => rw [e] at e'; cases e'
    | step e' l => rw [e] at e'; cases e'; rw [ih l]

theorem line_head {t : Ty} {ts : List Ty} (l : Line p t ts) : t ∈ ts := by
  cases l <;> exact List.mem_cons_self

/-- The direct base class of a type on a chain is on the chain. -/
theorem line_directBase {t x u : Ty} {ts : List Ty} (l : Line p t ts) (hx : x ∈ ts)
    (e : directBase p x = some u) : u ∈ ts := by
  induction l with
  | root e' => rw [List.mem_singleton.1 hx, e'] at e; cases e
  | step e' l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [e'] at e; cases e; exact List.mem_cons_of_mem _ (line_head l)
    · exact List.mem_cons_of_mem _ (ih hx)

/-- What a class type is verifier-assignable-to, in a program whose declared interfaces are
interface types: an interface type, or a type on its chain of base classes. -/
theorem onTree_above (hi : ∀ t u, u ∈ p.implementsAt t → ∃ n a, u = .named .iface n a)
    {t w : Ty} {ts : List Ty} (ht : OnTree p t) (l : Line p t ts) (h : Verifier p t w) :
    (∃ n a, w = .named .iface n a) ∨ w ∈ ts := by
  obtain ⟨ts', l', all, o⟩ := ht.line
  cases line_unique l l'
  have key := region_closed p (fun x => (∃ n a, x = .named .iface n a) ∨ x ∈ ts)
    (fun x hx => by
      rcases hx with ⟨n, a, rfl⟩ | hx
      · exact ⟨_, _, _, rfl⟩
      · obtain ⟨n, a, rfl⟩ := (all x hx).isClass
        exact ⟨_, _, _, rfl⟩)
    (fun x u _ e hx => by
      rcases hx with ⟨n, a, rfl⟩ | hx
      · cases e; exact .inr o
      · exact .inr (line_directBase l hx e))
    (fun x u _ e _ => .inl (hi _ _ (mem_interfaces e)))
    (fun k n a b hk hx _ => by
      rcases hx with ⟨_, _, e⟩ | hx
      · cases e; exact .inl ⟨_, _, rfl⟩
      · obtain ⟨_, _, e⟩ := (all _ hx).isClass
        cases e
        rcases hk with hk | hk <;> cases hk)
    h
  obtain ⟨n, a, rfl⟩ := ht.isClass
  have r := key (.inr (line_head l))
  rcases r with ⟨m, b, e⟩ | r
  · exact .inl ⟨m, b, eq_of_verification_named e⟩
  · obtain ⟨m, b, e⟩ := (all _ r).isClass
    rw [e] at r
    rw [eq_of_verification_named e]
    exact .inr r

theorem firstCommon_exists {xs ys : List Ty} {x : Ty} (hx : x ∈ xs) (hy : x ∈ ys) :
    ∃ u, FirstCommon ys xs u := by
  induction xs with
  | nil => cases hx
  | cons z xs ih =>
    by_cases hz : z ∈ ys
    · exact ⟨z, .hit hz⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hy hz
      · obtain ⟨u, f⟩ := ih hx
        exact ⟨u, .skip hz f⟩

/-- The first common type of two chains is verifier-assignable-to every later one that is
not a managed pointer. -/
theorem firstCommon_least {s u v : Ty} {xs ys : List Ty} (l : Line p s xs)
    (f : FirstCommon ys xs u) (hx : v ∈ xs) (hy : v ∈ ys)
    (hm : managed Reading.working v = false) : Verifier p u v := by
  induction l with
  | root e =>
    cases f with
    | hit => rw [List.mem_singleton.1 hx]; exact .equal
    | skip _ f => cases f
  | step e l ih =>
    cases f with
    | hit => exact verifier_line (.step e l) hx hm
    | skip hn f =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hy hn
      · exact ih f hx

/-- In a program whose declared interfaces are interface types, two class types on the tree
merge. The merged type is on the tree, both are
verifier-assignable-to it, and it is verifier-assignable-to every type on the tree that both
are verifier-assignable-to. It need not be a least upper bound among all types: finding
F-034. -/
theorem onTree_merge (hi : ∀ t u, u ∈ p.implementsAt t → ∃ n a, u = .named .iface n a)
    {s t : Ty} (hs : OnTree p s) (ht : OnTree p t) :
    (∃ u, Merge p s t u) ∧
    ∀ u, Merge p s t u → OnTree p u ∧ Verifier p s u ∧ Verifier p t u ∧
      ∀ v, OnTree p v → Verifier p s v → Verifier p t v → Verifier p u v := by
  obtain ⟨xs, lx, ax, ox⟩ := hs.line
  obtain ⟨ys, ly, _, oy⟩ := ht.line
  have obj : ∀ {x}, OnTree p x → ObjectType x := fun h => by
    obtain ⟨n, a, rfl⟩ := h.isClass
    exact .inl rfl
  constructor
  · by_cases h1 : Verifier p t s
    · exact ⟨s, .inl ⟨h1, rfl⟩⟩
    · by_cases h2 : Verifier p s t
      · exact ⟨t, .inr (.inl ⟨h1, h2, rfl⟩)⟩
      · obtain ⟨u, f⟩ := firstCommon_exists ox oy
        exact ⟨u, .inr (.inr ⟨h1, h2, obj hs, obj ht, xs, ys, lx, ly, f⟩)⟩
  · rintro u (⟨h, rfl⟩ | ⟨_, h, rfl⟩ | ⟨_, _, _, _, c⟩)
    · exact ⟨hs, .equal, h, fun _ _ h _ => h⟩
    · exact ⟨ht, h, .equal, fun _ _ _ h => h⟩
    · have c' := c
      obtain ⟨xs', ys', lx', ly', f⟩ := c'
      cases line_unique lx lx'
      cases line_unique ly ly'
      have hu := ax u (firstCommon_mem f).1
      have up := closest_upper c (objectType_not_managed (obj hu))
      refine ⟨hu, up.1, up.2, fun v hv h1 h2 => ?_⟩
      obtain ⟨n, a, rfl⟩ := hv.isClass
      refine firstCommon_least lx f ?_ ?_ rfl
      · rcases onTree_above hi hs lx h1 with ⟨_, _, e⟩ | h
        · cases e
        · exact h
      · rcases onTree_above hi ht ly h2 with ⟨_, _, e⟩ | h
        · cases e
        · exact h

/-- Three arrivals whose slots hold class types on the tree, in a program whose declared
interfaces are interface types: if they merge in one order they merge with the last two
exchanged, and the two stored states are each below the other. `Orders.order_decides_success` and
`Orders.order_decides_result` show that this fails when one of the types is an interface. -/
theorem classes_orders_agree (hi : ∀ t u, u ∈ p.implementsAt t → ∃ n a, u = .named .iface n a)
    {as bs cs ys : StackState} (ha : ∀ t, t ∈ as → OnTree p t) (hb : ∀ t, t ∈ bs → OnTree p t)
    (hc : ∀ t, t ∈ cs → OnTree p t) (s : StoreAll p none [as, bs, cs] (some ys)) :
    ∃ ys', StoreAll p none [as, cs, bs] (some ys') ∧ StackLE p ys ys' ∧ StackLE p ys' ys := by
  suffices key : ∀ {as bs xs : StackState}, StackMerge p as bs xs → ∀ {cs ys : StackState},
      StackMerge p xs cs ys → (∀ t, t ∈ as → OnTree p t) → (∀ t, t ∈ bs → OnTree p t) →
      (∀ t, t ∈ cs → OnTree p t) →
      ∃ xs' ys', StackMerge p as cs xs' ∧ StackMerge p xs' bs ys' ∧ StackLE p ys ys' ∧
        StackLE p ys' ys by
    cases s with
    | arrive e s =>
      cases e
      cases s with
      | arrive m s =>
        cases s with
        | arrive n s =>
          cases s
          obtain ⟨xs', ys', m', n', l⟩ := key m n ha hb hc
          exact ⟨ys', .arrive rfl (.arrive m' (.arrive n' .done)), l⟩
  intro as bs xs m
  induction m with
  | empty =>
    intro cs ys n _ _ _
    cases n
    exact ⟨[], [], .empty, .empty, .nil, .nil⟩
  | @slot a b x as bs xs m _ ih =>
    intro cs ys n ha hb hc
    cases n with
    | @slot _ c y _ cs ys n r =>
      obtain ⟨xs', ys', m', n', l, l'⟩ := ih r (fun t h => ha t (List.mem_cons_of_mem _ h))
        (fun t h => hb t (List.mem_cons_of_mem _ h)) (fun t h => hc t (List.mem_cons_of_mem _ h))
      have ta := ha a List.mem_cons_self
      have tb := hb b List.mem_cons_self
      have tc := hc c List.mem_cons_self
      have h1 := (onTree_merge hi ta tb).2 x m
      have h2 := (onTree_merge hi h1.1 tc).2 y n
      obtain ⟨x', k⟩ := (onTree_merge hi ta tc).1
      have k1 := (onTree_merge hi ta tc).2 x' k
      obtain ⟨y', k'⟩ := (onTree_merge hi k1.1 tb).1
      have k2 := (onTree_merge hi k1.1 tb).2 y' k'
      refine ⟨x' :: xs', y' :: ys', .slot k m', .slot k' n', .cons ?_ l, .cons ?_ l'⟩
      · exact h2.2.2.2 _ k2.1 (h1.2.2.2 _ k2.1 (verifier_trans k1.2.1 k2.2.1) k2.2.2.1)
          (verifier_trans k1.2.2.1 k2.2.1)
      · exact k2.2.2.2 _ h2.1 (k1.2.2.2 _ h2.1 (verifier_trans h1.2.1 h2.2.1) h2.2.2.1)
          (verifier_trans h1.2.2.1 h2.2.1)

/-- The conditions of `classes_orders_agree` hold of the classes of the program in which the
order decides, so it is the interface, and not the program, that makes the difference. -/
theorem Orders.classes_onTree :
    (∀ t u, u ∈ Siblings.program.implementsAt t → ∃ n a, u = .named .iface n a) ∧
    OnTree Siblings.program Siblings.left ∧ OnTree Siblings.program Siblings.right ∧
    OnTree Siblings.program Orders.other := by
  have r : OnTree Siblings.program Siblings.root := .root rfl
  refine ⟨fun t u h => ?_, .step rfl r, .step rfl r, .step rfl r⟩
  simp only [Siblings.program] at h
  split at h
  · exact ⟨_, _, List.mem_singleton.1 h⟩
  · exact ⟨_, _, List.mem_singleton.1 h⟩
  · cases h

/-! ### The condition on declared interfaces is needed -/

namespace DeclaredClass

open Siblings (root left right)

/-- A class (7) that extends `System.Object`. -/
def third : Ty := .named .classType 7 .nil

/-- The program of `Siblings`, except that what `Left` (5) and `Right` (6) are declared to
implement is the class `Third` (7), and not an interface. No valid file declares that: "The
InterfaceImpl table records the interfaces a type implements explicitly" (§II.22.23), and
rule 3c of that table, which is informative text, says that what a row names "shall be an
interface (Flags.Interface = 1), not a Class or ValueType". -/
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
    | .named .classType 5 _ | .named .classType 6 _ => [third]
    | _ => []
  variance n := if n = 4 then [.invariant] else []
  constraints _ := []

/-- The types `Left` can be related to. -/
def upLeft : List Ty := [left, root, third]
/-- The types `Right` can be related to. -/
def upRight : List Ty := [right, root, third]
/-- The types `Third` can be related to. -/
def upThird : List Ty := [third, root]
/-- The types `System.Object` can be related to. -/
def upRoot : List Ty := [root]

theorem closedLeft {q r : Ty} (h : Verifier program q r) : q ∈ upLeft → r ∈ upLeft :=
  region_list program upLeft (by decide) (by decide) (by decide) (by decide) h
theorem closedRight {q r : Ty} (h : Verifier program q r) : q ∈ upRight → r ∈ upRight :=
  region_list program upRight (by decide) (by decide) (by decide) (by decide) h
theorem closedThird {q r : Ty} (h : Verifier program q r) : q ∈ upThird → r ∈ upThird :=
  region_list program upThird (by decide) (by decide) (by decide) (by decide) h
theorem closedRoot {q r : Ty} (h : Verifier program q r) : q ∈ upRoot → r ∈ upRoot :=
  region_list program upRoot (by decide) (by decide) (by decide) (by decide) h

/-- The three classes are on the tree, so `classes_orders_agree` fails here only for its
condition on what is declared to be implemented. `Left`, `Right`, `Third` leave
`System.Object`; `Left`, `Third`, `Right` leave `Third`; and `System.Object` is not
verifier-assignable-to `Third`. -/
theorem needed :
    (OnTree program left ∧ OnTree program right ∧ OnTree program third) ∧
    StoreAll program none [[left], [right], [third]] (some [root]) ∧
    StoreAll program none [[left], [third], [right]] (some [third]) ∧
    ¬ StackLE program [root] [third] := by
  have r : OnTree program root := .root rfl
  have leftThird : Verifier program left third :=
    .assignment (.compatible (.ordinary rfl rfl (.implements rfl (by decide))))
  have rightThird : Verifier program right third :=
    .assignment (.compatible (.ordinary rfl rfl (.implements rfl (by decide))))
  have thirdRoot : Verifier program third root :=
    .assignment (.compatible (.ordinary rfl rfl (.parent rfl rfl)))
  have nLR : ¬ Verifier program left right := fun h =>
    absurd (closedLeft h (by decide)) (by decide)
  have nRL : ¬ Verifier program right left := fun h =>
    absurd (closedRight h (by decide)) (by decide)
  have nTL : ¬ Verifier program third left := fun h =>
    absurd (closedThird h (by decide)) (by decide)
  have nRootT : ¬ Verifier program root third := fun h =>
    absurd (closedRoot h (by decide)) (by decide)
  have merged : Merge program left right root :=
    .inr (.inr ⟨nRL, nLR, .inl rfl, .inl rfl,
      [left, root], [right, root], .step rfl (.root rfl), .step rfl (.root rfl),
      .skip (by decide) (.hit (by decide))⟩)
  refine ⟨⟨.step rfl r, .step rfl r, .step rfl r⟩,
    .arrive rfl (.arrive (.slot merged .empty)
      (.arrive (.slot (.inl ⟨thirdRoot, rfl⟩) .empty) .done)),
    .arrive rfl (.arrive (.slot (.inr (.inl ⟨nTL, leftThird, rfl⟩)) .empty)
      (.arrive (.slot (.inl ⟨rightThird, rfl⟩) .empty) .done)), fun k => ?_⟩
  cases k with
  | cons a => exact nRootT a

end DeclaredClass

/-! ## Sources -/

/-- What each law of this module rests on. -/
def ordersStated : List (Stated FindingId) :=
  [ { declarations := [ "Codicil.Method.Orders.order_decides_success", "Codicil.Method.Orders.order_decides_success_types", "Codicil.Method.Orders.other", "Codicil.Method.Orders.apart", "Codicil.Method.Orders.below_root", "Codicil.Method.Orders.closest_other", "Codicil.Method.Orders.leastClosest_other" ]
      defines := "the order of three arrivals can decide whether the merge succeeds, under either reading of finding F-028: a class that implements an interface, a class that does not, and the interface merge to System.Object in that order, and do not merge when the interface arrives second"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraphs 1-2, rules 1-4" ]
      findings := [ .closestSupertype, .mergeNotComplete ]
      authorship := .joined }
  , { declarations := [ "Codicil.Method.Orders.order_decides_result" ]
      defines := "where both orders of three arrivals succeed, the order can decide which state is stored, and the two need not each be below the other"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraphs 1-2, rules 1-4" ]
      findings := [ .closestSupertype, .mergeNotLeast ]
      authorship := .joined }
  , { declarations := [ "Codicil.Method.mergeLeast_orders_agree", "Codicil.Method.least_orders_agree" ]
      defines := "under author 1's reading of finding F-028, where both orders of three arrivals succeed the two stored states are each below the other, in every program"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraphs 1-2, rules 1-4" ]
      findings := [ .closestSupertype ]
      authorship := .joined }
  , { declarations := [ "Codicil.Method.classes_orders_agree", "Codicil.Method.onTree_merge", "Codicil.Method.onTree_above", "Codicil.Method.OnTree", "Codicil.Method.OnTree.isClass", "Codicil.Method.OnTree.line", "Codicil.Method.line_unique", "Codicil.Method.line_head", "Codicil.Method.line_directBase", "Codicil.Method.firstCommon_exists", "Codicil.Method.firstCommon_least", "Codicil.Method.Orders.classes_onTree" ]
      defines := "for class types whose chains of base classes end at System.Object, in a program whose declared interfaces are interface types: two always merge, and if three arrivals merge in one order they merge with the last two exchanged, to states that are each below the other; one lemma speaks of a type that is not a managed pointer (finding F-032)"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraphs 1-2, rules 1-4"
        , .standard .I [8, 9, 9] "paragraph 1 (\"The graph of the inherits-relation shall form a singly rooted tree with System.Object at the base\")"
        , .standard .I [8, 9, 11] "paragraph 1 (\"Object types form a single inheritance tree; interface types do not\")" ]
      findings := [ .closestSupertype, .controlledPointers ]
      authorship := .joined }
  , { declarations := [ "Codicil.Method.DeclaredClass.needed", "Codicil.Method.DeclaredClass.program", "Codicil.Method.DeclaredClass.third" ]
      defines := "the condition on what is declared to be implemented is needed: where two classes are declared to implement a third class, the three are on the tree of classes, and the order of the last two arrivals decides which state is stored; no valid file declares that"
      cites :=
        [ .standard .III [1, 8, 1, 3] "paragraphs 1-2, rules 1-4"
        , .standard .II [22, 23] "paragraph 2 (\"The InterfaceImpl table records the interfaces a type implements explicitly\") and rule 3c, which is informative" ]
      findings := [ .closestSupertype ]
      authorship := .joined } ]

/-- Every record names a declaration and cites at least one place. -/
theorem ordersStated_sourced : Stated.allSourced ordersStated = true := by decide

end Codicil.Method
