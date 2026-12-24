import Codicil.Method.Joined
import Codicil.Method.Marks.Ends

/-!
# Following a method of real instructions ends

`Codicil/Method/Whole/Ends.lean` proves that following a method ends where a finite list holds every type
that the rules give, and three other conditions hold. There the rule of each instruction is supplied. This
module takes the rules of the library, as `Codicil/Method/Joined.lean` joins them, and shows the conditions
of them.

**It reads no passage of the standard.** It argues from the definitions of the rules, which carry their
own sources.

**What is proved.** `types x` is a finite list, computed from what is given of the method, and following
the method meets no type outside it (`within`). The reason is that no rule builds a larger type out of one
on the stack. What a rule puts on the stack is one of three things (`opRule_adds`):

1. a type that the operation names, through what the method is given with: its arguments, its local
   variables, its tokens, and the fixed types of numbers (`pushes`);
2. a type that was on the stack before, as after `dup`;
3. for `ldind.ref` alone, the type that a managed pointer on the stack points to, where that is a
   reference type.

The rules of arithmetic give a type of numbers and nothing else. They pass no managed pointer on: `add`
and `sub` are refused where an operand is one.

So with the conditions below:

* `ending`: the conditions of `Whole/Ends.lean` hold.
* `visits_within`: in every order of the visits, and of the arrivals of each origin, following takes at
  most `bound x` visits. `bound x` is a number computed from what is given.
* `solve_not_outOfFuel`: the solver with more fuel than `bound x` never answers that the fuel ran out.
* `accepted_iff`: a method is accepted exactly when no operand names an address below 0, every
  instruction obeys the conditions that read no frame, and following is stopped in no order.
* `accepted_or_rejected`: a method is accepted, or rejected, or neither. In the third case it passes the
  two checks that read no frame, it is stopped, and every stop of it is for a judgment on types that the
  procedure does not settle (`neither_iff`). The third case is real
  (`Codicil/Method/Joined/Ends/Examples.lean`).

**The conditions.**

* `Whole.TestRight (setting x)`: the test for verifier-assignable-to, which the merge uses, is right for
  every two types.
* `NoPointerBase x.method.program`: no class or delegate is declared to extend a managed pointer, a
  controlled-mutability one included. `Program` holds what a program declares without checking it, so this
  has to be asked. It follows from `Whole.ObjectBases` (`noPointerBase_of_objectBases`). It is stronger
  than `NoManagedBase`, which `Whole/Ends.lean` asks, and which under the working choices lets a class
  extend a controlled-mutability pointer. The examples have a program for which `NoManagedBase` holds, and
  no finite list does what `within` says.

**What is not proved.** `TestRight` stays a condition. No test in this library that can be run is proved
to be right for every two types: the procedure that the command-line driver uses is proved sound where it
answers, and it does not always answer. So nothing here is claimed of a run of the driver. `bound x` is far
above the number of visits that a method takes, and nothing is said of the time that a visit takes. It is
not claimed that following a method can go on without end where `NoPointerBase` fails.
-/

namespace Codicil.Method.Joined

open Codicil Codicil.Types
open Codicil.Method.Marks (Tracked)
open Codicil.Objects (points)

/-! ## The types that an operation names -/

/-- The types of numbers that the rules of arithmetic give. -/
def numbers : List Ty := [Numeric.int32, Numeric.int64, Numeric.nativeInt, .floating]

/-- The types that the rule for an operation can put on the stack, other than those that it finds there:
each is read from the operation and from what the method is given with. `readonly` says whether the prefix
`readonly.` stands on the instruction, which bears on the type that a call returns. For `dup`, and for
`ldind.ref`, the table has nothing, since what they put there comes from the stack. -/
def pushes (M : Codicil.Method) (readonly : Bool) : Op → List Ty
  | .ldarg n => (M.args[n]?.map (intermediateIn M.reading)).toList
  | .ldarga n => (M.args[n]?.map fun t => .byref (verificationIn M.reading t)).toList
  | .ldloc n => (M.locals[n]?.map (intermediateIn M.reading)).toList
  | .ldloca n => (M.locals[n]?.map fun t => .byref (verificationIn M.reading t)).toList
  | .ldcI4 _ | .ceq => [Numeric.int32]
  | .ldcI8 _ => [Numeric.int64]
  | .ldnull => [.null]
  | .ldstr _ => [.named .classType M.stringName .nil]
  | .add | .sub | .mul | .bitAnd | .bitOr | .bitXor | .shl => numbers
  | .conv form => [intermediateIn M.reading (Conv.destination form).2]
  | .box tok | .isinst tok => ((M.typeOf tok).map (Objects.boxedForm M.nullable)).toList
  | .ldflda tok => ((M.fieldOf tok).map fun f => .byref (verificationIn M.reading f.type)).toList
  | .ldsfld tok => ((M.fieldOf tok).map fun f => intermediateIn M.reading f.type).toList
  | .ldobj tok => ((M.typeOf tok).map (intermediateIn M.reading)).toList
  | .ldind form => (form.type.map (intermediateIn M.reading)).toList
  | .newarr tok => ((M.typeOf tok).map (.array .vector)).toList
  | .newobj tok => ((M.ctorOf tok).map Objects.Ctor.owner).toList
  | .ldtoken tok => (Ldtoken.handleFor M.handles (M.kindOf tok)).toList
  | .call tok | .callvirt tok =>
    ((M.calleeOf tok).bind fun m => Calls.pushed M.reading readonly m.ret).toList
  | _ => []

/-! ## What each rule puts on the stack -/

/-- Where a type on the stack after an instruction can come from: the operation names it; or it was on
the stack before; or a managed pointer on the stack points to it, and it is a reference type. -/
def Known (M : Codicil.Method) (readonly : Bool) (stack : List Ty) (op : Op) (t : Ty) : Prop :=
  t ∈ pushes M readonly op ∨ t ∈ stack ∨ ∃ a ∈ stack, points a = some t ∧ reference t = true

/-- Every type of every state that a result gives has the property. -/
def Each (P : Ty → Prop) (σ : Succ Ty) : Prop := ∀ s, LeadsTo σ s → ∀ t ∈ s.stack, P t

section Walk

variable {P : Ty → Prop} {s u : State Ty} {a b c v : Ty} {rest : List Ty}

theorem all_exits : Each P Branches.exits := by
  rintro t (h | ⟨_, h⟩) <;> cases h

theorem all_fall (h : ∀ t ∈ u.stack, P t) : Each P (.fallThrough u) := by
  rintro t (e | ⟨_, e⟩) <;> cases e
  exact h

theorem all_branch {n : Nat} (h : ∀ t ∈ u.stack, P t) : Each P (.branchTo n u) := by
  rintro t (e | ⟨_, e⟩)
  · cases e
  · cases List.mem_singleton.1 e
    exact h

theorem all_or {n : Nat} (h : ∀ t ∈ u.stack, P t) : Each P (.fallThroughOr n u) := by
  rintro t (e | ⟨_, e⟩)
  · cases e
    exact h
  · cases List.mem_singleton.1 e
    exact h

theorem all_each {ns : List Nat} (h : ∀ t ∈ u.stack, P t) :
    Each P (Branches.fallThroughOrEach ns u) := by
  rintro t (e | ⟨_, e⟩)
  · cases e
    exact h
  · obtain ⟨_, _, e⟩ := List.mem_map.1 e
    cases e
    exact h

variable (hs : ∀ t ∈ s.stack, P t)
include hs

theorem all_push (hv : P v) : ∀ t ∈ (s.push v).stack, P t := by
  intro t ht
  rcases List.mem_cons.1 ht with rfl | ht
  · exact hv
  · exact hs t ht

/-- A stack of new items on a part of the old one. -/
theorem all_with {new : List Ty} (hn : ∀ t ∈ new, P t) (hr : ∀ t ∈ rest, t ∈ s.stack) :
    ∀ t ∈ (s.withStack (new ++ rest)).stack, P t := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact hn t ht
  · exact hs t (hr t ht)

theorem all_tail {new : List Ty} (hn : ∀ t ∈ new, P t) :
    ∀ t ∈ (s.withStack (new ++ s.stack.tail)).stack, P t :=
  all_with hs hn fun _ => List.mem_of_mem_tail

theorem all_top1 {new : List Ty} (h : top1 s.stack = some (a, rest)) (hn : ∀ t ∈ new, P t) :
    ∀ t ∈ (s.withStack (new ++ rest)).stack, P t := by
  refine all_with hs hn ?_
  obtain ⟨l⟩ := s
  match l, h with
  | _ :: _, h => cases h; exact fun _ m => List.mem_cons_of_mem _ m

theorem all_top2 {new : List Ty} (h : top2 s.stack = some (a, b, rest)) (hn : ∀ t ∈ new, P t) :
    ∀ t ∈ (s.withStack (new ++ rest)).stack, P t := by
  refine all_with hs hn ?_
  obtain ⟨l⟩ := s
  match l, h with
  | _ :: _ :: _, h =>
    cases h
    exact fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)

theorem all_top3 {new : List Ty} (h : Objects.top3 s.stack = some (a, b, c, rest))
    (hn : ∀ t ∈ new, P t) : ∀ t ∈ (s.withStack (new ++ rest)).stack, P t := by
  refine all_with hs hn ?_
  rw [Objects.top3_iff] at h
  rw [h]
  exact fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))

theorem all_popN {new items : List Ty} {k : Nat} (h : popN k s.stack = some (items, rest))
    (hn : ∀ t ∈ new, P t) : ∀ t ∈ (s.withStack (new ++ rest)).stack, P t := by
  refine all_with hs hn ?_
  unfold popN at h
  split at h
  · cases h
    exact fun _ => List.mem_of_mem_drop
  · cases h

theorem all_pop {new : List Ty} {m : Calls.Callee} {q : Calls.Popped}
    (h : Calls.pop m s.stack = some q) (hn : ∀ t ∈ new, P t) :
    ∀ t ∈ (s.withStack (new ++ q.rest)).stack, P t := by
  refine all_with hs hn ?_
  rw [((Calls.pop_iff m s.stack q).2 h).1]
  exact fun _ => List.mem_append_right _

end Walk

theorem all_nil {P : Ty → Prop} : ∀ t ∈ ([] : List Ty), P t := fun _ h => nomatch h

theorem all_one {P : Ty → Prop} {v : Ty} (h : P v) : ∀ t ∈ [v], P t :=
  fun _ m => List.mem_singleton.1 m ▸ h

/-- What the tables of arithmetic give on the stack is a type of numbers. For a managed pointer and for
an object reference they give none. -/
theorem stackType_numbers {k : Numeric.Kind} {t : Ty} (h : Numeric.stackType k = some t) :
    t ∈ numbers := by
  cases k <;> cases h <;> simp [numbers]

theorem white_numbers {box : Numeric.NumericBox} {t : Ty} (h : Numeric.white box = some t) :
    t ∈ numbers := by
  unfold Numeric.white at h
  split at h
  · cases h
  · exact stackType_numbers h

/-- The verification type of a reference type is itself, under every reading. -/
theorem verification_reference {rd : Reading} {t : Ty} (h : reference t = true) :
    verificationIn rd t = t := by
  cases t <;> first | rfl | cases h

/-- **What the rule for an operation puts on the stack is known.** For every family: each type of each
state that the rule gives, to the next instruction or to a target, is one that the operation names
(`pushes`), or was on the stack, or is what a managed pointer on the stack points to. -/
theorem opRule_adds (M : Codicil.Method) (F : Facts) (pre : Prefixes.Prefixed) (s : State Ty)
    (pc : Nat) (op : Op) (d : OpDecisions M F pre s op) :
    EachResult (Each (Known M pre.readonly s.stack op)) (opRule M F pre s pc op d) := by
  have hs : ∀ t ∈ s.stack, Known M pre.readonly s.stack op t := fun _ h => .inr (.inl h)
  have table : ∀ {t}, t ∈ pushes M pre.readonly op → Known M pre.readonly s.stack op t := .inl
  cases op
  case ldarg | ldarga | ldloc | ldloca | ldcI4 | ldcI8 | ldnull | ldstr | ldsfld | ldtoken =>
    refine each_map ?_
    repeat' first
      | exact each_done (all_fall (all_push hs (table (by simp [pushes, *]))))
      | refine each_test fun _ => ?_
      | refine each_note ?_
      | refine each_bind fun _ _ => ?_
  case nop => exact each_map (each_note (each_done (all_fall hs)))
  case dup =>
    refine each_map (each_test fun _ => each_bind fun v h => each_test fun _ => each_done
      (all_fall (all_push hs (hs _ (List.mem_of_head? h)))))
  case pop =>
    refine each_map (each_test fun _ => each_bind fun ⟨_, _⟩ h => ?_)
    exact each_test fun _ => each_done (all_fall (all_top1 hs h all_nil))
  case add | sub =>
    refine each_map (each_bind fun ⟨_, _, _⟩ h => each_test fun _ => each_test fun _ =>
      each_test fun _ => each_bind fun ⟨_, _⟩ _ => each_bind fun _ _ => each_bind fun _ e => ?_)
    exact each_done (all_fall (all_top2 hs h (all_one (table (white_numbers e)))))
  case mul =>
    refine each_map (each_bind fun ⟨_, _, _⟩ h => each_test fun _ => each_bind fun ⟨_, _⟩ _ =>
      each_bind fun _ e => ?_)
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    exact each_done (all_fall (all_top2 hs h (all_one (table (white_numbers e)))))
  case bitAnd | bitOr | bitXor | shl =>
    refine each_map (each_bind fun ⟨_, _, _⟩ h => each_test fun _ => each_bind fun ⟨_, _⟩ _ =>
      each_bind fun _ e => ?_)
    obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e
    exact each_done (all_fall (all_top2 hs h (all_one (table (stackType_numbers e)))))
  case ceq =>
    refine each_map (each_bind fun ⟨_, _, _⟩ h => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, _⟩ _ => each_bind fun _ _ => each_test fun _ => ?_)
    exact each_done (all_fall (all_top2 hs h (all_one (table (List.mem_singleton.2 rfl)))))
  case conv =>
    refine each_map (each_bind fun ⟨_, _⟩ h => each_test fun _ => each_test fun _ =>
      each_bind fun _ _ => each_bind fun _ _ => each_test fun _ => ?_)
    exact each_done (all_fall (all_top1 hs h (all_one (table (List.mem_singleton.2 rfl)))))
  case br =>
    refine each_map (each_test fun _ => each_bind fun _ _ => ?_)
    repeat' first
      | exact each_done (all_branch hs)
      | refine each_test fun _ => ?_
  case leave =>
    refine each_map (each_test fun _ => each_bind fun _ _ => ?_)
    repeat' first
      | exact each_done (all_branch all_nil)
      | refine each_test fun _ => ?_
  case brfalse | brtrue =>
    refine each_map (each_test fun _ => each_bind fun ⟨_, _⟩ h => ?_)
    repeat' first
      | exact each_done (all_or (all_top1 hs h all_nil))
      | refine each_test fun _ => ?_
      | refine each_bind fun _ _ => ?_
  case beq | bge | bgeUn | bgt | bgtUn | ble | bleUn | blt | bltUn | bneUn =>
    refine each_map (each_test fun _ => each_bind fun ⟨_, _, _⟩ h => ?_)
    repeat' first
      | exact each_done (all_or (all_top2 hs h all_nil))
      | refine each_test fun _ => ?_
      | refine each_bind fun _ _ => ?_
  case switch =>
    refine each_map (each_test fun _ => each_bind fun ⟨_, _⟩ h => ?_)
    repeat' first
      | exact each_done (all_each (all_top1 hs h all_nil))
      | refine each_test fun _ => ?_
      | refine each_bind fun _ _ => ?_
  case ret | throw | rethrow | endfilter | endfinally =>
    refine each_map ?_
    repeat' first
      | exact each_done all_exits
      | refine each_test fun _ => ?_
      | refine each_note ?_
      | refine each_bind fun ⟨⟨_, _⟩, _⟩ _ => ?_
      | refine each_bind fun ⟨_, _⟩ _ => ?_
  case starg | stloc =>
    refine each_map (each_test fun _ => each_test fun _ => each_note (each_bind fun ⟨_, _⟩ _ => ?_))
    repeat' first
      | exact each_done (all_fall (all_tail hs all_nil))
      | refine each_test fun _ => ?_
      | refine each_bind fun ⟨_, _⟩ _ => ?_
  case box =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, ht⟩ _ => each_test fun _ => each_test fun _ => each_bind fun ⟨_, _⟩ _ => ?_)
    have ht := Option.mem_def.1 ht
    exact each_test fun _ => each_done
      (all_fall (all_tail hs (all_one (table (by simp [pushes, ht])))))
  case initobj =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, _⟩ _ => each_test fun _ => each_test fun _ => each_bind fun ⟨_, _⟩ _ =>
      each_bind fun ⟨_, _⟩ _ => ?_)
    exact each_test fun _ => each_note (each_note (each_done (all_fall (all_tail hs all_nil))))
  case isinst =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ =>
      each_bind fun _ ht => each_test fun _ => each_bind fun ⟨_, _⟩ h => ?_)
    exact each_done (all_fall (all_top1 hs h (all_one (table (by simp [pushes, ht])))))
  case newarr =>
    refine each_map (each_test fun _ => each_bind fun _ ht => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, _⟩ h => ?_)
    exact each_test fun _ => each_done
      (all_fall (all_top1 hs h (all_one (table (by simp [pushes, ht])))))
  case ldflda =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, hf⟩ _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_test fun _ => each_test fun _ => each_bind fun ⟨_, _⟩ _ => ?_)
    have hf := Option.mem_def.1 hf
    exact each_test fun _ => each_test fun _ => each_note
      (each_done (all_fall (all_tail hs (all_one (table (by simp [pushes, hf]))))))
  case ldobj =>
    refine each_map (each_test fun _ => each_test fun _ => each_bind fun ⟨_, ht⟩ _ =>
      each_test fun _ => each_bind fun ⟨_, _⟩ _ => each_bind fun ⟨_, _⟩ _ => ?_)
    have ht := Option.mem_def.1 ht
    exact each_test fun _ => each_note (each_note
      (each_done (all_fall (all_tail hs (all_one (table (by simp [pushes, ht])))))))
  case ldind form =>
    refine each_map (each_bind fun ⟨a, ha⟩ _ => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨t, hp⟩ _ => each_test fun hr => ?_)
    refine each_test fun _ => each_note (each_done (all_fall (all_tail hs (all_one ?_))))
    cases e : form.type with
    | some u => exact table (by simp [pushes, Ldind.pushed, e])
    | none =>
      have hr : reference t = true := hr (by cases form <;> first | rfl | cases e)
      refine .inr (.inr ⟨a, List.mem_of_head? ha, ?_⟩)
      simp only [Ldind.pushed, e, verification_reference hr]
      exact ⟨hp, hr⟩
  case stfld =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, _⟩ _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_test fun _ => each_bind fun ⟨⟨_, _, _⟩, h⟩ _ => ?_)
    repeat' first
      | exact each_done (all_fall (all_top2 hs h all_nil))
      | refine each_test fun _ => ?_
      | refine each_note ?_
  case stind =>
    refine each_map (each_bind fun ⟨⟨_, _, _⟩, h⟩ _ => ?_)
    repeat' first
      | exact each_done (all_fall (all_top2 hs h all_nil))
      | refine each_test fun _ => ?_
      | refine each_note ?_
      | refine each_bind fun ⟨_, _⟩ _ => ?_
  case stelem =>
    refine each_map (each_bind fun ⟨⟨_, _, _, _⟩, h⟩ _ => ?_)
    repeat' first
      | exact each_done (all_fall (all_top3 hs h all_nil))
      | refine each_test fun _ => ?_
  case newobj tok =>
    refine each_map (each_test fun _ => each_bind fun ⟨c, hc⟩ _ => ?_)
    have hc := Option.mem_def.1 hc
    refine each_test fun _ => each_test fun _ => each_test fun _ => each_note
      (each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
        each_test fun _ => each_bind fun ⟨⟨_, _⟩, k⟩ _ => ?_)
    repeat' first
      | exact each_done (all_fall (all_popN hs k (all_one (table (by simp [pushes, hc])))))
      | refine each_test fun _ => ?_
  case call tok =>
    refine each_map (each_test fun _ => each_test fun _ => each_note (each_note
      (each_bind fun ⟨m, hm⟩ _ => ?_)))
    have hm := Option.mem_def.1 hm
    refine each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_test fun _ => each_test fun _ => each_bind fun ⟨_, k⟩ _ => ?_
    repeat' first
      | exact each_done (all_fall (all_pop hs k fun _ h => table (by simpa [pushes, hm] using h)))
      | refine each_test fun _ => ?_
  case callvirt tok =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_note (each_note (each_bind fun ⟨m, hm⟩ _ => ?_)))
    have hm := Option.mem_def.1 hm
    refine each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_test fun _ => each_test fun _ => each_note (each_note (each_test fun _ =>
      each_bind fun ⟨_, k⟩ _ => ?_))
    repeat' first
      | exact each_done (all_fall (all_pop hs k fun _ h => table (by simpa [pushes, hm] using h)))
      | refine each_test fun _ => ?_

/-! ## The finite list -/

/-- The types that the method names: for each instruction those that its operation can put on the stack
(`pushes`), and for each entry of the exception table those with which its filter or handler is
entered. -/
def named (x : Input) : List Ty :=
  (x.method.code.starts.flatMap fun pc =>
    match x.instrs pc with
    | some i => pushes x.method (Prefixes.record x.method.typeOf i.prefixes).readonly i.op
    | none => []) ++
  x.method.table.flatMap fun e => (Flow.entryStack (given x) x.method.program e).getD []

/-- What a managed pointer points to, where that is a reference type: what `ldind.ref` gives. -/
def target (t : Ty) : Option Ty := (points t).filter reference

/-- **The types that following a method can meet**, in a finite list without repetitions. It holds, and
nothing else:

* the types that the method names (`named`);
* for each of these that is a managed pointer to a reference type, that reference type, which `ldind.ref`
  puts on the stack;
* for each of all these, its chain of base classes, which the merge can give where paths meet.

It is finite because a method has finitely many instructions and entries, each names finitely many types,
and `x.height` bounds each chain of base classes. One step through a pointer is enough: what it gives is a
reference type, which is no pointer. -/
def types (x : Input) : List Ty :=
  ((named x ++ (named x).filterMap target).flatMap (lineage x.height)).eraseDups

/-- No class or delegate is declared to extend a managed pointer, a controlled-mutability one
included. -/
def NoPointerBase (p : Program) : Prop := ∀ n a u, p.extendsAt n a = some u → points u = none

theorem NoPointerBase.noManagedBase {p : Program} (h : NoPointerBase p) : NoManagedBase p := by
  intro n a u e
  have := h n a u e
  cases u <;> first | rfl | cases this

/-- The condition on the program that settling needs is the stronger one. -/
theorem noPointerBase_of_objectBases {p : Program} (h : Whole.ObjectBases p) : NoPointerBase p := by
  intro n a u e
  have k := h n a u e
  cases u with
  | byref v | controlled v =>
    exfalso
    unfold Flow.slotKind Flow.kindOnStack at k
    rw [Numeric.kindOf_intermediate] at k
    cases k
  | _ => rfl

section Closed

variable {p : Program}

/-- No direct base class is a pointer, in a program that declares none. -/
theorem directBase_points (hp : NoPointerBase p) {t u : Ty} (e : directBase p t = some u) :
    points u = none := by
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

/-- A type of a chain of base classes is the first, or no pointer. -/
theorem line_points (hp : NoPointerBase p) {t b : Ty} {ts : List Ty} (l : Line p t ts) (hb : b ∈ ts) :
    b = t ∨ points b = none := by
  induction l with
  | root => exact .inl (List.mem_singleton.1 hb)
  | step e _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact .inl rfl
    · rcases ih hb with rfl | h
      · exact .inr (directBase_points hp e)
      · exact .inr h

/-- A chain of base classes has the first type, and the base class of each type that it has. -/
theorem line_first {t : Ty} {ts : List Ty} (l : Line p t ts) : t ∈ ts := by
  cases l <;> exact List.mem_cons_self

theorem line_base {t b c : Ty} {ts : List Ty} (l : Line p t ts) (hb : b ∈ ts)
    (e : directBase p b = some c) : c ∈ ts := by
  induction l with
  | root e' =>
    rw [List.mem_singleton.1 hb, e'] at e
    cases e
  | step e' l ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [e'] at e
      cases e
      exact List.mem_cons_of_mem _ (line_first l)
    · exact List.mem_cons_of_mem _ (ih hb)

end Closed

variable {x : Input}

theorem mem_types {t : Ty} : t ∈ types x ↔
    ∃ r, (r ∈ named x ∨ ∃ a ∈ named x, target a = some r) ∧ t ∈ lineage x.height r := by
  simp only [types, List.mem_eraseDups, List.mem_flatMap, List.mem_append, List.mem_filterMap]

theorem named_types {t : Ty} (h : t ∈ named x) : t ∈ types x :=
  mem_types.2 ⟨t, .inl h, line_first (lineage_ok _ _)⟩

/-- The list has the direct base class of each of its types. -/
theorem types_base {t b : Ty} (h : t ∈ types x) (e : directBase x.method.program t = some b) :
    b ∈ types x := by
  obtain ⟨r, hr, ht⟩ := mem_types.1 h
  exact mem_types.2 ⟨r, hr, line_base (lineage_ok _ _) ht e⟩

/-- It has what `ldind.ref` gives from each of its types, where no base class is a pointer. -/
theorem types_target (hp : NoPointerBase x.method.program) {a t : Ty} (h : a ∈ types x)
    (e : points a = some t) (hr : reference t = true) : t ∈ types x := by
  obtain ⟨r, hn, ha⟩ := mem_types.1 h
  rcases line_points hp (lineage_ok _ _) ha with rfl | hx
  · rcases hn with hn | ⟨b, _, hb⟩
    · exact mem_types.2 ⟨t, .inr ⟨a, hn, by simp [target, e, hr]⟩, line_first (lineage_ok _ _)⟩
    · have ref : reference a = true := (Option.filter_eq_some_iff.1 hb).2
      cases a <;> first | (cases ref; done) | (cases e; done)
  · rw [hx] at e
    cases e

/-! ## The conditions of `Codicil/Method/Whole/Ends.lean` -/

/-- **Following a method of real instructions stays within the list,** where no class or delegate is
declared to extend a pointer. -/
theorem within (hp : NoPointerBase x.method.program) : Whole.Within (setting x) (types x) where
  rule pc dc f fl hpc _ hf h := by
    have h : rule x pc dc f = .ok fl := h
    obtain ⟨i, σ, hi, hs, rfl⟩ := rule_ok h
    have d : Decisions (methodOf x) (facts x pc i f) i f.state := by
      unfold rule at h
      rw [hi] at h
      cases e : decisions x.fuel (methodOf x) (facts x pc i f) i f.state with
      | found d => exact d
      | undecided j => simp [stepWith, e, Attempt.map] at h
    have key : ∀ s : State Ty, LeadsTo σ s → ∀ t ∈ s.stack, t ∈ types x := by
      intro s hl t ht
      rcases each_lines (opRule_adds (methodOf x) (facts x pc i f) _ f.state pc i.op d) σ
        (step_ok_iff.2 (hs d)) s hl t ht with ht | ht | ⟨a, ha, e, hr⟩
      · refine named_types (List.mem_append_left _ (List.mem_flatMap.2 ⟨pc, hpc, ?_⟩))
        rw [hi]
        exact ht
      · exact hf t ht
      · exact types_target hp (hf a ha) e hr
    constructor
    · intro g hg
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hg
      exact key s (.inl hs)
    · intro j hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      exact key q.2 (.inr ⟨q.1, hq⟩)
  entered e he st hs t ht := by
    refine named_types (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, ?_⟩))
    have hs : Flow.entryStack (given x) x.method.program e = some st := (Flow.entryStack_iff ..).1 hs
    rw [hs]
    exact ht
  base _ ht _ e := types_base ht e

/-- The rules keep one mark for each item of the stack. No condition. -/
theorem ruleFits (x : Input) : Whole.RuleFits (setting x) (fun n t => t.stack.length = n) :=
  fun _ dc _ _ _ _ hf h =>
    ⟨fun _ hg => flow_in_step (dc := dc) h hf (.inl hg),
      fun j hj => flow_in_step (dc := dc) h hf (.inr ⟨j.1, hj⟩)⟩

/-- **The conditions under which following ends hold of every method of real instructions,** where the
test for verifier-assignable-to is right, and no class or delegate is declared to extend a pointer. -/
theorem ending (ht : Whole.TestRight (setting x)) (hp : NoPointerBase x.method.program) :
    Whole.Ending (setting x) (types x) (fun n t => t.stack.length = n) Marks.rank
      (1 + 2 * x.maxStack) where
  test := ht
  noManagedBase := hp.noManagedBase
  within := within hp
  carry := Marks.carry_rises x.declared x.maxStack
  rule := ruleFits x

/-! ## What follows for a method of real instructions -/

/-- **A number of visits that is enough**: with `U` the number of types in `types x`, and `T` the largest
height of one of them, for each instruction of the method
`maxStack * (U * (T + 1) + T) + (1 + 2 * maxStack) + 1` visits. -/
def bound (x : Input) : Nat :=
  x.method.code.starts.length *
    (x.maxStack * ((types x).length * (Whole.tallest x.height (types x) + 1) +
      Whole.tallest x.height (types x)) + (1 + 2 * x.maxStack) + 1)

/-- It is the bound of `Codicil/Method/Whole/Ends.lean`. -/
theorem bound_eq (x : Input) : bound x = (setting x).given.code.starts.length *
    (Whole.highest (setting x) (types x) (1 + 2 * x.maxStack) + 1) := rfl

section Results

variable (ht : Whole.TestRight (setting x)) (hp : NoPointerBase x.method.program)
include ht hp

/-- **In every order of the visits, and of the arrivals of each origin, following a method of real
instructions takes at most `bound x` visits.** -/
theorem visits_within {S' : Steps (Frame Ty Tracked) (Whole.Refusal Why)}
    (hr : Whole.Reordered (Whole.steps (setting x)) S') {n : Nat} {w₀ w : Work (Frame Ty Tracked)}
    (hs : start S' = .ok w₀) (r : ReachesIn S' anyOrder n w₀ w) : n ≤ bound x :=
  Whole.visits_within (ending ht hp) hr hs r

/-- Following ends in every such order: with frames kept, or stopped. -/
theorem followed_or_stopped {S' : Steps (Frame Ty Tracked) (Whole.Refusal Why)}
    (hr : Whole.Reordered (Whole.steps (setting x)) S') {pick : Choice} (hq : Proper pick) :
    ∃ o, RunsBy S' pick o :=
  Whole.followed_or_stopped (ending ht hp) hr hq

/-- **The solver with more fuel than the bound never answers that the fuel ran out.** -/
theorem solve_not_outOfFuel {fuel : Nat} (hn : bound x < fuel) (w : Work (Frame Ty Tracked)) :
    solve x fuel ≠ .ok (.checked (.outOfFuel w)) :=
  fun h => Whole.solve_not_outOfFuel (ending ht hp) hn w (solve_ok h).2

/-- **Accepted, without the demand that following ends in some order.** The other parts of `Accepted`
stay: no operand names an address below 0, every instruction obeys the conditions that read no frame, and
following is stopped in no order, not even for a judgment on types that is not settled. -/
theorem accepted_iff : Accepted x ↔
    belowZero x = [] ∧ Whole.Lexical (given x) ∧ ∀ st, ¬ Whole.Stopped (setting x) st :=
  and_congr_right fun _ => Whole.accepted_iff (ending ht hp)

/-- What is neither accepted nor rejected is a method that is stopped, and for judgments on types that
the procedure does not settle only. -/
theorem neither_iff : ¬ Accepted x ∧ ¬ Rejected x ↔
    belowZero x = [] ∧ Whole.Lexical (given x) ∧ (∃ st, Whole.Stopped (setting x) st) ∧
      ∀ st, Whole.Stopped (setting x) st → unsettled st = true := by
  rw [accepted_iff ht hp]
  constructor
  · rintro ⟨ha, hr⟩
    have h0 : belowZero x = [] := Classical.byContradiction fun h => hr (.inl h)
    have hl : Whole.Lexical (given x) := Classical.byContradiction fun h => hr (.inr (.inl h))
    refine ⟨h0, hl, Classical.byContradiction fun h => ha ⟨h0, hl, fun st hs => h ⟨st, hs⟩⟩, ?_⟩
    intro st hs
    cases e : unsettled st with
    | true => rfl
    | false => exact absurd (.inr (.inr ⟨st, hs, e⟩)) hr
  · rintro ⟨h0, hl, ⟨st, hs⟩, hu⟩
    refine ⟨fun h => h.2.2 st hs, ?_⟩
    rintro (h | h | ⟨st, hs, e⟩)
    · exact h h0
    · exact h hl
    · rw [hu st hs] at e
      cases e

/-- **Every method is accepted, or rejected, or neither:** the third case is a method that passes the
two checks which read no frame, and that is stopped, and for judgments that are not settled only. It is
never both of the first two (`not_accepted_and_rejected`), and by `neither_iff` never the third with one
of them. The two checks belong to the third case: a method that is stopped only for such judgments is
still rejected where an operand names an address below 0. -/
theorem accepted_or_rejected : Accepted x ∨ Rejected x ∨
    (belowZero x = [] ∧ Whole.Lexical (given x) ∧ (∃ st, Whole.Stopped (setting x) st) ∧
      ∀ st, Whole.Stopped (setting x) st → unsettled st = true) := by
  by_cases ha : Accepted x
  · exact .inl ha
  · by_cases hr : Rejected x
    · exact .inr (.inl hr)
    · exact .inr (.inr ((neither_iff ht hp).1 ⟨ha, hr⟩))

end Results

end Codicil.Method.Joined
