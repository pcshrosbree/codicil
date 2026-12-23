import Codicil.Method.Frame
import Codicil.Method.Flow.Findings

/-!
# The named definitions of the judgment on control flow

What the clauses of `Codicil/Method/Flow.lean` mention. Each definition that is more than a lookup
of what is given is written twice: as a proposition that reads like the text, and as a function to
`Bool`, or to a list, with a proof that the two agree. For a list of arrivals the proof is about
which arrivals are in the list, and not about their order or their number.

The conditions on the exception table and on fall through are those of `Codicil/Exceptions/`, and
the merge is that of `Codicil/Types/Merge.lean`. None is restated here.

**Which draft each follows.** Author 1's: the instruction block, the class of fall through, and the
arrivals. Author 2's: the types that a catch handler may name and the type it is entered with, the
ways a path ends, restriction 5 of §I.12.4, and the kinds of two slots that meet. Three are changed
from the drafts. `Completes` asks for the innermost block, where author 1's asked for any finally or
fault handler around the instruction; `CaughtAs` gives the boxed form in author 1's arrivals; and
`slotKind` takes the kind of the intermediate type, where author 2's took that of the type as
written.
-/

namespace Codicil.Method.Flow

open Codicil Codicil.Types
open Codicil.Numeric (Kind KindOf kindOf kindOf_iff kindOf_intermediate)
open Codicil.Exceptions (Entry Table Within Encloses FallThroughClass EndfinallySource
  endfinallySource endfinallySource_iff FallThroughEntryStackEmpty fallThroughEntryStackEmpty
  fallThroughEntryStackEmpty_iff IsFirstInstruction)

variable {X : Type}

/-! ## Lookups of what is given -/

/-- Whether the instruction at `a` is endfilter. A lookup. -/
def isEndfilterAt (g : Given Ty) (a : Nat) : Bool :=
  (g.decoded a).any fun d => d.name == .endfilter

/-- The family of the instruction at `a`, if one is decoded there. A lookup. -/
def nameAt (g : Given Ty) (a : Nat) : Option Slice.Follower := (g.decoded a).map (·.name)

/-- Whether the instruction at `a` carries the tail. prefix. A lookup. -/
def tailAt (g : Given Ty) (a : Nat) : Bool :=
  (g.decoded a).any fun d => d.prefixes.contains .tail

/-! ## The instruction block (§III.1.7.1) -/

/-- Some instruction of the method ends where `s` begins. -/
def Follows (g : Given Ty) (s : Nat) : Prop :=
  ∃ s' ∈ g.code.starts, ∃ d, g.decoded s' = some d ∧ d.next = s

/-- `Follows`, computed. -/
def follows (g : Given Ty) (s : Nat) : Bool :=
  g.code.starts.any fun s' => (g.decoded s').any fun d => d.next == s

theorem follows_iff (g : Given Ty) (s : Nat) : follows g s = true ↔ Follows g s := by
  simp [follows, Follows, Option.any_eq_true]

/-- "Each instruction occupies an exact number of bytes, and until the end of the instruction
block, the next instruction begins immediately at the next byte. It is invalid for the instruction
block (as specified by the block’s length) to end without forming a complete last instruction."
(§III.1.7.1, paragraph 3.) Every address at which an instruction begins is within the block; it is
the first address or the address after another instruction; an instruction is decoded there; and it
ends further on, where another instruction begins or at the end of the block. -/
def CodeComplete (g : Given Ty) : Prop :=
  ∀ s ∈ g.code.starts, s < g.code.size ∧ (s = 0 ∨ Follows g s) ∧
    ∃ d, g.decoded s = some d ∧ s < d.next ∧ (d.next ∈ g.code.starts ∨ d.next = g.code.size)

/-- `CodeComplete`, computed. -/
def codeComplete (g : Given Ty) : Bool :=
  g.code.starts.all fun s =>
    decide (s < g.code.size) && (s == 0 || follows g s) &&
      (g.decoded s).any fun d =>
        decide (s < d.next) && (g.code.starts.contains d.next || d.next == g.code.size)

theorem codeComplete_iff (g : Given Ty) : codeComplete g = true ↔ CodeComplete g := by
  simp [codeComplete, CodeComplete, follows_iff, Option.any_eq_true, and_assoc]

/-! ## The types that catch handlers name (§I.12.4.2, §II.19.3) -/

/-- The class token of every catch handler names a type. -/
def CatchTokensNamed (g : Given Ty) : Prop :=
  ∀ e ∈ g.table, ∀ tok, e.handler = .catch tok → ∃ t, g.typeOf tok = some t

/-- `CatchTokensNamed`, computed. -/
def catchTokensNamed (g : Given Ty) : Bool :=
  g.table.all fun e =>
    match e.handler with
    | .catch tok => (g.typeOf tok).isSome
    | _ => true

theorem catchTokensNamed_iff (g : Given Ty) :
    catchTokensNamed g = true ↔ CatchTokensNamed g := by
  simp only [catchTokensNamed, CatchTokensNamed, List.all_eq_true]
  constructor
  · intro h e he tok ht
    have := h e he
    rw [ht] at this
    exact Option.isSome_iff_exists.1 this
  · intro h e he
    cases ht : e.handler with
    | «catch» tok => exact Option.isSome_iff_exists.2 (h e he tok ht)
    | _ => rfl

/-- What the class token of a catch handler may name (F-308): an object type, or a value type that
can be boxed. -/
def Catchable (t : Ty) : Prop := ObjectType t ∨ BoxableValue t

/-- `Catchable`, computed. -/
def catchable (t : Ty) : Bool := objectType t || boxableValue t

theorem catchable_iff (t : Ty) : catchable t = true ↔ Catchable t := by
  simp [catchable, Catchable, objectType_iff, boxableValue_iff]

/-- Every type that the class token of a catch handler names is one that it may name. A token that
names no type is another condition's. -/
def CatchTypesSuit (g : Given Ty) : Prop :=
  ∀ e ∈ g.table, ∀ tok t, e.handler = .catch tok → g.typeOf tok = some t → Catchable t

/-- `CatchTypesSuit`, computed. -/
def catchTypesSuit (g : Given Ty) : Bool :=
  g.table.all fun e =>
    match e.handler with
    | .catch tok => (g.typeOf tok).all catchable
    | _ => true

theorem catchTypesSuit_iff (g : Given Ty) : catchTypesSuit g = true ↔ CatchTypesSuit g := by
  simp only [catchTypesSuit, CatchTypesSuit, List.all_eq_true]
  constructor
  · intro h e he tok t ht hn
    have := h e he
    simp only [ht, hn, Option.all_some] at this
    exact (catchable_iff t).1 this
  · intro h e he
    cases ht : e.handler with
    | «catch» tok =>
      cases hn : g.typeOf tok with
      | none => simp [hn]
      | some t => simpa [hn] using (catchable_iff t).2 (h e he tok t ht hn)
    | _ => rfl

/-- The type of the exception object with which the handler for a catch of `t` is entered (F-314):
the boxed form of a value type that can be boxed, since exception objects "can be boxed value types"
and not "unboxed value types" (§I.12.4.2, paragraph 1); otherwise `t`. -/
def CaughtAs (t u : Ty) : Prop := (BoxableValue t ∧ u = .boxed t) ∨ (¬ BoxableValue t ∧ u = t)

/-- `CaughtAs`, computed. -/
def caughtAs (t : Ty) : Ty := if boxableValue t then .boxed t else t

theorem caughtAs_iff (t u : Ty) : CaughtAs t u ↔ u = caughtAs t := by
  unfold CaughtAs caughtAs
  rw [boxableValue_iff]
  by_cases h : boxableValue t = true <;> simp [h]

/-! ## The classes of fall through (§I.12.4.2.8.1) -/

/-- "I1 is a switch or conditional branch." The families of the slice that are. -/
def conditionalFamilies : List Slice.Follower :=
  [ .brfalse, .brtrue, .beq, .bge, .bgeUn, .bgt, .bgtUn, .ble, .bleUn, .blt, .bltUn, .bneUn
  , .switch ]

/-- "I1 is a method call instruction." The families of the slice that are: call and callvirt
(§I.12.4.1.2, "The CIL has three call instructions"; the third, calli, is not in the slice). -/
def callFamilies : List Slice.Follower := [.call, .callvirt]

/-- The other control-flow instructions of the slice, which do not fall through: "only
unconditional branches, ret, jmp, leave(.s), endfinally, endfault, endfilter, throw, and rethrow do
not" (§I.12.4.2.8.1, the second note; F-217). -/
def otherTransferFamilies : List Slice.Follower :=
  [.br, .ret, .leave, .throw, .rethrow, .endfilter, .endfinally]

/-- The class of fall through of a family (§I.12.4.2.8.1, paragraph 1, and its notes). A family that
is on none of the three lists is not a control-flow instruction. -/
def FallClassOf (f : Slice.Follower) : FallThroughClass → Prop
  | .switchOrConditional => f ∈ conditionalFamilies
  | .methodCall => f ∈ callFamilies
  | .otherControlFlow => f ∈ otherTransferFamilies
  | .notControlFlow =>
    f ∉ conditionalFamilies ∧ f ∉ callFamilies ∧ f ∉ otherTransferFamilies

instance (f : Slice.Follower) (c : FallThroughClass) : Decidable (FallClassOf f c) := by
  cases c <;> unfold FallClassOf <;> infer_instance

/-- `FallClassOf`, computed. -/
def fallClass (f : Slice.Follower) : FallThroughClass :=
  if f ∈ conditionalFamilies then .switchOrConditional
  else if f ∈ callFamilies then .methodCall
  else if f ∈ otherTransferFamilies then .otherControlFlow
  else .notControlFlow

theorem fallClass_iff (f : Slice.Follower) (c : FallThroughClass) :
    fallClass f = c ↔ FallClassOf f c := by
  cases f <;> cases c <;> decide

/-! ## At an instruction that control reaches -/

/-- Where control falls through from `pc` to `next` into a protected block, the stack that it takes
there is empty (§I.12.4.2.8.1). Whether control falls through is read from the flow. -/
def FallsIntoTryEmpty (t : Table Nat) (pc next : Nat) (after : Flow Ty X) : Prop :=
  ∀ f, after.next = some f → FallThroughEntryStackEmpty t pc next f.state.stack.isEmpty

/-- `FallsIntoTryEmpty`, computed. -/
def fallsIntoTryEmpty (t : Table Nat) (pc next : Nat) (after : Flow Ty X) : Bool :=
  after.next.all fun f => fallThroughEntryStackEmpty t pc next f.state.stack.isEmpty

theorem fallsIntoTryEmpty_iff (t : Table Nat) (pc next : Nat) (after : Flow Ty X) :
    fallsIntoTryEmpty t pc next after = true ↔ FallsIntoTryEmpty t pc next after := by
  unfold fallsIntoTryEmpty FallsIntoTryEmpty
  cases after.next <;> simp [fallThroughEntryStackEmpty_iff]

/-- The instruction at `pc` is where a finally or fault handler returns control to the exception
mechanism, the input `completes` of `HandlerEndsNormally` (F-079). Three things hold of it:

* the innermost block of the table that encloses it is the handler of a finally or fault entry.
  That is `EndfinallySource`, the rule for the place of an endfinally. A block is innermost if it
  encloses the address and lies within every block that does (`InnermostEnclosing`, F-075), so an
  instruction in a filter, a protected block or another handler nested in the handler does not end
  it;
* it has no successor in the flow that its rule gives;
* it is not throw or rethrow, which leave the handler by an exception. -/
def Completes (t : Table Nat) (pc : Nat) (i : Decoded) (after : Flow Ty X) : Prop :=
  EndfinallySource t pc ∧ after.next = none ∧ after.jumps = [] ∧
    i.name ≠ .throw ∧ i.name ≠ .rethrow

/-- `Completes`, computed. -/
def completes (t : Table Nat) (pc : Nat) (i : Decoded) (after : Flow Ty X) : Bool :=
  endfinallySource t pc && after.next.isNone && after.jumps.isEmpty && i.name != .throw
    && i.name != .rethrow

theorem completes_iff (t : Table Nat) (pc : Nat) (i : Decoded) (after : Flow Ty X) :
    completes t pc i after = true ↔ Completes t pc i after := by
  simp [completes, Completes, endfinallySource_iff, Option.isNone_iff_eq_none, List.isEmpty_iff,
    and_assoc]

/-- The families at which a path may end: ret and throw, by restriction 6 of §I.12.4; rethrow
(F-222); endfilter and endfinally (F-312). The restriction also names jmp, which is not in the
slice, and a call after tail., which `EndsPath` has. -/
def endFamilies : List Slice.Follower := [.ret, .throw, .rethrow, .endfilter, .endfinally]

/-- An instruction from which control goes to no instruction of the method is one at which a path
may end. -/
def EndsPath (i : Decoded) (after : Flow Ty X) : Prop :=
  after.next = none → after.jumps = [] → i.name ∈ endFamilies ∨ Slice.Prefix.tail ∈ i.prefixes

/-- `EndsPath`, computed. -/
def endsPath (i : Decoded) (after : Flow Ty X) : Bool :=
  after.next.isSome || !after.jumps.isEmpty || endFamilies.contains i.name
    || i.prefixes.contains .tail

theorem endsPath_iff (i : Decoded) (after : Flow Ty X) :
    endsPath i after = true ↔ EndsPath i after := by
  unfold endsPath EndsPath
  cases after.next <;> cases after.jumps <;> simp

/-! ## Arrivals through the exception mechanism -/

/-- System.Object, as a type: that of the exception object at the entry of a filter or a filtered
handler (F-315). -/
def exceptionObject (p : Program) : Ty := .named .classType p.objectName .nil

/-- Where the exception mechanism enters an entry: at its filter, for a filtered handler, and at its
handler otherwise. A lookup. -/
def entryTarget (e : Entry Nat) : Nat :=
  match e.handler with
  | .filtered fs => fs
  | _ => e.handlerStart

/-- The stack with which the exception mechanism enters an entry. For a catch handler: one slot, the
type that its class token names, or the boxed form of it (F-314). For a filter: one slot that holds
System.Object (F-315). For a finally or fault handler: none (F-316). Where the class token names no
type there is no such stack. -/
def EntryStack (g : Given Ty) (p : Program) (e : Entry Nat) (s : List Ty) : Prop :=
  match e.handler with
  | .catch tok => ∃ t u, g.typeOf tok = some t ∧ CaughtAs t u ∧ s = [u]
  | .filtered _ => s = [exceptionObject p]
  | .finally | .fault => s = []

/-- `EntryStack`, computed. -/
def entryStack (g : Given Ty) (p : Program) (e : Entry Nat) : Option (List Ty) :=
  match e.handler with
  | .catch tok => (g.typeOf tok).map fun t => [caughtAs t]
  | .filtered _ => some [exceptionObject p]
  | .finally | .fault => some []

theorem entryStack_iff (g : Given Ty) (p : Program) (e : Entry Nat) (s : List Ty) :
    EntryStack g p e s ↔ entryStack g p e = some s := by
  unfold EntryStack entryStack
  cases e.handler with
  | «catch» tok =>
    simp only [caughtAs_iff]
    cases g.typeOf tok with
    | none => simp
    | some t => simp; exact eq_comm
  | _ => simp [eq_comm]

/-- What the exception mechanism enters at an entry: its filter, for a filtered entry, and its handler
otherwise (`entryTarget`). A lookup. -/
def entryEntered (e : Entry Nat) : Entered :=
  match e.handler with
  | .catch _ => .catchHandler
  | .filtered _ => .filter
  | .finally => .finallyHandler
  | .fault => .faultHandler

/-- The frame with which a filter or a handler is entered from the frame `f`: the open component as
`Carry.intoHandler` gives it for what is entered, and the stack replaced. -/
def enter (k : Carry X) (what : Entered) (f : Frame Ty X) (stack : List Ty) : Frame Ty X :=
  Frame.withStack stack { state := f.state, more := k.intoHandler what f.more }

/-- Address `a` is within a filter of the table. -/
def WithinFilter (t : Table Nat) (a : Nat) : Prop :=
  ∃ b ∈ t.blocks, b.IsFilter ∧ Encloses b a

/-- `WithinFilter`, computed. -/
def withinFilter (t : Table Nat) (a : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsFilter ∧ Encloses b a)

theorem withinFilter_iff (t : Table Nat) (a : Nat) :
    withinFilter t a = true ↔ WithinFilter t a := by
  simp [withinFilter, WithinFilter]

/-- An arrival that the exception mechanism makes from the instruction at `pc` (F-313): the
instruction is not within a filter, and the arrival is at the filter or handler of an entry whose
protected block encloses `pc`, with the frame before the instruction entered with the stack of that
entry. -/
def ExceptionArrival (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (before : Frame Ty X)
    (a : Arrival Ty X) : Prop :=
  ¬ WithinFilter g.table pc ∧
    ∃ e ∈ g.table, Within pc e.tryRegion ∧
      ∃ s, EntryStack g p e s ∧ a = (entryTarget e, enter k (entryEntered e) before s)

/-- The arrivals of `ExceptionArrival`, one for each entry, in the order of the table. -/
def exceptionArrivals (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (before : Frame Ty X) :
    List (Arrival Ty X) :=
  if withinFilter g.table pc then []
  else
    g.table.filterMap fun e =>
      if Within pc e.tryRegion then
        (entryStack g p e).map fun s => (entryTarget e, enter k (entryEntered e) before s)
      else none

theorem mem_exceptionArrivals (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat)
    (before : Frame Ty X) (a : Arrival Ty X) :
    a ∈ exceptionArrivals g k p pc before ↔ ExceptionArrival g k p pc before a := by
  unfold exceptionArrivals ExceptionArrival
  by_cases hw : withinFilter g.table pc = true
  · simp [hw, (withinFilter_iff _ _).1 hw]
  · have hw' : ¬ WithinFilter g.table pc := fun h => hw ((withinFilter_iff _ _).2 h)
    simp only [hw, Bool.false_eq_true, ite_false, List.mem_filterMap, hw', not_false_eq_true,
      true_and, entryStack_iff]
    constructor
    · rintro ⟨e, he, h⟩
      by_cases hin : Within pc e.tryRegion
      · simp only [hin, ite_true, Option.map_eq_some_iff] at h
        obtain ⟨s, hs, rfl⟩ := h
        exact ⟨e, he, hin, s, hs, rfl⟩
      · simp [hin] at h
    · rintro ⟨e, he, hin, s, hs, rfl⟩
      exact ⟨e, he, by simp [hin, hs]⟩

/-- An arrival at a filtered handler from the endfilter at `pc` (F-317): the instruction is
endfilter, and the arrival is at the handler of a filtered entry whose filter encloses `pc`, with the
frame before the endfilter entered with the exception object. -/
def FilteredArrival (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (a : Arrival Ty X) : Prop :=
  i.name = .endfilter ∧
    ∃ e ∈ g.table, e.hasFilter = true ∧ Within pc e.filterRegion ∧
      a = (e.handlerStart, enter k .filteredHandler before [exceptionObject p])

/-- The arrivals of `FilteredArrival`, in the order of the table. -/
def filteredArrivals (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) : List (Arrival Ty X) :=
  if i.name = .endfilter then
    g.table.filterMap fun e =>
      if e.hasFilter = true ∧ Within pc e.filterRegion then
        some (e.handlerStart, enter k .filteredHandler before [exceptionObject p])
      else none
  else []

theorem mem_filteredArrivals (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (a : Arrival Ty X) :
    a ∈ filteredArrivals g k p pc i before ↔ FilteredArrival g k p pc i before a := by
  unfold filteredArrivals FilteredArrival
  by_cases hn : i.name = .endfilter
  · simp only [hn, ite_true, List.mem_filterMap, true_and]
    constructor
    · rintro ⟨e, he, h⟩
      by_cases hc : e.hasFilter = true ∧ Within pc e.filterRegion
      · simp only [hc, and_self, ite_true, Option.some.injEq] at h
        exact ⟨e, he, hc.1, hc.2, h.symm⟩
      · simp [hc] at h
    · rintro ⟨e, he, h1, h2, rfl⟩
      exact ⟨e, he, by simp [h1, h2]⟩
  · simp [hn]

/-- An arrival at a finally handler from the leave at `pc` (F-318): the instruction is leave, and the
arrival is at the handler of a finally entry whose protected block encloses `pc` and not the target,
with the frame that the leave gives that target, entered with an empty stack. -/
def FinallyArrival (g : Given Ty) (k : Carry X) (pc : Nat) (i : Decoded) (after : Flow Ty X)
    (a : Arrival Ty X) : Prop :=
  i.name = .leave ∧
    ∃ j ∈ after.jumps, ∃ e ∈ g.table, e.handler = .finally ∧ Within pc e.tryRegion ∧
      ¬ Within j.1 e.tryRegion ∧ a = (e.handlerStart, enter k .finallyHandler j.2 [])

/-- The arrivals of `FinallyArrival`, in the order of the table. -/
def finallyArrivals (g : Given Ty) (k : Carry X) (pc : Nat) (i : Decoded) (after : Flow Ty X) :
    List (Arrival Ty X) :=
  if i.name = .leave then
    after.jumps.flatMap fun j =>
      g.table.filterMap fun e =>
        if e.handler = .finally ∧ Within pc e.tryRegion ∧ ¬ Within j.1 e.tryRegion then
          some (e.handlerStart, enter k .finallyHandler j.2 [])
        else none
  else []

theorem mem_finallyArrivals (g : Given Ty) (k : Carry X) (pc : Nat) (i : Decoded)
    (after : Flow Ty X) (a : Arrival Ty X) :
    a ∈ finallyArrivals g k pc i after ↔ FinallyArrival g k pc i after a := by
  unfold finallyArrivals FinallyArrival
  by_cases hn : i.name = .leave
  · simp only [hn, ite_true, List.mem_flatMap, List.mem_filterMap, true_and]
    constructor
    · rintro ⟨j, hj, e, he, h⟩
      by_cases hc : e.handler = .finally ∧ Within pc e.tryRegion ∧ ¬ Within j.1 e.tryRegion
      · simp only [hc, not_false_eq_true, and_self, ite_true, Option.some.injEq] at h
        exact ⟨j, hj, e, he, hc.1, hc.2.1, hc.2.2, h.symm⟩
      · simp only [hc, ite_false, reduceCtorEq] at h
    · rintro ⟨j, hj, e, he, h1, h2, h3, rfl⟩
      exact ⟨j, hj, e, he, by simp [h1, h2, h3]⟩
  · simp [hn]

/-- An arrival that the instruction at `pc` causes: on falling through, at the address after it; at a
target of its flow; or through the exception mechanism, in one of the three ways above. -/
def ArrivesFrom (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (after : Flow Ty X) (a : Arrival Ty X) : Prop :=
  (∃ f, after.next = some f ∧ a = (i.next, f)) ∨ a ∈ after.jumps ∨
    ExceptionArrival g k p pc before a ∨ FilteredArrival g k p pc i before a ∨
    FinallyArrival g k pc i after a

/-- The arrivals of `ArrivesFrom`: the fall through first, then the targets, then those through the
exception mechanism. -/
def arrivalsFrom (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (after : Flow Ty X) : List (Arrival Ty X) :=
  (match after.next with
    | some f => [(i.next, f)]
    | none => []) ++
  after.jumps ++ exceptionArrivals g k p pc before ++ filteredArrivals g k p pc i before ++
    finallyArrivals g k pc i after

theorem mem_arrivalsFrom (g : Given Ty) (k : Carry X) (p : Program) (pc : Nat) (i : Decoded)
    (before : Frame Ty X) (after : Flow Ty X) (a : Arrival Ty X) :
    a ∈ arrivalsFrom g k p pc i before after ↔ ArrivesFrom g k p pc i before after a := by
  unfold arrivalsFrom ArrivesFrom
  rw [← mem_exceptionArrivals, ← mem_filteredArrivals, ← mem_finallyArrivals]
  cases after.next <;> simp

/-! ## Restriction 5 of §I.12.4 -/

/-- The unconditional control transfer instructions of the restriction that are in the slice: "br,
br.s, ret, jmp, throw, endfilter, endfault, or endfinally" (§I.12.4, restriction 5; F-323). br.s is
a form of br, endfault is a further name of endfinally, and jmp is not in the slice. -/
def restrictedFamilies : List Slice.Follower := [.br, .ret, .throw, .endfilter, .endfinally]

/-- The instruction at `a` follows one of those: some instruction of the method that is one of them
ends where `a` begins. -/
def AfterTransfer (g : Given Ty) (a : Nat) : Prop :=
  ∃ s ∈ g.code.starts, ∃ d, g.decoded s = some d ∧ d.next = a ∧ d.name ∈ restrictedFamilies

/-- `AfterTransfer`, computed. -/
def afterTransfer (g : Given Ty) (a : Nat) : Bool :=
  g.code.starts.any fun s =>
    (g.decoded s).any fun d => d.next == a && restrictedFamilies.contains d.name

theorem afterTransfer_iff (g : Given Ty) (a : Nat) : afterTransfer g a = true ↔ AfterTransfer g a := by
  simp [afterTransfer, AfterTransfer, Option.any_eq_true]

/-- The instruction at `a` is the first of a filter or a handler (F-322). -/
def BeginsHandler (t : Table Nat) (a : Nat) : Prop :=
  ∃ b ∈ t.blocks, b.IsFilterOrHandler ∧ IsFirstInstruction a b

/-- `BeginsHandler`, computed. -/
def beginsHandler (t : Table Nat) (a : Nat) : Bool :=
  t.blocks.any fun b => decide (b.IsFilterOrHandler ∧ IsFirstInstruction a b)

theorem beginsHandler_iff (t : Table Nat) (a : Nat) :
    beginsHandler t a = true ↔ BeginsHandler t a := by
  simp [beginsHandler, BeginsHandler]

/-- "at some earlier location within the method there has been a forward branch to that instruction"
(§I.12.4, restriction 5; F-323): an instruction at a lower address names `a` as a target. -/
def EarlierBranch (g : Given Ty) (a : Nat) : Prop :=
  ∃ s ∈ g.code.starts, s < a ∧ ∃ d, g.decoded s = some d ∧ a ∈ d.targets

/-- `EarlierBranch`, computed. -/
def earlierBranch (g : Given Ty) (a : Nat) : Bool :=
  g.code.starts.any fun s => decide (s < a) && (g.decoded s).any fun d => d.targets.contains a

theorem earlierBranch_iff (g : Given Ty) (a : Nat) : earlierBranch g a = true ↔ EarlierBranch g a := by
  simp [earlierBranch, EarlierBranch, Option.any_eq_true]

/-- Restriction 5 of §I.12.4 (F-219), for control that arrives at `a` with `stack`: the stack is
empty where the instruction follows an unconditional control transfer instruction, unless an earlier
instruction names it as a target, or it is the first of a filter or a handler. -/
def EmptyAfterTransfer (g : Given Ty) (a : Nat) (stack : List Ty) : Prop :=
  AfterTransfer g a → stack = [] ∨ BeginsHandler g.table a ∨ EarlierBranch g a

/-- `EmptyAfterTransfer`, computed. -/
def emptyAfterTransfer (g : Given Ty) (a : Nat) (stack : List Ty) : Bool :=
  !afterTransfer g a || stack.isEmpty || beginsHandler g.table a || earlierBranch g a

theorem emptyAfterTransfer_iff (g : Given Ty) (a : Nat) (stack : List Ty) :
    emptyAfterTransfer g a stack = true ↔ EmptyAfterTransfer g a stack := by
  unfold emptyAfterTransfer EmptyAfterTransfer
  rw [← afterTransfer_iff, ← beginsHandler_iff, ← earlierBranch_iff]
  cases afterTransfer g a <;> simp [List.isEmpty_iff, or_assoc]

/-! ## The kinds of two slots that meet (F-324) -/

/-- The kind of the value in a slot, for §I.12.3.2.1 and restriction 4 of §I.12.4. -/
inductive SlotKind where
  /-- One of the six types that the CLI tracks: int32, int64, native int, F, & and O. -/
  | tracked (k : Kind)
  /-- A kind of its own: that of a value of one value type, of a typed reference, or of one generic
  parameter (F-129). -/
  | itself (t : Ty)
  deriving DecidableEq

/-- `SlotKindOf t k`: a value of type `t` has the kind `k` where two paths meet. It is the kind of
the intermediate type of `t`, the type that a value has on the stack (§I.8.7), as `KindOf` gives it
for the operand tables; so a `bool`, a `char` and a short integer have the kind of an int32, and
`float32` that of F. A method pointer, which has none of those six kinds as an operand (F-121), has
that of a native int here (F-325). Any other type that has none of the six is a kind of its own. -/
def SlotKindOf (t : Ty) (k : SlotKind) : Prop :=
  ∃ u, Intermediate Reading.working t u ∧
    match k with
    | .tracked k => KindOf u k ∨ (k = .nativeInt ∧ ∃ c r ps v, u = .method c r ps v)
    | .itself v => v = u ∧ (∀ k, ¬ KindOf u k) ∧ ¬ ∃ c r ps v, u = .method c r ps v

/-- The kind of a type that is its own intermediate type. -/
def kindOnStack (u : Ty) : SlotKind :=
  match kindOf u with
  | some k => .tracked k
  | none =>
    match u with
    | .method .. => .tracked .nativeInt
    | _ => .itself u

/-- `SlotKindOf`, computed. -/
def slotKind (t : Ty) : SlotKind := kindOnStack (intermediate t)

theorem slotKind_iff (t : Ty) (k : SlotKind) : SlotKindOf t k ↔ k = slotKind t := by
  unfold SlotKindOf slotKind
  simp only [intermediate_iff, exists_eq_left, kindOf_iff]
  change _ ↔ k = kindOnStack (intermediateIn Reading.working t)
  generalize intermediateIn Reading.working t = u
  unfold kindOnStack
  cases hk : kindOf u with
  | some j =>
    have hm : ¬ ∃ c r ps v, u = .method c r ps v := by
      rintro ⟨c, r, ps, v, rfl⟩
      cases hk
    cases k <;> simp [hm, eq_comm]
  | none =>
    cases u with
    | method c r ps v => cases k <;> simp
    | _ => cases k <;> simp

/-- The kind of a type is that of its intermediate type: two slots never differ in kind only because
one of them is written in the form of a location. -/
theorem slotKind_intermediate (t : Ty) : slotKind (intermediate t) = slotKind t := by
  have h : intermediate (intermediate t) = intermediate t := by
    cases t with
    | integer w u => cases w <;> rfl
    | enumeration n w u => cases w <;> rfl
    | byref s =>
      cases s with
      | integer w u => cases w <;> rfl
      | enumeration n w u => cases w <;> rfl
      | _ => rfl
    | _ => rfl
  unfold slotKind
  rw [h]

/-- Two stacks of one depth have the same kinds, slot by slot. Of stacks of two depths it says
nothing: that is another condition. -/
def SameKinds (kept arriving : StackState) : Prop :=
  kept.length = arriving.length →
    ∀ q ∈ kept.zip arriving, ∃ k, SlotKindOf q.1 k ∧ SlotKindOf q.2 k

/-- `SameKinds`, computed. -/
def sameKinds (kept arriving : StackState) : Bool :=
  kept.length != arriving.length ||
    (kept.zip arriving).all fun q => slotKind q.1 == slotKind q.2

theorem sameKinds_iff (kept arriving : StackState) :
    sameKinds kept arriving = true ↔ SameKinds kept arriving := by
  unfold sameKinds SameKinds
  by_cases h : kept.length = arriving.length
  · simp [h, slotKind_iff]
  · simp [h]

/-! ## What is kept where control arrives -/

/-- The component to keep: the one that arrives, where none is kept; otherwise what `Carry.combine`
gives. A lookup. -/
def combineMore (k : Carry X) (kept : Option (Frame Ty X)) (arriving : Frame Ty X) : Option X :=
  match kept with
  | none => some arriving.more
  | some f => k.combine f.more arriving.more

/-! ## What the named definitions rest on -/

/-- The places and the findings that each named definition rests on. The findings of other modules are
given by number. -/
def flowStated : List (Stated FindingId) :=
  [ { declarations :=
        [ "Codicil.Method.Flow.CodeComplete", "Codicil.Method.Flow.codeComplete"
        , "Codicil.Method.Flow.codeComplete_iff", "Codicil.Method.Flow.Follows"
        , "Codicil.Method.Flow.follows", "Codicil.Method.Flow.follows_iff" ]
      defines := "whether the instructions given fill the instruction block, one after another"
      cites :=
        [ std .III [1, 7, 1] "paragraph 3, and the paragraph beginning “Instruction prefixes extend \
            the length”" ]
      onFail := some .invalid
      leftOut := some "That no address is listed twice is a condition on the input." }
  , { declarations :=
        [ "Codicil.Method.Flow.CatchTokensNamed", "Codicil.Method.Flow.catchTokensNamed"
        , "Codicil.Method.Flow.catchTokensNamed_iff" ]
      defines := "whether the class token of every catch handler names a type"
      cites := [ std .II [19, 3] "paragraph 1", std .II [25, 4, 6] "the tables of clauses, row \
        ClassToken" ]
      findings := [ .catchTokenVerdict ]
      onFail := some .invalid }
  , { declarations :=
        [ "Codicil.Method.Flow.CatchTypesSuit", "Codicil.Method.Flow.catchTypesSuit"
        , "Codicil.Method.Flow.catchTypesSuit_iff", "Codicil.Method.Flow.Catchable"
        , "Codicil.Method.Flow.catchable", "Codicil.Method.Flow.catchable_iff" ]
      defines := "whether the types that catch handlers name are object types or value types that \
        can be boxed"
      cites :=
        [ exceptionObjects
        , std .I [12, 4, 2] "paragraph 2, bullet 3"
        , std .I [8, 9] "the note after the list of explicit type definers, informative" ]
      findings := [ .catchType ]
      elsewhere := [33]
      onFail := some .invalid }
  , { declarations :=
        [ "Codicil.Method.Flow.CaughtAs", "Codicil.Method.Flow.caughtAs"
        , "Codicil.Method.Flow.caughtAs_iff", "Codicil.Method.Flow.EntryStack"
        , "Codicil.Method.Flow.entryStack", "Codicil.Method.Flow.entryStack_iff"
        , "Codicil.Method.Flow.exceptionObject", "Codicil.Method.Flow.entryTarget"
        , "Codicil.Method.Flow.entryEntered", "Codicil.Method.Flow.enter" ]
      defines := "where the exception mechanism enters an entry, and with what stack"
      cites := [ exceptionObjects, objectPushed, std .II [19, 3] "paragraph 1" ]
      findings := [ .catchStack, .filterStack, .cleanupStack ]
      elsewhere := [33] }
  , { declarations :=
        [ "Codicil.Method.Flow.FallClassOf", "Codicil.Method.Flow.fallClass"
        , "Codicil.Method.Flow.fallClass_iff", "Codicil.Method.Flow.conditionalFamilies"
        , "Codicil.Method.Flow.callFamilies", "Codicil.Method.Flow.otherTransferFamilies" ]
      defines := "the class of fall through of each family of instructions"
      cites :=
        [ std .I [12, 4, 2, 8, 1] "paragraph 1, its three bullets, and the first two notes, \
            informative"
        , std .I [12, 4, 1, 2] "paragraph 1, sentence 1 (“The CIL has three call instructions”)" ]
      elsewhere := [217] }
  , { declarations :=
        [ "Codicil.Method.Flow.FallsIntoTryEmpty", "Codicil.Method.Flow.fallsIntoTryEmpty"
        , "Codicil.Method.Flow.fallsIntoTryEmpty_iff" ]
      defines := "where control falls through into a protected block, the stack is empty"
      cites :=
        [ std .I [12, 4, 2, 8, 1] "the paragraph “Entry to protected blocks can be accomplished by \
            fall-through, at which time the evaluation stack shall be empty.”" ]
      elsewhere := [71]
      onFail := some .invalid }
  , { declarations :=
        [ "Codicil.Method.Flow.Completes", "Codicil.Method.Flow.completes"
        , "Codicil.Method.Flow.completes_iff" ]
      defines := "whether an instruction is where a finally or fault handler returns control to the \
        exception mechanism"
      cites :=
        [ std .II [19, 5] "the sentence after the grammar"
        , std .II [19, 6] "the sentence after the grammar"
        , std .I [12, 4, 2, 7] "paragraph 6, bullet 1 (an entry with a filter may lie within a \
            finally handler)"
        , std .I [12, 4, 2, 8, 2, 6] "source, rule 1, and the second note, informative" ]
      elsewhere := [66, 75, 79] }
  , { declarations :=
        [ "Codicil.Method.Flow.EndsPath", "Codicil.Method.Flow.endsPath"
        , "Codicil.Method.Flow.endsPath_iff", "Codicil.Method.Flow.endFamilies" ]
      defines := "whether an instruction without a successor is one at which a path may end"
      cites :=
        [ restriction6
        , std .III [3, 34] "Description, paragraph 2, last sentence"
        , std .III [3, 35] "Description, paragraph 2, sentence 2" ]
      findings := [ .pathEnds, .generalVerdict ]
      elsewhere := [222]
      onFail := some .invalid }
  , { declarations :=
        [ "Codicil.Method.Flow.ExceptionArrival", "Codicil.Method.Flow.exceptionArrivals"
        , "Codicil.Method.Flow.mem_exceptionArrivals", "Codicil.Method.Flow.WithinFilter"
        , "Codicil.Method.Flow.withinFilter", "Codicil.Method.Flow.withinFilter_iff" ]
      defines := "the arrivals that the exception mechanism makes from an instruction of a protected \
        block"
      cites :=
        [ std .III [1, 8, 1, 1] "the paragraph beginning “Verification simulates”"
        , std .II [19] "paragraph 1, sentences 3 and 4"
        , handlerSearch
        , std .III [3, 34] "Description, the last sentence" ]
      findings := [ .exceptionPaths, .searchKinds, .filteredEntry ] }
  , { declarations :=
        [ "Codicil.Method.Flow.FilteredArrival", "Codicil.Method.Flow.filteredArrivals"
        , "Codicil.Method.Flow.mem_filteredArrivals" ]
      defines := "the arrival at a filtered handler from the endfilter of its filter"
      cites :=
        [ std .III [3, 34] "Description, the list of the two values"
        , std .I [12, 4, 2, 7] "paragraph 2, bullet 3" ]
      findings := [ .filteredEntry, .filterStack, .resumption ] }
  , { declarations :=
        [ "Codicil.Method.Flow.FinallyArrival", "Codicil.Method.Flow.finallyArrivals"
        , "Codicil.Method.Flow.mem_finallyArrivals" ]
      defines := "the arrivals at the finally handlers whose protected blocks a leave exits"
      cites :=
        [ std .I [12, 4, 2, 6] "bullet 2"
        , std .III [3, 46] "Description, paragraph 2, last sentence"
        , std .III [3, 35] "Description, paragraph 2, sentence 3" ]
      findings := [ .finallyPaths, .cleanupStack ] }
  , { declarations :=
        [ "Codicil.Method.Flow.ArrivesFrom", "Codicil.Method.Flow.arrivalsFrom"
        , "Codicil.Method.Flow.mem_arrivalsFrom" ]
      defines := "all the arrivals that an instruction causes"
      cites :=
        [ std .III [1, 8, 1, 1] "the paragraph beginning “With the exception of the unconditional \
            branch instructions”"
        , allPaths ]
      findings := [ .finallyPaths ]
      elsewhere := [217, 277] }
  , { declarations :=
        [ "Codicil.Method.Flow.EmptyAfterTransfer", "Codicil.Method.Flow.emptyAfterTransfer"
        , "Codicil.Method.Flow.emptyAfterTransfer_iff", "Codicil.Method.Flow.AfterTransfer"
        , "Codicil.Method.Flow.afterTransfer", "Codicil.Method.Flow.afterTransfer_iff"
        , "Codicil.Method.Flow.restrictedFamilies", "Codicil.Method.Flow.BeginsHandler"
        , "Codicil.Method.Flow.beginsHandler", "Codicil.Method.Flow.beginsHandler_iff"
        , "Codicil.Method.Flow.EarlierBranch", "Codicil.Method.Flow.earlierBranch"
        , "Codicil.Method.Flow.earlierBranch_iff" ]
      defines := "whether a stack may arrive at an instruction that follows an unconditional control \
        transfer instruction"
      cites :=
        [ restriction5
        , std .III [1, 7, 5] "the note, informative"
        , .augment "Backward branch constraints" "Backward branch constraints" .III [1, 7, 5] ]
      findings := [ .handlerStartsExempt, .transferList, .generalVerdict ]
      elsewhere := [14, 219]
      onFail := some .invalid }
  , { declarations :=
        [ "Codicil.Method.Flow.SlotKindOf", "Codicil.Method.Flow.slotKind"
        , "Codicil.Method.Flow.slotKind_iff", "Codicil.Method.Flow.SlotKind"
        , "Codicil.Method.Flow.kindOnStack", "Codicil.Method.Flow.slotKind_intermediate"
        , "Codicil.Method.Flow.SameKinds", "Codicil.Method.Flow.sameKinds"
        , "Codicil.Method.Flow.sameKinds_iff" ]
      defines := "the kind of the value in a slot, and whether two stacks have the same kinds"
      cites :=
        [ typeState
        , std .I [12, 3, 2, 1] "paragraph 3 and its list"
        , .augment "Transient pointers" "Transient pointers" .I [12, 3, 2, 1]
        , restriction4
        , std .I [8, 7] "Definitions, “The intermediate type of a type T”, rules 1-3"
        , .augment "Function Pointer Type Identity" "I.8.7 Assignment compatibility" .I [8, 7]
        , .augment "Ref Fields" "I.8.7" .I [8, 7]
        , std .III [1, 5] "paragraph 1"
        , std .III [1, 1] "the list of basic CLI types" ]
      findings := [ .pathsMeet, .methodPointerKind, .generalVerdict ]
      elsewhere := [11, 37, 129]
      onFail := some .invalid } ]

/-- Every record names a declaration and cites at least one place. -/
theorem flowStated_sourced : Stated.allSourced flowStated = true := by decide

end Codicil.Method.Flow
