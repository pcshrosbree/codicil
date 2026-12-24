import Codicil.Instr.Decide
import Codicil.Method.Whole
import Codicil.Method.Marks.Laws

/-!
# A method of real instructions, followed with the rules of the library

`Codicil/Method/Whole.lean` follows a method with the judgment on control flow. It takes what the
rule of each instruction gives as something supplied (`Setting.rule`), and the open component of
a frame as any type with three operations. This module supplies both from the library itself:

* the rule is the rule for an instruction of `Codicil/Instr.lean`, with the decisions on types
  found by the procedure of `Codicil/Instr/Decide.lean`;
* the component is what the judgment `method-marks` keeps (`Codicil/Method/Marks.lean`), and the
  facts about `this` that the rule takes as given are the functions of that judgment, at the
  component of the frame.

**This module reads no passage of the standard.** Every condition here is one of the two
judgments or of a rule, with its sources there. What the module adds is the joining, and each
choice in it is listed here.

**What is given** (`Input`). The method as the rules take it (`Codicil.Method`); the instruction at
each address, with its prefixes and operand (`Instr`); what `method-marks` is given of the
declaration (`Declared`); the maximum stack; for a method token, how the method stands to the one
that is checked (`Standing`); the three facts about an instruction that neither judgment gives;
and, for the search and the merge, a fuel, a height of the program and a test for
verifier-assignable-to.

**What this module chooses.**

1. *Two fields of the method are not taken as given.* `writesArgument0` is computed from the
   instructions (`Marks.writesArgument0`), and `interior` is empty: each of the two sequences
   that create a delegate contains `ldftn` or `ldvirtftn`, which are not in the first slice. For
   the same reason the fact `sequence` of every `newobj` is that there is none.
2. *The counts of an instruction are a table* (`counts`), by family and operand. They are not read
   off the stacks before and after: two stacks can be equal where an instruction has taken an
   item and put one, as `isinst` does with its own class. `counts_right` proves this much of the
   table: the stack that a rule gives is the stack before it without its top `taken` items, with
   `put` items on top. That does not fix the two numbers in every case. For `dup`, 0 and 1 would
   do as well as 1 and 2, and the marks would come out the same where the frame has a mark for
   the item on top; and nothing is said of the numbers of an instruction whose rule gives no
   stack.
3. *`leave` takes the whole stack*, since its rule gives its target the empty stack. So the
   counts of an instruction depend on the state.
4. *An operand that names an address below 0* names no instruction, and `Decoded.targets` holds
   natural numbers. Such an instruction breaks the condition `targetsBegin` of the judgment on
   control flow, whose tree cannot be given it. It is reported apart (`belowZero`), and a method
   with one is not followed.
5. *A judgment on types that the procedure does not settle* stops the following of the method
   with `Why.undecided`. That is not a refusal by a rule. `Whole.Rejected` counts every stop, so
   this module has judgments of its own: a method stopped only so is not `Rejected` here, and it is
   not `Accepted` either.
6. *The instruction after an instruction is `ret`* where the family of the instruction decoded at
   the next address is `ret`, as the clause `tailThenRet` of the judgment on control flow reads
   it.
7. *A certificate has one mark for each item of each stack that it keeps* (`InStep`). Where two
   lists of marks meet, `method-marks` combines as far as the shorter goes. So an arrival would
   leave as it is a frame that lacks a mark, and a rule would then read the item as no
   uninitialized `this`. Following a method never keeps such a frame (`kept_in_step`), but a map
   that is supplied can hold one, and `Whole.Certified` alone would pass it.

**What is proved.** No method is both `Accepted` and `Rejected`. The table of counts is right
(`counts_right`). What `rule` answers is what the rule of the instruction gives, whatever
decisions on types that rule is handed (`rule_ok`, `rule_failed`), or a judgment that the
procedure does not settle (`rule_undecided`). A map that the solver keeps is a certificate
(`solve_certified`). A method is `Rejected` where the solver answers with operands that name an
address below 0, with faults against the conditions that read no frame, or with a stop other than
one for a judgment that is not settled (`solve_below`, `solve_lexical`, `solve_stopped`). Its
other answers, that the fuel ran out or that the checker faults what was kept, show neither
judgment. What following keeps, in whatever order the addresses are visited, is a certificate,
where no operand names an address below 0, under a condition on the program, and where the test
is right (`followed_certified`). In both, that every frame kept has one mark for each item of its
stack is `kept_in_step`.

**What is not proved.** That following a method ends: `Codicil/Method/Whole/Ends.lean` proves
it under conditions, and one of them, a finite list of the types that the rules give for a method,
is not shown of these rules. That a method is `Accepted` where the
solver keeps a map: the solver follows one order. And that the facts move the right way for the
rules where paths meet, so that a rule which accepts at a frame kept after a meeting would accept
at each frame that met there.
-/

namespace Codicil.Method.Joined

open Codicil Codicil.Types
open Codicil.Method.Marks (Tracked)

/-! ## What is given -/

/-- What following a method of real instructions takes as given.

The parts are given apart, and nothing here checks that they agree. They are expected to: the
`standing` of a token says that the method is a constructor of the own class or of its base class
exactly where the rules are given so (`Calls.Callee.isChainConstructor`, and `ctorOf` for
`newobj`); and `declared` says of the method what `method.args` and `inInstanceConstructor` say
(whether it has a `this`, and whether it is an instance constructor).

The rules decide the relations on types under the reading of the method (`method.reading`). The
merge takes no reading: it uses `test`, whatever that is. Nothing here checks `test`. The theorem
on what following keeps asks, as `Whole.TestRight`, that it is right for verifier-assignable-to
under the working choices; where `method.reading` is another reading, the rules and such a test
do not read the relation alike. -/
structure Input where
  /-- The method, as the rules of the instructions take it. Its fields `writesArgument0` and
  `interior` are not read (`methodOf`). -/
  method : Codicil.Method
  /-- The instruction that begins at an address, with its prefixes and its operand. -/
  instrs : Nat → Option Instr
  /-- What the judgment `method-marks` is given about the declaration of the method. -/
  declared : Declared
  /-- The maximum depth of the stack that the header declares. -/
  maxStack : Nat
  /-- How the method that a token names stands to the method that is checked. -/
  standing : Nat → Standing
  /-- For the instruction at an address: the type that `constrained.` names is constrained to
  implement the interface that the method called belongs to. -/
  implementsInterface : Nat → Bool
  /-- For the instruction at an address: it stands in the type initializer of the type that
  declares the field of `stfld`. -/
  inTypeInitializer : Nat → Bool
  /-- For the instruction at an address: it stands in an instance constructor of that type. -/
  inInstanceConstructor : Nat → Bool
  /-- The fuel of the procedure that decides the relations on types. -/
  fuel : Nat
  /-- A bound on the chains of base classes of the program, for the merge. -/
  height : Height method.program
  /-- A test for verifier-assignable-to, for the merge. -/
  test : Ty → Ty → Bool

/-! ## The method as each judgment takes it -/

/-- The offsets that the operand of an operation gives, each counted from the address after the
instruction. -/
def offsets : Op → List Int
  | .br _ o | .brfalse _ o | .brtrue _ o | .beq _ o | .bge _ o | .bgeUn _ o | .bgt _ o
  | .bgtUn _ o | .ble _ o | .bleUn _ o | .blt _ o | .bltUn _ o | .bneUn _ o | .leave _ o => [o]
  | .switch os => os
  | _ => []

/-- The address that an offset names, counted from `next`; none below 0. -/
def targetOf (next : Nat) (offset : Int) : Option Nat :=
  if 0 ≤ (next : Int) + offset then some ((next : Int) + offset).toNat else none

/-- The instruction at an address, as the judgment on control flow takes it. An offset that names
an address below 0 gives no target here (`belowZero`). -/
def decoded (x : Input) (pc : Nat) : Option Decoded :=
  (x.instrs pc).map fun i =>
    { prefixes := i.prefixes
      name := i.op.follower
      targets := (offsets i.op).filterMap (targetOf (x.method.nextOf pc))
      next := x.method.nextOf pc }

/-- The method, as the judgment on control flow takes it. -/
def given (x : Input) : Given Ty where
  code := x.method.code
  table := x.method.table
  maxStack := x.maxStack
  localsInit := x.method.localsInit
  decoded := decoded x
  typeOf := x.method.typeOf

/-- The addresses of the instructions with an operand that names an address below 0. -/
def belowZero (x : Input) : List Nat :=
  x.method.code.starts.filter fun pc =>
    (x.instrs pc).any fun i =>
      (offsets i.op).any fun o => (targetOf (x.method.nextOf pc) o).isNone

/-- What the judgment `method-marks` is given of the operand of an operation. For `newobj` the
constructor is given as a method that has a `this` and is neither virtual nor final. Nothing rests
on those three: that judgment reads what is given of a method for `call` and `callvirt` only. -/
def operand (x : Input) : Op → Operand
  | .ldarg n | .ldarga n | .starg n => .argument n
  | .ldloc n | .ldloca n | .stloc n => .localVariable n
  | .call tok | .callvirt tok =>
    match x.method.calleeOf tok with
    | some m => .method ⟨m.takesThis, m.isVirtual, m.isFinal, x.standing tok⟩
    | none => .other
  | .newobj tok =>
    match x.method.ctorOf tok with
    | some _ => .method ⟨true, false, false, x.standing tok⟩
    | none => .other
  | _ => .other

/-- How many items an operation takes from the stack `stack`, and how many it puts: the stack that
its rule gives to a next instruction or to a target is `stack` without its top `taken` items, with
`put` items on top (`counts_right`). For `ret`, `throw`, `rethrow`, `endfilter` and `endfinally`,
whose rules give a stack to neither, the two numbers mean nothing. The constructor of a delegate
type takes the two arguments that the rule of `newobj` fixes for it, whatever parameters it is
given with. -/
def counts (x : Input) (stack : List Ty) : Op → Nat × Nat
  | .ldarg _ | .ldarga _ | .ldloc _ | .ldloca _ | .ldcI4 _ | .ldcI8 _ | .ldnull | .ldstr _
  | .ldsfld _ | .ldtoken _ => (0, 1)
  | .starg _ | .stloc _ | .pop | .brfalse _ _ | .brtrue _ _ | .switch _ | .initobj _ => (1, 0)
  | .dup => (1, 2)
  | .nop | .br _ _ => (0, 0)
  | .add | .sub | .mul | .bitAnd | .bitOr | .bitXor | .shl | .ceq => (2, 1)
  | .conv _ | .box _ | .isinst _ | .ldflda _ | .ldobj _ | .ldind _ | .newarr _ => (1, 1)
  | .beq _ _ | .bge _ _ | .bgeUn _ _ | .bgt _ _ | .bgtUn _ _ | .ble _ _ | .bleUn _ _
  | .blt _ _ | .bltUn _ _ | .bneUn _ _ | .stfld _ | .stind _ => (2, 0)
  | .stelem => (3, 0)
  | .leave _ _ => (stack.length, 0)
  | .ret | .throw | .rethrow | .endfilter | .endfinally => (0, 0)
  | .newobj tok =>
    match x.method.ctorOf tok with
    | some c => (if Newobj.delegateType c.owner then 2 else c.params.length, 1)
    | none => (0, 0)
  | .call tok | .callvirt tok =>
    match x.method.calleeOf tok with
    | some m =>
      (m.params.length + (if m.takesThis then 1 else 0), if m.ret = .void then 0 else 1)
    | none => (0, 0)

/-- The instruction at an address, as the judgment `method-marks` takes it, at a stack. -/
def seen (x : Input) (pc : Nat) (i : Instr) (stack : List Ty) : Seen where
  decoded :=
    { prefixes := i.prefixes
      name := i.op.follower
      targets := (offsets i.op).filterMap (targetOf (x.method.nextOf pc))
      next := x.method.nextOf pc }
  operand := operand x i.op
  taken := (counts x stack i.op).1
  put := (counts x stack i.op).2

/-- The method, as the judgment `method-marks` takes it. The counts are those at the empty stack:
of the body that judgment reads only which instructions store to argument 0 or take its address,
which no count enters. -/
def body (x : Input) : Body Ty where
  given := given x
  declared := x.declared
  seen := fun pc => (x.instrs pc).map fun i => seen x pc i []

/-- The method, as the rules of the instructions take it: whether its body stores to argument 0 or
takes its address is computed, and no address is within a sequence that creates a delegate. -/
def methodOf (x : Input) : Codicil.Method :=
  { x.method with writesArgument0 := Marks.writesArgument0 (body x), interior := [] }

/-- What the rule of the instruction at `pc` takes as given, at a frame. The facts about `this` are
those of `Codicil/Method/Marks.lean`, at the component of the frame. -/
def facts (x : Input) (pc : Nat) (i : Instr) (f : Frame Ty Tracked) : Facts where
  argument0IsUninitThis := Marks.argument0IsUninitThis f.more
  topIsUninitThis := Marks.itemIsUninitThis f.more 0
  belowIsUninitThis := Marks.itemIsUninitThis f.more 1
  thirdIsUninitThis := Marks.itemIsUninitThis f.more 2
  argumentIsUninitThis := Marks.argumentIsUninitThis (seen x pc i f.state.stack) f.more
  receiverIsUninitThis := Marks.receiverIsUninitThis (seen x pc i f.state.stack) f.more
  receiverIsArgument0 := Marks.receiverIsArgument0 (seen x pc i f.state.stack) f.more
  implementsInterface := x.implementsInterface pc
  nextIsRet := (x.instrs (x.method.nextOf pc)).any fun j => j.op.follower == .ret
  constructorPending := Marks.constructorPending f.more
  inTypeInitializer := x.inTypeInitializer pc
  inInstanceConstructor := x.inInstanceConstructor pc
  sequence := .other

/-! ## The rule of an instruction, as following a method takes it -/

/-- Why the instruction at an address gives no flow. -/
inductive Why where
  /-- Its rule refuses, with these clauses. -/
  | failed (clauses : List Clause)
  /-- The procedure did not settle this judgment on types. It is not a refusal. -/
  | undecided (judgment : Fact)
  /-- No instruction is given at the address. -/
  | notGiven
  deriving DecidableEq

/-- The flow that the rule of an instruction gives, with the component after the instruction. -/
def flowOf (σ : Succ Ty) (more : Tracked) : Flow Ty Tracked where
  next := σ.next.map fun s => { state := s, more := more }
  jumps := σ.jumps.map fun p => (p.1, { state := p.2, more := more })

/-- What the rule of the instruction at `pc` gives at a frame. -/
def rule (x : Input) (pc : Nat) (_ : Decoded) (f : Frame Ty Tracked) :
    Except Why (Flow Ty Tracked) :=
  match x.instrs pc with
  | none => .error .notGiven
  | some i =>
    match stepWith x.fuel (methodOf x) (facts x pc i f) pc i f.state with
    | .undecided j => .error (.undecided j)
    | .found (.fail cs) => .error (.failed cs)
    | .found (.ok σ) =>
      .ok (flowOf σ (Marks.afterInstruction (seen x pc i f.state.stack) f.more))

/-- The setting of `Codicil/Method/Whole.lean` for a method of real instructions. -/
def setting (x : Input) : Whole.Setting Tracked Why where
  given := given x
  carry := Marks.carry x.declared
  program := x.method.program
  height := x.height
  test := x.test
  rule := rule x

/-! ## The judgments on a method of real instructions -/

/-- Following was stopped at an instruction for a judgment on types that the procedure did not
settle. Such a stop is no refusal. -/
def unsettled : Stop (Frame Ty Tracked) (Whole.Refusal Why) → Bool
  | .refused _ (.rule (.undecided _)) => true
  | _ => false

/-- The component of the frame has one mark for each item of its stack. -/
def InStep (f : Frame Ty Tracked) : Prop := f.more.stack.length = f.state.stack.length

/-- A certificate: no operand names an address below 0, the map is a certificate of the setting
(`Whole.Certified`), and every frame that it keeps has one mark for each item of its stack. The
first part is needed: an offset that names an address below 0 gives no target to the judgment on
control flow, which would pass such an instruction. So is the third: an arrival leaves as it is a
frame that lacks a mark, and the rules read an item without a mark as no uninitialized `this`. -/
def Certified (x : Input) (k : Kept (Frame Ty Tracked)) : Prop :=
  belowZero x = [] ∧ Whole.Certified (setting x) k ∧ ∀ pc f, k.frame pc = some f → InStep f

/-- Accepted: no operand names an address below 0, and the method is accepted in every order
(`Whole.Accepted`, the working choice of finding F-328) with the rules of the library and what
`method-marks` keeps. Following is then stopped in no order, not even for a judgment that is not
settled. -/
def Accepted (x : Input) : Prop := belowZero x = [] ∧ Whole.Accepted (setting x)

/-- Rejected: an operand names an address below 0; or an instruction breaks a condition that reads
no frame; or following is stopped, in some order, by a refusal of a rule or of a tree. A stop for a
judgment that is not settled does not make a method rejected. -/
def Rejected (x : Input) : Prop :=
  belowZero x ≠ [] ∨ ¬ Whole.Lexical (given x) ∨
    ∃ st, Whole.Stopped (setting x) st ∧ unsettled st = false

/-- The solver: the addresses of the operands that name an address below 0, if there are any, and
else the answer of `Whole.solve`. It follows the method in one order, and its answer says what
happens in that order. -/
def solve (x : Input) (fuel : Nat) : Except (List Nat) (Whole.Solved Tracked Why) :=
  if belowZero x = [] then .ok (Whole.solve (setting x) fuel) else .error (belowZero x)

/-! ## The table of counts is right -/

section Counts

variable {C D σ : Type} {P : σ → Prop}

/-- Every result with which the rule can accept has the property. -/
def EachResult (P : σ → Prop) {sh : Shape C} (r : Rule C σ sh) : Prop := ∀ a, r.Accepts a → P a

theorem each_done {c : C} {a : σ} (h : P a) : EachResult P (.done c a : Rule C σ _) :=
  fun _ e => (show _ = a from e) ▸ h

theorem each_test {c : C} {p : Prop} {_ : Decidable p} {sh : Shape C} {next : Rule C σ sh}
    (h : p → EachResult P next) : EachResult P (.test c p next) := fun a e => h e.1 a e.2

theorem each_note {c : C} {sh : Shape C} {next : Rule C σ sh} (h : EachResult P next) :
    EachResult P (.note c next) := fun a e => h a e

theorem each_bind {c : C} {α : Type} {found : Option α} {sh : Shape C} {next : α → Rule C σ sh}
    (h : ∀ v, found = some v → EachResult P (next v)) : EachResult P (.bind c found next) :=
  fun a ⟨v, e, r⟩ => h v e a r

theorem each_map {f : C → D} {sh : Shape C} {r : Rule C σ sh} (h : EachResult P r) :
    EachResult P (r.map f) := fun a e => h a ((Rule.map_accepts f r a).1 e)

/-- The lines on the prefixes do not change the result of the rule behind them. -/
theorem each_lines {emb : Prefixes.Clause → D} {resolve : Nat → Option Ty}
    {ps : List Slice.Prefix} {f : Slice.Follower} {sh : Shape D} {next : Rule D σ sh}
    (h : EachResult P next) : EachResult P (Prefixes.lines emb resolve ps f next) := by
  unfold Prefixes.lines Prefixes.kindLines
  repeat' first
    | exact h
    | refine each_test fun _ => ?_
    | refine each_note ?_

end Counts

/-- The states that a result gives, to the next instruction or to a target. -/
def LeadsTo (σ : Succ Ty) (t : State Ty) : Prop := σ.next = some t ∨ ∃ a, (a, t) ∈ σ.jumps

/-- The state is one whose stack is `stack` without its top `n.1` items, with `n.2` items on top. -/
def Moved (stack : List Ty) (n : Nat × Nat) (t : State Ty) : Prop :=
  n.1 ≤ stack.length ∧ ∃ new, new.length = n.2 ∧ t.stack = new ++ stack.drop n.1

/-- Every state that a result gives is such a one. -/
def Moves (stack : List Ty) (n : Nat × Nat) (σ : Succ Ty) : Prop :=
  ∀ t, LeadsTo σ t → Moved stack n t

section Moves

variable {stack : List Ty} {n : Nat × Nat} {u : State Ty}

theorem moves_exits : Moves stack n Branches.exits := by
  rintro t (h | ⟨_, h⟩) <;> cases h

theorem moves_fall (h : Moved stack n u) : Moves stack n (.fallThrough u) := by
  rintro t (e | ⟨_, e⟩) <;> cases e
  exact h

theorem moves_branch {a : Nat} (h : Moved stack n u) : Moves stack n (.branchTo a u) := by
  rintro t (e | ⟨_, e⟩)
  · cases e
  · cases List.mem_singleton.1 e
    exact h

theorem moves_or {a : Nat} (h : Moved stack n u) : Moves stack n (.fallThroughOr a u) := by
  rintro t (e | ⟨_, e⟩)
  · cases e
    exact h
  · cases List.mem_singleton.1 e
    exact h

theorem moves_each {as : List Nat} (h : Moved stack n u) :
    Moves stack n (Branches.fallThroughOrEach as u) := by
  rintro t (e | ⟨_, e⟩)
  · cases e
    exact h
  · obtain ⟨_, _, e⟩ := List.mem_map.1 e
    cases e
    exact h

variable {s : State Ty} {a b c v w : Ty} {rest : List Ty}

theorem moved_push : Moved s.stack (0, 1) (s.push v) := ⟨Nat.zero_le _, [v], rfl, rfl⟩

theorem moved_none : Moved s.stack (0, 0) s := ⟨Nat.zero_le _, [], rfl, rfl⟩

theorem moved_head (h : s.stack.head? = some v) (new : List Ty) :
    Moved s.stack (1, new.length) (s.withStack (new ++ s.stack.tail)) := by
  obtain ⟨l⟩ := s
  cases l with
  | nil => cases h
  | cons x l => exact ⟨Nat.le_add_left 1 _, new, rfl, rfl⟩

theorem moved_top1 (h : top1 s.stack = some (a, rest)) (new : List Ty) :
    Moved s.stack (1, new.length) (s.withStack (new ++ rest)) := by
  obtain ⟨l⟩ := s
  cases l with
  | nil => cases h
  | cons x l => cases h; exact ⟨Nat.le_add_left 1 _, new, rfl, rfl⟩

theorem moved_top2 (h : top2 s.stack = some (a, b, rest)) (new : List Ty) :
    Moved s.stack (2, new.length) (s.withStack (new ++ rest)) := by
  obtain ⟨l⟩ := s
  match l, h with
  | _ :: _ :: l, h => cases h; exact ⟨Nat.le_add_left 2 _, new, rfl, rfl⟩

theorem moved_top3 (h : Objects.top3 s.stack = some (a, b, c, rest)) (new : List Ty) :
    Moved s.stack (3, new.length) (s.withStack (new ++ rest)) := by
  obtain ⟨l⟩ := s
  match l, h with
  | _ :: _ :: _ :: l, h => cases h; exact ⟨Nat.le_add_left 3 _, new, rfl, rfl⟩

theorem moved_popN {k : Nat} {items : List Ty} (h : popN k s.stack = some (items, rest))
    (new : List Ty) : Moved s.stack (k, new.length) (s.withStack (new ++ rest)) := by
  unfold popN at h
  split at h
  · cases h; exact ⟨by assumption, new, rfl, rfl⟩
  · cases h

theorem moved_pop {m : Calls.Callee} {q : Calls.Popped} (h : Calls.pop m s.stack = some q)
    (new : List Ty) :
    Moved s.stack (m.params.length + (if m.takesThis then 1 else 0), new.length)
      (s.withStack (new ++ q.rest)) := by
  obtain ⟨e, t, k⟩ := (Calls.pop_iff m s.stack q).2 h
  have l : q.taken.reverse.length = m.params.length + (if m.takesThis then 1 else 0) := by
    rw [List.length_reverse, Calls.Popped.taken, List.length_append, k, ← t, Nat.add_comm]
    cases q.this <;> rfl
  refine ⟨?_, new, rfl, ?_⟩
  · rw [e, List.length_append, l]
    exact Nat.le_add_right _ _
  · show new ++ q.rest = _
    rw [e, List.drop_left' l]

theorem pushed_length (rd : Reading) (b : Bool) (r : Ty) :
    (Calls.pushed rd b r).toList.length = if r = .void then 0 else 1 := by
  unfold Calls.pushed
  split <;> simp_all

end Moves

/-- **The table says what the rule for an operation does to the stack.** -/
theorem opRule_moves (x : Input) {M : Codicil.Method} (hc : M.calleeOf = x.method.calleeOf)
    (hn : M.ctorOf = x.method.ctorOf) (F : Facts) (pre : Prefixes.Prefixed) (s : State Ty)
    (pc : Nat) (op : Op) (d : OpDecisions M F pre s op) :
    EachResult (Moves s.stack (counts x s.stack op)) (opRule M F pre s pc op d) := by
  cases op
  case ldarg | ldarga | ldloc | ldloca | ldcI4 | ldcI8 | ldnull | ldstr | ldsfld | ldtoken =>
    refine each_map ?_
    repeat' first
      | exact each_done (moves_fall moved_push)
      | refine each_test fun _ => ?_
      | refine each_note ?_
      | refine each_bind fun _ _ => ?_
  case nop => exact each_map (each_note (each_done (moves_fall moved_none)))
  case dup =>
    refine each_map (each_test fun _ => each_bind fun v h => each_test fun _ => each_done
      (moves_fall ?_))
    obtain ⟨l⟩ := s
    cases l with
    | nil => cases h
    | cons y l => cases h; exact ⟨Nat.le_add_left 1 _, [v, v], rfl, rfl⟩
  case pop =>
    refine each_map (each_test fun _ => each_bind fun ⟨_, _⟩ h => ?_)
    exact each_test fun _ => each_done (moves_fall (moved_top1 h []))
  case add | sub | mul | bitAnd | bitOr | bitXor | shl | ceq =>
    refine each_map (each_bind fun ⟨_, _, _⟩ h => ?_)
    repeat' first
      | exact each_done (moves_fall (moved_top2 h [_]))
      | refine each_test fun _ => ?_
      | refine each_bind fun _ _ => ?_
  case conv =>
    refine each_map (each_bind fun ⟨_, _⟩ h => ?_)
    repeat' first
      | exact each_done (moves_fall (moved_top1 h [_]))
      | refine each_test fun _ => ?_
      | refine each_bind fun _ _ => ?_
  case br =>
    refine each_map (each_test fun _ => each_bind fun _ _ => ?_)
    repeat' first
      | exact each_done (moves_branch moved_none)
      | refine each_test fun _ => ?_
  case leave =>
    refine each_map (each_test fun _ => each_bind fun _ _ => ?_)
    repeat' first
      | exact each_done (moves_branch ⟨Nat.le_refl _, [], rfl, List.drop_length.symm⟩)
      | refine each_test fun _ => ?_
  case brfalse | brtrue =>
    refine each_map (each_test fun _ => each_bind fun ⟨_, _⟩ h => ?_)
    repeat' first
      | exact each_done (moves_or (moved_top1 h []))
      | refine each_test fun _ => ?_
      | refine each_bind fun _ _ => ?_
  case beq | bge | bgeUn | bgt | bgtUn | ble | bleUn | blt | bltUn | bneUn =>
    refine each_map (each_test fun _ => each_bind fun ⟨_, _, _⟩ h => ?_)
    repeat' first
      | exact each_done (moves_or (moved_top2 h []))
      | refine each_test fun _ => ?_
      | refine each_bind fun _ _ => ?_
  case switch =>
    refine each_map (each_test fun _ => each_bind fun ⟨_, _⟩ h => ?_)
    repeat' first
      | exact each_done (moves_each (moved_top1 h []))
      | refine each_test fun _ => ?_
      | refine each_bind fun _ _ => ?_
  case ret | throw | rethrow | endfilter | endfinally =>
    refine each_map ?_
    repeat' first
      | exact each_done moves_exits
      | refine each_test fun _ => ?_
      | refine each_note ?_
      | refine each_bind fun ⟨⟨_, _⟩, _⟩ _ => ?_
      | refine each_bind fun ⟨_, _⟩ _ => ?_
  case starg | stloc =>
    refine each_map (each_test fun _ => each_test fun _ => each_note (each_bind fun ⟨_, h⟩ _ => ?_))
    repeat' first
      | exact each_done (moves_fall (moved_head h []))
      | refine each_test fun _ => ?_
      | refine each_bind fun ⟨_, _⟩ _ => ?_
  case box =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, _⟩ _ => each_test fun _ => each_test fun _ => each_bind fun ⟨_, h⟩ _ => ?_)
    exact each_test fun _ => each_done (moves_fall (moved_head h [_]))
  case initobj =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, _⟩ _ => each_test fun _ => each_test fun _ => each_bind fun ⟨_, h⟩ _ =>
      each_bind fun ⟨_, _⟩ _ => ?_)
    exact each_test fun _ => each_note (each_note (each_done (moves_fall (moved_head h []))))
  case isinst =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ =>
      each_bind fun _ _ => each_test fun _ => each_bind fun ⟨_, _⟩ h => ?_)
    exact each_done (moves_fall (moved_top1 h [_]))
  case newarr =>
    refine each_map (each_test fun _ => each_bind fun _ _ => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, _⟩ h => ?_)
    exact each_test fun _ => each_done (moves_fall (moved_top1 h [_]))
  case ldflda =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, _⟩ _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_test fun _ => each_test fun _ => each_bind fun ⟨_, h⟩ _ => ?_)
    exact each_test fun _ => each_test fun _ =>
      each_note (each_done (moves_fall (moved_head h [_])))
  case ldobj =>
    refine each_map (each_test fun _ => each_test fun _ => each_bind fun ⟨_, _⟩ _ =>
      each_test fun _ => each_bind fun ⟨_, h⟩ _ => each_bind fun ⟨_, _⟩ _ => ?_)
    exact each_test fun _ => each_note (each_note (each_done (moves_fall (moved_head h [_]))))
  case ldind =>
    refine each_map (each_bind fun ⟨_, h⟩ _ => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, _⟩ _ => ?_)
    exact each_test fun _ => each_test fun _ =>
      each_note (each_done (moves_fall (moved_head h [_])))
  case stfld =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_bind fun ⟨_, _⟩ _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_test fun _ => each_bind fun ⟨⟨_, _, _⟩, h⟩ _ => ?_)
    repeat' first
      | exact each_done (moves_fall (moved_top2 h []))
      | refine each_test fun _ => ?_
      | refine each_note ?_
  case stind =>
    refine each_map (each_bind fun ⟨⟨_, _, _⟩, h⟩ _ => ?_)
    repeat' first
      | exact each_done (moves_fall (moved_top2 h []))
      | refine each_test fun _ => ?_
      | refine each_note ?_
      | refine each_bind fun ⟨_, _⟩ _ => ?_
  case stelem =>
    refine each_map (each_bind fun ⟨⟨_, _, _, _⟩, h⟩ _ => ?_)
    repeat' first
      | exact each_done (moves_fall (moved_top3 h []))
      | refine each_test fun _ => ?_
  case newobj tok =>
    refine each_map (each_test fun _ => each_bind fun ⟨c, h⟩ _ => ?_)
    have e : counts x s.stack (.newobj tok) = ((Newobj.parameters M.program c).length, 1) := by
      have h' : x.method.ctorOf tok = some c := hn ▸ h
      simp only [counts, h', Newobj.parameters]
      split <;> rfl
    rw [e]
    refine each_test fun _ => each_test fun _ => each_test fun _ => each_note
      (each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
        each_test fun _ => each_bind fun ⟨⟨_, _⟩, k⟩ _ => ?_)
    repeat' first
      | exact each_done (moves_fall (moved_popN k [_]))
      | refine each_test fun _ => ?_
  case call tok =>
    refine each_map (each_test fun _ => each_test fun _ => each_note (each_note
      (each_bind fun ⟨m, h⟩ _ => ?_)))
    have h' : x.method.calleeOf tok = some m := hc ▸ h
    simp only [counts, h', ← pushed_length M.reading pre.readonly m.ret]
    refine each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_test fun _ => each_test fun _ => each_bind fun ⟨_, k⟩ _ => ?_
    repeat' first
      | exact each_done (moves_fall (moved_pop k _))
      | refine each_test fun _ => ?_
  case callvirt tok =>
    refine each_map (each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_note (each_note (each_bind fun ⟨m, h⟩ _ => ?_)))
    have h' : x.method.calleeOf tok = some m := hc ▸ h
    simp only [counts, h', ← pushed_length M.reading pre.readonly m.ret]
    refine each_test fun _ => each_test fun _ => each_test fun _ => each_test fun _ =>
      each_test fun _ => each_test fun _ => each_note (each_note (each_test fun _ =>
      each_bind fun ⟨_, k⟩ _ => ?_))
    repeat' first
      | exact each_done (moves_fall (moved_pop k _))
      | refine each_test fun _ => ?_

/-- **The table `counts` says what each rule does to the stack**, for every family. Each state that the
rule of an instruction gives, to the next instruction or to a target, has the stack before the
instruction without its top items, as many as the first number, and with as many items on top as the
second number. The rule may read any method that finds the same methods and constructors for a token as
the one given. -/
theorem counts_right (x : Input) {M : Codicil.Method} (hc : M.calleeOf = x.method.calleeOf)
    (hn : M.ctorOf = x.method.ctorOf) {F : Facts} {pc : Nat} {i : Instr} {s : State Ty}
    {d : Decisions M F i s} {σ : Succ Ty} (h : step M F pc i s d = .ok σ) {t : State Ty}
    (ht : σ.next = some t ∨ ∃ a, (a, t) ∈ σ.jumps) :
    (counts x s.stack i.op).1 ≤ s.stack.length ∧
      ∃ new, new.length = (counts x s.stack i.op).2 ∧
        t.stack = new ++ s.stack.drop (counts x s.stack i.op).1 :=
  each_lines (opRule_moves x hc hn F _ s pc i.op d) σ (step_ok_iff.2 h) t ht

/-! ## What a flow and a refusal of the rule are -/

section Rule

variable {x : Input} {pc : Nat} {dc : Decoded} {f : Frame Ty Tracked}

/-- A flow is that of `step`, at any value of the decisions, with the component after the
instruction. -/
theorem rule_ok {fl : Flow Ty Tracked} (h : rule x pc dc f = .ok fl) :
    ∃ i σ, x.instrs pc = some i ∧
      (∀ d, step (methodOf x) (facts x pc i f) pc i f.state d = .ok σ) ∧
      fl = flowOf σ (Marks.afterInstruction (seen x pc i f.state.stack) f.more) := by
  unfold rule at h
  split at h
  · cases h
  · rename_i i hi
    split at h
    · cases h
    · cases h
    · rename_i σ hs
      cases h
      exact ⟨i, σ, hi, fun d => stepWith_found hs d, rfl⟩

/-- A refusal is that of `step`, at any value of the decisions, with the same clauses. -/
theorem rule_failed {cs : List Clause} (h : rule x pc dc f = .error (.failed cs)) :
    ∃ i, x.instrs pc = some i ∧
      ∀ d, step (methodOf x) (facts x pc i f) pc i f.state d = .fail cs := by
  unfold rule at h
  split at h
  · cases h
  · rename_i i hi
    split at h
    · cases h
    · rename_i hs
      cases h
      exact ⟨i, hi, fun d => stepWith_found hs d⟩
    · cases h

/-- A judgment that is given back is one that the procedure does not settle at the fuel given. -/
theorem rule_undecided {j : Fact} (h : rule x pc dc f = .error (.undecided j)) :
    Types.Decide.decide (methodOf x).program (methodOf x).reading x.fuel j = .undecided := by
  unfold rule at h
  split at h
  · cases h
  · split at h
    · rename_i hs
      cases h
      exact stepWith_undecided hs
    · cases h
    · cases h

end Rule

/-! ## One mark for each item of the stack -/

/-- What a tree gives, as the scheme takes it, is its result. -/
theorem ofResult_ok {α : Type} {r : Result Flow.Clause α} {a : α}
    (h : (Whole.ofResult r : Except (Whole.Refusal Why) α) = .ok a) : r = .ok a := by
  cases r <;> cases h
  rfl

/-- The entry of the method arrives in step. -/
theorem entry_in_step {x : Input} {as : List (Nat × Frame Ty Tracked)}
    (h : (Whole.steps (setting x)).entry = .ok as) : ∀ a ∈ as, InStep a.2 := by
  refine (?_ : EachResult (fun as => ∀ a ∈ as, InStep a.2)
    (Flow.method (given x) (Marks.carry x.declared))) as ((Rule.run_ok_iff _ _).2 (ofResult_ok h))
  unfold Flow.method
  repeat' first
    | refine each_test fun _ => ?_
    | refine each_done ?_
  intro a ha
  cases List.mem_singleton.1 ha
  rfl

/-- After an instruction that its rule accepts, every state that the rule gives has as many items as
the component after the instruction has marks. -/
theorem flow_in_step {x : Input} {pc : Nat} {dc : Decoded} {f : Frame Ty Tracked}
    {fl : Flow Ty Tracked} (h : rule x pc dc f = .ok fl) (hf : InStep f) {g : Frame Ty Tracked}
    (hg : fl.next = some g ∨ ∃ a, (a, g) ∈ fl.jumps) : InStep g := by
  obtain ⟨i, σ, hi, hs, rfl⟩ := rule_ok h
  have key : ∀ t : State Ty, (σ.next = some t ∨ ∃ a, (a, t) ∈ σ.jumps) →
      InStep ⟨t, Marks.afterInstruction (seen x pc i f.state.stack) f.more⟩ := by
    intro t ht
    have d : Decisions (methodOf x) (facts x pc i f) i f.state := by
      unfold rule at h
      rw [hi] at h
      cases e : decisions x.fuel (methodOf x) (facts x pc i f) i f.state with
      | found d => exact d
      | undecided j => simp [stepWith, e, Attempt.map] at h
    obtain ⟨_, new, hn, e⟩ := counts_right x (M := methodOf x) rfl rfl (hs d) ht
    have hf : f.more.stack.length = f.state.stack.length := hf
    show (Marks.afterInstruction _ _).stack.length = t.stack.length
    simp [Marks.afterInstruction, Marks.leftMarks_length, e, hn, hf, seen]
  rcases hg with hg | ⟨a, hg⟩
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hg
    exact key t (.inl ht)
  · obtain ⟨p, hp, e⟩ := List.mem_map.1 hg
    cases e
    exact key p.2 (.inr ⟨p.1, hp⟩)

/-- From a frame that is in step, every arrival of an instruction is in step: those of the flow of its
rule, and those at filters and handlers. -/
theorem after_in_step {x : Input} {pc : Nat} {f : Frame Ty Tracked}
    {as : List (Nat × Frame Ty Tracked)} (h : (Whole.steps (setting x)).after pc f = .ok as)
    (hf : InStep f) : ∀ a ∈ as, InStep a.2 := by
  unfold Whole.steps at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · rename_i dc _
      split at h
      · cases h
      · rename_i fl hr
        have hr : rule x pc dc f = .ok fl := hr
        refine (?_ : EachResult (fun as => ∀ a ∈ as, InStep a.2)
          (Flow.instruction (given x) (Marks.carry x.declared) x.method.program pc dc f fl)) as
          ((Rule.run_ok_iff _ _).2 (ofResult_ok h))
        refine each_test fun _ => each_test fun _ => each_test fun _ => each_note (each_note
          (each_note (each_done fun a ha => ?_)))
        rcases (Flow.mem_arrivalsFrom ..).1 ha with ⟨g, hg, rfl⟩ | hj | ⟨_, e, _, _, s, hs, rfl⟩ |
          ⟨_, e, _, _, _, rfl⟩ | ⟨_, j, _, e, _, _, _, _, rfl⟩
        · exact flow_in_step hr hf (.inl hg)
        · exact flow_in_step hr hf (.inr ⟨a.1, hj⟩)
        · unfold Flow.EntryStack at hs
          unfold Flow.entryEntered
          split at hs
          · obtain ⟨_, u, _, _, rfl⟩ := hs
            simp [*, InStep, Flow.enter, Frame.withStack, State.withStack, Marks.carry,
              Marks.intoHandler, Marks.entryMarks]
          all_goals
            subst hs
            simp [*, InStep, Flow.enter, Frame.withStack, State.withStack, Marks.carry,
              Marks.intoHandler, Marks.entryMarks]
        · rfl
        · rfl
  · cases h

/-- The merge of two stacks, computed, has the depth of the second. -/
theorem stackMerge_depth {p : Program} (h : Height p) (test : Ty → Ty → Bool) {ss ts us : StackState}
    (m : stackMerge h test ss ts = some us) : us.length = ts.length := by
  induction ss generalizing ts us with
  | nil => cases ts <;> cases m; rfl
  | cons s ss ih =>
    cases ts with
    | nil => cases m
    | cons t ts =>
      cases e : merge h test s t <;> cases g : stackMerge h test ss ts <;>
        simp [stackMerge, e, g] at m
      subst m
      simp [ih g]

/-- Where the frame that arrives and the frame kept are in step, so is the frame that is kept then. -/
theorem arrive_in_step {x : Input} {t : Nat} {f r : Frame Ty Tracked}
    {o : Option (Frame Ty Tracked)} (h : (Whole.steps (setting x)).arrive t f o = .ok r)
    (hf : InStep f) (ho : ∀ k ∈ o, InStep k) : InStep r := by
  obtain ⟨_, _, h3, _, us, hs, m, hm, rfl⟩ := (Rule.run_ok_iff _ _).2 (ofResult_ok h)
  show m.stack.length = us.length
  cases o with
  | none =>
    cases hs
    cases hm
    exact hf
  | some k =>
    have hk : k.more.stack.length = k.state.stack.length := ho k rfl
    have hf : f.more.stack.length = f.state.stack.length := hf
    have hd : k.state.stack.length = f.state.stack.length := h3 k rfl
    cases hm
    rw [stackMerge_depth _ _ hs, ← hf]
    exact Marks.meetStacks_length _ _ (by rw [hk, hf, hd])

/-- What holds of every arrival of the entry, of every arrival from a frame of which it holds, and of
the frame that an arrival leaves kept, holds of every frame that following keeps. -/
theorem runs_keep {Fr E : Type} [DecidableEq Fr] {S : Steps Fr E} {P : Fr → Prop}
    (entry : ∀ as, S.entry = .ok as → ∀ a ∈ as, P a.2)
    (after : ∀ pc f as, S.after pc f = .ok as → P f → ∀ a ∈ as, P a.2)
    (arrive : ∀ t f o r, S.arrive t f o = .ok r → P f → (∀ k ∈ o, P k) → P r)
    {k : Kept Fr} (h : Runs S (.kept k)) : ∀ pc f, k.frame pc = some f → P f := by
  let Q (w : Work Fr) : Prop := ∀ pc f, w.kept.frame pc = some f → P f
  have one : ∀ {o as w w'}, landAll S o w as = .ok w' → (∀ a ∈ as, P a.2) → Q w → Q w' := by
    intro o as
    induction as with
    | nil => intro w w' h _ hw; cases h; exact hw
    | cons a as ih =>
      intro w w' h ha hw
      unfold landAll at h
      split at h
      · cases h
      · rename_i w₁ h₁
        refine ih h (fun b hb => ha b (List.mem_cons_of_mem _ hb)) ?_
        obtain ⟨r, hr, ⟨_, rfl⟩ | ⟨e, _⟩⟩ := land_ok h₁
        · exact hw
        · intro pc f hf
          rw [e, Kept.frame_set] at hf
          split at hf
          · cases hf
            exact arrive _ _ _ _ hr (ha a List.mem_cons_self) fun k hk => hw _ _ hk
          · exact hw pc f hf
  cases h with
  | done hs r _ =>
    refine reaches_keeps (P := Q) (fun w w' pc hw hv => ?_) r ?_
    · unfold visit at hv
      split at hv
      · cases hv; exact hw
      · rename_i f hf
        split at hv
        · cases hv
        · rename_i as ha
          exact one hv (after pc f as ha (hw _ _ hf)) hw
    · unfold start at hs
      split at hs
      · cases hs
      · rename_i as he
        exact one hs (entry as he) fun _ _ hf => nomatch hf

/-- **In whatever following keeps, every frame has one mark for each item of its stack.** -/
theorem kept_in_step {x : Input} {k : Kept (Frame Ty Tracked)}
    (h : Runs (Whole.steps (setting x)) (.kept k)) : ∀ pc f, k.frame pc = some f → InStep f :=
  runs_keep (fun _ => entry_in_step) (fun _ _ _ => after_in_step) (fun _ _ _ _ => arrive_in_step) h

/-! ## Following and the certificate -/

/-- The arrivals of a method of real instructions settle, where every type that a class or delegate is
declared to extend has the kind of an object reference and the test for verifier-assignable-to is
right. Nothing is asked of the component. -/
theorem settles {x : Input} (hb : Whole.ObjectBases x.method.program)
    (ht : Whole.TestRight (setting x)) : Settles (Whole.steps (setting x)) :=
  Whole.steps_settle (setting x) hb ht (Marks.carry_settles x.declared)

/-- Then what following keeps, in whatever order the addresses are visited, is a certificate, where
no operand names an address below 0. -/
theorem followed_certified {x : Input} (hb : Whole.ObjectBases x.method.program)
    (ht : Whole.TestRight (setting x)) (h0 : belowZero x = []) {k : Kept (Frame Ty Tracked)}
    (h : Whole.Followed (setting x) k) : Certified x k :=
  ⟨h0, Whole.followed_certified (settles hb ht) h, kept_in_step h.2⟩

/-- No method is both. -/
theorem not_accepted_and_rejected (x : Input) : ¬ (Accepted x ∧ Rejected x) := by
  rintro ⟨⟨h0, hl, _, hn⟩, h | h | ⟨st, h, _⟩⟩
  · exact h h0
  · exact h hl
  · exact hn st h

/-! ## What the answers of the solver mean -/

section Solve

variable {x : Input} {fuel : Nat}

/-- An answer beside the list of addresses is that of `Whole.solve`, and no operand names an address
below 0. -/
theorem solve_ok {a : Whole.Solved Tracked Why} (h : solve x fuel = .ok a) :
    belowZero x = [] ∧ Whole.solve (setting x) fuel = a := by
  unfold solve at h
  split at h
  · exact ⟨by assumption, Except.ok.inj h⟩
  · cases h

/-- A method with an operand that names an address below 0 is rejected. -/
theorem solve_below {as : List Nat} (h : solve x fuel = .error as) : Rejected x := by
  unfold solve at h
  split at h
  · cases h
  · exact .inl (by assumption)

/-- So is one with an instruction that breaks a condition that reads no frame. -/
theorem solve_lexical {faults : List Whole.LexicalFault}
    (h : solve x fuel = .ok (.lexical faults)) : Rejected x := by
  refine .inr (.inl fun hl => ?_)
  have h' := (solve_ok h).2
  have none : Whole.lexicalFaults (setting x).given = [] := (Whole.lexical_iff_faults _).1 hl
  unfold Whole.solve at h'
  rw [none] at h'
  cases h'

/-- And one at which the solver is stopped, unless it is stopped for a judgment that is not settled. -/
theorem solve_stopped {st : Stop (Frame Ty Tracked) (Whole.Refusal Why)}
    (h : solve x fuel = .ok (.checked (.stopped st))) (hu : unsettled st = false) : Rejected x := by
  have h' := (solve_ok h).2
  unfold Whole.solve at h'
  split at h'
  · have hs := Whole.solve_of_solveChecked (Whole.Solved.checked.inj h')
    exact .inr (.inr ⟨st, ⟨_, .refl _,
      runs_of_inOrder ((solve_iff_runs _ (.stopped st)).1 ⟨fuel, hs⟩)⟩, hu⟩)
  · cases h'

/-- What the solver keeps, when it ends with the checker, is a certificate. No condition. -/
theorem solve_certified {k : Kept (Frame Ty Tracked)}
    (h : solve x fuel = .ok (.checked (.kept k))) : Certified x k := by
  obtain ⟨h0, h'⟩ := solve_ok h
  refine ⟨h0, Whole.solve_certified h', kept_in_step (x := x) ?_⟩
  unfold Whole.solve at h'
  split at h'
  · have hs := Whole.Solved.checked.inj h'
    unfold solveChecked at hs
    split at hs
    · rename_i k' e
      split at hs
      · cases hs
        exact runs_of_inOrder ((solve_iff_runs _ (.kept k)).1 ⟨fuel, e⟩)
      · cases hs
    · cases hs
    · cases hs
  · cases h'

end Solve

end Codicil.Method.Joined
