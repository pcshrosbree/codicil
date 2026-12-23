import Codicil.Instr
import Codicil.Types.Decide

/-!
# Finding the decisions that the rule for an instruction takes

The rule for an instruction (`Codicil/Instr.lean`) takes the decisions of the relations on types
as an input. This module tries to find them, with the procedure of `Codicil/Types/Decide.lean`,
and then runs the checker:

* `decisions` tries to build the value that `rule` and `step` take;
* `stepWith` gives the result of `step`, or the first judgment that the procedure did not settle.

The caller gives the fuel, as for `Types.Decide.decide`.

**`undecided` is not "no".** The judgment may hold and may not. A caller must not treat it as a
refusal: it says nothing about whether the instruction is accepted. More fuel may turn it into an
answer; for some judgments no fuel does. The procedure is not complete for every program:
`Codicil/Types/Decide.lean` says where it is not, and under what conditions it is.

A result that `stepWith` gives is the result of `step`, whatever value of the decisions `step` is
given (`stepWith_found`), so nothing about the search is part of what an accepted or a rejected
instruction rests on. A judgment that it gives back is one that the procedure answers `undecided` at
that fuel (`stepWith_undecided`).

`decisions` asks in order for the judgments that the type of the decisions names. It stops at the first
one that the procedure does not settle, and gives that one back. So there is a result only where every
judgment that the type names is settled, whether or not the outcome of the instruction depends on it, and
`stepWith` can be undecided on an instruction that `step` rejects for another reason. A judgment that the
type names under a condition, such as one for `tail.`, is asked for only where the condition holds.
-/

namespace Codicil

open Types (Program Reading Ty Fact Holds VerifierIn)

/-! ## An attempt -/

/-- What an attempt gives: a value, or a judgment that was not settled. -/
inductive Attempt (α : Type) where
  | found (value : α)
  /-- The procedure did not settle the judgment. It may hold and it may not. -/
  | undecided (judgment : Fact)
  deriving DecidableEq

/-- Go on with the value, if there is one. -/
def Attempt.bind {α β : Type} : Attempt α → (α → Attempt β) → Attempt β
  | .found a, next => next a
  | .undecided f, _ => .undecided f

/-- Change the value, if there is one. -/
def Attempt.map {α β : Type} (g : α → β) : Attempt α → Attempt β
  | .found a => .found (g a)
  | .undecided f => .undecided f

/-! ## The attempts for the parts of the decisions -/

section
variable (p : Program) (rd : Reading) (fuel : Nat)

/-- Decide one judgment. -/
def attempt (f : Fact) : Attempt (Decidable (Holds p rd f)) :=
  match e : Types.Decide.decide p rd fuel f with
  | .holds => .found (isTrue (Types.Decide.decide_holds e))
  | .doesNotHold => .found (isFalse (Types.Decide.decide_doesNotHold e))
  | .undecided => .undecided f

/-- A value for what a lookup finds, from an attempt for what it finds. Where it finds nothing there is
nothing to ask. -/
def attemptOn {α : Type} {P : α → Type} (try' : ∀ x, Attempt (P x)) :
    (o : Option α) → Attempt (∀ x : {x // x ∈ o}, P x.val)
  | none => .found fun x => nomatch x.property
  | some x => (try' x).map fun d ⟨_, h⟩ => Option.some.inj h ▸ d

/-- A value under a condition. The attempt takes a proof of the condition, so it is made only where the
condition holds. -/
def attemptIf {c : Prop} [Decidable c] {α : Type} (a : c → Attempt α) : Attempt (c → α) :=
  if h : c then (a h).map fun d _ => d else .found fun k => absurd k h

/-- Decide one relation for the types that two lookups find. -/
def attemptDecides (judge : Ty → Ty → Fact) (src dst : Option Ty) :
    Attempt (Objects.Decides p rd judge src dst) :=
  attemptOn (P := fun x => ∀ y : {y // y ∈ dst}, Decidable (Holds p rd (judge x y.val)))
    (fun x => attemptOn (P := fun y => Decidable (Holds p rd (judge x y)))
      (fun y => attempt p rd fuel (judge x y)) dst) src

/-- Decide one relation for each two items in the same place of two lists. -/
def attemptEach (judge : Ty → Ty → Fact) :
    (xs ys : List Ty) → Attempt (Newobj.EachDecision (fun x y => Holds p rd (judge x y)) xs ys)
  | [], _ => .found ()
  | _ :: _, [] => .found ()
  | x :: xs, y :: ys =>
    (attempt p rd fuel (judge x y)).bind fun d => (attemptEach judge xs ys).map fun ds => (d, ds)

/-- The decisions for a constructor, the instructions before it and a stack. The comparison of signatures is asked
for wherever the instructions before load a function, although the rule reads it for a delegate's constructor
only: the type of the decisions names it for any constructor. -/
def attemptCtor (c : Objects.Ctor) (seq : Newobj.Sequence) (invoke : Newobj.Signature)
    (stack : List Ty) : Attempt (Newobj.Decisions p rd c seq invoke stack) :=
  (attemptEach p rd fuel (Objects.verifies rd) (Newobj.taken p c stack)
    (Newobj.compared p (Newobj.delegateType c.owner) c.params)).bind fun arguments =>
  (attemptDecides p rd fuel (Objects.verifies rd) (Newobj.taken p c stack).head?
    (seq.function.bind Newobj.Function.this)).bind fun target =>
  (attemptOn (P := fun f => Newobj.SignatureDecision p rd f.signature invoke) (fun f =>
    (attemptEach p rd fuel .assign f.signature.params invoke.params).bind fun ds =>
    (attempt p rd fuel (.assign invoke.result f.signature.result)).map fun d => (ds, d))
    seq.function).map fun signature =>
  ⟨arguments, target, signature⟩

/-- The decisions that the lines shared by `call` and `callvirt` need, for the method found. -/
def attemptCall (pre : Prefixes.Prefixed) (m : Calls.Callee) (returns : Ty) (stack : List Ty) :
    Attempt (Calls.Decisions p rd pre m returns stack) :=
  (attemptIf fun _ => attempt p rd fuel (.assign m.ret returns)).bind fun result =>
  (attemptIf fun _ => attemptDecides p rd fuel (Objects.verifies rd)
    ((Calls.receiver m stack).map Calls.seen) (Calls.thisSig m)).bind fun this =>
  (attemptEach p rd fuel (Objects.verifies rd) (Calls.taken m stack) m.params).map fun arguments =>
  ⟨result, this, arguments⟩

/-- The decisions that `callvirt` needs, for the method found. -/
def attemptCallvirt (nullable : Ty → Option Ty) (pre : Prefixes.Prefixed) (m : Calls.Callee)
    (returns : Ty) (stack : List Ty) :
    Attempt (Callvirt.Decided p rd nullable pre m returns stack) :=
  (attemptCall p rd fuel pre m returns stack).bind fun shared =>
  (attemptOn (P := fun t => ∀ u : {u // u ∈ Callvirt.comparedWith m}, Objects.boxable t = true →
      Decidable (VerifierIn p rd (Callvirt.compared nullable m.owner t) u.val))
    (fun t => attemptOn (P := fun u => Objects.boxable t = true →
        Decidable (VerifierIn p rd (Callvirt.compared nullable m.owner t) u))
      (fun u => attemptIf fun _ =>
        attempt p rd fuel (Objects.verifies rd (Callvirt.compared nullable m.owner t) u))
      (Callvirt.comparedWith m)) pre.thisType).map fun subclass =>
  ⟨shared, subclass⟩

end

/-! ## The attempt for an instruction -/

section
variable (fuel : Nat) (M : Method) (F : Facts)

/-- The decisions that the rule for an operation needs. -/
def opDecisions (pre : Prefixes.Prefixed) (s : State Ty) :
    (op : Op) → Attempt (OpDecisions M F pre s op)
  | .starg num => attemptDecides M.program M.reading fuel (Objects.verifies M.reading)
      s.stack.head? M.args[num]?
  | .stloc indx => attemptDecides M.program M.reading fuel (Objects.verifies M.reading)
      s.stack.head? M.locals[indx]?
  | .ret => attemptDecides M.program M.reading fuel (Objects.verifies M.reading)
      (Ret.valueReturned M.returns s.stack) (some M.returns)
  | .box tok => attemptDecides M.program M.reading fuel (Objects.verifies M.reading)
      s.stack.head? (M.typeOf tok)
  | .initobj tok => attemptDecides M.program M.reading fuel .assign (M.typeOf tok)
      (s.stack.head?.bind Objects.points)
  | .ldflda tok =>
    (attemptDecides M.program M.reading fuel .sig (s.stack.head?.map Objects.holder)
      ((M.fieldOf tok).map Objects.Field.owner)).bind fun c =>
    (attemptDecides M.program M.reading fuel (Objects.verifies M.reading)
      (s.stack.head?.map Objects.holder) ((M.fieldOf tok).map Objects.Field.owner)).map fun d =>
    (c, d)
  | .stfld tok =>
    (attemptDecides M.program M.reading fuel .sig (s.stack[1]?.map Objects.holder)
      ((M.fieldOf tok).map Objects.Field.owner)).bind fun c =>
    (attemptDecides M.program M.reading fuel (Objects.verifies M.reading)
      (s.stack[1]?.map Objects.holder) ((M.fieldOf tok).map Objects.Field.owner)).bind fun d =>
    (attemptDecides M.program M.reading fuel (Objects.verifies M.reading) s.stack[0]?
      ((M.fieldOf tok).map Objects.Field.type)).map fun e =>
    (c, d, e)
  | .ldobj tok => attemptDecides M.program M.reading fuel .assign
      (s.stack.head?.bind Objects.points) (M.typeOf tok)
  | .ldind form => attemptDecides M.program M.reading fuel .assign
      (s.stack.head?.bind Objects.points) form.type
  | .stind form =>
    (attemptDecides M.program M.reading fuel (Objects.verifies M.reading) s.stack[0]?
      (s.stack[1]?.bind Objects.points)).bind fun d =>
    (attemptDecides M.program M.reading fuel .assign (some form.type)
      (s.stack[1]?.bind Objects.points)).map fun e =>
    (d, e)
  | .newobj tok => attemptOn (P := fun c =>
        Newobj.Decisions M.program M.reading c F.sequence (M.invokeOf tok) s.stack)
      (fun c => attemptCtor M.program M.reading fuel c F.sequence (M.invokeOf tok) s.stack)
      (M.ctorOf tok)
  | .stelem => attemptDecides M.program M.reading fuel .elem s.stack[0]?
      (s.stack[2]?.bind Stelem.vectorElement)
  | .call tok => attemptOn (P := fun m =>
        Calls.Decisions M.program M.reading pre m M.returns s.stack)
      (fun m => attemptCall M.program M.reading fuel pre m M.returns s.stack) (M.calleeOf tok)
  | .callvirt tok => attemptOn (P := fun m =>
        Callvirt.Decided M.program M.reading M.nullable pre m M.returns s.stack)
      (fun m => attemptCallvirt M.program M.reading fuel M.nullable pre m M.returns s.stack)
      (M.calleeOf tok)
  -- The other operations need nothing decided.
  | .ldarg _ | .ldarga _ | .ldloc _ | .ldloca _ | .ldcI4 _ | .ldcI8 _ | .ldnull | .ldstr _
  | .dup | .pop | .nop
  | .add | .sub | .mul | .bitAnd | .bitOr | .bitXor | .shl | .ceq | .conv _
  | .br _ _ | .brfalse _ _ | .brtrue _ _ | .beq _ _ | .bge _ _ | .bgeUn _ _ | .bgt _ _
  | .bgtUn _ _ | .ble _ _ | .bleUn _ _ | .blt _ _ | .bltUn _ _ | .bneUn _ _ | .switch _
  | .leave _ _ | .throw | .rethrow | .endfilter | .endfinally
  | .isinst _ | .ldsfld _ | .newarr _ | .ldtoken _ => .found ()

/-- The decisions that the rule for an instruction with its prefixes needs, or the first judgment that is
not settled. -/
def decisions (i : Instr) (s : State Ty) : Attempt (Decisions M F i s) :=
  opDecisions fuel M F (Prefixes.record M.typeOf i.prefixes) s i.op

/-- The checker, with the decisions found by the procedure: the result of `step`, or a judgment that the
procedure did not settle. The second is not a refusal of the instruction. -/
def stepWith (pc : Nat) (i : Instr) (s : State Ty) : Attempt (Result Clause (Succ Ty)) :=
  (decisions fuel M F i s).map (step M F pc i s)

end

/-! ## What the answers mean -/

section
variable {fuel : Nat} {M : Method} {F : Facts} {pc : Nat} {i : Instr} {s : State Ty}

/-- **A result is that of `step`.** Where `stepWith` gives a result, `step` gives it at every value of
the decisions. -/
theorem stepWith_found {r : Result Clause (Succ Ty)}
    (h : stepWith fuel M F pc i s = .found r) (d : Decisions M F i s) : step M F pc i s d = r := by
  unfold stepWith at h
  cases e : decisions fuel M F i s with
  | found d' =>
    rw [e] at h
    cases h
    exact step_independent d d'
  | undecided f =>
    rw [e] at h
    cases h

/-- So a result of `stepWith` does not change with the fuel. -/
theorem stepWith_fuel {fuel' : Nat} {r r' : Result Clause (Succ Ty)}
    (h : stepWith fuel M F pc i s = .found r) (h' : stepWith fuel' M F pc i s = .found r') :
    r = r' := by
  unfold stepWith at h'
  cases e : decisions fuel' M F i s with
  | found d =>
    rw [e] at h'
    cases h'
    exact (stepWith_found h d).symm
  | undecided f =>
    rw [e] at h'
    cases h'

end

/-- Every judgment that the attempt can give back is one that the procedure does not settle. -/
def Attempt.Honest (p : Program) (rd : Reading) (fuel : Nat) {α : Type} (a : Attempt α) : Prop :=
  ∀ f, a = .undecided f → Types.Decide.decide p rd fuel f = .undecided

section
variable {p : Program} {rd : Reading} {fuel : Nat}

theorem honest_found {α : Type} (x : α) : (Attempt.found x).Honest p rd fuel :=
  fun _ h => nomatch h

theorem honest_bind {α β : Type} {a : Attempt α} {next : α → Attempt β}
    (h : a.Honest p rd fuel) (k : ∀ x, (next x).Honest p rd fuel) :
    (a.bind next).Honest p rd fuel := by
  cases a with
  | found x => exact k x
  | undecided f =>
    intro g e
    cases e
    exact h f rfl

theorem honest_map {α β : Type} {a : Attempt α} {g : α → β} (h : a.Honest p rd fuel) :
    (a.map g).Honest p rd fuel := by
  cases a with
  | found x => exact honest_found _
  | undecided f =>
    intro g e
    cases e
    exact h f rfl

theorem honest_attempt (f : Fact) : (attempt p rd fuel f).Honest p rd fuel := by
  intro g e
  unfold attempt at e
  split at e
  · cases e
  · cases e
  · cases e; assumption

theorem honest_on {α : Type} {P : α → Type} {try' : ∀ x, Attempt (P x)}
    (h : ∀ x, (try' x).Honest p rd fuel) (o : Option α) :
    (attemptOn try' o).Honest p rd fuel := by
  cases o with
  | none => exact honest_found _
  | some x => exact honest_map (h x)

theorem honest_if {c : Prop} [Decidable c] {α : Type} {a : c → Attempt α}
    (h : ∀ k, (a k).Honest p rd fuel) : (attemptIf a).Honest p rd fuel := by
  unfold attemptIf
  split
  · exact honest_map (h _)
  · exact honest_found _

theorem honest_decides (judge : Ty → Ty → Fact) (src dst : Option Ty) :
    (attemptDecides p rd fuel judge src dst).Honest p rd fuel :=
  honest_on (fun _ => honest_on (fun _ => honest_attempt _) _) _

theorem honest_each (judge : Ty → Ty → Fact) (xs ys : List Ty) :
    (attemptEach p rd fuel judge xs ys).Honest p rd fuel := by
  induction xs generalizing ys with
  | nil => exact honest_found _
  | cons x xs ih =>
    cases ys with
    | nil => exact honest_found _
    | cons y ys => exact honest_bind (honest_attempt _) fun _ => honest_map (ih ys)

theorem honest_ctor (c : Objects.Ctor) (seq : Newobj.Sequence) (invoke : Newobj.Signature)
    (stack : List Ty) : (attemptCtor p rd fuel c seq invoke stack).Honest p rd fuel :=
  honest_bind (honest_each _ _ _) fun _ => honest_bind (honest_decides _ _ _) fun _ =>
    honest_map (honest_on (fun _ => honest_bind (honest_each _ _ _) fun _ =>
      honest_map (honest_attempt _)) _)

theorem honest_call (pre : Prefixes.Prefixed) (m : Calls.Callee) (returns : Ty) (stack : List Ty) :
    (attemptCall p rd fuel pre m returns stack).Honest p rd fuel :=
  honest_bind (honest_if fun _ => honest_attempt _) fun _ =>
    honest_bind (honest_if fun _ => honest_decides _ _ _) fun _ => honest_map (honest_each _ _ _)

theorem honest_callvirt (nullable : Ty → Option Ty) (pre : Prefixes.Prefixed) (m : Calls.Callee)
    (returns : Ty) (stack : List Ty) :
    (attemptCallvirt p rd fuel nullable pre m returns stack).Honest p rd fuel :=
  honest_bind (honest_call _ _ _ _) fun _ =>
    honest_map (honest_on (fun t => honest_on (fun u => honest_if fun _ =>
      honest_attempt (Objects.verifies rd (Callvirt.compared nullable m.owner t) u)) _) _)

end

theorem honest_op (fuel : Nat) (M : Method) (F : Facts) (pre : Prefixes.Prefixed) (s : State Ty)
    (op : Op) : (opDecisions fuel M F pre s op).Honest M.program M.reading fuel := by
  cases op
  case starg | stloc | ret | box | initobj | ldobj | ldind | stelem => exact honest_decides _ _ _
  case ldflda | stind => exact honest_bind (honest_decides _ _ _) fun _ => honest_map (honest_decides _ _ _)
  case stfld =>
    exact honest_bind (honest_decides _ _ _) fun _ =>
      honest_bind (honest_decides _ _ _) fun _ => honest_map (honest_decides _ _ _)
  case newobj => exact honest_on (fun c => honest_ctor c F.sequence _ s.stack) _
  case call => exact honest_on (fun m => honest_call pre m M.returns s.stack) _
  case callvirt => exact honest_on (fun m => honest_callvirt M.nullable pre m M.returns s.stack) _
  all_goals exact honest_found _

/-- **A judgment given back is not settled.** Where `stepWith` gives a judgment, the procedure answers
`undecided` for it, at that fuel. -/
theorem stepWith_undecided {fuel : Nat} {M : Method} {F : Facts} {pc : Nat} {i : Instr} {s : State Ty}
    {f : Fact} (h : stepWith fuel M F pc i s = .undecided f) :
    Types.Decide.decide M.program M.reading fuel f = .undecided :=
  honest_map (honest_op fuel M F _ s i.op) f h

end Codicil
