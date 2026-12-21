import Codicil.Proposal.Predicates

/-!
# Format proposal: the worked rules

Each rule is written once, as a clause tree: one line per clause, giving the
clause and the condition it states. Read a rule from the top; the last line is
the result.

* `.bind c found fun x => …` — clause `c` holds when `found` yields a value, and
  the lines below may use it as `x`. They need this clause.
* `.test c p` — clause `c` holds when `p` does. The lines below do not need it.
* `.note c` — clause `c` always holds.
* `.done c result` — clause `c` defines the result.

Before each rule comes its *shape*: the same clauses with the conditions left
out. The shape is the declared record of which clause needs which, and Lean
rejects a rule that does not have the shape declared for it.

Nothing else is written per instruction. When a rule accepts, which clauses
fail, the verdict, the checker, and the proofs that these agree, all come from
`Codicil.Proposal.Tree`.
-/

namespace Codicil.Proposal

section
variable {Ty : Type} (T : Types Ty) (M : Method Ty)

/-! ## ldloc — load local variable onto the stack (§III.3.43) -/

def ldlocShape : Shape :=
  .test .ldloc_range <|
  .test .ldloc_init <|
  .bind .ldloc_index <|
  .done .ldloc_result

def ldlocRule (n : Nat) (s : State Ty) : Rule (Succ Ty) ldlocShape :=
  .test .ldloc_range (n ≤ 65534) <|
  .test .ldloc_init (M.localsInit = true) <|
  .bind .ldloc_index M.locals[n]? fun t =>
  .done .ldloc_result ⟨some ⟨T.intermediate t :: s.stack⟩, []⟩

/-! ## stloc — pop value from stack to local variable (§III.3.63) -/

def stlocShape : Shape :=
  .test .stloc_range <|
  .bind .stloc_stack <|
  .bind .stloc_index <|
  .test .stloc_assignable <|
  .done .stloc_result

def stlocRule (n : Nat) (s : State Ty) : Rule (Succ Ty) stlocShape :=
  .test .stloc_range (n ≤ 65534) <|
  .bind .stloc_stack (top1 s.stack) fun (v, rest) =>
  .bind .stloc_index M.locals[n]? fun t =>
  .test .stloc_assignable (T.VerifierAssignableTo v t) <|
  .done .stloc_result ⟨some ⟨rest⟩, []⟩

/-! ## add — add numeric values (§III.3.1) -/

def addShape : Shape :=
  .bind .add_stack <|
  .bind .add_tracked <|
  .bind .add_valid <|
  .bind .add_verifiable <|
  .done .add_result

def addRule (s : State Ty) : Rule (Succ Ty) addShape :=
  .bind .add_stack (top2 s.stack) fun (v2, v1, rest) =>
  .bind .add_tracked (kinds2 T v1 v2) fun (k1, k2) =>
  .bind .add_valid (addCell k1 k2).valid? fun cell =>
  .bind .add_verifiable cell fun r =>
  .done .add_result ⟨some ⟨T.ofNum r :: rest⟩, []⟩

/-! ## call — call a method (§III.3.19), "typical use" only -/

def callShape : Shape :=
  .bind .call_token <|
  .test .call_accessible <|
  .test .call_not_abstract <|
  .test .call_no_byref_return <|
  .bind .call_stack <|
  .test .call_this <|
  .test .call_args <|
  .done .call_result

def callRule (token : Nat) (s : State Ty) : Rule (Succ Ty) callShape :=
  .bind .call_token (M.callee token) fun m =>
  .test .call_accessible (m.accessible = true) <|
  .test .call_not_abstract (m.abstract = false) <|
  .test .call_no_byref_return (NoByrefReturn T m) <|
  .bind .call_stack (popN m.arity s.stack) fun (actuals, rest) =>
  .test .call_this (ThisAssignable T m actuals) <|
  .test .call_args (Forall₂ T.VerifierAssignableTo (actuals.drop m.thisCount) m.params) <|
  .done .call_result ⟨some ⟨(m.ret.map T.intermediate).toList ++ rest⟩, []⟩

/-! ## leave — exit a protected region of code (§III.3.46) -/

def leaveShape : Shape :=
  .test .leave_target <|
  .test .leave_src_handler <|
  .test .leave_src_protected <|
  .test .leave_src_catch <|
  .test .leave_tgt_handler <|
  .test .leave_tgt_protected <|
  .done .leave_result

def leaveRule (pc target : Nat) : Rule (Succ Ty) leaveShape :=
  .test .leave_target (M.isInstr target = true) <|
  .test .leave_src_handler (LeaveSrcHandler M.blocks pc target) <|
  .test .leave_src_protected (LeaveSrcProtected M.blocks pc target) <|
  .test .leave_src_catch (LeaveSrcCatch M.blocks pc target) <|
  .test .leave_tgt_handler (LeaveTgtHandler M.blocks pc target) <|
  .test .leave_tgt_protected (LeaveTgtProtected M.blocks pc target) <|
  .done .leave_result ⟨none, [(target, ⟨[]⟩)]⟩

/-! ## ldind.<type> — load value indirect onto the stack (§III.3.42) -/

def ldindShape : Shape :=
  .bind .ldind_stack <|
  .test .ldind_address <|
  .bind .ldind_managed <|
  .test .ldind_ref_not_generic <|
  .test .ldind_ref_reference <|
  .test .ldind_assignable <|
  .done .ldind_result

def ldindRule (type : IndType) (s : State Ty) : Rule (Succ Ty) ldindShape :=
  .bind .ldind_stack (top1 s.stack) fun (addr, rest) =>
  .test .ldind_address
    ((T.pointee addr).isSome = true ∨ T.kind addr = some (.num .nativeInt)) <|
  .bind .ldind_managed (T.pointee addr) fun t =>
  .test .ldind_ref_not_generic (type = .ref → T.isGenericParam t = false) <|
  .test .ldind_ref_reference (type = .ref → T.isReference t = true) <|
  .test .ldind_assignable (type ≠ .ref → T.AssignableTo t (T.ofInd type)) <|
  .done .ldind_result ⟨some ⟨ldindResult T type t :: rest⟩, []⟩

/-! ## callvirt — call a method associated, at runtime, with an object (§III.4.2)

"Typical use" only, like `call`. -/

def callvirtShape : Shape :=
  .bind .callvirt_token <|
  .bind .callvirt_has_this <|
  .test .callvirt_accessible <|
  .test .callvirt_no_byref_return <|
  .bind .callvirt_stack <|
  .test .callvirt_this <|
  .test .callvirt_args <|
  .done .callvirt_result

def callvirtRule (token : Nat) (s : State Ty) : Rule (Succ Ty) callvirtShape :=
  .bind .callvirt_token (M.callee token) fun m =>
  .bind .callvirt_has_this m.this fun thisType =>
  .test .callvirt_accessible (m.accessible = true) <|
  .test .callvirt_no_byref_return (NoByrefReturn T m) <|
  .bind .callvirt_stack (popCall m.params.length s.stack) fun (obj, args, rest) =>
  .test .callvirt_this (T.VerifierAssignableTo obj thisType) <|
  .test .callvirt_args (Forall₂ T.VerifierAssignableTo args m.params) <|
  .done .callvirt_result ⟨some ⟨(m.ret.map T.intermediate).toList ++ rest⟩, []⟩

/-! ## constrained. callvirt — invoke a member on a value of a variable type (§III.2.1)

`constrained.` changes what the call requires, so the prefixed instruction has a
rule of its own; it is not the rule for `callvirt` with lines added. Where
`callvirt` asks that the type of obj be verifier-assignable-to the method's
`this` type, the prefixed form asks that ptr be a managed pointer to thisType
and that boxed thisType be verifier-assignable-to the type the method belongs
to. The first line reads the whole instruction, prefixes and operation: the
prefix must come immediately before a `callvirt`.

Each condition stands below only the lines whose values it reads. The condition
on boxed thisType reads neither the stack nor ptr, and the condition on the
arguments does not read what ptr points to, so each is reported whether or not
ptr is a managed pointer.

This rule covers the `callvirt` form only. The augments document amends §III.2.1
so that the prefix is also permitted on `call` and `ldftn`; those two forms are
not written yet, and until they are, this rule rejects them. The clause
`constrained_follows` cites the augment and records what it leaves out. -/

def constrainedShape : Shape :=
  .bind .constrained_follows <|
  .bind .constrained_type_token <|
  .bind .constrained_method <|
  .test .constrained_has_this <|
  .test .constrained_accessible <|
  .test .constrained_no_byref_return <|
  .test .constrained_this <|
  .bind .constrained_stack <|
  .test .constrained_args <|
  .bind .constrained_ptr_byref <|
  .test .constrained_ptr_type <|
  .done .constrained_result

def constrainedRule [DecidableEq Ty] (i : Instr) (s : State Ty) :
    Rule (Succ Ty) constrainedShape :=
  .bind .constrained_follows i.constrainedCallvirt? fun (typeToken, token) =>
  .bind .constrained_type_token (M.typeOf typeToken) fun thisType =>
  .bind .constrained_method (M.callee token) fun m =>
  .test .constrained_has_this (m.this.isSome = true) <|
  .test .constrained_accessible (m.accessible = true) <|
  .test .constrained_no_byref_return (NoByrefReturn T m) <|
  .test .constrained_this (T.VerifierAssignableTo (T.boxed thisType) m.owner) <|
  .bind .constrained_stack (popCall m.params.length s.stack) fun (ptr, args, rest) =>
  .test .constrained_args (Forall₂ T.VerifierAssignableTo args m.params) <|
  .bind .constrained_ptr_byref (T.pointee ptr) fun pointee =>
  .test .constrained_ptr_type (pointee = thisType) <|
  .done .constrained_result ⟨some ⟨(m.ret.map T.intermediate).toList ++ rest⟩, []⟩

/-! ## volatile. — pointer reference is volatile (§III.2.6)

`volatile.` changes nothing about the instruction it precedes, so it adds lines
in front of that instruction's rule: one condition, and a note that the
instruction is otherwise unchanged. A second condition applies convention C-2:
the sources do not say what a repeated prefix means, so the prefix may appear
only once. -/

def volatileShape : (present : Bool) → Shape → Shape
  | false, sh => sh
  | true, sh =>
    .test .volatile_follows <|
    .test .volatile_repeat <|
    .note .volatile_transparent <|
    sh

def volatileRule {σ : Type} (op : Op) (repeated : Bool) :
    (present : Bool) → {sh : Shape} → Rule σ sh → Rule σ (volatileShape present sh)
  | false, _, r => r
  | true, _, r =>
    .test .volatile_follows (op.volatileAllowed = true) <|
    .test .volatile_repeat (repeated = false) <|
    .note .volatile_transparent <|
    r

/-! ## Every instruction -/

/-- The shape of the rule for an instruction without prefixes. -/
def Op.shape : Op → Shape
  | .ldloc _ => ldlocShape
  | .stloc _ => stlocShape
  | .add => addShape
  | .call _ => callShape
  | .callvirt _ => callvirtShape
  | .leave _ => leaveShape
  | .ldind _ => ldindShape

/-- The rule for an instruction without prefixes, at address `pc`, in state `s`. -/
def opRule (pc : Nat) (s : State Ty) : (op : Op) → Rule (Succ Ty) op.shape
  | .ldloc n => ldlocRule T M n s
  | .stloc n => stlocRule T M n s
  | .add => addRule T s
  | .call token => callRule T M token s
  | .callvirt token => callvirtRule T M token s
  | .leave target => leaveRule M pc target
  | .ldind type => ldindRule T type s

def Instr.hasConstrained (i : Instr) : Bool := i.prefixes.any Prefix.isConstrained

def Instr.hasVolatile (i : Instr) : Bool := i.prefixes.contains .volatile

def Instr.repeatsVolatile (i : Instr) : Bool := decide (2 ≤ i.prefixes.count .volatile)

/-- The shape of an instruction's rule before the `volatile.` lines: that of
`constrained. callvirt` if the instruction has a `constrained.` prefix, and
otherwise that of its operation. -/
def baseShape : (constrained : Bool) → Op → Shape
  | true, _ => constrainedShape
  | false, op => op.shape

def baseRule [DecidableEq Ty] (pc : Nat) (s : State Ty) (i : Instr) :
    (constrained : Bool) → Rule (Succ Ty) (baseShape constrained i.op)
  | true => constrainedRule T M i s
  | false => opRule T M pc s i.op

/-- The shape of the rule for an instruction with its prefixes. -/
def Instr.shape (i : Instr) : Shape :=
  volatileShape i.hasVolatile (baseShape i.hasConstrained i.op)

/-- The rule for an instruction with its prefixes. -/
def rule [DecidableEq Ty] (pc : Nat) (i : Instr) (s : State Ty) : Rule (Succ Ty) i.shape :=
  volatileRule i.op i.repeatsVolatile i.hasVolatile (baseRule T M pc s i i.hasConstrained)

/-- `Accepted T M pc i s σ`: instruction `i` at address `pc` of method `M`, in
state `s`, is accepted, with successors `σ`. -/
def Accepted [DecidableEq Ty] (pc : Nat) (i : Instr) (s : State Ty) (σ : Succ Ty) : Prop :=
  (rule T M pc i s).Accepts σ

/-- `Failed T M pc i s c`: clause `c` fails for instruction `i`. -/
def Failed [DecidableEq Ty] (pc : Nat) (i : Instr) (s : State Ty) (c : ClauseId) : Prop :=
  (rule T M pc i s).Fails c

/-- `Rejected T M pc i s v`: instruction `i` is rejected, with verdict `v`. -/
def Rejected [DecidableEq Ty] (pc : Nat) (i : Instr) (s : State Ty) (v : Verdict) : Prop :=
  (rule T M pc i s).Rejects v

/-- The checker: the successors, or every clause that failed. -/
def step [DecidableEq Ty] (pc : Nat) (i : Instr) (s : State Ty) : Result (Succ Ty) :=
  (rule T M pc i s).run

end

/-! ## Agreement

Each is an instance of a theorem proved once in `Codicil.Proposal.Tree`. -/

section
variable {Ty : Type} [DecidableEq Ty] {T : Types Ty} {M : Method Ty} {pc : Nat} {i : Instr}
  {s : State Ty}

/-- **Agreement on acceptance.** -/
theorem step_ok_iff {σ : Succ Ty} : Accepted T M pc i s σ ↔ step T M pc i s = .ok σ :=
  Rule.run_ok_iff _ _

/-- **Agreement on failed clauses.** -/
theorem step_fail_iff {c : ClauseId} :
    Failed T M pc i s c ↔ c ∈ (step T M pc i s).failed :=
  Rule.run_fail_iff _ _

/-- **Agreement on the verdict.** -/
theorem rejected_iff {v : Verdict} :
    Rejected T M pc i s v ↔ (step T M pc i s).verdict? = some v :=
  Rule.run_verdict_iff _ _

/-- **The rules are total.** -/
theorem step_total : (∃ σ, Accepted T M pc i s σ) ∨ (∃ c, Failed T M pc i s c) :=
  Rule.total _

/-- **Acceptance is deterministic.** -/
theorem accepted_unique {σ σ' : Succ Ty}
    (h : Accepted T M pc i s σ) (h' : Accepted T M pc i s σ') : σ = σ' :=
  Rule.accepts_unique _ h h'

/-- **Acceptance and failure exclude each other.** -/
theorem accepted_not_failed {σ : Succ Ty} {c : ClauseId}
    (h : Accepted T M pc i s σ) : ¬ Failed T M pc i s c :=
  Rule.accepts_not_fails _ h

end

/-! ## Instruction families

A rule covers a family of instructions: every encoding of one operation, and
every value of its parameter. -/

/-- How a family's rule came to be written. -/
inductive Authorship where
  /-- Reconciled from the drafts of two authors, each of whom worked from the
  sources without seeing the other's draft. -/
  | blind
  /-- Written by one author and shown to the authors of the other rules as an
  example of the format. It is not the product of two independent readings. -/
  | example
  /-- Written by one author before the two authors' drafts, and not shown to
  them. It is to be compared with their drafts as a third draft. -/
  | thirdDraft
  deriving DecidableEq, Repr

/-- One family of instructions, for the documentation. -/
structure Family where
  /-- The family's name, which is also the name of its page. -/
  name : String
  /-- The assembly forms the rule covers. -/
  forms : List String
  /-- What the rule is parameterised by. -/
  parameters : String
  /-- The section of the standard that describes the family. -/
  describedIn : Source
  /-- The clauses that belong to the family, in rule order. -/
  shape : Shape
  /-- An instruction of the family. -/
  sample : Instr
  /-- Who wrote the rule. Every worked rule had one author. -/
  authorship : Authorship := .thirdDraft

def families : List Family :=
  [ { name := "ldloc", parameters := "the index of the local variable"
      authorship := .example
      forms := ["ldloc indx", "ldloc.s indx", "ldloc.0", "ldloc.1", "ldloc.2", "ldloc.3"]
      describedIn := .standard .III [3, 43] "whole section"
      shape := ldlocShape, sample := ⟨[], .ldloc 0⟩ }
  , { name := "stloc", parameters := "the index of the local variable"
      forms := ["stloc indx", "stloc.s indx", "stloc.0", "stloc.1", "stloc.2", "stloc.3"]
      describedIn := .standard .III [3, 63] "whole section"
      shape := stlocShape, sample := ⟨[], .stloc 0⟩ }
  , { name := "add", parameters := "none"
      forms := ["add"]
      describedIn := .standard .III [3, 1] "whole section"
      shape := addShape, sample := ⟨[], .add⟩ }
  , { name := "call", parameters := "the method token"
      forms := ["call method"]
      describedIn := .standard .III [3, 19] "whole section"
      shape := callShape, sample := ⟨[], .call 0⟩ }
  , { name := "callvirt", parameters := "the method token"
      forms := ["callvirt method"]
      describedIn := .standard .III [4, 2] "whole section"
      shape := callvirtShape, sample := ⟨[], .callvirt 0⟩ }
  , { name := "leave", parameters := "the target address"
      forms := ["leave target", "leave.s target"]
      describedIn := .standard .III [3, 46] "whole section"
      shape := leaveShape, sample := ⟨[], .leave 0⟩ }
  , { name := "ldind", parameters := "the type named by the instruction"
      forms :=
        [ "ldind.i1", "ldind.u1", "ldind.i2", "ldind.u2", "ldind.i4", "ldind.u4"
        , "ldind.i8", "ldind.u8", "ldind.i", "ldind.r4", "ldind.r8", "ldind.ref" ]
      describedIn := .standard .III [3, 42] "whole section"
      shape := ldindShape, sample := ⟨[], .ldind .i4⟩ }
  , { name := "constrained", parameters := "the type token and the method token"
      forms := ["constrained. thisType callvirt method"]
      describedIn := .standard .III [2, 1] "whole section"
      shape := constrainedShape, sample := ⟨[.constrained 0], .callvirt 0⟩ }
  , { name := "volatile", parameters := "the instruction that follows the prefix"
      forms := ["volatile. followed by an instruction"]
      describedIn := .standard .III [2, 6] "whole section"
      shape := volatileShape true (.done .ldind_result)
      sample := ⟨[.volatile, .volatile], .ldind .i4⟩ } ]

/-! ## Open points

Points raised against a worked rule that are not settled. The worked rules are
demonstrations of the format and are to be replaced; a point listed here is to
be taken up when the rule is drafted again. Each is printed on the family's page. -/

/-- The open points against each family's rule, by the family's name. -/
def openPoints : List (String × List String) :=
  [ ("stloc", [ "§III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain \
         operand positions and calls every other use invalid. The placeholder types do \
         not tell such a pointer from another managed pointer, so the rule states no \
         such condition." ])
  , ("add", [ "§III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain \
         operand positions and calls every other use invalid. The placeholder types do \
         not tell such a pointer from another managed pointer, so the rule states no \
         such condition." ])
  , ("leave",
      [ "The descriptions of endfilter and endfinally say that it is not valid to execute a \
         leave within a filter, a fault handler or a finally handler. The rule follows \
         §I.12.4.2.8.2.8 alone and accepts such a leave when its target is within the same \
         region. Finding F-020." ])
  , ("call",
      [ "The Correctness paragraph of §III.3.19 asks for arguments of the correct type. The \
         rule states no condition of validity on the type of an argument. Finding F-001 \
         says why, and gives the reading under which a wrong argument type is invalid."
      , "§III.3.19 says that a global method shall be static. The rule does not read whether \
         the method is global."
      , "The rule covers the typical use of call only. Constructors, the tail. prefix and \
         the restriction on calling a non-final virtual method are not covered."
      , "Whether the method is accessible is read as one fact about the method. For family \
         access, §I.8.5.3.2 adds a requirement for verifiable code on the item the member \
         is accessed through, and the rule does not state it."
      , "§I.12.4.1.4 says that for a method on an object the this pointer is an object \
         reference, and §I.12.3.2.1 that a managed pointer may not be passed where an \
         unmanaged pointer is required. Table II.2 marks a call to an instance method of an \
         interface invalid. The rule states none of these as a condition of validity. \
         Finding F-001 records the first two."
      , "§III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain \
         operand positions and calls every other use invalid. The placeholder types do \
         not tell such a pointer from another managed pointer, so the rule states no \
         such condition." ])
  , ("callvirt",
      [ "Partition II says that callvirt shall not be used with unboxed value types. The \
         rule has no condition about value types. Finding F-018."
      , "§I.12.4.1.3 says that the method token shall refer to a virtual method on a class \
         that is a direct ancestor of the class of the first argument. The rule does not \
         require the method to be virtual. Finding F-019."
      , "The Correctness paragraph of §III.4.2 asks that the values on the stack correspond \
         to the types of the parameters. The rule states no condition of validity on the \
         type of an argument. Finding F-001."
      , "Family access, the kind of the this pointer and the direction of pointer \
         arguments: as for call."
      , "§III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain \
         operand positions and calls every other use invalid. The placeholder types do \
         not tell such a pointer from another managed pointer, so the rule states no \
         such condition." ])
  , ("ldind",
      [ "The Correctness paragraph of §III.3.42 asks that ldind be used in a manner \
         consistent with the type of the pointer. The rule states no such condition of \
         validity. Finding F-001."
      , "The Description asks that the address be aligned for the type. The state the rule \
         reads records no alignment, and no clause states the requirement." ])
  , ("constrained",
      [ "The augments document also permits the prefix on call and ldftn, for a virtual \
         static method of an interface. The rule covers the callvirt form only: it rejects \
         constrained. call, which is wrong for such a method, and constrained. ldftn cannot \
         be written, since ldftn is not among the instructions written so far."
      , "The points against callvirt about a virtual method (finding F-019) and about \
         family access apply here too."
      , "The rule asks that the type ptr points to be the same type as thisType. Whether \
         §III.2.1 means identity of types, identity of verification types or the standard's \
         pointer-element-compatible-with relation is to be settled, and recorded as a \
         finding, when the type definitions are written."
      , "§III.1.8.1.2.2 allows a controlled-mutability managed pointer only in certain \
         operand positions and calls every other use invalid. The placeholder types do \
         not tell such a pointer from another managed pointer, so the rule states no \
         such condition." ]) ]

/-- Every list of open points is for a family that exists. -/
theorem open_points_name_families :
    (openPoints.all fun (n, _) => families.any fun f => f.name == n) = true := by
  decide

/-! ## Checks on the form of the rules, as theorems -/

/-- The shape of every worked rule, with the `volatile.` lines once. -/
def allShapes : List Shape :=
  [ ldlocShape, stlocShape, addShape, callShape, callvirtShape, leaveShape
  , constrainedShape, volatileShape true ldindShape ]

/-- Every clause stands on exactly one line of the shapes in `allShapes`, where
the `volatile.` lines are counted once, in front of the shape of `ldind`. -/
theorem every_clause_in_one_rule :
    ∀ c ∈ ClauseId.all, ((allShapes.flatMap Shape.clauses).filter (· == c)).length = 1 := by
  decide

/-- A `bind` or `test` line carries a condition; a `note` line and the last line
carry a clause that cannot fail; and the last line defines the result. -/
def Shape.wellKinded : Shape → Bool
  | .done c => c.info.kind == .defines
  | .bind c rest | .test c rest =>
    (match c.info.kind with
      | .requires _ => true
      | _ => false) && rest.wellKinded
  | .note c rest =>
    (match c.info.kind with
      | .requires _ => false
      | _ => true) && rest.wellKinded

theorem shapes_wellKinded : ∀ sh ∈ allShapes, sh.wellKinded = true := by
  decide

/-- Each place where a validity clause needs a verifiability clause, with the
reason it has to. When the verifiability clause fails, the validity clause is
not checked, and the verdict is *unverifiable* although the instruction might
also have been *invalid*. -/
def crossVerdictNotes : List (ClauseId × ClauseId × String) :=
  [ ( .ldind_ref_not_generic, .ldind_managed
    , "The condition is about T, the type addr points to. T exists only when addr is a \
       managed pointer; for a native int address there is no T to test." ) ]

/-- `crossVerdictNotes` lists every such place, and no other. -/
theorem crossVerdict_all_justified :
    allShapes.flatMap Shape.crossVerdict = crossVerdictNotes.map (fun n => (n.1, n.2.1)) := by
  decide

/-! ## The augments document

The augments document amends sections that the rules cite. Each family either
cites the amendment or records why it does not. -/

/-- A recorded reason why a family cites a section that the augments document
amends, without citing the amendment. -/
structure AugmentNote where
  /-- The family's name. -/
  family : String
  /-- The line of the heading, as in `Codicil.augments`. -/
  line : Nat
  reason : String

/-- The sections of the standard a family's clauses cite. -/
def Family.cited (f : Family) : List (Partition × List Nat) :=
  f.shape.clauses.flatMap fun c =>
    c.info.sources.filterMap fun
      | .standard p sect _ => some (p, sect)
      | _ => none

/-- Whether a clause of the family cites a heading of the augments document. -/
def Family.citesAugment (f : Family) (a : Augment) : Bool :=
  f.shape.clauses.any fun c =>
    c.info.sources.any fun
      | .augment area heading _ _ => area == a.area && heading == a.title
      | _ => false

def augmentNotes : List AugmentNote :=
  [ { family := "call", line := 846
      reason := "This heading changes the Description of call to include calls to virtual \
        static methods. The call rule written so far covers only the typical use of call and \
        treats no virtual static method. The rule for the amended call is to be written with \
        the rules for the first slice, the first group of instructions the project covers." }
  , { family := "call", line := 771
      reason := "The text under this heading replaces the first paragraph of §II.15.2, on \
        static methods, to cover static virtual methods. The call rule cites a later \
        sentence of §II.15.2, on abstract virtual methods, which the text leaves as it is. \
        The call rule written so far treats no static virtual method; finding F-017 says \
        so." }
  , { family := "call", line := 1224
      reason := "The text under this heading says that implicit argument coercion as \
        defined in §III.1.6 does not match existing practice. It gives one example and no \
        replacement wording, so there is nothing to apply. The doubt it casts on §III.1.6 \
        is recorded in finding F-001." }
  , { family := "callvirt", line := 1224
      reason := "As for call: the text gives one example and no replacement wording, so \
        there is nothing to apply. The doubt it casts on §III.1.6 is recorded in finding \
        F-001." }
  , { family := "callvirt", line := 434
      reason := "For §III.4.2 the text adds two exceptions that callvirt may throw when it \
        runs. It changes no condition under Correctness or Verifiability." }
  , { family := "constrained", line := 434
      reason := "In §III.2.1 the text extends the paragraph on the case where ptr, the \
        managed pointer operand, is boxed. In §III.4.2 it adds two exceptions that the call \
        may throw when it runs. It changes no condition under Correctness or Verifiability." }
  , { family := "constrained", line := 1078
      reason := "The text adds a case to what the prefixed call does when it runs: it throws \
        an exception at the call site when thisType, the type the prefix names, is \
        ByRefLike and does not implement the method. It states no condition of verification. \
        The rule requires boxed thisType to be verifier-assignable-to the type the method \
        belongs to. Whether the text bears on that condition when thisType cannot be boxed is \
        left to be considered when the type definitions are written." }
  , { family := "volatile", line := 434
      reason := "The volatile family cites §III.2, the introduction to prefixes. This \
        heading amends §III.2.1, which describes the `constrained.` prefix. It says nothing \
        about the `volatile.` prefix." }
  , { family := "volatile", line := 802
      reason := "The volatile family cites §III.2, the introduction to prefixes. This \
        heading amends §III.2.1, which describes the `constrained.` prefix. It says nothing \
        about the `volatile.` prefix." }
  , { family := "volatile", line := 1078
      reason := "The volatile family cites §III.2, the introduction to prefixes. This \
        heading amends §III.2.1, which describes the `constrained.` prefix. It says nothing \
        about the `volatile.` prefix." } ]

/-- The headings of the augments document that touch a section the family cites,
and that the family neither cites nor has a note for. By line. -/
def Family.overlooked (f : Family) : List Nat :=
  (augments.filter fun a =>
    (a.amends.any fun x => f.cited.any fun (p, sect) => x.touches p sect)
      && !f.citesAugment a
      && !(augmentNotes.any fun n => n.family == f.name && n.line == a.line)).map (·.line)

/-- **No amendment is overlooked.** Where the augments document touches a section
a family cites, a clause of the family cites the amendment or a note says why
not. -/
theorem no_augment_overlooked : ∀ f ∈ families, f.overlooked = [] := by
  decide

/-- Every note is for a family and a heading that exist, and is needed: the
heading touches a section the family cites, and the family does not cite it. -/
theorem augment_notes_needed :
    augmentNotes.all (fun n =>
      families.any fun f =>
        f.name == n.family
          && augments.any fun a =>
              a.line == n.line && !f.citesAugment a
                && a.amends.any fun x => f.cited.any fun (p, sect) => x.touches p sect)
      = true := by
  decide

/-- Every citation of the augments document by a clause names a heading that is
in the table, under its area, for a section that heading amends. -/
theorem clause_augments_known :
    ∀ c ∈ ClauseId.all, c.info.sources.all Source.augmentKnown = true := by
  decide

/-! ## One rule restated as a classical inference rule

A tree can be restated in the usual form, premises above and conclusion below,
and the restatement proved. This is `stloc`. -/

theorem stloc_accepts_iff {Ty : Type} {T : Types Ty} {M : Method Ty} {n : Nat} {s : State Ty}
    {σ : Succ Ty} :
    (stlocRule T M n s).Accepts σ ↔
      ∃ v rest t,
        s.stack = v :: rest
        ∧ M.locals[n]? = some t
        ∧ n ≤ 65534
        ∧ T.VerifierAssignableTo v t
        ∧ σ = ⟨some ⟨rest⟩, []⟩ := by
  cases hs : s.stack with
  | nil => simp [stlocRule, Rule.Accepts, top1, hs]
  | cons v rest =>
    simp only [stlocRule, Rule.Accepts, top1, hs]
    constructor
    · intro ⟨hr, a, ha, t, ht, hv, hσ⟩
      cases ha
      exact ⟨v, rest, t, rfl, ht, hr, hv, hσ⟩
    · intro ⟨v', rest', t, hvr, ht, hr, hv, hσ⟩
      cases hvr
      exact ⟨hr, (v, rest), rfl, t, ht, hv, hσ⟩

end Codicil.Proposal
