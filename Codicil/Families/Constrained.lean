import Codicil.Family
import Codicil.State
import Codicil.Stack
import Codicil.Groups.Calls

/-!
# constrained. callvirt — invoke a member on a value of a variable type (§III.2.1)

`constrained.` changes what the call requires, so the prefixed instruction has a
rule of its own; it is not the rule for `callvirt` with lines added. Where
`callvirt` asks that the type of obj be verifier-assignable-to the method's
`this` type, the prefixed form asks that ptr be a managed pointer to thisType,
and that boxed thisType be verifier-assignable-to the type the method belongs
to. The conditions it shares with `callvirt` are taken from `Codicil.Calls`, so
the two rules cannot state them differently.

This rule covers the `callvirt` form only. That the prefix stands on a `callvirt`
is a condition on the list of prefixes, and is stated with the other such
conditions in `Codicil.Prefixes`; that clause cites the augments document, which
also permits the prefix on `call` and `ldftn`, and records what is left out.

Written by one reader before the two authors' drafts, and not shown to them. It
is compared with their drafts as a third reading.
-/

namespace Codicil.Constrained

open Codicil Codicil.Calls

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | subclass | pointerTo | notAPointer
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .subclass =>
    { number := 13
      kind := .ambiguous
      about :=
        [ std .III [2, 1] "Verifiability, sentences 2 and 3"
        , std .III [1, 8, 1, 2, 3] "rules 6 and 7" ]
      summary := "For constrained. callvirt the standard says that the rules of callvirt \
        apply \"after the ptr transformation as described above\", and that \"This is \
        equivalent to requiring that a boxed thisType must be a subclass of the class which \
        method belongs to.\" \"Subclass\" is not one of the standard's type relations. Read \
        literally, it leaves out a method that belongs to an interface thisType implements."
      workingChoice := "\"Subclass of\" is read as verifier-assignable-to. Under that relation \
        a boxed type is verifier-assignable-to its base class and to the interfaces it \
        implements."
      alternatives :=
        [ { reading := "\"Subclass\" is read literally: boxed thisType must derive from the \
              class the method belongs to. A call to a method of an interface that thisType \
              implements is then unverifiable."
            effect := .rejectsMore } ] }
  | .pointerTo =>
    { number := 24
      kind := .ambiguous
      about :=
        [ std .III [2, 1] "Verifiability, sentence 1"
        , std .III [2, 1] "Description, sentence 2"
        , std .I [8, 7, 2] "the definition of pointer-element-compatible-with"
        , std .I [8, 7] "the definition of verification type" ]
      summary := "The standard asks that ptr be \"a managed pointer (&) to thisType\". It \
        does not say whether the type ptr points to must be the same type as thisType, or \
        whether the type of ptr need only be related to the type managed pointer to \
        thisType by the standard's relation between managed pointer types, \
        pointer-element-compatible-with (§I.8.7.2)."
      workingChoice := "The type ptr points to must be the same type as thisType."
      alternatives :=
        [ { reading := "The type of ptr need only be pointer-element-compatible-with the type \
              managed pointer to thisType. §I.8.7.2 defines that relation between the two \
              pointer types: they have the same verification type. By the definition of \
              verification type in §I.8.7, that is so when the type ptr points to and \
              thisType have the same verification type, as int32 and unsigned int32 have."
            effect := .acceptsMore } ] }
  | .notAPointer =>
    { number := 25
      kind := .ambiguous
      about :=
        [ std .III [2, 1] "Description, sentence 2"
        , std .III [2, 1] "Verifiability, sentence 1" ]
      summary := "The Description says that \"The type of ptr must be a managed pointer (&) to \
        thisType.\" The Verifiability paragraph says nearly the same. The standard does not \
        say whether a ptr that is not a managed pointer at all makes the instruction invalid \
        or only unverifiable."
      workingChoice := "A ptr that is not a managed pointer makes the instruction invalid: the \
        Description names the type, among those tracked by the CLI, that the operand must \
        have. A managed pointer to another type makes it unverifiable."
      convention := some .C1
      alternatives :=
        [ { reading := "Both conditions are conditions of verification only. A ptr that is \
              not a managed pointer makes the instruction unverifiable, and not invalid."
            effect := .verdictOnly } ] }

instance : Findings FindingId where
  info := FindingId.info
  all := [.subclass, .pointerTo, .notAPointer]

/-- The findings a clause of this family may cite: those of the clauses shared by the
rules for calls, and the family's own. -/
abbrev Cited := WithGroup Calls.FindingId FindingId

/-! ## Clauses -/

inductive Clause where
  /-- A clause shared with the other rules for calls. -/
  | calls (c : Calls.Clause)
  | typeToken | this | stack | ptrByref | ptrType | result
  deriving DecidableEq, Repr

/-- Why the conditions of `callvirt` apply to the prefixed instruction. -/
private def callvirtRulesApply : Place :=
  std .III [2, 1] "Verifiability, sentence 2 (the normal verification rules of callvirt apply \
    after the ptr transformation)"

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .calls c =>
    let shared := (Calls.Clause.info c).map WithGroup.group
    { shared with sources := shared.sources ++ [.text callvirtRulesApply] }
  | .typeToken =>
    { kind := requires invalid
      text := "thisType is a typedef, typeref or typespec token that refers to a type"
      sources := [.text (std .III [2, 1] "Correctness, sentence 2")] }
  | .this =>
    { kind := requires unverifiable
      text := "boxed thisType is verifier-assignable-to the type the method belongs to"
      sources :=
        [ .text (std .III [2, 1] "Verifiability, sentence 3")
        , .text callvirtRulesApply
        , .finding (.own .subclass) ] }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds ptr, in the place of the this pointer, and one item for each \
               parameter"
      sources :=
        [ .text (std .III [2, 1] "Stack Transition")
        , .text (std .III [4, 2] "Stack Transition") ] }
  | .ptrByref =>
    { kind := requires invalid
      text := "ptr is a managed pointer"
      sources :=
        [ .text (std .III [2, 1] "Description, sentence 2")
        , .finding (.own .notAPointer) ] }
  | .ptrType =>
    { kind := requires unverifiable
      text := "ptr is a managed pointer to thisType"
      sources :=
        [ .text (std .III [2, 1] "Verifiability, sentence 1")
        , .text (std .III [2, 1] "Description, sentence 2")
        , .finding (.own .pointerTo) ] }
  | .result =>
    { kind := defines
      text := "ptr and the arguments are popped; if the method returns a value, the \
               intermediate type of its return type is pushed"
      sources :=
        [ .text (std .III [2, 1] "Stack Transition")
        , .text (std .III [4, 2] "Stack Transition")
        , .text (std .III [4, 2] "Description, paragraph beginning \"callvirt pops the \
            object\"")
        , .text (std .III [4, 2] "Verifiability, paragraph after item (d)") ] }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .typeToken, .calls .method, .calls .hasThis, .calls .accessible
    , .calls .noByrefReturn, .this, .stack, .calls .args, .ptrByref, .ptrType, .result ]

/-! ## The rule

Each condition stands below only the lines whose values it reads. The condition
on boxed thisType reads neither the stack nor ptr, and the condition on the
arguments does not read what ptr points to, so each is reported whether or not
ptr is a managed pointer.

`thisType` is what the prefix's type token refers to, if it refers to a type,
and `callee` what the method token of the `callvirt` refers to, if it refers to
a method. `boxed` gives the boxed form of a type. -/

def shape : Shape Clause :=
  .bind .typeToken <|
  methodShape .calls <|
  .test .this <|
  .bind .stack <|
  .test (.calls .args) <|
  .bind .ptrByref <|
  .test .ptrType <|
  .done .result

def rule {Ty : Type} [DecidableEq Ty] (pointee : Ty → Option Ty)
    (VerifierAssignableTo : Ty → Ty → Prop) [DecidableRel VerifierAssignableTo]
    (intermediate boxed : Ty → Ty) (thisType : Option Ty) (callee : Option (Callee Ty))
    (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .bind Clause.typeToken thisType fun thisType =>
  methodLines Clause.calls pointee callee fun m _ =>
  .test Clause.this (VerifierAssignableTo (boxed thisType) m.owner) <|
  .bind Clause.stack (popCall m.params.length s.stack) fun (ptr, args, rest) =>
  argsLine Clause.calls VerifierAssignableTo args m.params <|
  .bind Clause.ptrByref (pointee ptr) fun pointedTo =>
  .test Clause.ptrType (pointedTo = thisType) <|
  .done Clause.result (.fallThrough (s.withStack ((m.ret.map intermediate).toList ++ rest)))

def family : Family Clause where
  name := "constrained"
  forms := ["constrained. thisType callvirt method"]
  parameters := "the type token and the method token"
  describedIn := std .III [2, 1] "whole section"
  shape := shape
  authorship := .thirdDraft

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited ((Findings.all (F := FindingId)).map WithGroup.own) = true := by
  decide
theorem findingsHaveReadings : Codicil.findingsHaveReadings Cited = true := by decide
theorem rulingsChooseAReading : Codicil.rulingsChooseAReading Cited = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

These run the checker on a toy type system, and Lean's kernel checks each by
evaluation. A passing example shows only that the checker agrees with what its
author expected. -/

namespace Examples

inductive Toy where
  | int32 | float | object | string | value
  | byref (pointee : Toy)
  deriving DecidableEq, Repr

def toyPointee : Toy → Option Toy
  | .byref t => some t
  | _ => none

/-- A toy relation: a type to itself, and `string` to `object`. -/
def ToyAssignable (t u : Toy) : Prop := t = u ∨ (t = .string ∧ u = .object)

instance : DecidableRel ToyAssignable := fun t u => by unfold ToyAssignable; infer_instance

/-- The boxed form of the one value type is `object`. -/
def toyBoxed : Toy → Toy
  | .value => .object
  | t => t

/-- An instance method on `object`, and one on `string`, each taking `(int32)`. -/
def onObject : Callee Toy :=
  { owner := .object, this := some .object, params := [.int32], ret := none
    accessible := true, abstract := false }

def onString : Callee Toy := { onObject with owner := .string, this := some .string }

/-- `thisType` and the method the tokens refer to; the stack is written top first. -/
def run (thisType : Option Toy) (callee : Option (Callee Toy)) (stack : List Toy) :
    Result Clause (Succ Toy) :=
  (rule toyPointee ToyAssignable id toyBoxed thisType callee ⟨stack⟩).run

-- The same stack that `callvirt` rejects is accepted with the prefix.
example :
    run (some .value) (some onObject) [.int32, .byref .value, .float]
      = .ok (.fallThrough ⟨[.float]⟩) := by decide

-- And on a reference type, through a managed pointer to it.
example : run (some .string) (some onObject) [.int32, .byref .string] = .ok (.fallThrough ⟨[]⟩) := by
  decide

-- ptr must be a managed pointer: an object reference makes the call invalid.
example : (run (some .string) (some onObject) [.int32, .string]).failed = [.ptrByref] := by decide
example : (run (some .string) (some onObject) [.int32, .string]).verdict? = some .invalid := by
  decide

-- ptr must point to thisType: a pointer to another type is unverifiable.
example : (run (some .value) (some onObject) [.int32, .byref .int32]).failed = [.ptrType] := by
  decide

-- A condition that does not read ptr is reported whatever ptr is.
example :
    (run (some .string) (some onObject) [.float, .string]).failed
      = [.calls .args, .ptrByref] := by decide

-- The condition on boxed thisType reads neither the stack nor ptr.
example : (run (some .value) (some onString) [.int32, .byref .value]).failed = [.this] := by
  decide
example : (run (some .value) (some onString) []).failed = [.this, .stack] := by decide
example :
    (run (some .value) (some onString) [.int32, .object]).failed = [.this, .ptrByref] := by decide

-- The type token must name a type.
example : (run none (some onObject) [.int32, .byref .value]).failed = [.typeToken] := by decide

-- Stack depth, on both sides: ptr and one argument are needed.
example : (run (some .value) (some onObject) [.int32]).failed = [.stack] := by decide

-- An accepted call rests on two findings, each with a reading under which it
-- could be rejected: the one on a virtual method of an ancestor, and the one on
-- the literal reading of "subclass". The findings that would only accept more,
-- or only change a verdict, are not listed.
example :
    (run (some .value) (some onObject) [.int32, .byref .value]).restsOn shape
      = [.group .virtualAncestor, .own .subclass] := by
  decide
example :
    (run (some .value) (some onObject) [.int32, .byref .value]).basis shape = .workingChoice := by
  decide

end Examples

end Codicil.Constrained
