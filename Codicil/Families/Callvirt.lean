import Codicil.Family
import Codicil.State
import Codicil.Stack
import Codicil.Groups.Calls

/-!
# callvirt — call a method associated, at runtime, with an object (§III.4.2)

The "typical use" only. Five of this rule's clauses are shared with
`constrained. callvirt` and are taken from `Codicil.Calls`.

Written by one reader before the two authors' drafts, and not shown to them. It
is compared with their drafts as a third reading.
-/

namespace Codicil.Callvirt

open Codicil Codicil.Calls

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Findings -/

inductive FindingId where
  | unboxedValueType
  deriving DecidableEq, Repr

def FindingId.info : FindingId → Finding
  | .unboxedValueType =>
    { number := 18
      kind := .conflict
      about :=
        [ std .II [13, 3] "paragraph 1, last sentence"
        , std .II [13, 3] "Table II.2, the row for callvirt"
        , std .III [2, 1] "Description, the sentence \"Normally the callvirt instruction is \
            not valid on value types.\""
        , std .III [4, 2] "Description, the note on calls to methods on value types"
        , std .I [8, 6, 1, 5] "the item on the type of the this pointer"
        , std .II [13, 3] "paragraph 2"
        , std .I [4, 2] "the sentence \"Unless text is identified as being informative, it is \
            normative.\"" ]
      summary := "§II.13.3 says that \"The callvirt instruction shall not be used with \
        unboxed value types (see Partition I), but it can be used on boxed value types.\" \
        §III.2.1 says that \"Normally the callvirt instruction is not valid on value \
        types.\" Yet the description of callvirt itself has the note \"For calls to methods \
        on value types, the this pointer may be a managed pointer, not an instance \
        reference\". That passage is a note, and so informative. But Table II.2, in \
        §II.13.3 itself, gives \"managed pointer to value type\" as the type of this for \
        callvirt on an instance method of a value type, boxed or unboxed. So Partition II \
        does not say plainly what it is for callvirt to be used with an unboxed value type: \
        that the method belongs to a value type, or that obj is a managed pointer to one."
      workingChoice := "The rule for callvirt has no condition about value types. It accepts \
        a call whose obj is verifier-assignable-to the this type of the method's signature, \
        which the rule is given. §I.8.6.1.5 says what that type is for a method of a value \
        type T whose signature does not state it: a managed pointer to T if the method is \
        not virtual, and boxed T if it is. What the body of such a method is coded to expect \
        is a separate matter. §II.13.3 says that it is a managed pointer to the unboxed \
        value type, and that the CLI converts a boxed value type to such a pointer when it \
        is passed as this to a virtual method that the value type implements."
      alternatives :=
        [ { reading := "§II.13.3 governs: a callvirt whose obj is a managed pointer to a \
              value type, or whose method belongs to a value type, is invalid."
            effect := .rejectsMore } ] }

instance : Findings FindingId where
  info := FindingId.info
  all := [.unboxedValueType]

/-- The findings a clause of this family may cite: those of the clauses shared by the
rules for calls, and the family's own. -/
abbrev Cited := WithGroup Calls.FindingId FindingId

/-! ## Clauses -/

inductive Clause where
  /-- A clause shared with the other rules for calls. -/
  | calls (c : Calls.Clause)
  | stack | this | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .calls c => (Calls.Clause.info c).map WithGroup.group
  | .stack =>
    { kind := requires invalid
      text := "the stack holds obj and one item for each parameter"
      sources :=
        [ .text (std .III [4, 2] "Stack Transition")
        , .text (std .III [4, 2] "Correctness, sentence 1") ] }
  | .this =>
    { kind := requires unverifiable
      text := "the type of obj is verifier-assignable-to the this type of the method's \
               signature"
      sources :=
        [ .text (std .III [4, 2] "Verifiability, item (b)")
        , .finding (.group .argumentTypes)
        , .finding (.own .unboxedValueType) ] }
  | .result =>
    { kind := defines
      text := "obj and the arguments are popped; if the method returns a value, the \
               intermediate type of its return type is pushed"
      sources :=
        [ .text (std .III [4, 2] "Stack Transition")
        , .text (std .III [4, 2] "Description, paragraph beginning \"callvirt pops the \
            object\"")
        , .text (std .III [4, 2] "Verifiability, paragraph after item (d)") ] }

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [ .calls .method, .calls .hasThis, .calls .accessible, .calls .noByrefReturn
    , .stack, .this, .calls .args, .result ]

/-! ## The rule

The rule takes what it reads of types: `pointee`, giving `T` for a managed
pointer type `T&`; the relation verifier-assignable-to; and the function giving
the intermediate type of a type. `callee` is what the method token refers to, if
it refers to a method. -/

def shape : Shape Clause :=
  methodShape .calls <|
  .bind .stack <|
  .test .this <|
  .test (.calls .args) <|
  .done .result

def rule {Ty : Type} (pointee : Ty → Option Ty) (VerifierAssignableTo : Ty → Ty → Prop)
    [DecidableRel VerifierAssignableTo] (intermediate : Ty → Ty) (callee : Option (Callee Ty))
    (s : State Ty) : Rule Clause (Succ Ty) shape :=
  methodLines Clause.calls pointee callee fun m thisType =>
  .bind Clause.stack (popCall m.params.length s.stack) fun (obj, args, rest) =>
  .test Clause.this (VerifierAssignableTo obj thisType) <|
  argsLine Clause.calls VerifierAssignableTo args m.params <|
  .done Clause.result (.fallThrough (s.withStack ((m.ret.map intermediate).toList ++ rest)))

def family : Family Clause where
  name := "callvirt"
  forms := ["callvirt method"]
  parameters := "the method token"
  describedIn := std .III [4, 2] "whole section"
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

/-- An instance method on `object` taking `(int32)` and returning nothing. -/
def m : Callee Toy :=
  { owner := .object, this := some .object, params := [.int32], ret := none
    accessible := true, abstract := false }

/-- The stack is written top first. -/
def run (callee : Option (Callee Toy)) (stack : List Toy) : Result Clause (Succ Toy) :=
  (rule toyPointee ToyAssignable id callee ⟨stack⟩).run

example : run (some m) [.int32, .string, .float] = .ok (.fallThrough ⟨[.float]⟩) := by decide

-- A managed pointer to a value type is not verifier-assignable-to `object`.
example : (run (some m) [.int32, .byref .value]).failed = [.this] := by decide
example : (run (some m) [.int32, .byref .value]).verdict? = some .unverifiable := by decide

-- A token that refers to no method.
example : (run none [.int32, .object]).failed = [.calls .method] := by decide
example : (run none [.int32, .object]).verdict? = some .invalid := by decide

-- A static method takes no this pointer: callvirt on it is invalid.
example : (run (some { m with this := none }) [.int32, .object]).failed
    = [.calls .hasThis] := by decide

-- Stack depth, on both sides: obj and one argument are needed.
example : (run (some m) [.int32]).failed = [.stack] := by decide
example : (run (some m) [.int32, .object]) = .ok (.fallThrough ⟨[]⟩) := by decide

-- Several conditions fail at once; each is reported, in rule order.
example :
    (run (some { m with accessible := false, ret := some (.byref .int32) }) [.float, .int32]).failed
      = [.calls .accessible, .calls .noByrefReturn, .this, .calls .args] := by decide

-- A rejection for a method that returns a managed pointer rests on the finding
-- about where such a return is verified.
example :
    (run (some { m with ret := some (.byref .int32) }) [.int32, .object]).restsOn shape
      = [.group .byrefReturn] := by decide

-- An accepted call rests on the two findings that have a reading under which it
-- could be rejected. A finding whose other readings would only accept more is
-- not listed.
example :
    (run (some m) [.int32, .object]).restsOn shape
      = [.group .virtualAncestor, .own .unboxedValueType] := by decide

end Examples

end Codicil.Callvirt
