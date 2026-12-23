import Codicil.Families.LoadsStores

/-!
# ldarga — load an argument address (§III.3.39)

The rule asks that the operand be the index of an argument the method declares, that the
argument's type not be a managed pointer type, and that the argument not be an
uninitialized `this`. It pushes a managed pointer to the verification type of the
argument's type. The types of the arguments are input, as for `ldarg`, and so is the mark
that argument 0 is an uninitialized `this`.

There is no clause on the size of the operand: a decoded index is at most 65535, and
§III.3.39 sets no lower limit.

The augments document, under "Transient pointers", deletes what §I.12.3.2.1 says of
transient pointers, among them that `ldarga` produces one, and adds a note to this section.
The result is the managed pointer of the Verifiability paragraph.

The type pointed to is `verificationIn` of `Codicil/Types/Functions.lean`, under the reading
the rule is given. The clause on the result cites the two findings that the type depends
on, F-011 and F-037.

What is left out: that the body of a method contains no `ldarga 0` where the rules for
`call` and `newobj` ask it, which is a condition on a whole method.
-/

namespace Codicil.Ldarga

open Codicil Codicil.Types

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | early | method | typed | index | notPointer | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo LoadsStores.Cited
  | .early =>
    { kind := requires unverifiable
      text := "the argument is not an uninitialized this"
      sources := [ .text LoadsStores.uninitThis, .finding (.own .addressUninitThis) ]
      leftOut := some "That argument 0 is an uninitialized this is an input of the rule. The \
        state does not carry it: it would have to record, along each path of a constructor, \
        whether the base class constructor has been called." }
  | .method =>
    { kind := allows
      text := "the address of an argument of method pointer type may be loaded"
      sources :=
        [ .text (std .III [3, 39] "Verifiability")
        , .finding (.own .methodPointerSlot) ] }
  | .typed =>
    { kind := allows
      text := "the address of an argument of type typedref may be loaded"
      sources :=
        [ .text (.augment "Ref Fields" "I.8.2.1.1 Managed pointers and related types" .I [8, 2, 1, 1])
        , .text (std .I [8, 6, 1, 2] "the list of location constraints, to which the augments document adds the byref constraint")
        , .text (.augment "Ref Fields" "I.8.6.1.2" .I [8, 6, 1, 2])
        , .finding (.own .typedrefSlot) ] }
  | .index =>
    { kind := requires invalid
      text := "argNum is the index of an argument the method's signature declares, this first; \
        in a method with a variable-length argument list, of one of the fixed arguments"
      sources :=
        [ .text (std .III [3, 39] "Correctness")
        , .text (std .III [3, 39] "Description, paragraph 1, sentence 1, and paragraph 2")
        , .text (std .III [3, 19] "Description, last paragraph (\"the arg0 parameter/this pointer is accessed as argument 0\")")
        , .text (std .I [12, 3, 2, 2] "paragraph 1 (\"Both arrays start at 0\")")
        , .text (std .I [12, 3, 2, 3] "last paragraph (\"only these can be accessed directly using the ldarg, starg, and ldarga instructions\")")
        , .text (std .I [8, 6, 1, 5] "the note on argument numbering")
        , .finding (.own .varargIndex) ] }
  | .notPointer =>
    { kind := requires invalid
      text := "the argument's type is not a managed pointer type"
      sources :=
        [ .text (std .III [1, 1, 5, 2] "the item \"A managed pointer cannot point to another managed pointer, but it can point to an object reference or a value type.\"")
        , .text (std .I [8, 6, 1, 2] "the list of location constraints, to which the augments document adds the byref constraint")
        , .text (.augment "Ref Fields" "I.8.6.1.2" .I [8, 6, 1, 2])
        , .text (std .I [12, 1, 6, 1] "Table I.8, row Argument, informative")
        , .finding (.own .pointerToPointer) ] }
  | .result =>
    { kind := defines
      text := "a managed pointer to the verification type of the argument's type is pushed, and \
        control falls through"
      sources :=
        [ .text (std .III [3, 39] "Stack Transition")
        , .text (std .III [3, 39] "Description, paragraph 1, last sentence (\"The result is a managed pointer (type &).\")")
        , .text (std .III [3, 39] "Verifiability")
        , .text (std .I [8, 7] "Definitions, \"The verification type\"")
        , .text (.augment "Transient pointers" "Transient pointers" .III [3, 39])
        , .text (.augment "Transient pointers" "Transient pointers" .I [12, 3, 2, 1])
        , .text LoadsStores.fallsThrough ]
        ++ LoadsStores.pushedFindings.map .finding
      leftOut := some "The state does not record which slot the address points to, or that it \
        is not to be used after the method returns. The Verifiability paragraph of call \
        (§III.3.19) and item 6 of that of newobj for a delegate (§III.4.21) ask that the body \
        \"does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0\": that is a condition on \
        a whole method. That the address is aligned, and can be converted without pinning, \
        concerns execution." }

instance : Clauses Clause LoadsStores.Cited where
  info := Clause.info
  all := [.early, .method, .typed, .index, .notPointer, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .early <|
  .note .method <|
  .note .typed <|
  .bind .index <|
  .test .notPointer <|
  .done .result

/-- `rd`: the reading of the shared definitions in force; `args`: the types of the method's
arguments, `this` first for an instance method, the fixed arguments only; `uninitThis`:
argument 0 is an uninitialized `this` here; `argNum`: the operand; `s`: the state before
the instruction. -/
def rule (rd : Reading) (args : List Ty) (uninitThis : Bool) (argNum : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.early (argNum ≠ 0 ∨ uninitThis = false) <|
  .note Clause.method <|
  .note Clause.typed <|
  .bind Clause.index args[argNum]? fun t =>
  .test Clause.notPointer (managed rd t = false) <|
  .done Clause.result (.fallThrough (s.push (.byref (verificationIn rd t))))

def family : Family Clause where
  name := "ldarga"
  forms := ["ldarga argNum", "ldarga.s argNum"]
  parameters := "the index of the argument"
  describedIn := std .III [3, 39] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .varargIndex, .own .addressUninitThis, .own .pointerToPointer
       , .own .methodPointerSlot, .own .typedrefSlot ] ++ LoadsStores.pushedFindings)
      = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. -/

namespace Examples

/-- A class (name 9), as the type of `this`, with parameters unsigned int16 and int32&. -/
def args : List Ty :=
  [.named .classType 9 .nil, .integer .w16 true, .byref (.integer .w32 false)]

def run (uninitThis : Bool) (n : Nat) : Result Clause (Succ Ty) :=
  (rule .working args uninitThis n ⟨[.null]⟩).run

-- The address of an unsigned int16 argument is an int16&.
example : run false 1 = .ok (.fallThrough ⟨[.byref (.integer .w16 false), .null]⟩) := by decide

-- An index past the last argument is invalid.
example : (run false 3).failed = [.index] := by decide
example : (run false 3).verdict? = some .invalid := by decide

-- An argument that is itself a managed pointer: invalid, by a working choice (F-105).
example : (run false 2).failed = [.notPointer] := by decide
example : (run false 2).verdict? = some .invalid := by decide
example : (run false 2).restsOn shape = [.own .pointerToPointer] := by decide

-- The uninitialized this of a constructor: unverifiable, by the working choice of finding
-- F-104. Without the mark, which is what its other reading would come to, the same
-- instruction is accepted. The mark concerns argument 0 only.
example : (run true 0).failed = [.early] := by decide
example : (run true 0).verdict? = some .unverifiable := by decide
example : (run true 0).restsOn shape = [.own .addressUninitThis] := by decide
example : run false 0 = .ok (.fallThrough ⟨[.byref (.named .classType 9 .nil), .null]⟩) := by
  decide
example : (run true 1).failed = [] := by decide

-- An argument of type typedref (F-107), and one of method pointer type (F-106).
example : (rule .working [.typedref] false 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref .typedref]⟩) := by decide
example : (rule .working [.method ⟨true, 0, none⟩ .staticMethod .nil .void] false 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.method ⟨true, 0, none⟩ .staticMethod .nil .void)]⟩) := by
  decide
example : (run false 1).restsOn shape
    = [ .own .methodPointerSlot, .own .typedrefSlot, .ldind .unmanagedPointer
      , .types .reducedItself ] := by decide

-- The address of an argument of type int32*, under the three readings of finding F-011.
-- The examples of `Starg.lean` store each of these addresses.
example : (rule .working [.unmanaged (.integer .w32 false)] false 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.integer .native false)]⟩) := by decide
example : (rule .unmanagedNativeAtIntermediate [.unmanaged (.integer .w32 false)] false 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.unmanaged (.integer .w32 false))]⟩) := by decide
example : (rule .unmanagedAsOwnType [.unmanaged (.integer .w32 false)] false 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.unmanaged (.integer .w32 false))]⟩) := by decide

-- this in a virtual method of a value type (name 9), under the two answers to finding
-- F-102. As a managed pointer to the value it makes ldarga 0 invalid; as the boxed value
-- it is accepted.
example : (rule .working [.byref (.named .value 9 .nil)] false 0 ⟨[]⟩).run.failed
    = [.notPointer] := by decide
example : (rule .working [.byref (.named .value 9 .nil)] false 0 ⟨[]⟩).run.verdict?
    = some .invalid := by decide
example : (rule .working [.boxed (.named .value 9 .nil)] false 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.boxed (.named .value 9 .nil))]⟩) := by decide

end Examples

end Codicil.Ldarga
