import Codicil.Families.LoadsStores

/-!
# starg — store a value in an argument slot (§III.3.61)

The rule asks that the stack hold a value, that the operand be the index of an argument the
method declares, and that the value fit the argument's type, in two clauses: a store that
is not correct is invalid, and a correct store whose value is not verifier-assignable-to
the argument's type is unverifiable. The one store between the two is that of a native int
to a managed pointer argument. The rule also rejects a controlled-mutability managed
pointer, a store over an uninitialized `this`, and the store of one.

The types of the arguments are input, as for `ldarg`, and so are the two marks for an
uninitialized `this`. There is no clause on the size of the operand: a decoded index is at
most 65535, and §III.3.61 sets no lower limit.

Verifier-assignable-to is `VerifierIn` of `Codicil/Types/Relations.lean`, under the reading
the rule is given; the rule takes a decision of it for the two types it looks up. The two
clauses that test it cite the findings on the shared definitions that it depends on
(`LoadsStores.relationFindings`).

The stack is looked up before the argument. Neither lookup depends on the other; the format
puts one above the other, so on an empty stack a bad index is not reported.

What is left out: that the body of a method contains no `starg 0` where the rules for
`call` and `newobj` ask it, which is a condition on a whole method.
-/

namespace Codicil.Starg

open Codicil Codicil.Types
open Codicil.LoadsStores (controlled Decision)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | early | sourceThis | transport | stack | notControlled | index | correct | verifiable
  | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo LoadsStores.Cited
  | .early =>
    { kind := requires unverifiable
      text := "the argument stored to is not an uninitialized this"
      sources := [ .text LoadsStores.uninitThis, .finding (.own .overwriteUninitThis) ]
      leftOut := some "That argument 0 is an uninitialized this is an input of the rule. The \
        state does not carry it: it would have to record, along each path of a constructor, \
        whether the base class constructor has been called." }
  | .sourceThis =>
    { kind := requires unverifiable
      text := "the value is not an uninitialized this"
      sources := [ .text LoadsStores.uninitThis, .finding (.own .storeUninitThis) ]
      leftOut := some "That the value is an uninitialized this is an input of the rule. The \
        state does not carry it: a stack slot would have to be marked when ldarg loads one." }
  | .transport =>
    { kind := allows
      text := "a byref or a typed reference may be stored to an argument of the same method"
      sources :=
        [ .text (std .III [1, 1, 5, 2] "the item \"Managed pointers can be passed as arguments and stored in local variables.\"")
        , .text (std .I [12, 4, 1, 5, 2] "last paragraph")
        , .text (std .I [12, 4, 1, 5, 3] "the paragraph beginning \"Like a regular byref parameter\"")
        , .finding (.own .byrefTransport) ]
      leftOut := some "What is done with the pointer in the end, and whether it outlives what \
        it points to, would take a record of where each address came from, which the state does \
        not carry." }
  | .stack =>
    { kind := requires invalid
      text := "the stack holds a value"
      sources :=
        [ .text (std .III [3, 61] "Stack Transition")
        , .text LoadsStores.diagram
        , .text LoadsStores.stackHolds ] }
  | .notControlled =>
    { kind := requires invalid
      text := "the value is not a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses, .finding (.own .controlledUse) ] }
  | .index =>
    { kind := requires invalid
      text := "num is the index of an argument the method's signature declares, this first; in \
        a method with a variable-length argument list, of one of the fixed arguments"
      sources :=
        [ .text (std .III [3, 61] "Correctness, sentence 1")
        , .text (std .III [3, 61] "Description, paragraph 2")
        , .text (std .III [3, 19] "Description, last paragraph (\"the arg0 parameter/this pointer is accessed as argument 0\")")
        , .text (std .I [12, 3, 2, 2] "paragraph 1 (\"Both arrays start at 0\")")
        , .text (std .I [12, 3, 2, 3] "last paragraph (\"only these can be accessed directly using the ldarg, starg, and ldarga instructions\")")
        , .text (std .I [8, 6, 1, 5] "the note on argument numbering")
        , .finding (.own .varargIndex) ] }
  | .correct =>
    { kind := requires invalid
      text := "the value's type is verifier-assignable-to the argument's type, or the value is \
        a native int and the argument's type is a managed pointer type"
      sources :=
        [ .text (std .III [3, 61] "Correctness, sentence 2")
        , .text (std .III [3, 61] "Description, paragraph 1, sentence 2")
        , .text (std .III [3, 61] "Verifiability")
        , .text (std .III [1, 6] "paragraph 2 (\"Correct CIL also allows a native int to be passed as a byref (&)\")")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9")
        , .finding (.own .stargCorrectness)
        , .finding (.own .typedrefTable) ]
        ++ LoadsStores.relationFindings.map .finding
      leftOut := some "That the garbage collector then tracks the value is a matter of execution, not of types." }
  | .verifiable =>
    { kind := requires unverifiable
      text := "the value's type is verifier-assignable-to the argument's type"
      sources :=
        [ .text (std .III [3, 61] "Verifiability")
        , .text (std .III [3, 61] "Description, paragraph 1, sentence 2")
        , .text (std .III [1, 6] "paragraph 2 (\"as with the starg (§III.3.61) instruction, is determined by the verifier-assignable-to relation\")")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9")
        , .text (std .I [8, 3, 1] "sentence 1")
        , .finding (.own .stargCorrectness)
        , .finding (.own .typedrefTable) ]
        ++ LoadsStores.relationFindings.map .finding }
  | .result =>
    { kind := defines
      text := "the value is popped, and control falls through"
      sources :=
        [ .text (std .III [3, 61] "Stack Transition")
        , .text (std .III [3, 61] "Description, paragraph 1, sentence 1")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "The state does not record that the argument was written, where an \
        address stored in it came from, or that it now holds this. The Verifiability paragraph \
        of call (§III.3.19) and item 6 of that of newobj for a delegate (§III.4.21) ask that the \
        body \"does not contain starg.s 0, starg 0 or ldarga.s 0, ldarga 0\": that is a \
        condition on a whole method. The truncation and rounding of the value (Description, \
        paragraph 3, and §III.1.1.1) are matters of execution, not of types." }

instance : Clauses Clause LoadsStores.Cited where
  info := Clause.info
  all :=
    [ .early, .sourceThis, .transport, .stack, .notControlled, .index, .correct, .verifiable
    , .result ]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .early <|
  .test .sourceThis <|
  .note .transport <|
  .bind .stack <|
  .test .notControlled <|
  .bind .index <|
  .test .correct <|
  .test .verifiable <|
  .done .result

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `args`: the types
of the method's arguments, `this` first for an instance method, the fixed arguments only;
`uninitThis`: argument 0 is an uninitialized `this` here; `num`: the operand;
`topIsUninitThis`: the value on top of the stack is one; `s`: the state before the
instruction; `d`: a decision of verifier-assignable-to for the value and the argument. "A
native int" is the stack type native int, and "a byref (&)" an argument whose type is a
managed pointer type (`managed`). -/
def rule (p : Program) (rd : Reading) (args : List Ty) (uninitThis : Bool) (num : Nat)
    (topIsUninitThis : Bool) (s : State Ty) [d : Decision p rd s.stack.head? args[num]?] :
    Rule Clause (Succ Ty) shape :=
  .test Clause.early (num ≠ 0 ∨ uninitThis = false) <|
  .test Clause.sourceThis (s.stack = [] ∨ topIsUninitThis = false) <|
  .note Clause.transport <|
  .bind Clause.stack s.stack.head?.attach fun ⟨v, hv⟩ =>
  .test Clause.notControlled (controlled v = false) <|
  .bind Clause.index args[num]?.attach fun ⟨t, ht⟩ =>
  letI := d ⟨v, hv⟩ ⟨t, ht⟩
  .test Clause.correct (VerifierIn p rd v t ∨ (v = .integer .native false ∧ managed rd t = true)) <|
  .test Clause.verifiable (VerifierIn p rd v t) <|
  .done Clause.result (.fallThrough (s.withStack s.stack.tail))

def family : Family Clause where
  name := "starg"
  forms := ["starg num", "starg.s num"]
  parameters := "the index of the argument"
  describedIn := std .III [3, 61] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .varargIndex, .own .overwriteUninitThis, .own .stargCorrectness
       , .own .storeUninitThis, .own .byrefTransport, .own .typedrefTable, .own .controlledUse ]
        ++ LoadsStores.relationFindings) = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker on the program `Siblings.program` of `Codicil/Types/Laws.lean`, in which
two classes, `left` and `right`, extend System.Object, here `root`. Each takes a decision of
verifier-assignable-to that is built from a proof. Lean's kernel checks each by evaluation. A
passing example shows only that the checker agrees with what its author expected. -/

namespace Examples

open Siblings LoadsStores.Examples

/-- A store to argument 0, whose type is `arg`, of the value `v`, over a null. -/
def run (arg v : Ty) (d : Decision program .working (some v) (some arg))
    (uninitThis topIsUninitThis : Bool := false) : Result Clause (Succ Ty) :=
  (@rule program .working [arg] uninitThis 0 topIsUninitThis ⟨[v, .null]⟩ d).run

-- A class to its base class, null to a class, an int32 to a bool, a byref to a byref.
example : run root left (yes upper.1) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : run root .null (yes (.nullRef rfl)) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : run .boolean (.integer .w32 false) (yes (.assignment (.representation rfl)))
    = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : run (.byref left) (.byref left) (yes .equal) = .ok (.fallThrough ⟨[.null]⟩) := by decide

-- A class to an unrelated class: invalid, by the working choice of finding F-109. The
-- rejection rests on every finding that the two failed clauses cite, those on the shared
-- definitions included.
example : (run right left (no incomparable.1)).failed = [.correct, .verifiable] := by decide
example : (run right left (no incomparable.1)).verdict? = some .invalid := by decide
example : (run right left (no incomparable.1)).restsOn shape
    = [.own .stargCorrectness, .own .typedrefTable] ++ LoadsStores.relationFindings := by decide

-- A native int to a managed pointer argument: correct, and unverifiable.
example : (run (.byref left) (.integer .native false) (no (native_not_byref left))).failed
    = [.verifiable] := by decide
example : (run (.byref left) (.integer .native false) (no (native_not_byref left))).verdict?
    = some .unverifiable := by decide

-- A native int to an argument that is not a managed pointer has no such permission.
example : (run left (.integer .native false) (no native_not_left)).failed
    = [.correct, .verifiable] := by decide

-- A typed reference to an argument of type typedref: accepted (F-112). An accepted store
-- rests on the findings that have a reading which rejects more: two of the loads and stores
-- (F-111 and F-112), and seven on the shared definitions (F-011, F-037, F-044, F-045, F-047,
-- F-049 and F-051).
example : run .typedref .typedref (yes .equal) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : (run .typedref .typedref (yes .equal)).restsOn shape
    = [ .own .byrefTransport, .own .typedrefTable, .ldind .unmanagedPointer
      , .types .reducedItself, .types .callingConvention, .types .immediateBaseClass
      , .types .voidResult, .types .methodPointerLocations, .types .signatureDirections ] := by
  decide

-- A controlled-mutability managed pointer to a managed pointer argument (F-116).
example : (run (.byref left) (.controlled left)
      (no (controlled_not_verifier_byref program left left))).failed
    = [.notControlled, .correct, .verifiable] := by decide
example : (run (.byref left) (.controlled left)
      (no (controlled_not_verifier_byref program left left))).verdict? = some .invalid := by decide

-- A store over an uninitialized this (F-108), and the store of one (F-110). Without the
-- marks, which is what the other readings would come to, the same store is accepted: it is
-- the first example above.
example : (run root left (yes upper.1) (uninitThis := true)).failed = [.early] := by decide
example : (run root left (yes upper.1) (uninitThis := true)).verdict? = some .unverifiable := by
  decide
example : (run root left (yes upper.1) (uninitThis := true)).restsOn shape
    = [.own .overwriteUninitThis] := by decide
example : (run root left (yes upper.1) (topIsUninitThis := true)).failed = [.sourceThis] := by
  decide
example : (run root left (yes upper.1) (topIsUninitThis := true)).verdict?
    = some .unverifiable := by decide
example : (run root left (yes upper.1) (topIsUninitThis := true)).restsOn shape
    = [.own .storeUninitThis] := by decide

/-- `run` under the reading given, without the marks for an uninitialized `this`. -/
def runIn (rd : Reading) (arg v : Ty) (d : Decision program rd (some v) (some arg)) :
    Result Clause (Succ Ty) :=
  (@rule program rd [arg] false 0 false ⟨[v, .null]⟩ d).run

-- Finding F-011: a native int to an argument of type int32*, accepted under the working
-- choice, and invalid under the reading that keeps an unmanaged pointer type apart.
example : runIn .working (.unmanaged (.integer .w32 false)) (.integer .native false) (yes .equal)
    = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : (runIn .unmanagedAsOwnType (.unmanaged (.integer .w32 false)) (.integer .native false)
    (no (native_not_unmanaged _))).failed = [.correct, .verifiable] := by decide
example : (runIn .unmanagedAsOwnType (.unmanaged (.integer .w32 false)) (.integer .native false)
    (no (native_not_unmanaged _))).verdict? = some .invalid := by decide

/-- int32*&. -/
def ptrRef : Ty := .byref (.unmanaged (.integer .w32 false))
/-- native int&. -/
def nativeRef : Ty := .byref (.integer .native false)

-- Finding F-011: the address of an argument of type int32*, as ldarga pushes it
-- (`Ldarga.lean`), stored to an argument of type int32*&. Under the working choice the address
-- is a native int&, which is also the verification type of int32*&, by the maintainer's
-- decision of 2026-12-21. Under the two other readings it is an int32*&. All three accept it.
example : runIn .working ptrRef nativeRef (yes .equal) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : runIn .unmanagedNativeAtIntermediate ptrRef ptrRef (yes .equal)
    = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : runIn .unmanagedAsOwnType ptrRef ptrRef (yes .equal)
    = .ok (.fallThrough ⟨[.null]⟩) := by decide

-- The same address stored to an argument of type native int&: accepted under the working
-- choice, and invalid under the two other readings (F-109).
example : runIn .working nativeRef nativeRef (yes .equal) = .ok (.fallThrough ⟨[.null]⟩) := by
  decide
example : (runIn .unmanagedNativeAtIntermediate nativeRef ptrRef
    (no (byref_not_byref (by decide)))).failed = [.correct, .verifiable] := by decide
example : (runIn .unmanagedNativeAtIntermediate nativeRef ptrRef
    (no (byref_not_byref (by decide)))).verdict? = some .invalid := by decide
example : (runIn .unmanagedAsOwnType nativeRef ptrRef
    (no (byref_not_byref (by decide)))).failed = [.correct, .verifiable] := by decide
example : (runIn .unmanagedAsOwnType nativeRef ptrRef
    (no (byref_not_byref (by decide)))).verdict? = some .invalid := by decide

-- The mark on argument 0 does not concern a store to another argument.
example : (@rule program .working [root, root] true 1 false ⟨[left]⟩ (yes upper.1)).run
    = .ok (.fallThrough ⟨[]⟩) := by decide

-- An empty stack, whatever the mark on the value says, and an index past the last argument.
example : (@rule program .working [left] false 0 true ⟨[]⟩ (noTop _)).run.failed = [.stack] := by
  decide
example : (@rule program .working [left] false 0 false ⟨[]⟩ (noTop _)).run.failed = [.stack] := by
  decide
example : (@rule program .working [left] false 1 false ⟨[left]⟩ (noSlot _)).run.failed
    = [.index] := by decide
example : (@rule program .working [left] false 1 false ⟨[left]⟩ (noSlot _)).run.verdict?
    = some .invalid := by decide

-- On an empty stack a bad index is not reported: the index line needs the stack line.
example : (@rule program .working [] false 0 false ⟨[]⟩ (noTop _)).run.failed = [.stack] := by
  decide

end Examples

end Codicil.Starg
