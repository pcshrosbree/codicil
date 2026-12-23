import Codicil.Families.LoadsStores

/-!
# stloc — pop value from stack to local variable (§III.3.63)

The rule asks that the operand be at most 65534 and the index of a local variable, that the
stack hold a value, and that the value's type be verifier-assignable-to the variable's type.
A value that fails the last condition makes the instruction unverifiable. Unlike the section
on `starg`, §III.3.63 names no store that is correct and not verifiable. The rule also
rejects a controlled-mutability managed pointer and an uninitialized `this`; the mark for
the second is an input.

Verifier-assignable-to is `VerifierIn` of `Codicil/Types/Relations.lean`, under the reading
the rule is given; the rule takes a decision of it for the two types it looks up. The clause
that tests it cites the findings on the shared definitions that it depends on
(`LoadsStores.relationFindings`).

The stack is looked up before the local variable. Neither lookup depends on the other; the
format puts one above the other, so on an empty stack a bad index is not reported.

What is left out: the state has no record of which local variables have been assigned. That
a verifiable method has its `localsinit` flag set (§III.1.8.1.1, paragraph 2) is a condition
on a whole method, which §III.3.63 does not repeat.

The rule was reconciled from the drafts of two authors, and compared with a third draft,
written before theirs and not shown to them.
-/

namespace Codicil.Stloc

open Codicil Codicil.Types
open Codicil.LoadsStores (controlled Decision)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | range | sourceThis | transport | stack | notControlled | index | verifiable | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo LoadsStores.Cited
  | .range =>
    { kind := requires invalid
      text := "indx is at most 65534"
      sources := [ .text (std .III [3, 63] "Correctness, sentence 2") ] }
  | .sourceThis =>
    { kind := requires unverifiable
      text := "the value is not an uninitialized this"
      sources := [ .text LoadsStores.uninitThis, .finding (.own .storeUninitThis) ]
      leftOut := some "That the value is an uninitialized this is an input of the rule. The \
        state does not carry it: a stack slot would have to be marked when ldarg loads one." }
  | .transport =>
    { kind := allows
      text := "a byref or a typed reference may be stored to a local variable"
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
        [ .text (std .III [3, 63] "Stack Transition")
        , .text LoadsStores.diagram
        , .text LoadsStores.stackHolds ] }
  | .notControlled =>
    { kind := requires invalid
      text := "the value is not a controlled-mutability managed pointer"
      sources := [ .text LoadsStores.controlledUses, .finding (.own .controlledUse) ] }
  | .index =>
    { kind := requires invalid
      text := "indx is the index of a local variable of the method"
      sources :=
        [ .text (std .III [3, 63] "Correctness, sentence 1")
        , .text (std .III [3, 63] "Description, paragraph 1, sentence 1")
        , .text (std .I [12, 3, 2, 2] "paragraph 1 (\"Both arrays start at 0\")")
        , .finding (.own .shortFormLow) ] }
  | .verifiable =>
    { kind := requires unverifiable
      text := "the value's type is verifier-assignable-to the local variable's type"
      sources :=
        [ .text (std .III [3, 63] "Verifiability")
        , .text (std .III [3, 63] "Description, paragraph 1, sentence 2")
        , .text (std .III [1, 8, 1, 2, 3] "paragraph 2 and rules 1-9")
        , .text (std .I [12, 3, 2] "the item \"A local variable array\" (\"a particular slot shall be used in a type consistent way\")")
        , .text (std .I [8, 3, 1] "sentence 1")
        , .finding (.own .stlocMatch) ]
        ++ LoadsStores.relationFindings.map .finding }
  | .result =>
    { kind := defines
      text := "the value is popped, and control falls through"
      sources :=
        [ .text (std .III [3, 63] "Stack Transition")
        , .text (std .III [3, 63] "Description, paragraph 1, sentence 1")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "The state does not record that the local variable has been assigned, \
        which a definite-assignment analysis would need (finding F-006 of ldloc), where an \
        address stored in it came from, or that it now holds this. The truncation and rounding \
        of the value (Description, paragraph 2, and §III.1.1.1) are matters of execution, not of types." }

instance : Clauses Clause LoadsStores.Cited where
  info := Clause.info
  all :=
    [.range, .sourceThis, .transport, .stack, .notControlled, .index, .verifiable, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .range <|
  .test .sourceThis <|
  .note .transport <|
  .bind .stack <|
  .test .notControlled <|
  .bind .index <|
  .test .verifiable <|
  .done .result

/-- `p`: the program; `rd`: the reading of the shared definitions in force; `locals`: the
types of the method's local variables; `indx`: the operand; `topIsUninitThis`: the value on
top of the stack is an uninitialized `this`; `s`: the state before the instruction; `d`: a
decision of verifier-assignable-to for the value and the local variable. -/
def rule (p : Program) (rd : Reading) (locals : List Ty) (indx : Nat)
    (topIsUninitThis : Bool) (s : State Ty) [d : Decision p rd s.stack.head? locals[indx]?] :
    Rule Clause (Succ Ty) shape :=
  .test Clause.range (indx ≤ 65534) <|
  .test Clause.sourceThis (s.stack = [] ∨ topIsUninitThis = false) <|
  .note Clause.transport <|
  .bind Clause.stack s.stack.head?.attach fun ⟨v, hv⟩ =>
  .test Clause.notControlled (controlled v = false) <|
  .bind Clause.index locals[indx]?.attach fun ⟨t, ht⟩ =>
  letI := d ⟨v, hv⟩ ⟨t, ht⟩
  .test Clause.verifiable (VerifierIn p rd v t) <|
  .done Clause.result (.fallThrough (s.withStack s.stack.tail))

def family : Family Clause where
  name := "stloc"
  forms := ["stloc indx", "stloc.s indx", "stloc.0", "stloc.1", "stloc.2", "stloc.3"]
  parameters := "the index of the local variable"
  describedIn := std .III [3, 63] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .storeUninitThis, .own .byrefTransport, .own .stlocMatch, .own .controlledUse
       , .own .shortFormLow ]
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

/-- A store to local variable 0, whose type is `var`, of the value `v`, over a null. -/
def run (var v : Ty) (d : Decision program .working (some v) (some var))
    (topIsUninitThis : Bool := false) : Result Clause (Succ Ty) :=
  (@rule program .working [var] 0 topIsUninitThis ⟨[v, .null]⟩ d).run

-- A class to its base class, null to a class, an int32 to a bool, a byref to a byref.
example : run root left (yes upper.1) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : run root .null (yes (.nullRef rfl)) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : run .boolean (.integer .w32 false) (yes (.assignment (.representation rfl)))
    = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : run (.byref left) (.byref left) (yes .equal) = .ok (.fallThrough ⟨[.null]⟩) := by decide

-- A class to an unrelated class: unverifiable, by the working choice of finding F-021. The
-- rejection rests on every finding that the failed clause cites, those on the shared
-- definitions included.
example : (run right left (no incomparable.1)).failed = [.verifiable] := by decide
example : (run right left (no incomparable.1)).verdict? = some .unverifiable := by decide
example : (run right left (no incomparable.1)).restsOn shape
    = .own .stlocMatch :: LoadsStores.relationFindings := by decide

-- A native int to a managed pointer variable: unverifiable, like any other mismatch.
example : (run (.byref left) (.integer .native false) (no (native_not_byref left))).failed
    = [.verifiable] := by decide

-- An accepted store rests on the findings that have a reading which rejects more: three of the
-- loads and stores (F-111, F-302 and F-021), and seven on the shared definitions (F-011, F-037,
-- F-044, F-045, F-047, F-049 and F-051).
example : (run root left (yes upper.1)).restsOn shape
    = [ .own .byrefTransport, .own .shortFormLow, .own .stlocMatch, .ldind .unmanagedPointer
      , .types .reducedItself, .types .callingConvention, .types .immediateBaseClass
      , .types .voidResult, .types .methodPointerLocations, .types .signatureDirections ] := by
  decide

-- A controlled-mutability managed pointer to a managed pointer variable: invalid (F-116).
-- The third draft had no clause on these pointers. Its types did not tell one from another
-- managed pointer; applied to these types, its rule gives unverifiable.
example : (run (.byref left) (.controlled left)
      (no (controlled_not_verifier_byref program left left))).failed
    = [.notControlled, .verifiable] := by decide
example : (run (.byref left) (.controlled left)
      (no (controlled_not_verifier_byref program left left))).verdict? = some .invalid := by decide

-- The store of an uninitialized this (F-110). Without the mark, which is what the other
-- reading would come to, the same store is accepted: it is the first example above.
example : (run root left (yes upper.1) (topIsUninitThis := true)).failed = [.sourceThis] := by
  decide
example : (run root left (yes upper.1) (topIsUninitThis := true)).verdict?
    = some .unverifiable := by decide
example : (run root left (yes upper.1) (topIsUninitThis := true)).restsOn shape
    = [.own .storeUninitThis] := by decide

/-- A value type. -/
def v : Ty := .named .value 9 .nil

-- What ldarg.0 pushes in a virtual method of the value type, stored to a local variable of
-- type v&, under the two answers to finding F-102: a managed pointer to the value is
-- accepted, and its boxed form is unverifiable.
example : run (.byref v) (.byref v) (yes .equal) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : (run (.byref v) (.boxed v) (no (boxed_not_byref v v))).failed = [.verifiable] := by
  decide

/-- `run` under the reading given, without the mark for an uninitialized `this`. -/
def runIn (rd : Reading) (var v : Ty) (d : Decision program rd (some v) (some var)) :
    Result Clause (Succ Ty) :=
  (@rule program rd [var] 0 false ⟨[v, .null]⟩ d).run

/-- int32. -/
def i32 : Ty := .integer .w32 false
/-- int64. -/
def i64 : Ty := .integer .w64 false
/-- native int. -/
def native : Ty := .integer .native false

-- Finding F-011: a native int to a local variable of type int32*. The working choice and the
-- reading that translates at the intermediate type accept it; the reading that keeps an
-- unmanaged pointer type apart does not.
example : runIn .working (.unmanaged i32) native (yes .equal) = .ok (.fallThrough ⟨[.null]⟩) := by
  decide
example : runIn .unmanagedNativeAtIntermediate (.unmanaged i32) native
    (yes (.assignment (.representation rfl))) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : (runIn .unmanagedAsOwnType (.unmanaged i32) native (no (native_not_unmanaged _))).failed
    = [.verifiable] := by decide

-- Finding F-011: the address of a local variable of type int32*, as ldloca pushes it
-- (`Ldloca.lean`), stored to a local variable of type int32*&. Under the working choice the
-- address is a native int&, which is also the verification type of int32*&, by the maintainer's
-- decision of 2026-12-21. Under the two other readings it is an int32*&. All three accept it.
example : runIn .working (.byref (.unmanaged i32)) (.byref native) (yes .equal)
    = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : runIn .unmanagedNativeAtIntermediate (.byref (.unmanaged i32)) (.byref (.unmanaged i32))
    (yes .equal) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : runIn .unmanagedAsOwnType (.byref (.unmanaged i32)) (.byref (.unmanaged i32))
    (yes .equal) = .ok (.fallThrough ⟨[.null]⟩) := by decide

-- The same address stored to a local variable of type native int&: accepted under the working
-- choice, and unverifiable under the two other readings.
example : runIn .working (.byref native) (.byref native) (yes .equal)
    = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : (runIn .unmanagedNativeAtIntermediate (.byref native) (.byref (.unmanaged i32))
    (no (byref_not_byref (by decide)))).failed = [.verifiable] := by decide
example : (runIn .unmanagedNativeAtIntermediate (.byref native) (.byref (.unmanaged i32))
    (no (byref_not_byref (by decide)))).verdict? = some .unverifiable := by decide
example : (runIn .unmanagedAsOwnType (.byref native) (.byref (.unmanaged i32))
    (no (byref_not_byref (by decide)))).failed = [.verifiable] := by decide
example : (runIn .unmanagedAsOwnType (.byref native) (.byref (.unmanaged i32))
    (no (byref_not_byref (by decide)))).verdict? = some .unverifiable := by decide

-- A consequence of the decision: the address of a local variable of type int64* stored to a
-- local variable of type int32*&. Accepted under the working choice, where the address is a
-- native int&, and unverifiable under the two other readings, where it is an int64*&.
example : runIn .working (.byref (.unmanaged i32)) (.byref (verification (.unmanaged i64)))
    (yes .equal) = .ok (.fallThrough ⟨[.null]⟩) := by decide
example : (runIn .unmanagedNativeAtIntermediate (.byref (.unmanaged i32)) (.byref (.unmanaged i64))
    (no (byref_not_byref (by decide)))).failed = [.verifiable] := by decide
example : (runIn .unmanagedAsOwnType (.byref (.unmanaged i32)) (.byref (.unmanaged i64))
    (no (byref_not_byref (by decide)))).failed = [.verifiable] := by decide

-- Finding F-030: an int32[] to a local variable whose type is the general array of rank 1 of
-- int32. Unverifiable under the working choice, accepted where rule 6 covers vectors.
example : (runIn .working (.array (.general 0) i32) (.array .vector i32)
    (no (vector_not_general _ _ _))).failed = [.verifiable] := by decide
example : runIn .vectorsInRule6 (.array (.general 0) i32) (.array .vector i32)
    (yes (.assignment (.compatible (.ordinary rfl rfl (.arrays (by decide) (.bits rfl))))))
    = .ok (.fallThrough ⟨[.null]⟩) := by decide

-- Finding F-032, which no clause of this rule cites: a controlled-mutability pointer to a managed pointer
-- variable fails the same clauses under the working choice and under the reading that treats
-- it as an ordinary managed pointer.
example : (runIn .working (.byref left) (.controlled left) (no (controlled_not_byref _ _))).failed
    = [.notControlled, .verifiable] := by decide
example : (runIn .controlledAsOrdinary (.byref left) (.controlled left)
    (no (controlled_not_byref _ _))).failed = [.notControlled, .verifiable] := by decide

-- An empty stack, whatever the mark on the value says.
example : (@rule program .working [left] 0 true ⟨[]⟩ (noTop _)).run.failed = [.stack] := by decide
example : (@rule program .working [left] 0 false ⟨[]⟩ (noTop _)).run.failed = [.stack] := by decide
example : (@rule program .working [left] 0 false ⟨[]⟩ (noTop _)).run.verdict?
    = some .invalid := by decide

-- The limit on the index, on both sides: 65534 is in range, 65535 and 65536 are not.
example : (@rule program .working [] 65534 false ⟨[left]⟩ (noSlot _)).run.failed
    = [.index] := by decide
example : (@rule program .working [] 65535 false ⟨[left]⟩ (noSlot _)).run.failed
    = [.range, .index] := by decide
example : (@rule program .working [] 65536 false ⟨[left]⟩ (noSlot _)).run.failed
    = [.range, .index] := by decide

-- On an empty stack a bad index is not reported: the index line needs the stack line.
example : (@rule program .working [] 0 false ⟨[]⟩ (noTop _)).run.failed = [.stack] := by decide

end Examples

end Codicil.Stloc
