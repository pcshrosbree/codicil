import Codicil.Families.LoadsStores

/-!
# ldarg — load argument onto the stack (§III.3.38)

The rule asks that the operand be the index of an argument the method declares, and pushes
the intermediate type of that argument's type. It takes the types of the arguments as
input, `this` first for an instance method, and the fixed arguments only for a method with
a variable-length argument list. Which type argument 0 has in a virtual method of a value
type is finding F-102, about that input.

There is no clause on the size of the operand. The long form carries an unsigned int16 and
the short form an unsigned int8, so a decoded index is at most 65535, and §III.3.38, unlike
the sections of the instructions on local variables, sets no lower limit.

The type pushed is `intermediateIn` of `Codicil/Types/Functions.lean`, under the reading the
rule is given. The clause on the result cites the two findings that the type depends on,
F-011 and F-037. Finding F-042 changes only the name of the type pushed for a
floating-point argument, and is not cited.

What is left out: the state has no mark for an uninitialized `this`, and does not record
that a value was loaded from argument 0.
-/

namespace Codicil.Ldarg

open Codicil Codicil.Types

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | receiver | index | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo LoadsStores.Cited
  | .receiver =>
    { kind := allows
      text := "an uninitialized this may be loaded"
      sources := [ .text LoadsStores.uninitThis, .finding (.own .loadUninitThis) ]
      leftOut := some "The value pushed is then an uninitialized this. The state has no mark \
        for one, so the rule cannot record it. To check later uses, the state would have to \
        carry the mark on a stack slot, and whether the base class constructor has been called \
        on the path so far." }
  | .index =>
    { kind := requires invalid
      text := "num is the index of an argument the method's signature declares, this first; in \
        a method with a variable-length argument list, of one of the fixed arguments"
      sources :=
        [ .text (std .III [3, 38] "Correctness")
        , .text (std .III [3, 38] "Description, paragraph 1, sentence 1, and paragraph 3")
        , .text (std .III [3, 19] "Description, last paragraph (\"the arg0 parameter/this pointer is accessed as argument 0\")")
        , .text (std .I [12, 3, 2, 2] "paragraph 1 (\"Both arrays start at 0\")")
        , .text (std .I [12, 3, 2, 3] "last paragraph (\"only these can be accessed directly using the ldarg, starg, and ldarga instructions\")")
        , .text (std .I [8, 6, 1, 5] "the note on argument numbering")
        , .finding (.own .varargIndex)
        , .finding (.own .shortFormLow) ] }
  | .result =>
    { kind := defines
      text := "the intermediate type of the argument's type is pushed, and control falls through"
      sources :=
        [ .text (std .III [3, 38] "Stack Transition")
        , .text (std .III [3, 38] "Description, paragraph 1, sentence 2, and paragraph 4")
        , .text (std .III [3, 38] "Verifiability")
        , .text (std .I [8, 7] "Definitions, \"The intermediate type of a type T\"")
        , .text LoadsStores.fallsThrough ]
        ++ LoadsStores.pushedFindings.map .finding
      leftOut := some "The state does not record that the value came from argument 0. The \
        Verifiability paragraph of call (§III.3.19) and item 6 of that of newobj for a delegate \
        (§III.4.21) ask whether an instance reference \"is the result of ldarg.s 0, ldarg 0 or \
        ldarg.0\". Nor does it record where an address came from or how long it lives. The \
        conversion of the value to its intermediate type is a matter of execution, not of types." }

instance : Clauses Clause LoadsStores.Cited where
  info := Clause.info
  all := [.receiver, .index, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .note .receiver <|
  .bind .index <|
  .done .result

/-- `rd`: the reading of the shared definitions in force; `args`: the types of the method's
arguments, `this` first for an instance method, the fixed arguments only; `num`: the
operand; `s`: the state before the instruction. -/
def rule (rd : Reading) (args : List Ty) (num : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .note Clause.receiver <|
  .bind Clause.index args[num]? fun t =>
  .done Clause.result (.fallThrough (s.push (intermediateIn rd t)))

def family : Family Clause where
  name := "ldarg"
  forms := ["ldarg num", "ldarg.s num", "ldarg.0", "ldarg.1", "ldarg.2", "ldarg.3"]
  parameters := "the index of the argument"
  describedIn := std .III [3, 38] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([.own .varargIndex, .own .loadUninitThis, .own .shortFormLow]
        ++ LoadsStores.pushedFindings) = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. -/

namespace Examples

/-- An instance method of a class (name 9) with parameters int16 and float32. -/
def args : List Ty := [.named .classType 9 .nil, .integer .w16 false, .f32]

def run (num : Nat) : Result Clause (Succ Ty) := (rule .working args num ⟨[.null]⟩).run

-- Argument 0 is this. An int16 is pushed as int32, and a float32 as F.
example : run 0 = .ok (.fallThrough ⟨[.named .classType 9 .nil, .null]⟩) := by decide
example : run 1 = .ok (.fallThrough ⟨[.integer .w32 false, .null]⟩) := by decide
example : run 2 = .ok (.fallThrough ⟨[.floating, .null]⟩) := by decide

-- An index past the last argument is invalid. In a method with a variable-length argument
-- list it may fall in the variable part, so the verdict rests on finding F-101. It rests on
-- finding F-302, on the short form, as well, which the same clause cites.
example : (run 3).failed = [.index] := by decide
example : (run 3).verdict? = some .invalid := by decide
example : (run 3).restsOn shape = [.own .varargIndex, .own .shortFormLow] := by decide
example : (run 65535).failed = [.index] := by decide

-- An accepted load rests on finding F-103: under its other reading the load of an
-- uninitialized this is rejected, and the rule cannot tell such a load from another. It
-- rests on finding F-302, under whose other reading ldarg.s 0 is rejected. It
-- rests as well on the two findings that the type pushed depends on, F-011 and F-037: each
-- has a reading under which some later store of the value is rejected.
example : (run 0).restsOn shape
    = [ .own .loadUninitThis, .own .shortFormLow, .ldind .unmanagedPointer
      , .types .reducedItself ] := by decide

-- Finding F-037: an argument whose type is an enumeration over bool is pushed as int32.
example : (rule .working [.boolEnum 9] 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.integer .w32 false]⟩) := by decide

-- An unmanaged pointer, under the three readings of finding F-011.
example : (rule .working [.unmanaged .boolean] 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.integer .native false]⟩) := by decide
example : (rule .unmanagedNativeAtIntermediate [.unmanaged .boolean] 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.integer .native false]⟩) := by decide
example : (rule .unmanagedAsOwnType [.unmanaged .boolean] 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.unmanaged .boolean]⟩) := by decide

-- this in a virtual method of a value type (name 9), under the two answers to finding
-- F-102: a managed pointer to the value, or its boxed form.
example : (rule .working [.byref (.named .value 9 .nil)] 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.byref (.named .value 9 .nil)]⟩) := by decide
example : (rule .working [.boxed (.named .value 9 .nil)] 0 ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.boxed (.named .value 9 .nil)]⟩) := by decide

end Examples

end Codicil.Ldarg
