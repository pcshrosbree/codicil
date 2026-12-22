import Codicil.Families.Branches

/-!
# endfilter — end exception handling filter clause (§III.3.34)

The rule asks that `endfilter` be the last instruction of a filter, and for one item on the stack,
an int32. A value of another type is invalid, a native int included; more than one item is
unverifiable. Control goes back to the exception mechanism.

The rule rejects every object reference and every managed pointer as invalid, and so has no clause
on the uninitialized `this` or on the controlled-mutability managed pointer.

What is left out: whether the value is 0 or 1 (finding F-216), and what §III.3.34 asks of the filter
as a whole.
-/

namespace Codicil.Endfilter

open Codicil Codicil.Types Codicil.Branches

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## Clauses -/

inductive Clause where
  | last | pop | operand | onlyItem | value | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .last =>
    { kind := requires invalid
      text := "the instruction is within a filter, and the next instruction begins where the filter \
        ends"
      sources :=
        [ .text (std .I [12, 4, 2, 8, 2, 5] "source, rule 1 (\"Shall appear as the lexically last instruction in the filter.\")")
        , .text (std .III [3, 34] "Description, paragraph 2 (\"The endfilter shall be the (lexically) last instruction in the filter’s code block\")")
        , .text (std .III [3, 34] "Correctness (\"Correct CIL guarantees the control transfer restrictions specified above.\")") ]
      leftOut := some "That a filter has an endfilter even if no path reaches it, that control \
        enters a filter at its first instruction, and that no try block is within a filter are \
        conditions on the method and its exception table, and not on this instruction." }
  | .pop =>
    { kind := requires invalid
      text := "the stack holds an item, value"
      sources :=
        [ .text (std .III [3, 34] "Stack Transition")
        , .text LoadsStores.diagram
        , .text LoadsStores.stackHolds ] }
  | .operand =>
    { kind := requires invalid
      text := "value is an int32"
      sources :=
        [ .text (std .III [3, 34] "Description, sentence 2 (\"value (which shall be of type int32 and one of a specific set of values) is returned from the filter clause\")")
        , .text (std .III [3, 34] "Verifiability (\"The stack shall contain exactly one item (of type int32).\")") ]
        ++ kindPlaces ++
        [ .finding (.own .endfilterType), .finding (.own .untrackedOperand)
        , .finding (.numeric .genericOperand) ] }
  | .onlyItem =>
    { kind := requires unverifiable
      text := "nothing is on the stack beneath value"
      sources :=
        [ .text (std .III [3, 34] "Verifiability (\"The stack shall contain exactly one item (of type int32).\")")
        , .finding (.own .endfilterOnlyItem) ] }
  | .value =>
    { kind := allows
      text := "value is not shown to be 0 or 1"
      sources :=
        [ .text (std .III [3, 34] "Description, the list, and the sentence after it (\"The result of using any other integer value is unspecified.\")")
        , .text (std .III [1, 8, 1, 1] "the paragraph on data values (\"does not take advantage of any data values\")")
        , .finding (.own .filterValue) ]
      leftOut := some "That value is exception_continue_search (0) or exception_execute_handler \
        (1). The types on the stack do not show it." }
  | .result =>
    { kind := defines
      text := "control goes back to the exception mechanism; there is no fall through"
      sources :=
        [ .text (std .III [3, 34] "Description, paragraph 2 (\"After executing the endfilter instruction, control logically flows back to the CLI exception handling mechanism.\")")
        , .text (std .I [12, 4, 2, 8, 2, 5] "target, rule 1")
        , .text noFallThrough
        , .finding (.own .noPathAfter) ] }

instance : Clauses Clause Cited where
  info := Clause.info
  all := [.last, .pop, .operand, .onlyItem, .value, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .last <|
  .bind .pop <|
  .test .operand <|
  .test .onlyItem <|
  .note .value <|
  .done .result

/-- `table`: the method's exception table; `address`: that of the instruction; `next`: that of the
instruction after it; `s`: the state before the instruction. -/
def rule {Tok : Type} (table : Exceptions.Table Tok) (address next : Nat) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.last (Exceptions.endfilterSource table address next = true) <|
  .bind Clause.pop (top1 s.stack) fun (value, rest) =>
  .test Clause.operand (kindIn [.int32] value = true) <|
  .test Clause.onlyItem (rest = []) <|
  .note Clause.value <|
  .done Clause.result exits

def family : Family Clause where
  name := "endfilter"
  forms := ["endfilter"]
  parameters := "none"
  describedIn := std .III [3, 34] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      [ .own .endfilterType, .own .untrackedOperand, .numeric .genericOperand
      , .own .endfilterOnlyItem, .own .filterValue, .own .noPathAfter ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. A stack is written top first. -/

namespace Examples

open Codicil.Numeric (int32 int64 nativeInt)
open Codicil.Numeric.Examples (cls ptr ftn value columns)
open Codicil.Branches.Examples (ok inv)

/-- A protected block over 0 and 1, a filter over 2 and 3, and its handler over 4 and 5. -/
def table : Exceptions.Table Nat := [⟨0, 2, 4, 2, .filtered 2⟩]

/-- The rule at the address 3, the last of the filter, unless another is given. Each instruction is
one byte long. -/
def run (stack : List Ty) (address : Nat := 3) : Result Clause (Succ Ty) :=
  (rule table address (address + 1) ⟨stack⟩).run

-- Accepted: one int32, or a type of a location that loads as one.
example : run [int32] = .ok ⟨none, []⟩ := by decide
example : run [.boolean] = .ok ⟨none, []⟩ := by decide

-- The place: not the last instruction of the filter, in the protected block, at the end of the
-- handler, and in no block.
example : (run [int32] (address := 2)).failed = [.last] := by decide
example : (run [int32] (address := 1)).failed = [.last] := by decide
example : (run [int32] (address := 5)).failed = [.last] := by decide
example : (run [int32] (address := 6)).failed = [.last] := by decide
example : (run [int32] (address := 2)).verdict? = some .invalid := by decide

-- The last instruction is the one the filter ends after, and not one that begins at its last byte:
-- an endfilter at 2 that is two bytes long.
example : (rule table 2 4 ⟨[int32]⟩).run = .ok ⟨none, []⟩ := by decide

-- The depth of the stack: none is too few, and invalid; two are too many, and unverifiable.
example : (run []).failed = [.pop] := by decide
example : (run []).verdict? = some .invalid := by decide
example : (run [int32, int32]).failed = [.onlyItem] := by decide
example : (run [int32, int32]).verdict? = some .unverifiable := by decide
example : (run [int32, int32]).restsOn shape = [.own .endfilterOnlyItem] := by decide

-- The type of the value, for each of the six kinds, in the order int32, int64, native int, F, &
-- and O: int32 only. So a native int is invalid, as finding F-127 of the numeric instructions
-- supposes of the value that shl gives under one of its readings.
example : columns.map (fun t => (run [t]).verdict?) = [ok, inv, inv, inv, inv, inv] := by decide
example : (run [nativeInt]).failed = [.operand] := by decide
example : (run [nativeInt, int32]).failed = [.operand, .onlyItem] := by decide
example : (run [nativeInt, int32]).verdict? = some .invalid := by decide

-- A generic parameter (F-129), a value type (F-201) and a method pointer: invalid.
example : (run [.param 0]).failed = [.operand] := by decide
example : (run [value]).failed = [.operand] := by decide
example : (run [ftn]).failed = [.operand] := by decide

-- An accepted endfilter rests on the readings that reject more: that the value be shown to be 0 or
-- 1, and that there be a path to the next instruction. The other reading of finding F-129 that
-- rejects more is about boxed generic parameters, which endfilter does not take; the list is made
-- from the clauses, and names the finding all the same.
example : (run [int32]).restsOn shape
    = [.numeric .genericOperand, .own .filterValue, .own .noPathAfter] := by decide

end Examples

end Codicil.Endfilter
