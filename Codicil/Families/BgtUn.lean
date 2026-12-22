import Codicil.Families.Branches

/-!
# bgt.un — branch on greater than, unsigned or unordered (§III.3.9)

The rule asks that the offset be one the form can hold; for two operands on the stack, neither of
them a controlled-mutability managed pointer, each of one of the six types the operand type tables
name; and that Table III.4 admit the pair for `bgt.un`. A box marked ✗, or one that lists the tests of
equality only, makes the instruction invalid. Two object references are invalid, though the table
admits them for `cgt.un` (finding F-205). The target must be an instruction of the method, outside
any sequence that creates a delegate but for its start, and one that a branch may reach by the rules
on exception handling. Control falls through or goes to the target.

No clause is about shading: a box that admits an ordering branch is never shaded
(`Branches.ordering_not_shaded`). And none is about the uninitialized `this`: the rule rejects every
object reference as invalid already.

What is left out: which way the branch goes, the merge of states and the rules on fall through.
-/

namespace Codicil.BgtUn

open Codicil Codicil.Types Codicil.Branches
open Codicil.Numeric hiding Cited FindingId
open Codicil.LoadsStores (controlled)

/-- The section, for the clauses this family shares with others. -/
private def page : Page := { sect := [3, 9], name := "bgt.un" }

/-- The findings on Table III.4 that the branch depends on. -/
private def tableFindings : List Cited :=
  [ .numeric .sameType, .own .sameArray, .own .bgtUnObjects ]

/-! ## Clauses -/

inductive Clause where
  | offset | pop | notControlled | operands | table | target | delegate | source
  | protectedTarget | handlerTarget | result
  deriving DecidableEq, Repr

/-- The clause of the shared rule that says the same. -/
def Clause.shared : Clause → OrderingClause
  | .offset => .offset
  | .pop => .pop
  | .notControlled => .notControlled
  | .operands => .operands
  | .table => .table
  | .target => .target
  | .delegate => .delegate
  | .source => .source
  | .protectedTarget => .protectedTarget
  | .handlerTarget => .handlerTarget
  | .result => .result

/-- The name here of a clause of the shared rule. -/
def Clause.ofShared : OrderingClause → Clause
  | .offset => .offset
  | .pop => .pop
  | .notControlled => .notControlled
  | .operands => .operands
  | .table => .table
  | .target => .target
  | .delegate => .delegate
  | .source => .source
  | .protectedTarget => .protectedTarget
  | .handlerTarget => .handlerTarget
  | .result => .result

def Clause.info (c : Clause) : ClauseInfo Cited := binaryInfo page tableFindings c.shared.asEquality

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [.offset, .pop, .notControlled, .operands, .table, .target, .delegate, .source,
     .protectedTarget, .handlerTarget, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .offset <|
  .bind .pop <|
  .test .notControlled <|
  .bind .operands <|
  .bind .table <|
  .bind .target <|
  .test .delegate <|
  .test .source <|
  .test .protectedTarget <|
  .test .handlerTarget <|
  .done .result

/-- The instruction, as Table III.4 names it. The short form reads the table as its own. -/
def instruction : OffsetForm → CompareOp
  | .long => .bgt_un
  | .short => .bgt_un_s

/-- `form`: the long or the short form; `offset`: the operand; `site`: the method's instructions and
exception table, and the place of the branch; `s`: the state before the
instruction. -/
def rule {Tok : Type} (form : OffsetForm) (offset : Int) (site : Site Tok)
    (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.offset (Fits form offset) <|
  .bind Clause.pop (top2 s.stack) fun (value2, value1, rest) =>
  .test Clause.notControlled (controlled value1 = false ∧ controlled value2 = false) <|
  .bind Clause.operands (kindsOf value1 value2) fun (a, b) =>
  .bind Clause.table (compareFor (instruction form) a b) fun _ =>
  .bind Clause.target (validTarget site.code site.next offset) fun target =>
  .test Clause.delegate (target ∉ site.interior) <|
  .test Clause.source (Exceptions.branchSource site.table site.address target = true) <|
  .test Clause.protectedTarget (Exceptions.branchTarget1 site.table site.address target = true) <|
  .test Clause.handlerTarget (Exceptions.branchTarget2 site.table site.address target = true) <|
  .done Clause.result (.fallThroughOr target (s.withStack rest))

/-- The rule is the one the eight ordering branches share, for this instruction. -/
theorem rule_shared {Tok : Type} (form : OffsetForm) (offset : Int) (site : Site Tok)
    (s : State Ty) :
    rule form offset site s
      = orderingRule Clause.ofShared (instruction form) form offset site s :=
  rfl

def family : Family Clause where
  name := "bgt.un"
  forms := ["bgt.un target", "bgt.un.s target"]
  parameters := "the offset of the target, and the form (long or short)"
  describedIn := .standard .III [3, 9] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      [ .own .targetVerdict, .numeric .untrackedOperand, .numeric .methodPointer
      , .numeric .unmanagedKind, .numeric .genericOperand, .numeric .sameType
      , .own .sameArray, .own .bgtUnObjects
      , .exceptions .branchToTryStartStack, .exceptions .branchIntoTry ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. A stack is written top first:
`[value2, value1, …]`. The method is that of `Branches.Examples`: instructions at the addresses 0 to 11, a
protected block over 3 and 4 with a catch handler over 5 and 6, and the address 8 within a sequence
that creates a delegate. The branch is at the address 0 unless another is given, so an offset of 8
names the address 9. -/

namespace Examples

open Codicil.Numeric.Examples (cls ptr readonlyPtr star ftn value)
open Branches.Examples

/-- The rule on a stack. -/
def run (stack : List Ty) (offset : Int := 8) (address : Nat := 0) (form : OffsetForm := .long) :
    Result Clause (Succ Ty) := (rule form offset (site address) ⟨stack⟩).run

-- An accepted bgt.un: the two operands go, what is beneath them stays, and control falls through or
-- goes to the target in the same state.
example : run [.floating, .floating, .null] = .ok (.fallThroughOr 9 ⟨[.null]⟩) := by decide
example : run [int32, nativeInt] (form := .short) = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide

-- The instruction each form reads the table as.
example : instruction .long = .bgt_un ∧ instruction .short = .bgt_un_s := by decide

-- Table III.4 as the rule reads it, row by row. Each row is for one type of value1, and its six
-- outcomes are for value2 of type int32, int64, native int, F, & and O.
example : verdicts run int32 = [ok, inv, ok, inv, inv, inv] := by decide
example : verdicts run int64 = [inv, ok, inv, inv, inv, inv] := by decide
example : verdicts run nativeInt = [ok, inv, ok, inv, inv, inv] := by decide
example : verdicts run .floating = [inv, inv, inv, ok, inv, inv] := by decide
example : verdicts run ptr = [inv, inv, inv, inv, ok, inv] := by decide
example : verdicts run cls = [inv, inv, inv, inv, inv, inv] := by decide

-- The depth of the stack, on both sides: one item is too few, two are enough.
example : (run []).failed = [.pop] := by decide
example : (run [int32]).failed = [.pop] := by decide
example : (run [int32]).verdict? = some .invalid := by decide
example : run [int32, int32] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide

-- Two object references, and a native int with a managed pointer: the box lists the tests of
-- equality only.
example : (run [cls, .null]).failed = [.table] := by decide
example : (run [cls, .null]).verdict? = some .invalid := by decide
example : (run [ptr, nativeInt]).failed = [.table] := by decide
example : (run [ptr, nativeInt]).verdict? = some .invalid := by decide

-- Two managed pointers, whatever they point into (finding F-206).
example : run [.byref int64, ptr] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide

-- The question of finding F-205 is seen in what the rejection of two object references rests on.
-- The table admits the pair for cgt.un.
example : (run [cls, .null]).restsOn shape
    = [ .numeric .sameType, .own .sameArray, .own .bgtUnObjects ] := by decide
example : (compareFor .cgt_un .object .object).isSome = true := by decide

-- A controlled-mutability managed pointer, in either place: invalid.
example : (run [readonlyPtr, ptr]).failed = [.notControlled] := by decide
example : (run [ptr, readonlyPtr]).failed = [.notControlled] := by decide
example : (run [readonlyPtr, ptr]).verdict? = some .invalid := by decide

-- A method pointer has no kind (F-121): invalid, against both authors' drafts.
example : (run [ftn, ftn]).failed = [.operands] := by decide
example : (run [nativeInt, ftn]).failed = [.operands] := by decide
example : (run [ftn, int32]).verdict? = some .invalid := by decide

-- A generic parameter (F-129), a value type and a typed reference (F-007): invalid.
example : (run [.null, .param 1]).failed = [.operands] := by decide
example : (run [value, value]).failed = [.operands] := by decide
example : (run [.typedref, .typedref]).failed = [.operands] := by decide

-- An unmanaged pointer kept as its own type counts as a native int (F-122), and a type of a
-- location as the type that loading it gives.
example : run [star, nativeInt] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide
example : run [.boolean, .integer .w8 true] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide

-- The limits of the offset, on both sides, for each form. An offset within the limits that names no
-- instruction fails on the target.
example : (run [int32, int32] (offset := 127) (form := .short)).failed = [.target] := by decide
example : (run [int32, int32] (offset := 128) (form := .short)).failed = [.offset, .target] := by decide
example : (run [int32, int32] (offset := 128) (form := .long)).failed = [.target] := by decide
example : (run [int32, int32] (offset := 2147483648)).failed = [.offset, .target] := by decide
example : (run [int32, int32] (offset := 2147483648)).verdict? = some .invalid := by decide

-- The target: a branch back to the address 0, and one past the last instruction.
example : run [int32, int32] (offset := -1) = .ok (.fallThroughOr 0 ⟨[]⟩) := by decide
example : (run [int32, int32] (offset := 11)).failed = [.target] := by decide
example : (run [int32, int32] (offset := 11)).verdict? = some .invalid := by decide
example : (run [int32, int32] (offset := 11)).restsOn shape = [.own .targetVerdict] := by decide

-- To an address within a sequence that creates a delegate: unverifiable.
example : (run [int32, int32] (offset := 7)).failed = [.delegate] := by decide
example : (run [int32, int32] (offset := 7)).verdict? = some .unverifiable := by decide

-- Exception handling. To the first instruction of a protected block: accepted. To its second
-- instruction, into its handler, and out of it: invalid. Within it: accepted.
example : run [int32, int32] (offset := 2) = .ok (.fallThroughOr 3 ⟨[]⟩) := by decide
example : (run [int32, int32] (offset := 3)).failed = [.protectedTarget] := by decide
example : (run [int32, int32] (offset := 3)).verdict? = some .invalid := by decide
example : (run [int32, int32] (offset := 4)).failed = [.handlerTarget] := by decide
example : (run [int32, int32] (offset := 4)).verdict? = some .invalid := by decide
example : (run [int32, int32] (offset := 5) (address := 3)).failed = [.source] := by decide
example : (run [int32, int32] (offset := 5) (address := 3)).verdict? = some .invalid := by decide
example : run [int32, int32] (offset := 0) (address := 3) = .ok (.fallThroughOr 4 ⟨[]⟩) := by decide

-- A bad target does not hide a failure on the operands that finds no value; a line that has to find
-- a value and does not hides the target.
example : (run [readonlyPtr, ptr] (offset := 11)).failed = [.notControlled, .target] := by decide
example : (run [int32] (offset := 11)).failed = [.pop] := by decide
example : (run [cls, int32] (offset := 11)).failed = [.table] := by decide

end Examples

end Codicil.BgtUn
