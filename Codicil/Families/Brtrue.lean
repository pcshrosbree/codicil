import Codicil.Families.Branches

/-!
# brtrue — branch on non-false or non-null (§III.3.18)

`brinst` is a further name of the same instruction.

The rule asks that the offset be one the form can hold; for a value on the stack that is no
uninitialized `this` and no controlled-mutability managed pointer, and that is an int32, a native int
or an object reference. §III.3.18 names the last two. The int32 comes from what §III.3.5 says of
`beq`. An int64 and a managed pointer, which §III.3.17 names for the opposite instruction, are
invalid here; this is the working choice of finding F-204, and an open question for the maintainer.
The target must be an instruction of the method, outside any sequence that creates a delegate but for
its start, and one that a branch may reach by the rules on exception handling. Control falls through
or goes to the target.

The clause on the controlled-mutability managed pointer is part of the rule that `brtrue` shares with
`brfalse`. Such a pointer fails the clause on the type as well, since `brtrue` takes no managed
pointer.

What is left out: which way the branch goes, the merge of states and the rules on fall through. The
mark of the uninitialized `this` is an input.
-/

namespace Codicil.Brtrue

open Codicil Codicil.Types Codicil.Branches
open Codicil.Numeric hiding Cited FindingId
open Codicil.LoadsStores (controlled)

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-- The section, for the clauses this family shares with others. -/
private def page : Page :=
  { sect := [3, 18], name := "brtrue", targetWord := "Target" }

/-! ## Clauses -/

inductive Clause where
  | offset | pop | initialized | notControlled | operand | target | delegate | source
  | protectedTarget | handlerTarget | result
  deriving DecidableEq, Repr

/-- The clause of the shared rule that says the same. -/
def Clause.shared : Clause → UnaryClause
  | .offset => .offset
  | .pop => .pop
  | .initialized => .initialized
  | .notControlled => .notControlled
  | .operand => .operand
  | .target => .target
  | .delegate => .delegate
  | .source => .source
  | .protectedTarget => .protectedTarget
  | .handlerTarget => .handlerTarget
  | .result => .result

/-- The name here of a clause of the shared rule. -/
def Clause.ofShared : UnaryClause → Clause
  | .offset => .offset
  | .pop => .pop
  | .initialized => .initialized
  | .notControlled => .notControlled
  | .operand => .operand
  | .target => .target
  | .delegate => .delegate
  | .source => .source
  | .protectedTarget => .protectedTarget
  | .handlerTarget => .handlerTarget
  | .result => .result

open ClauseKind Verdict in
/-- The clause on the type of the operand, which the two one-operand branches do not share. -/
def operandInfo : ClauseInfo Cited where
  kind := requires invalid
  text := "value is an int32, a native int or an object reference; an unmanaged pointer counts as a \
    native int, and a method pointer as none of them"
  sources :=
    [ page.at "Description, paragraph 1, sentence 1 (\"value (of type native int)\")"
    , page.at "Description, paragraph 2 (\"If the value is an object reference (type O) then brinst (an alias for brtrue) transfers control if it represents an instance of an object\")"
    , .text (std .III [3, 5] "Description, sentence 2 (\"The effect is identical to performing a ceq instruction followed by a brtrue target.\")")
    , .text (std .III [3, 21] "Description, paragraph 1 (\"then 1 (of type int32) is pushed on the stack\")") ]
      ++ kindPlaces ++ objectPlaces ++
      [ .finding (.own .brtrueOperand), .finding (.own .unaryTypes)
      , .finding (.own .untrackedOperand), .finding (.numeric .methodPointer)
      , .finding (.numeric .unmanagedKind), .finding (.numeric .genericOperand) ]

def Clause.info (c : Clause) : ClauseInfo Cited := unaryInfo page operandInfo c.shared

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [.offset, .pop, .initialized, .notControlled, .operand, .target, .delegate, .source,
     .protectedTarget, .handlerTarget, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .offset <|
  .bind .pop <|
  .test .initialized <|
  .test .notControlled <|
  .test .operand <|
  .bind .target <|
  .test .delegate <|
  .test .source <|
  .test .protectedTarget <|
  .test .handlerTarget <|
  .done .result

/-- `form`: the long or the short form; `offset`: the operand; `site`: the method's instructions and
exception table, and the place of the branch; `topIsUninitThis`: the value is an uninitialized
`this`; `s`: the state before the instruction. -/
def rule {Tok : Type} (form : OffsetForm) (offset : Int) (site : Site Tok)
    (topIsUninitThis : Bool) (s : State Ty) : Rule Clause (Succ Ty) shape :=
  .test Clause.offset (Fits form offset) <|
  .bind Clause.pop (top1 s.stack) fun (value, rest) =>
  .test Clause.initialized (topIsUninitThis = false) <|
  .test Clause.notControlled (controlled value = false) <|
  .test Clause.operand (kindIn brtrueKinds value = true) <|
  .bind Clause.target (validTarget site.code site.next offset) fun target =>
  .test Clause.delegate (target ∉ site.interior) <|
  .test Clause.source (Exceptions.branchSource site.table site.address target = true) <|
  .test Clause.protectedTarget (Exceptions.branchTarget1 site.table site.address target = true) <|
  .test Clause.handlerTarget (Exceptions.branchTarget2 site.table site.address target = true) <|
  .done Clause.result (.fallThroughOr target (s.withStack rest))

/-- The rule is the one the two branches on one operand share, for the types this one takes. -/
theorem rule_shared {Tok : Type} (form : OffsetForm) (offset : Int) (site : Site Tok)
    (topIsUninitThis : Bool) (s : State Ty) :
    rule form offset site topIsUninitThis s
      = unaryRule Clause.ofShared brtrueKinds form offset site topIsUninitThis s :=
  rfl

def family : Family Clause where
  name := "brtrue"
  forms := ["brtrue target", "brtrue.s target", "brinst target", "brinst.s target"]
  parameters := "the offset of the target, and the form (long or short)"
  describedIn := std .III [3, 18] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      [ .own .targetVerdict, .own .uninitThis, .own .unaryTypes
      , .own .brtrueOperand, .own .untrackedOperand, .numeric .methodPointer
      , .numeric .unmanagedKind, .numeric .genericOperand
      , .exceptions .branchToTryStartStack, .exceptions .branchIntoTry ] = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. A stack is written top first:
`[value, …]`. The method is that of `Branches.Examples`: instructions at the addresses 0 to 11, a
protected block over 3 and 4 with a catch handler over 5 and 6, and the address 8 within a sequence
that creates a delegate. The branch is at the address 0 unless another is given, so an offset of 8
names the address 9. -/

namespace Examples

open Codicil.Numeric.Examples (cls ptr readonlyPtr star ftn value columns)
open Branches.Examples

/-- The rule on a stack, with no operand marked as an uninitialized `this`. -/
def run (stack : List Ty) (offset : Int := 8) (address : Nat := 0) (form : OffsetForm := .long) :
    Result Clause (Succ Ty) := (rule form offset (site address) false ⟨stack⟩).run

-- An accepted brtrue: the value goes, what is beneath it stays, and control falls through or goes to
-- the target in the same state.
example : run [nativeInt, .floating] = .ok (.fallThroughOr 9 ⟨[.floating]⟩) := by decide
example : run [cls] (form := .short) = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide

-- The depth of the stack, on both sides.
example : (run []).failed = [.pop] := by decide
example : (run []).verdict? = some .invalid := by decide
example : (rule .long 8 (site 0) true ⟨[]⟩).run.failed = [.pop] := by decide

-- The type of the value, for each of the six kinds, in the order int32, int64, native int, F, &
-- and O: int32, native int and O. The first other reading of finding F-204 rejects the int32, and
-- the second accepts the int64 and the managed pointer.
example : columns.map (fun t => (run [t]).verdict?) = [ok, inv, ok, inv, inv, ok] := by decide
example : (run [int64]).failed = [.operand] := by decide
example : (run [ptr]).failed = [.operand] := by decide

-- A controlled-mutability managed pointer: invalid, on two clauses.
example : (run [readonlyPtr]).failed = [.notControlled, .operand] := by decide
example : (run [readonlyPtr]).verdict? = some .invalid := by decide

-- An object reference is a class, an interface, an array, a null, or a boxed value or generic
-- parameter.
example : run [.null] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide
example : run [.array .vector int32] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide
example : run [.boxed value] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide
example : run [.boxed (.param 1)] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide

-- An uninitialized this: unverifiable, by the working choice of finding F-202. Without the mark it
-- is accepted.
example : (rule .long 8 (site 0) true ⟨[cls]⟩).run.failed = [.initialized] := by decide
example : (rule .long 8 (site 0) true ⟨[cls]⟩).run.verdict? = some .unverifiable := by decide
example : (rule .long 8 (site 0) true ⟨[cls]⟩).run.restsOn shape = [.own .uninitThis] := by decide

-- A method pointer has no kind (F-121): invalid, against both authors' drafts.
example : (run [ftn]).failed = [.operand] := by decide
example : (run [ftn]).verdict? = some .invalid := by decide

-- A generic parameter (F-129), a value type and a typed reference (F-201): invalid.
example : (run [.param 1]).failed = [.operand] := by decide
example : (run [value]).failed = [.operand] := by decide
example : (run [.typedref]).failed = [.operand] := by decide
example : (run [.typedref]).verdict? = some .invalid := by decide

-- An unmanaged pointer kept as its own type counts as a native int, and a type of a location as the
-- type that loading it gives.
example : run [star] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide
example : run [.boolean] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide

-- The limits of the offset, on both sides, for each form. An offset within the limits that names no
-- instruction fails on the target.
example : (run [nativeInt] (offset := 127) (form := .short)).failed = [.target] := by decide
example : (run [nativeInt] (offset := 128) (form := .short)).failed = [.offset, .target] := by decide
example : (run [nativeInt] (offset := 128) (form := .long)).failed = [.target] := by decide
example : (run [nativeInt] (offset := 2147483648)).failed = [.offset, .target] := by decide
example : (run [nativeInt] (offset := 2147483648)).verdict? = some .invalid := by decide

-- The target: a branch back to the address 0, and one past the last instruction.
example : run [nativeInt] (offset := -1) = .ok (.fallThroughOr 0 ⟨[]⟩) := by decide
example : (run [nativeInt] (offset := 11)).failed = [.target] := by decide
example : (run [nativeInt] (offset := 11)).verdict? = some .invalid := by decide
example : (run [nativeInt] (offset := 11)).restsOn shape = [.own .targetVerdict] := by decide

-- To an address within a sequence that creates a delegate: unverifiable.
example : (run [nativeInt] (offset := 7)).failed = [.delegate] := by decide
example : (run [nativeInt] (offset := 7)).verdict? = some .unverifiable := by decide

-- Exception handling. To the first instruction of a protected block: accepted. To its second
-- instruction, into its handler, and out of it: invalid. Within it: accepted.
example : run [nativeInt] (offset := 2) = .ok (.fallThroughOr 3 ⟨[]⟩) := by decide
example : (run [nativeInt] (offset := 3)).failed = [.protectedTarget] := by decide
example : (run [nativeInt] (offset := 3)).verdict? = some .invalid := by decide
example : (run [nativeInt] (offset := 4)).failed = [.handlerTarget] := by decide
example : (run [nativeInt] (offset := 4)).verdict? = some .invalid := by decide
example : (run [nativeInt] (offset := 5) (address := 3)).failed = [.source] := by decide
example : (run [nativeInt] (offset := 5) (address := 3)).verdict? = some .invalid := by decide
example : run [nativeInt] (offset := 0) (address := 3) = .ok (.fallThroughOr 4 ⟨[]⟩) := by decide

-- A bad target does not hide a failure on the operands that finds no value; a line that has to find
-- a value and does not hides the target.
example : (run [.floating] (offset := 11)).failed = [.operand, .target] := by decide
example : (run [] (offset := 11)).failed = [.pop] := by decide

end Examples

end Codicil.Brtrue
