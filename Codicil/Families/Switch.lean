import Codicil.Families.Branches

/-!
# switch — table switch based on value (§III.3.66)

The operand is the list of the offsets of the targets. The rule asks that each be a signed integer
of 4 bytes; for a value on the stack of one of the three integer types; and that each target be an
instruction of the method, outside any sequence that creates a delegate but for its start, and one
that a branch may reach by the rules on exception handling. Control falls through or goes to any of
the targets, with the value popped. A `switch` with no targets only falls through.

§III.3.66 names no type for the value. The rule takes int32, int64 and native int, under convention
C-2 (finding F-207). It rejects every object reference as invalid, and so has no clause on the
uninitialized `this`; nor has it one on the controlled-mutability managed pointer, since it takes no
managed pointer.

What is left out: which target is taken, the merge of states and the rules on fall through.
-/

namespace Codicil.Switch

open Codicil Codicil.Types Codicil.Branches

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-- The section, for the clauses this family shares with others. -/
private def page : Page :=
  { sect := [3, 66], name := "switch"
    correctness := "Correctness (\"Correct CIL obeys the control transfer constraints listed above.\")" }

/-! ## Clauses -/

inductive Clause where
  | offsets | pop | operand | targets | delegate | source | protectedTarget | handlerTarget | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .offsets =>
    { kind := requires invalid
      text := "each offset is a signed integer of 4 bytes"
      sources :=
        [ page.at "the Format table (<unsigned int32> <int32>… <int32>)"
        , page.at "Description, paragraph 1 (\"followed by N int32 values specifying jump targets\")"
        , .text (std .III [1, 7, 2] "paragraph 3") ]
      leftOut := some "That the number of targets is an unsigned int32 is not stated. It is the \
        length of the list of offsets, and a method that held 2^32 of them would need more bytes \
        of code than its header can count (§II.25.4.3)." }
  | .pop =>
    { kind := requires invalid
      text := "the stack holds an item, value"
      sources :=
        [ page.at "Stack Transition"
        , page.at "Description, paragraph 2 (\"The switch instruction pops value off the stack\")"
        , .text LoadsStores.diagram
        , .text LoadsStores.stackHolds ] }
  | .operand =>
    { kind := requires invalid
      text := "value is an int32, an int64 or a native int; an unmanaged pointer counts as a \
        native int, and a method pointer as none of them"
      sources :=
        [ page.at "Description, paragraph 2 (\"compares it, as an unsigned integer, to n\")" ]
        ++ kindPlaces ++
        [ .finding (.own .switchOperand), .finding (.own .untrackedOperand)
        , .finding (.numeric .methodPointer), .finding (.numeric .unmanagedKind)
        , .finding (.numeric .genericOperand) ] }
  | .targets =>
    { kind := requires invalid
      text := "each target, the address of the next instruction plus its offset, is the first byte \
        of an instruction of the method; for an instruction with prefixes that is its first prefix"
      sources :=
        page.at "Description, paragraph 1 (\"these targets are represented as offsets (positive or negative) from the beginning of the instruction following this switch instruction\")"
          :: (targetInfo page).sources.drop 1 }
  | .delegate =>
    { delegateInfo with
      text := "no target is within a sequence of instructions that creates a delegate, other than \
        at its start" }
  | .source =>
    { sourceInfo page with
      text := "if the instruction is within a protected block, a filter or a handler, every target \
        is within the same one"
      sources := (sourceInfo page).sources ++ [ .text allTargets ] }
  | .protectedTarget =>
    { protectedTargetInfo page with
      text := "if a target is within a protected block and is not its first instruction, the \
        instruction is within the same block"
      sources := (protectedTargetInfo page).sources ++ [ .text allTargets ] }
  | .handlerTarget =>
    { handlerTargetInfo page with
      text := "if a target is within a filter or a handler, the instruction is within the same one"
      sources := (handlerTargetInfo page).sources ++ [ .text allTargets ] }
  | .result =>
    { kind := defines
      text := "value is popped; control falls through or goes to any of the targets, in that state"
      sources :=
        [ page.at "Stack Transition"
        , page.at "Description, paragraph 2"
        , .text LoadsStores.fallsThrough
        , .text (std .III [1, 8, 1, 1] "the same paragraph, sentence 2 (\"or targets, in the case of the switch instruction\")") ]
      leftOut := some ("Which target is taken depends on the value, which the types do not show: \
        every target is a successor. " ++ pathsLeftOut) }
where
  allTargets : Place :=
    std .I [12, 4, 2, 8, 2, 7] "target, the sentence \"The targets of switch are all of the addresses specified in the jump table.\""

instance : Clauses Clause Cited where
  info := Clause.info
  all :=
    [.offsets, .pop, .operand, .targets, .delegate, .source, .protectedTarget, .handlerTarget,
     .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .offsets <|
  .bind .pop <|
  .test .operand <|
  .bind .targets <|
  .test .delegate <|
  .test .source <|
  .test .protectedTarget <|
  .test .handlerTarget <|
  .done .result

/-- `offsets`: the operand; `site`: the method's instructions and exception table, and the place of
the switch (`site.next` is the address after its table of offsets); `s`: the state before the
instruction. -/
def rule {Tok : Type} (offsets : List Int) (site : Site Tok) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.offsets (∀ offset ∈ offsets, Fits .long offset) <|
  .bind Clause.pop (top1 s.stack) fun (value, rest) =>
  .test Clause.operand (kindIn switchKinds value = true) <|
  .bind Clause.targets (validTargets site.code site.next offsets) fun targets =>
  .test Clause.delegate (∀ t ∈ targets, t ∉ site.interior) <|
  .test Clause.source (∀ t ∈ targets, Exceptions.branchSource site.table site.address t = true) <|
  .test Clause.protectedTarget (∀ t ∈ targets, Exceptions.branchTarget1 site.table site.address t = true) <|
  .test Clause.handlerTarget (∀ t ∈ targets, Exceptions.branchTarget2 site.table site.address t = true) <|
  .done Clause.result (fallThroughOrEach targets (s.withStack rest))

def family : Family Clause where
  name := "switch"
  forms := ["switch (t1, t2 … tN)"]
  parameters := "the offsets of the targets"
  describedIn := std .III [3, 66] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      [ .own .targetVerdict, .own .switchOperand, .own .untrackedOperand
      , .numeric .methodPointer, .numeric .unmanagedKind, .numeric .genericOperand
      , .exceptions .branchToTryStartStack, .exceptions .branchIntoTry ] = true := by
  decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows
only that the checker agrees with what its author expected. A stack is written top first. The method
is that of `Branches.Examples`: instructions at the addresses 0 to 11, a protected block over 3 and
4 with a catch handler over 5 and 6, and the address 8 within a sequence that creates a delegate.
The switch is at the address 0 unless another is given, so an offset of 8 names the address 9. -/

namespace Examples

open Codicil.Numeric (int32 int64 nativeInt)
open Codicil.Numeric.Examples (cls ptr readonlyPtr star ftn value columns)
open Branches.Examples

/-- The rule on a list of offsets and a stack. -/
def run (offsets : List Int) (stack : List Ty := [int32]) (address : Nat := 0) :
    Result Clause (Succ Ty) := (rule offsets (site address) ⟨stack⟩).run

-- Accepted: the value goes, what is beneath it stays, and each target gets that state. The targets
-- keep their order, and one named twice is there twice.
example : run [8, 1, 8] [int32, .null] = .ok ⟨some ⟨[.null]⟩, [(9, ⟨[.null]⟩), (2, ⟨[.null]⟩), (9, ⟨[.null]⟩)]⟩ := by
  decide

-- The next address as the length of the instruction gives it: one byte of opcode, four for the number
-- of targets and four for each offset. With two targets the next instruction is at 13.
example : (rule (Tok := Nat) [1, -13] ⟨⟨[0, 13, 14], 15⟩, [], [], 0, 13⟩ ⟨[int32]⟩).run
    = .ok (fallThroughOrEach [14, 0] ⟨[]⟩) := by decide

-- No targets: control only falls through.
example : run [] = .ok (.fallThrough ⟨[]⟩) := by decide

-- The depth of the stack, on both sides.
example : (run [8] []).failed = [.pop] := by decide
example : (run [8] []).verdict? = some .invalid := by decide

-- The type of the value, for each of the six kinds, in the order int32, int64, native int, F, &
-- and O: the three integer types.
example : columns.map (fun t => (run [8] [t]).verdict?) = [ok, ok, ok, inv, inv, inv] := by decide
example : (run [8] [cls]).failed = [.operand] := by decide
example : (run [8] [readonlyPtr]).failed = [.operand] := by decide

-- A method pointer (F-121, against both authors' drafts), a generic parameter (F-129), a value type
-- and a typed reference (F-201): invalid. An unmanaged pointer kept as its own type counts as a
-- native int (F-122), and a bool as an int32.
example : (run [8] [ftn]).failed = [.operand] := by decide
example : (run [8] [ftn]).verdict? = some .invalid := by decide
example : (run [8] [.param 1]).failed = [.operand] := by decide
example : (run [8] [value]).failed = [.operand] := by decide
example : (run [8] [.typedref]).failed = [.operand] := by decide
example : run [8] [star] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide
example : run [8] [.boolean] = .ok (.fallThroughOr 9 ⟨[]⟩) := by decide

-- The limits of an offset, on both sides. One bad offset is enough, wherever it stands.
example : (run [8, 2147483647]).failed = [.targets] := by decide
example : (run [8, 2147483648]).failed = [.offsets, .targets] := by decide
example : (run [-2147483649, 8]).failed = [.offsets, .targets] := by decide
example : (run [8, 2147483648]).verdict? = some .invalid := by decide

-- One target that is no instruction.
example : (run [8, 11]).failed = [.targets] := by decide
example : (run [11, 8]).failed = [.targets] := by decide
example : (run [8, 11]).verdict? = some .invalid := by decide

-- One target within a sequence that creates a delegate: unverifiable.
example : (run [8, 7]).failed = [.delegate] := by decide
example : (run [8, 7]).verdict? = some .unverifiable := by decide

-- Exception handling. One target at the first instruction of a protected block: accepted. One at
-- its second instruction, one in its handler, and one out of it: invalid.
example : run [2] = .ok (.fallThroughOr 3 ⟨[]⟩) := by decide
example : (run [8, 3]).failed = [.protectedTarget] := by decide
example : (run [8, 3]).verdict? = some .invalid := by decide
example : (run [4, 8]).failed = [.handlerTarget] := by decide
example : (run [4, 8]).verdict? = some .invalid := by decide
example : (run [0, 5] (address := 3)).failed = [.source] := by decide
example : (run [0, 5] (address := 3)).verdict? = some .invalid := by decide
example : run [0] (address := 3) = .ok (.fallThroughOr 4 ⟨[]⟩) := by decide

-- A bad target does not hide a value of the wrong type; an empty stack hides a bad target.
example : (run [11] [.floating]).failed = [.operand, .targets] := by decide
example : (run [11] []).failed = [.pop] := by decide

-- An accepted switch rests on the findings that have a reading which rejects more.
example : (run [8]).restsOn shape
    = [ .own .switchOperand, .numeric .unmanagedKind, .numeric .genericOperand
      , .exceptions .branchToTryStartStack, .exceptions .branchIntoTry ] := by decide

end Examples

end Codicil.Switch
