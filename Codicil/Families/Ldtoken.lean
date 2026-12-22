import Codicil.Families.Objects

/-!
# ldtoken — load the runtime representation of a metadata token (§III.4.17)

The rule asks that the token be of one of the kinds that the section lists and that it name
something. It pushes the handle type for its kind, and reads nothing from the stack. A token for a
literal field is accepted (finding F-175).

The three handle types are value types of the class library, which `Program` does not name. They
are inputs.
-/

namespace Codicil.Ldtoken

open Codicil Codicil.Types Codicil.Objects

private def std (p : Partition) (sect : List Nat) (para : String) : Place :=
  .standard p sect para

/-! ## The handles -/

/-- The value types of the class library that `ldtoken` pushes. -/
structure Handles where
  /-- System.RuntimeMethodHandle. -/
  method : Ty
  /-- System.RuntimeTypeHandle. -/
  type : Ty
  /-- System.RuntimeFieldHandle. -/
  field : Ty

/-- `HandleFor h k t`: for a token of the kind `k`, `ldtoken` pushes `t`. "A methoddef, methodref or
methodspec: pushes a RuntimeMethodHandle", "A typedef, typeref, or typespec : pushes a
RuntimeTypeHandle", "A fielddef or fieldref : pushes a RuntimeFieldHandle" (§III.4.17,
Description). -/
inductive HandleFor (h : Handles) : TokenKind → Ty → Prop where
  | method {k : TokenKind} : k.isMethod = true → HandleFor h k h.method
  | type {k : TokenKind} : k.isType = true → HandleFor h k h.type
  | field {k : TokenKind} : k.isField = true → HandleFor h k h.field

/-- The executable form of `HandleFor`. -/
def handleFor (h : Handles) : TokenKind → Option Ty
  | .methodDef | .methodRef | .methodSpec => some h.method
  | .typeDef | .typeRef | .typeSpec => some h.type
  | .fieldDef | .fieldRef => some h.field
  | .other => none

theorem handleFor_iff (h : Handles) (k : TokenKind) (t : Ty) :
    HandleFor h k t ↔ handleFor h k = some t := by
  constructor
  · intro e
    cases e with
    | method e | type e | field e => cases k <;> first | rfl | cases e
  · intro e
    cases k <;> cases e <;> first | exact .method rfl | exact .type rfl | exact .field rfl

/-! ## Clauses -/

inductive Clause where
  | valid | token | noMore | literalField | result
  deriving DecidableEq, Repr

open ClauseKind Verdict in
def Clause.info : Clause → ClauseInfo Cited
  | .token =>
    { kind := requires invalid
      text := "token is a methoddef, methodref, methodspec, typedef, typeref, typespec, fielddef or \
        fieldref"
      sources :=
        [ .text (std .III [4, 17] "Description, sentence 2 and the list after it (\"The token shall be one of:\")")
        , .text (std .III [4, 17] "Correctness (\"Correct CIL requires that token describes a valid metadata token of the kinds listed above\")")
        , .text (std .III [1, 9] "paragraph 1") ] }
  | .valid =>
    { kind := requires invalid
      text := "token names something"
      sources := [ .text (std .III [4, 17] "Correctness (\"a valid metadata token\")") ]
      leftOut := some "Whether the token names something is input. That its row, its signature and \
        its instantiation are well formed is a matter of the metadata (Partition II)." }
  | .noMore =>
    { kind := allows
      text := "there is no further condition for verification"
      sources :=
        [ .text (std .III [4, 17] "Verifiability (\"There are no additional verification requirements.\")") ] }
  | .literalField =>
    { kind := allows
      text := "a token may name a literal field"
      sources :=
        [ .text (std .III [4, 17] "Description, the list of tokens, and the sentence after it (\"The value pushed on the stack can be used in calls to reflection methods in the system class library\")")
        , .text (std .I [8, 6, 1, 2] "the item on the literal constraint (\"but are available using reflection and tools that directly deal with the metadata\")")
        , .finding (.own .literalHandle) ]
      leftOut := some "Whether the field is literal is not an input of the rule." }
  | .result =>
    { kind := defines
      text := "the handle type for the kind of the token is pushed, and control falls through"
      sources :=
        [ .text (std .III [4, 17] "Stack Transition")
        , .text (std .III [4, 17] "Description, the list of tokens")
        , .text LoadsStores.fallsThrough ]
      leftOut := some "Which token the handle stands for is not in the state." }

instance : Clauses Clause Cited where
  info := Clause.info
  all := [.valid, .token, .noMore, .literalField, .result]

/-! ## The rule -/

def shape : Shape Clause :=
  .test .valid <|
  .bind .token <|
  .note .noMore <|
  .note .literalField <|
  .done .result

/-- `h`: the three handle types; `kind`: the kind of the token; `valid`: it names something; `s`: the
state before the instruction. -/
def rule (h : Handles) (kind : TokenKind) (valid : Bool) (s : State Ty) :
    Rule Clause (Succ Ty) shape :=
  .test Clause.valid (valid = true) <|
  .bind Clause.token (handleFor h kind) fun handle =>
  .note Clause.noMore <|
  .note Clause.literalField <|
  .done Clause.result (.fallThrough (s.push handle))

def family : Family Clause where
  name := "ldtoken"
  forms := ["ldtoken token"]
  parameters := "the metadata token"
  describedIn := std .III [4, 17] "whole section"
  shape := shape
  authorship := .blind

/-! ## Checks on the form -/

theorem eachClauseOnce : family.eachClauseOnce = true := by decide
theorem noStrayClause : family.noStrayClause = true := by decide
theorem sourced : family.sourced = true := by decide
theorem wellKinded : shape.wellKinded = true := by decide
theorem findingsCited :
    family.findingsCited
      ([ .own .literalHandle ]) = true := by decide

/-- No validity clause of this rule needs a verifiability clause. -/
theorem crossVerdict : shape.crossVerdict = [] := by decide

/-! ## Examples

They run the checker, and Lean's kernel checks each by evaluation. A passing example shows only
that the checker agrees with what its author expected. -/

namespace Examples

/-- Three value types for the handles. -/
def handles : Handles :=
  { method := .named .value 20 .nil, type := .named .value 21 .nil, field := .named .value 22 .nil }

/-- ldtoken of a token of the kind `k`, on a stack that holds a null. -/
def run (k : TokenKind) (valid : Bool := true) : Result Clause (Succ Ty) :=
  (rule handles k valid ⟨[.null]⟩).run

-- Each of the eight kinds.
example : [run .methodDef, run .methodRef, run .methodSpec]
    = List.replicate 3 (.ok (.fallThrough ⟨[.named .value 20 .nil, .null]⟩)) := by decide
example : [run .typeDef, run .typeRef, run .typeSpec]
    = List.replicate 3 (.ok (.fallThrough ⟨[.named .value 21 .nil, .null]⟩)) := by decide
example : [run .fieldDef, run .fieldRef]
    = List.replicate 2 (.ok (.fallThrough ⟨[.named .value 22 .nil, .null]⟩)) := by decide

-- The stack may be empty.
example : (rule handles .typeDef true ⟨[]⟩).run
    = .ok (.fallThrough ⟨[.named .value 21 .nil]⟩) := by decide

-- A token of another kind, and one that names nothing: invalid.
example : (run .other).failed = [.token] := by decide
example : (run .other).verdict? = some .invalid := by decide
example : (run .typeDef (valid := false)).failed = [.valid] := by decide
example : (run .typeDef (valid := false)).verdict? = some .invalid := by decide
example : (run .other (valid := false)).failed = [.valid, .token] := by decide

-- An accepted ldtoken rests on what is said of a literal field (F-175).
example : (run .fieldRef).restsOn shape = [.own .literalHandle] := by decide

end Examples

end Codicil.Ldtoken
