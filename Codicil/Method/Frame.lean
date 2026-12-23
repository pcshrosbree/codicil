import Codicil.Family
import Codicil.State
import Codicil.Slice
import Codicil.Exceptions.Table

/-!
# What a judgment on a whole method is written over

A rule says what the standard asks of one instruction. The standard also asks things of a
method as a whole: of its header, of its exception table, of the ways control passes through
it. A *judgment on a method* is to state those, in the form a rule has: clauses with their
sources, in clause trees.

This file gives the types that such a judgment is written over, and what it states about
itself. **It carries no reading of the standard.** Nothing here says what a method must
satisfy, where control goes, or what is kept as a method is followed beyond what the rules of
the instructions already read.

* `Frame`: what is kept for one instruction.
* `Flow`: where control goes after an instruction that its rule accepts, in frames.
* `Carry`: the operations on the part of a frame that this file leaves open, and `Entered`,
  what control enters where it enters a filter or a handler.
* `Decoded`, `Given`: what is given about one instruction and about the method.
* `Arrival`: control arriving at an instruction, with a frame.
* `Judgment`: what a judgment states about itself, and the checks on its form.

`Ty` is the type of types, and `X` the type of the part of a frame that is left open.
-/

namespace Codicil.Method

open Codicil

/-! ## Frames -/

/-- What is kept for one instruction: the state that the rule of the instruction reads, and
one more component, `more`. What `more` holds is not settled by this file. A judgment that
is not about that component does not look into it: it moves it with the operations of
`Carry`, and with nothing else. A judgment on the component says what it holds. -/
structure Frame (Ty X : Type) where
  state : State Ty
  more : X
  deriving DecidableEq, Repr

/-- The frame with the stack replaced, and the rest as it was. -/
def Frame.withStack {Ty X : Type} (stack : List Ty) (f : Frame Ty X) : Frame Ty X :=
  { f with state := f.state.withStack stack }

/-- What control enters, where it enters a filter or a handler: the handler of a catch entry
of the exception table, the filter of a filtered entry, the handler of a filtered entry, a
finally handler or a fault handler. It names the place, and not the way in which control
comes there. -/
inductive Entered where
  | catchHandler | filter | filteredHandler | finallyHandler | faultHandler
  deriving DecidableEq, Repr

/-- The operations on the component `more` of a frame. A judgment that is not about the
component takes them as given. -/
structure Carry (X : Type) where
  /-- The component at the first instruction of the method. -/
  atEntry : X
  /-- The component to keep where control arrives at an instruction for which a frame is
  already kept: from the component kept and the one that arrives. `none` where the two
  cannot be combined. -/
  combine : (kept arriving : X) → Option X
  /-- The component with which control enters a filter or a handler, from what is entered
  and the component of the frame from which control enters it. -/
  intoHandler : Entered → X → X

/-- Where control goes after an instruction that its rule accepts, and with what frame. It
is the result of the rule (`Succ`), with the component `more` as the instruction leaves it.
It gives a frame for falling through, where the instruction falls through, and a frame for
each target that the operand of the instruction names, and nothing else. -/
structure Flow (Ty X : Type) where
  /-- The frame on falling through to the next instruction; `none` when the instruction
  does not fall through. -/
  next : Option (Frame Ty X)
  /-- The frame carried to each branch target. -/
  jumps : List (Nat × Frame Ty X)
  deriving DecidableEq, Repr

/-- Control arriving at the instruction at an address, with a frame. -/
abbrev Arrival (Ty X : Type) := Nat × Frame Ty X

/-! ## What is given -/

/-- One instruction as decoded, as far as a judgment on a method is given it. The operand
is given only where it names addresses. -/
structure Decoded where
  /-- The prefixes on the instruction, in order. -/
  prefixes : List Slice.Prefix
  /-- The family of the instruction. -/
  name : Slice.Follower
  /-- The addresses that the operand names: one for a branch or a `leave`, each of the
  targets of a `switch`, and none for any other instruction. -/
  targets : List Nat
  /-- The address just past the instruction. -/
  next : Nat
  deriving DecidableEq, Repr

/-- What is given about the method. It is taken as decoded: nothing here is computed from
the file. Every instruction of the method is of the first slice; a method with another
instruction is given no judgment. -/
structure Given (Ty : Type) where
  /-- The addresses at which the instructions begin, and the length of the instruction
  block. -/
  code : Exceptions.Code
  /-- The method's exception table. The type token of a catch handler is a metadata
  token. -/
  table : Exceptions.Table Nat
  /-- The maximum depth of the evaluation stack that the method header declares. For a
  method with a tiny header it is the depth that the format gives such a method. -/
  maxStack : Nat
  /-- The `localsinit` flag of the method header. -/
  localsInit : Bool
  /-- The instruction that begins at an address, if one does. -/
  decoded : Nat → Option Decoded
  /-- The type that a metadata token names, if it names one. -/
  typeOf : Nat → Option Ty

/-! ## What a judgment states about itself -/

/-- One tree of a judgment: the kind of site it is checked at, and its shape. -/
structure Part (C : Type) where
  /-- A name for the kind of site, such as `method`, `instruction` or `arrival`. -/
  site : String
  /-- What a site of this kind is, in one line. -/
  about : String
  /-- The clauses of the tree, in order. -/
  shape : Shape C

/-- A judgment on a method: its name, and the trees it is made of. -/
structure Judgment (C : Type) where
  name : String
  parts : List (Part C)
  authorship : Authorship

/-- Every clause of every tree, in order. -/
def Judgment.clauses {C : Type} (j : Judgment C) : List C :=
  j.parts.flatMap fun p => p.shape.clauses

section
variable {C F : Type} [Clauses C F] [Findings F] [DecidableEq C] [DecidableEq F]

/-- Every clause of the judgment stands on exactly one line of exactly one tree. -/
def Judgment.eachClauseOnce (j : Judgment C) : Bool :=
  (Clauses.all (C := C)).all fun c => j.clauses.count c == 1

/-- Every line of every tree carries a clause of the judgment. -/
def Judgment.noStrayClause (j : Judgment C) : Bool :=
  j.clauses.all fun c => (Clauses.all (C := C)).contains c

/-- Every clause has a source. -/
def Judgment.sourced (_j : Judgment C) : Bool :=
  (Clauses.all (C := C)).all fun c => !(Clauses.info c).sources.isEmpty

/-- Every line of every tree is of the kind its clause has (`Shape.wellKinded`). -/
def Judgment.wellKinded (j : Judgment C) : Bool :=
  j.parts.all fun p => p.shape.wellKinded

/-- Every finding of the judgment is cited by a clause, or says why none cites it. A judgment
whose clauses also cite findings that another module states gives its own findings as
`required`. -/
def Judgment.findingsCited (_j : Judgment C) (required : List F := Findings.all (F := F)) :
    Bool :=
  required.all fun x =>
    ((Clauses.all (C := C)).any fun c => (Clauses.findingsOf c).contains x)
      || (Findings.info x).pending.isSome

/-- The pairs `(c, b)`, in any one tree, where `c` is a validity clause that needs `b`, and
`b` is a verifiability clause (`Shape.crossVerdict`). Each such pair must be listed by the
judgment with the reason it has to be so. -/
def Judgment.crossVerdict (j : Judgment C) : List (C × C) :=
  j.parts.flatMap fun p => p.shape.crossVerdict

end

end Codicil.Method
