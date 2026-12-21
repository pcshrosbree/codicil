/-!
# The verification state, and what a rule's result may do to it

A rule's last line gives the result of an accepted instruction: where control
goes, and with what state. Rules do not build states by hand. They use the named
operations below, so that the state can gain fields without any rule being
edited.

`Ty` is the type of types. This file says nothing about what a type is.

**The state shown here is a placeholder.** It carries the evaluation stack and
nothing else. What the verification state must carry is not settled: that is part
of reading the standard, and it is not decided by this file.
-/

namespace Codicil

/-- The verification state at one instruction. The top of the stack is the head
of the list. -/
structure State (Ty : Type) where
  stack : List Ty
  deriving DecidableEq, Repr

/-- The state with one more item on the stack. -/
def State.push {Ty : Type} (t : Ty) (s : State Ty) : State Ty :=
  { s with stack := t :: s.stack }

/-- The state with the stack replaced. -/
def State.withStack {Ty : Type} (stack : List Ty) (s : State Ty) : State Ty :=
  { s with stack := stack }

/-- Where control goes after an instruction, and with what state. -/
structure Succ (Ty : Type) where
  /-- The state on falling through to the next instruction; `none` when the
  instruction does not fall through. -/
  next : Option (State Ty)
  /-- The state carried to each branch target. -/
  jumps : List (Nat × State Ty)
  deriving DecidableEq, Repr

/-- Control falls through to the next instruction, in state `s`. -/
def Succ.fallThrough {Ty : Type} (s : State Ty) : Succ Ty := ⟨some s, []⟩

/-- Control goes to `target` only, in state `s`. -/
def Succ.branchTo {Ty : Type} (target : Nat) (s : State Ty) : Succ Ty := ⟨none, [(target, s)]⟩

/-- Control falls through in state `s`, or goes to `target` in the same state. -/
def Succ.fallThroughOr {Ty : Type} (target : Nat) (s : State Ty) : Succ Ty :=
  ⟨some s, [(target, s)]⟩

end Codicil
