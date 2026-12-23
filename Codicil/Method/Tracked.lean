import Codicil.Method.Frame

/-!
# What a judgment on the open component of a frame is written over

`Codicil/Method/Frame.lean` leaves one component of a frame open, and gives the operations on
it (`Carry`). A judgment that says what that component holds has to be given a little more
about an instruction, and about the method, than `Decoded` and `Given` hold. This file gives
the types for that. **It carries no reading of the standard.** Nothing here says what the
component holds, what an instruction does to it, or what the standard asks of it.

* `Declared`: what is given about the declaration of the method that is checked.
* `Called`: what is given about a method that an instruction names.
* `Operand`: what is given of the operand of an instruction.
* `Seen`: one instruction, as such a judgment is given it.
* `Body`: the method, as such a judgment is given it.

Everything here is given. Nothing here is computed from the file that holds the method, or from
the rule of an instruction.
-/

namespace Codicil.Method

/-- What is given about the declaration of the method that is checked. -/
structure Declared where
  /-- The method is called on an instance: it is an instance method or an instance
  constructor, and not a static method. -/
  hasThis : Bool
  /-- The method is an instance constructor. -/
  instanceConstructor : Bool
  /-- The type that declares the method is a value type. -/
  declaredByValueType : Bool
  deriving DecidableEq, Repr

/-- How a method that an instruction names stands to the method that is checked. -/
inductive Standing where
  /-- It is an instance constructor of the base class of the class that declares the method
  that is checked. -/
  | constructorOfBase
  /-- It is an instance constructor of the class that declares the method that is checked.
  `itself` says whether it is that very method. -/
  | constructorOfOwn (itself : Bool)
  /-- It is neither. -/
  | other
  deriving DecidableEq, Repr

/-- What is given about a method that an instruction names by a metadata token. -/
structure Called where
  /-- The method is called on an instance. -/
  hasThis : Bool
  /-- The method is declared virtual. -/
  virtual : Bool
  /-- The method is declared final. -/
  final : Bool
  /-- How it stands to the method that is checked. -/
  standing : Standing
  deriving DecidableEq, Repr

/-- What is given of the operand of an instruction. An operand that names addresses is in
`Decoded.targets`, and not here. -/
inductive Operand where
  /-- The number of the argument that the instruction names. For the families `ldarg`,
  `ldarga` and `starg`, in each of their forms. -/
  | argument (index : Nat)
  /-- The number of the local variable that the instruction names. For the families `ldloc`,
  `ldloca` and `stloc`, in each of their forms. -/
  | localVariable (index : Nat)
  /-- The method that the instruction names. For the families `call`, `callvirt` and
  `newobj`. -/
  | method (called : Called)
  /-- Any other operand, and no operand. It is not given. -/
  | other
  deriving DecidableEq, Repr

/-- One instruction, as a judgment on the open component is given it.

`taken` and `put` are given, and come from the rule of the instruction. The rule gives a stack
for the next instruction, where the instruction falls through, and one for each target that
its operand names. Each is the stack before the instruction without its top `taken` items, and
with `put` items on top. Where the rule gives a stack to neither, the two counts are given no
meaning. -/
structure Seen where
  /-- The instruction as `Frame.lean` gives it. -/
  decoded : Decoded
  /-- Its operand, as far as it is given. -/
  operand : Operand
  /-- How many items the instruction takes from the top of the stack. -/
  taken : Nat
  /-- How many items it puts on the stack. -/
  put : Nat
  deriving DecidableEq, Repr

/-- The method, as a judgment on the open component is given it. Where `seen` gives an
instruction at an address, its `decoded` is what `given.decoded` gives there: that is a
condition on the input, which nothing here checks. -/
structure Body (Ty : Type) where
  /-- The method as `Frame.lean` gives it. -/
  given : Given Ty
  /-- Its declaration. -/
  declared : Declared
  /-- The instruction that begins at an address, if one does. -/
  seen : Nat → Option Seen

end Codicil.Method
