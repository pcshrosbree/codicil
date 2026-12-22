/-!
# The prefixes, and the families of the first slice, by name

Two types of names, for the rule on a list of prefixes (the format for authors, section 8,
"Prefixes"). They carry no reading of the standard. Nothing here says which instruction a
prefix may stand before, which prefixes go together, or what a prefix does: that is for the
rule.

* `Prefix`: the six instruction prefixes of Partition III, chapter 2, each with its operand
  as it is decoded.
* `Follower`: the instruction that a list of prefixes stands on, by the name of its family.
  The families are those of the first slice of instructions, the first group of
  instructions that the library covers. An instruction outside the slice has no name here,
  and a rule over these names says nothing of it.
-/

namespace Codicil.Slice

/-- An instruction prefix (§III.2.1 to §III.2.6), with its operand as decoded. -/
inductive Prefix where
  /-- `constrained. thisType` (§III.2.1). The operand is a metadata token. -/
  | constrained (thisType : Nat)
  /-- `no.` (§III.2.2). The operand is an unsigned int8, the flags. -/
  | no (flags : Nat)
  /-- `readonly.` (§III.2.3). No operand. -/
  | readonly
  /-- `tail.` (§III.2.4). No operand. -/
  | tail
  /-- `unaligned. alignment` (§III.2.5). The operand is an unsigned int8. -/
  | unaligned (alignment : Nat)
  /-- `volatile.` (§III.2.6). No operand. -/
  | volatile
  deriving DecidableEq, Repr

/-- The family of the instruction that a list of prefixes stands on. Each name covers every
form of its family: `ldarg` is `ldarg`, `ldarg.s` and `ldarg.0` to `ldarg.3`; `ldind` is
every `ldind.*` of the slice; `stelem` is `stelem.ref`. -/
inductive Follower where
  -- loads and stores
  | ldarg | ldarga | starg | ldloc | ldloca | stloc | ldcI4 | ldcI8 | ldnull | ldstr
  | dup | pop | nop
  -- numeric
  | add | sub | mul | bitAnd | bitOr | bitXor | shl | ceq | conv
  -- branches
  | br | brfalse | brtrue | beq | bge | bgeUn | bgt | bgtUn | ble | bleUn | blt | bltUn
  | bneUn | switch | ret | leave | throw | rethrow | endfilter | endfinally
  -- objects
  | box | initobj | isinst | ldflda | ldsfld | stfld | ldobj | ldind | stind | newarr
  | newobj | stelem | ldtoken
  -- calls
  | call | callvirt
  deriving DecidableEq, Repr

/-- Every family of the slice, in the order above. -/
def Follower.all : List Follower :=
  [ .ldarg, .ldarga, .starg, .ldloc, .ldloca, .stloc, .ldcI4, .ldcI8, .ldnull, .ldstr
  , .dup, .pop, .nop
  , .add, .sub, .mul, .bitAnd, .bitOr, .bitXor, .shl, .ceq, .conv
  , .br, .brfalse, .brtrue, .beq, .bge, .bgeUn, .bgt, .bgtUn, .ble, .bleUn, .blt, .bltUn
  , .bneUn, .switch, .ret, .leave, .throw, .rethrow, .endfilter, .endfinally
  , .box, .initobj, .isinst, .ldflda, .ldsfld, .stfld, .ldobj, .ldind, .stind, .newarr
  , .newobj, .stelem, .ldtoken
  , .call, .callvirt ]

/-- The list has 57 names, one for each family of the slice. -/
theorem Follower.all_length : Follower.all.length = 57 := by decide

/-- Every family is on the list. -/
theorem Follower.all_complete (f : Follower) : f ∈ Follower.all := by
  cases f <;> decide

end Codicil.Slice
