<p>
  <a href="../../README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/codicil-lockup-horizontal-dark.svg">
      <img src="../../assets/logo/codicil-lockup-horizontal.svg" alt="Codicil" width="248">
    </picture>
  </a>
</p>

# Rules

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

Every rule here was drafted twice, by two blind authors, who did not see each other's draft, and then reconciled; the column *Written by* says so for each. A rule is the project's reading of its instructions so far, and rests on working choices where the standard leaves a question open. No rule here is yet a reference for any instruction. Each rule page says who wrote the rule and lists any open points against it: points raised that are not yet settled.

| Family | Forms covered | Written by |
|---|---|---|
| [ldloc](rules/ldloc.md) | `ldloc indx`, `ldloc.s indx`, `ldloc.0`, `ldloc.1`, `ldloc.2`, `ldloc.3` | two blind authors |
| [ldloca](rules/ldloca.md) | `ldloca indx`, `ldloca.s indx` | two blind authors |
| [stloc](rules/stloc.md) | `stloc indx`, `stloc.s indx`, `stloc.0`, `stloc.1`, `stloc.2`, `stloc.3` | two blind authors |
| [ldarg](rules/ldarg.md) | `ldarg num`, `ldarg.s num`, `ldarg.0`, `ldarg.1`, `ldarg.2`, `ldarg.3` | two blind authors |
| [ldarga](rules/ldarga.md) | `ldarga argNum`, `ldarga.s argNum` | two blind authors |
| [starg](rules/starg.md) | `starg num`, `starg.s num` | two blind authors |
| [ldc.i4](rules/ldc.i4.md) | `ldc.i4 num`, `ldc.i4.s num`, `ldc.i4.m1`, `ldc.i4.M1`, `ldc.i4.0`, `ldc.i4.1`, `ldc.i4.2`, `ldc.i4.3`, `ldc.i4.4`, `ldc.i4.5`, `ldc.i4.6`, `ldc.i4.7`, `ldc.i4.8` | two blind authors |
| [ldc.i8](rules/ldc.i8.md) | `ldc.i8 num` | two blind authors |
| [ldnull](rules/ldnull.md) | `ldnull` | two blind authors |
| [ldstr](rules/ldstr.md) | `ldstr string` | two blind authors |
| [dup](rules/dup.md) | `dup` | two blind authors |
| [pop](rules/pop.md) | `pop` | two blind authors |
| [nop](rules/nop.md) | `nop` | two blind authors |
| [add](rules/add.md) | `add` | two blind authors |
| [sub](rules/sub.md) | `sub` | two blind authors |
| [mul](rules/mul.md) | `mul` | two blind authors |
| [and](rules/and.md) | `and` | two blind authors |
| [or](rules/or.md) | `or` | two blind authors |
| [xor](rules/xor.md) | `xor` | two blind authors |
| [shl](rules/shl.md) | `shl` | two blind authors |
| [ceq](rules/ceq.md) | `ceq` | two blind authors |
| [conv](rules/conv.md) | `conv.i`, `conv.i8`, `conv.u`, `conv.u2`, `conv.u8` | two blind authors |
| [box](rules/box.md) | `box typeTok` | two blind authors |
| [initobj](rules/initobj.md) | `initobj typeTok` | two blind authors |
| [isinst](rules/isinst.md) | `isinst typeTok` | two blind authors |
| [ldflda](rules/ldflda.md) | `ldflda field` | two blind authors |
| [ldsfld](rules/ldsfld.md) | `ldsfld field` | two blind authors |
| [stfld](rules/stfld.md) | `stfld field` | two blind authors |
| [ldobj](rules/ldobj.md) | `ldobj typeTok` | two blind authors |
| [stind](rules/stind.md) | `stind.i4`, `stind.i8` | two blind authors |
| [newarr](rules/newarr.md) | `newarr etype` | two blind authors |
| [newobj](rules/newobj.md) | `newobj ctor` | two blind authors |
| [stelem](rules/stelem.md) | `stelem.ref` | two blind authors |
| [ldtoken](rules/ldtoken.md) | `ldtoken token` | two blind authors |
| [br](rules/br.md) | `br target`, `br.s target` | two blind authors |
| [brfalse](rules/brfalse.md) | `brfalse target`, `brfalse.s target`, `brnull target`, `brnull.s target`, `brzero target`, `brzero.s target` | two blind authors |
| [brtrue](rules/brtrue.md) | `brtrue target`, `brtrue.s target`, `brinst target`, `brinst.s target` | two blind authors |
| [beq](rules/beq.md) | `beq target`, `beq.s target` | two blind authors |
| [bge](rules/bge.md) | `bge target`, `bge.s target` | two blind authors |
| [bge.un](rules/bge.un.md) | `bge.un target`, `bge.un.s target` | two blind authors |
| [bgt](rules/bgt.md) | `bgt target`, `bgt.s target` | two blind authors |
| [bgt.un](rules/bgt.un.md) | `bgt.un target`, `bgt.un.s target` | two blind authors |
| [ble](rules/ble.md) | `ble target`, `ble.s target` | two blind authors |
| [ble.un](rules/ble.un.md) | `ble.un target`, `ble.un.s target` | two blind authors |
| [blt](rules/blt.md) | `blt target`, `blt.s target` | two blind authors |
| [blt.un](rules/blt.un.md) | `blt.un target`, `blt.un.s target` | two blind authors |
| [bne.un](rules/bne.un.md) | `bne.un target`, `bne.un.s target` | two blind authors |
| [switch](rules/switch.md) | `switch (t1, t2 … tN)` | two blind authors |
| [ret](rules/ret.md) | `ret` | two blind authors |
| [throw](rules/throw.md) | `throw` | two blind authors |
| [rethrow](rules/rethrow.md) | `rethrow` | two blind authors |
| [endfilter](rules/endfilter.md) | `endfilter` | two blind authors |
| [endfinally](rules/endfinally.md) | `endfinally`, `endfault` | two blind authors |
| [call](rules/call.md) | `call method` | two blind authors |
| [callvirt](rules/callvirt.md) | `callvirt method`, `constrained. thisType callvirt method` | two blind authors |
| [leave](rules/leave.md) | `leave target`, `leave.s target` | two blind authors |
| [ldind](rules/ldind.md) | `ldind.i1`, `ldind.i2`, `ldind.i4`, `ldind.i8`, `ldind.u1`, `ldind.u2`, `ldind.u4`, `ldind.r4`, `ldind.u8`, `ldind.r8`, `ldind.i`, `ldind.ref` | two blind authors |

A clause is one named condition or step of a rule. Clauses that several rules share, each group written once:

- [prefixes](groups/prefixes.md)
- [calls](groups/calls.md)

A judgment on a whole method is about a method's instructions taken together and the paths through it. There are two. The second states no condition: it says what is kept along the paths for the rules of the instructions to read.

- [method-flow](judgments/method-flow.md): What the standard asks of a method beyond the rule of each of its instructions, as far as it concerns the flow of control and the evaluation stack.
- [method-marks](judgments/method-marks.md): What is kept of `this` along the paths of a method, beside the state of the stack: in a constructor, whether another constructor has still to be called on it and which values are that uninitialized `this`; and which values are the result of `ldarg 0`.

How a method is followed with the clause trees of the first is stated in `Codicil/Method/Whole.lean`, and not on its page. That module takes the operations on the second's component as given, and `Codicil/Method/Marks/Laws.lean` gives them.

Other indexes and reference pages:

- [by section of the standard](by-section.md)
- [by finding](by-finding.md): the open questions met in writing the rules, the working choice made for each, and the other readings the sources allow
- [rulings](../../RULINGS.md): the maintainer's decisions on findings
- [the headings of the augments document](augments.md), the .NET runtime's addendum to ECMA-335, with the sections each heading amends
- [the definitions the rules use](definitions.md)
- [the axiom audit](axiom-audit.txt): the axioms the proofs depend on

57 families of instructions, 2 groups of shared clauses, 2 judgments on a whole method, 558 clauses and 245 findings.

Section 10 of [the rule format](../rule-format.md) lists what is proved about the form of the rules whenever the library is built. Those proofs check the form of the rules and of what is recorded about them, such as their sources and findings, not whether a rule reads the standard correctly.

The Markdown pages in this folder and under it, and `RULINGS.md`, are rendered from one data file, [`codicil.json`](codicil.json), which the generator writes first.
