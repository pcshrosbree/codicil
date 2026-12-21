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

These are worked rules, written to show [the rule format](../rule-format.md). They are not yet the project's reading of these instructions.

| Family | Forms covered | Section of ECMA-335 |
|---|---|---|
| [ldloc](rules/ldloc.md) | `ldloc indx`, `ldloc.s indx`, `ldloc.0`, `ldloc.1`, `ldloc.2`, `ldloc.3` | §III.3.43 |
| [stloc](rules/stloc.md) | `stloc indx`, `stloc.s indx`, `stloc.0`, `stloc.1`, `stloc.2`, `stloc.3` | §III.3.63 |
| [add](rules/add.md) | `add` | §III.3.1 |
| [call](rules/call.md) | `call method` | §III.3.19 |
| [callvirt](rules/callvirt.md) | `callvirt method` | §III.4.2 |
| [leave](rules/leave.md) | `leave target`, `leave.s target` | §III.3.46 |
| [ldind](rules/ldind.md) | `ldind.i1`, `ldind.u1`, `ldind.i2`, `ldind.u2`, `ldind.i4`, `ldind.u4`, `ldind.i8`, `ldind.u8`, `ldind.i`, `ldind.r4`, `ldind.r8`, `ldind.ref` | §III.3.42 |
| [constrained](rules/constrained.md) | `constrained. thisType callvirt method` | §III.2.1 |
| [volatile](rules/volatile.md) | `volatile. followed by an instruction` | §III.2.6 |

Other indexes and reference pages:

- [by section of the standard](by-section.md)
- [by finding](by-finding.md): the open questions met in writing the rules, and the working choices made for them
- [the headings of the augments document](augments.md), the .NET runtime's addendum to ECMA-335, with the sections each heading amends
- [the definitions the rules use](definitions.md)
- [the axiom audit](axiom-audit.txt): the axioms the proofs depend on

9 families of instructions and prefixes, 59 clauses and 20 findings. A clause is one named condition or step of a rule.

The following are proved as theorems whenever the library is built. They check the form of the rules and of their records, not whether a rule reads the standard correctly:

- Every clause stands on exactly one line of the rules, where the lines for `volatile.` are counted once, in front of the rule for `ldind`.
- Each line of a rule carries a clause of the kind the line requires: a condition on a `bind` or `test` line, a clause that cannot fail on a `note` line, and the definition of the result on the last line.
- Wherever a verifiability clause must hold before a validity clause is checked, the dependency is listed with the reason. Section 5 of [the rule format](../rule-format.md) gives the list.
- Every clause that rests on a convention, a choice the sources do not make, is listed under a finding.
- Every finding names at least one clause, or says why it names none yet.
- Every citation of the augments document names a heading in [the table of headings](augments.md) and a section that heading amends.
- Where the augments document amends a section that a family cites, a clause of the family cites the amendment, or a note in [the index by section](by-section.md) says why not. The same holds when the amended section lies within a section the family cites, or contains one.

Lean's type checker checks that every rule has exactly the shape declared for it. The shape gives the clauses the rule uses, in order, each on the kind of line declared.
