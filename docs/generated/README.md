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

These are worked rules, written to show [the rule format](../rule-format.md). They are not yet the project's reading of these instructions. Each rule page says who wrote the rule and lists any open points against it: points raised that are not yet settled.

| Family | Forms covered | Written by |
|---|---|---|
| [ldloc](rules/ldloc.md) | `ldloc indx`, `ldloc.s indx`, `ldloc.0`, `ldloc.1`, `ldloc.2`, `ldloc.3` | one author, as an example |
| [stloc](rules/stloc.md) | `stloc indx`, `stloc.s indx`, `stloc.0`, `stloc.1`, `stloc.2`, `stloc.3` | one author so far; to be compared with two independent drafts |
| [add](rules/add.md) | `add` | one author so far; to be compared with two independent drafts |
| [call](rules/call.md) | `call method` | one author so far; to be compared with two independent drafts |
| [callvirt](rules/callvirt.md) | `callvirt method` | one author so far; to be compared with two independent drafts |
| [leave](rules/leave.md) | `leave target`, `leave.s target` | one author so far; to be compared with two independent drafts |
| [ldind](rules/ldind.md) | `ldind.i1`, `ldind.u1`, `ldind.i2`, `ldind.u2`, `ldind.i4`, `ldind.u4`, `ldind.i8`, `ldind.u8`, `ldind.i`, `ldind.r4`, `ldind.r8`, `ldind.ref` | one author so far; to be compared with two independent drafts |
| [constrained](rules/constrained.md) | `constrained. thisType callvirt method` | one author so far; to be compared with two independent drafts |

A clause is one named condition or step of a rule. Clauses that several rules share, each group written once:

- [prefixes](groups/prefixes.md)
- [calls](groups/calls.md)

Other indexes and reference pages:

- [by section of the standard](by-section.md)
- [by finding](by-finding.md): the open questions met in writing the rules, the working choice made for each, and the other readings the sources allow
- [rulings](../../RULINGS.md): the maintainer's decisions on findings
- [the headings of the augments document](augments.md), the .NET runtime's addendum to ECMA-335, with the sections each heading amends
- [the definitions the rules use](definitions.md)
- [the axiom audit](axiom-audit.txt): the axioms the proofs depend on

8 families of instructions, 2 groups of shared clauses, 61 clauses and 71 findings.

Section 10 of [the rule format](../rule-format.md) lists what is proved about the form of the rules whenever the library is built. Those proofs check the form of the rules and of what is recorded about them, such as their sources and findings, not whether a rule reads the standard correctly.

The Markdown pages in this folder and under it, and `RULINGS.md`, are rendered from one data file, [`codicil.json`](codicil.json), which the generator writes first.
