# Rules

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

These are the worked rules of the format proposal. They show the format; they are not yet the project's reading of these instructions.

| Family | Forms covered | Described in |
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

Other views:

- [by section of the standard](by-section.md)
- [by finding](by-finding.md)
- [the headings of the augments document](augments.md), with the sections they amend
- [the definitions the rules use](definitions.md)
- [the axiom audit](axiom-audit.txt)

9 families, 59 clauses and 16 findings.

Checked whenever the library is built, as theorems:

- Every clause belongs to exactly one rule.
- Each line of a rule carries a clause of the right kind.
- Every validity clause that needs a verifiability clause is listed with its reason.
- Every convention is recorded by a finding.
- Every finding names a clause or says why it names none.
- Every citation of the augments document names a heading in the table and a section that heading amends.
- Where the augments document touches a section a family cites, a clause cites the amendment or a note says why not.

Checked by Lean's type checker: every rule has exactly the shape declared for it.
