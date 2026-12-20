# Sources

Every rule in this repository cites one of the documents below. Neither document is
kept in the repository: ECMA-335 is the property of Ecma International, and the
augments document belongs to the .NET runtime project. To check a citation, fetch the
file from its URL and compare its SHA-256 with the one given here.

## Admitted as authority

| Source | Edition or commit | URL | SHA-256 |
|---|---|---|---|
| ECMA-335, *Common Language Infrastructure (CLI)*, Partitions I to III | 6th edition, June 2012 (PDF) | https://www.ecma-international.org/wp-content/uploads/ECMA-335_6th_edition_june_2012.pdf | `8c1decf6d482f020776a12dd601537e024d5d5f30df130a3ea3bbf3c51adb1d6` |
| ECMA-335 augments (*ECMA-335 CLI Specification Addendum*), from dotnet/runtime | commit `1da9846aeb987b062282a73d195742c2b7ce1cbd` | https://github.com/dotnet/runtime/blob/1da9846aeb987b062282a73d195742c2b7ce1cbd/docs/design/specs/Ecma-335-Augments.md | `a3442394aa411b1c3fd8bf384cabd13c25b0144e81ac2cf6349f734324d5fe96` |
| Rulings made for this project | as recorded in `RULINGS.md` | this repository | — |

The PDF is the authority for ECMA-335. Where the standard and the augments document
disagree, the augments document says how the standard is to be changed, and the rule
cites both.

No ruling has been made yet, so `RULINGS.md` does not exist yet.

## A working copy, not an authority

| File | Made from | SHA-256 |
|---|---|---|
| Plain-text copy of the ECMA-335 PDF, with layout preserved | the PDF above | `a1b789e9851d38300fd52b68c0261f57d8cec17a9cc597a8b6ffcfeb2da032da` |

The text copy is used for searching. It loses the marks and shading of the standard's
tables, so every table is read from the PDF, and every citation is to the PDF.

## How a citation is written

A citation to the standard gives the partition, the section and a locator within the
section: for example *§III.3.43, Correctness, sentence 1*. Printed page numbers of
the 6th edition are given where a table is transcribed. A citation to the augments
document gives the heading the text appears under.

## Not sources

- **Implementations.** The source code of any CIL verifier or CLR implementation is
  not a source, and has not been read in writing this specification. What an
  implementation does is not evidence for what the standard says.
- **Published formal models** of CLR verification are background reading only. No rule
  cites one.
