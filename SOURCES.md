<p>
  <a href="README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="assets/logo/codicil-lockup-horizontal-dark.svg">
      <img src="assets/logo/codicil-lockup-horizontal.svg" alt="Codicil" width="248">
    </picture>
  </a>
</p>

# Sources

Every rule in this repository cites ECMA-335, the ECMA-335 augments document, or both.
Neither document is kept in the repository: ECMA-335 is the property of Ecma
International, and the augments document belongs to the .NET runtime project. To check
a citation, fetch the file from its URL and compare its SHA-256 with the one given
here. For the augments document the SHA-256 is that of the Markdown file itself, which
the page at the URL offers as "Raw", not of the web page.

Sentences of the standard and of the augments document are quoted beside the rules
that rest on them. [`NOTICE.md`](NOTICE.md) carries the copyright notice and licence
of each, as those licences require.

## Admitted as authority

| Source | Edition or commit | URL | SHA-256 |
|---|---|---|---|
| ECMA-335, *Common Language Infrastructure (CLI)*, Partitions I to III | 6th edition, June 2012 (PDF) | https://www.ecma-international.org/wp-content/uploads/ECMA-335_6th_edition_june_2012.pdf | `8c1decf6d482f020776a12dd601537e024d5d5f30df130a3ea3bbf3c51adb1d6` |
| ECMA-335 augments (*ECMA-335 CLI Specification Addendum*), from dotnet/runtime | commit `1da9846aeb987b062282a73d195742c2b7ce1cbd` | https://github.com/dotnet/runtime/blob/1da9846aeb987b062282a73d195742c2b7ce1cbd/docs/design/specs/Ecma-335-Augments.md | `a3442394aa411b1c3fd8bf384cabd13c25b0144e81ac2cf6349f734324d5fe96` |
| Rulings made for this project: the maintainer's decisions on open questions | as recorded in `RULINGS.md` | this repository | — |

The PDF is the authority for ECMA-335. Where the standard and the augments document
disagree, the augments document says how the standard is to be changed, and the rule
cites both.

No ruling has been made yet, and [`RULINGS.md`](RULINGS.md) says so. It is generated
from the rulings recorded in the project's Lean library.

## A working copy, not an authority

| File | Made from | SHA-256 |
|---|---|---|
| Plain-text copy of the ECMA-335 PDF, with text layout preserved | the PDF above | `a1b789e9851d38300fd52b68c0261f57d8cec17a9cc597a8b6ffcfeb2da032da` |

The text copy is used for searching. It loses the marks and shading of the standard's
tables, so every table is read from the PDF, and every citation of the standard is to
the PDF.

## How a citation is written

A citation to the standard gives the partition, the section and a locator within the
section: for example *§III.3.43, Correctness, sentence 1*. Printed page numbers of
the 6th edition are given where a table is transcribed. A citation to the augments
document gives the feature area, the heading the text appears under, and the section
of the standard that the text amends. Every heading of that document is transcribed
once, with the sections it amends, in
[`docs/generated/augments.md`](docs/generated/augments.md), and each citation of the
augments document is checked against that table when the library is built.

## Not sources

- **Implementations.** The source code of any CIL verifier or CLR implementation is
  not a source, and has not been read in writing this specification. What an
  implementation does is not evidence for what the standard says.
- **Observations of implementations.** What an implementation is observed to do,
  when small CIL cases are run on it, is recorded separately from the rules and is
  not a source for any rule. The observations are made by people other than those who
  write the rules, after the rules concerned are committed. A ruling may cite an
  observation, and a difference between an implementation and a rule is listed as a
  divergence. No observation has been made yet.
- **Published formal models** of CIL and its verification are background reading
  only, and are listed below. No rule, finding or ruling cites one. A *finding* is a
  place where the sources are silent, ambiguous or in conflict; the findings are
  listed in [`docs/generated/by-finding.md`](docs/generated/by-finding.md).

## Background reading

Published formal models of CIL and its verification, most relevant first. Paper 9 is
an exception: it is about the Java virtual machine (see the last item below). None is
kept in the repository.

1. Fruja, *Type safety of C# and .NET CLR*, doctoral thesis, ETH Zürich, 2007.
   https://research-collection.ethz.ch/handle/20.500.11850/72699
2. Fruja, "Towards proving type safety of .NET CIL", *Science of Computer Programming*
   72(3), 2008. https://doi.org/10.1016/j.scico.2008.05.004
3. Fruja and Börger, "Modeling the .NET CLR Exception Handling Mechanism for a
   Mathematical Analysis", *Journal of Object Technology*, 2006.
   https://typeset.io/pdf/modeling-the-net-clr-exception-handling-mechanism-for-a-4uf0znyi2r.pdf
4. Fruja and Börger, "Analysis of the .NET CLR Exception Handling Mechanism", ETH
   technical report 489, 2005.
   https://www.research-collection.ethz.ch/handle/20.500.11850/69594
5. Fruja, "Type Safety of Generics for the .NET Common Language Runtime", ESOP 2006.
   https://doi.org/10.1007/11693024_22
6. Gordon and Syme, "Typing a Multi-Language Intermediate Code", POPL 2001.
   https://www.microsoft.com/en-us/research/publication/typing-a-multi-language-intermediate-code/
7. Yu, Kennedy and Syme, "Formalization of Generics for the .NET Common Language
   Runtime", POPL 2004.
   https://www.microsoft.com/en-us/research/wp-content/uploads/2004/01/formalizationofgenerics.pdf
8. Bannwart and Müller, "A Program Logic for Bytecode", 2005.
   https://doi.org/10.1016/J.ENTCS.2005.02.026
9. Nipkow, "Verified Bytecode Verifiers".
   https://link.springer.com/content/pdf/10.1007/3-540-45315-6_23.pdf

**How the papers are handled.**

- Papers 1 to 8 are read only by the project's advisor, who reviews each proposal and
  deliverable before it is published. The authors of the rules and whoever reconciles
  their drafts do not read these papers: several describe what an implementation did,
  and not only what the standard says.
- The advisor reads the part of a paper that covers a topic only after the rules on
  that topic are committed and the advisor has given its own reading of them.
- The papers are used to find places in the standard that were missed or read too
  quickly. Whatever the advisor raises from a paper is put as a question about the
  text, citing the section of ECMA-335 or of the augments document. What a paper says
  an implementation does is not passed on.
- Papers 1 to 8 date from 2001 to 2008, and so model earlier editions and subsets of
  the standard. Where a paper and the sources above differ, the sources govern.
- Paper 9 is about the Java virtual machine and about proof method. It may be read by
  those who write the whole-method proofs.
