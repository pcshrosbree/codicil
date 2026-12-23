# Rulings

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

A ruling is the project maintainer's decision on a [finding](docs/generated/by-finding.md), a place where the sources admitted by [SOURCES.md](SOURCES.md) are silent, ambiguous or in conflict. Each ruling gives the reading chosen and what it rests on: the text, an observed behaviour, or a choice where the sources are silent.

## R-001

2026-12-20. On [F-030](docs/generated/by-finding.md#f-030). Chosen: No (`Rule6Shapes` under `Reading.working`): rule 6 relates general arrays of the same rank. In a program that declares no general array as a base type or an interface, a vector is then compatible-with no general array (`vector_not_compatible_general`). Under the other reading rule 5 would say nothing that rule 6 does not, and the standard treats a vector and a general array of rank 1 as different types. It rests on a ruling that follows the text. The maintainer's words: "Rule 6 does not cover vectors." A ruling on the text does not end observation; a result that differs from it is recorded as a divergence and does not by itself change the ruling.

## R-002

2026-12-20. On [F-033](docs/generated/by-finding.md#f-033). Chosen: The boxed form is defined for value types other than a typed reference, and for generic parameters, only (`HasBoxedForm`, `BoxableValue`), and the relations say nothing of any other: rules 6 and 7 apply only when the boxed content is a value type that can be boxed, and boxed C has no base class and no interfaces. A typed reference has no boxed form (`typedref_no_boxed_form`). The text: §I.8.2.4 defines the boxed type "For every value type"; §III.1.8.1.1 extends the notion to generic parameters and to nothing else; and of box, §III.4.1 says "When typeTok represents a non-nullable value type or a generic parameter, the resulting type is “boxed” typeTok; when typeTok is Nullable<T>, the resulting type is “boxed” T." and, of a reference type, "the resulting type is typeTok." It rests on a ruling that follows the text. The maintainer's words: "A reference type has no boxed form; boxing it gives the type itself (§III.4.1)." The ruling also asked that a typed reference have no boxed form if §I.8.2.4 excludes typed references from the boxable types. It does, and the definitions were changed (`BoxableValue`).

## R-003

2026-12-22. On [F-134](docs/generated/by-finding.md#f-134). Chosen: The footnote is part of the box it is attached to: cgt.un is admitted and verifiable for two object references (`CompareBox.Admits`). It rests on a ruling that follows the text. The maintainer's words: "Okay, I agree with those recommendations. Go with those." The recommendation, which the advisor made: "Rule option 1 on the text now (normative Table III.4 footnote 2 explicitly admits cgt.un on O × O; no first-slice request is pending for cgt.un, and the separate part of F-134 on signed comparisons of managed pointers stays open)." Option 1 is the reading chosen here. The separate part is now finding F-224, and is not ruled on. A ruling on the text does not end observation; a result that differs from it is recorded as a divergence and does not by itself change the ruling.

