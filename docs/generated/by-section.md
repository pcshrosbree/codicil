# The rules, by section of the standard

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

Each section that a family, a group of shared clauses or a shared definition cites, with what cites it, the headings of the [augments document](augments.md) that amend it, a section within it or a section containing it, and the note that says why an amendment is not cited. In **Cited by**, a name such as `call` is a family, the forms of an instruction that one rule covers; `prefixes` and `calls` are groups of shared clauses; a name that begins `Codicil.` is a shared definition, listed on [the definitions page](definitions.md). Each note under a heading begins with the family, group or definition it is about. Where a heading has no note for a name under **Cited by**, that name cites the heading itself. The findings the notes name are listed in [the index by finding](by-finding.md).

<a id="I.12.1"></a>

## §I.12.1

Cited by: add.


<a id="I.12.4.2.8.1"></a>

## §I.12.4.2.8.1

Cited by: leave.


<a id="I.12.4.2.8.2.8"></a>

## §I.12.4.2.8.2.8

Cited by: leave.


<a id="II.3"></a>

## §II.3

Cited by: call.


<a id="II.15.2"></a>

## §II.15.2

Cited by: call.

- Augments, line 771, Static Interface Methods, “II.15.2 Static, Instance and Virtual Methods (page 177)”.
  - call: The text under this heading replaces the first paragraph of §II.15.2, on static methods, to cover static virtual methods. The call rule cites a later sentence of §II.15.2, on abstract virtual methods, which the text leaves as it is. The call rule written so far treats no static virtual method; finding F-017 says so.

<a id="III.1.5"></a>

## §III.1.5

Cited by: add, Codicil.addCell.


<a id="III.1.6"></a>

## §III.1.6

Cited by: call, calls.

- Augments, line 1224, Implict argument coercion rules, “Implict argument coercion rules”.
  - call: The text under this heading says that implicit argument coercion as defined in §III.1.6 does not match existing practice. It gives one example and no replacement wording, so there is nothing to apply. The doubt it casts on §III.1.6 is recorded in finding F-001.
  - calls: As for call: the text gives one example and no replacement wording, so there is nothing to apply. The doubt it casts on §III.1.6 is recorded in finding F-001.

<a id="III.1.7.1"></a>

## §III.1.7.1

Cited by: prefixes.


<a id="III.1.7.2"></a>

## §III.1.7.2

Cited by: leave.


<a id="III.1.7.6"></a>

## §III.1.7.6

Cited by: leave.


<a id="III.1.8"></a>

## §III.1.8

Cited by: stloc, add, ldind.


<a id="III.1.8.1.1"></a>

## §III.1.8.1.1

Cited by: ldloc.


<a id="III.1.8.1.2.1"></a>

## §III.1.8.1.2.1

Cited by: calls.


<a id="III.2"></a>

## §III.2

Cited by: prefixes.

- Augments, line 434, Default Interface Methods, “Proposed specification change”.
  - prefixes: In §III.2.1 the text extends the paragraph on the case where ptr, the managed pointer operand, is boxed. It changes nothing about which instruction a prefix may precede, or about how prefixes combine.
- Augments, line 802, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)”.
- Augments, line 1078, ByRefLike types in generics, “III.2.1”.
  - prefixes: The text adds a case to what a call with the constrained. prefix does when it runs. It changes nothing about which instruction a prefix may precede, or about how prefixes combine.

<a id="III.2.1"></a>

## §III.2.1

Cited by: constrained, prefixes.

- Augments, line 434, Default Interface Methods, “Proposed specification change”.
  - constrained: In §III.2.1 the text extends the paragraph on the case where ptr, the managed pointer operand, is boxed. In §III.4.2 it adds two exceptions that the call may throw when it runs. It changes no condition under Correctness or Verifiability.
  - prefixes: In §III.2.1 the text extends the paragraph on the case where ptr, the managed pointer operand, is boxed. It changes nothing about which instruction a prefix may precede, or about how prefixes combine.
- Augments, line 802, Static Interface Methods, “III.2.1, constrained. - (prefix) invoke a member on a value of a variable type (page 316)”.
  - constrained: The text under this heading permits the prefix on call and ldftn as well as on callvirt. The clause that says which instruction the prefix may precede is one of the prefix clauses, `prefixes.permitted.constrained`. That clause cites this heading and says what it leaves out. The rest of this rule is for the callvirt form only.
- Augments, line 1078, ByRefLike types in generics, “III.2.1”.
  - constrained: The text adds a case to what the prefixed call does when it runs: it throws an exception at the call site when thisType, the type the prefix names, is ByRefLike and does not implement the method. It states no condition of verification. The rule requires boxed thisType to be verifier-assignable-to the type the method belongs to. Whether the text bears on that condition when thisType cannot be boxed is left to be considered when the type definitions are written.
  - prefixes: The text adds a case to what a call with the constrained. prefix does when it runs. It changes nothing about which instruction a prefix may precede, or about how prefixes combine.

<a id="III.2.6"></a>

## §III.2.6

Cited by: prefixes.


<a id="III.3.1"></a>

## §III.3.1

Cited by: add.


<a id="III.3.19"></a>

## §III.3.19

Cited by: call.

- Augments, line 846, Static Interface Methods, “III.3.19, call - call a method (page 342)”.
  - call: This heading changes the Description of call to include calls to virtual static methods. The call rule written so far covers only the typical use of call and treats no virtual static method. The rule for the amended call is to be written with the rules for the first slice, the first group of instructions the project covers.

<a id="III.3.42"></a>

## §III.3.42

Cited by: ldind.


<a id="III.3.43"></a>

## §III.3.43

Cited by: ldloc.


<a id="III.3.46"></a>

## §III.3.46

Cited by: leave.


<a id="III.3.63"></a>

## §III.3.63

Cited by: stloc.


<a id="III.4.2"></a>

## §III.4.2

Cited by: callvirt, constrained, calls.

- Augments, line 434, Default Interface Methods, “Proposed specification change”.
  - callvirt: For §III.4.2 the text adds two exceptions that callvirt may throw when it runs. It changes no condition under Correctness or Verifiability.
  - constrained: In §III.2.1 the text extends the paragraph on the case where ptr, the managed pointer operand, is boxed. In §III.4.2 it adds two exceptions that the call may throw when it runs. It changes no condition under Correctness or Verifiability.
  - calls: As for callvirt: for §III.4.2 the text adds two exceptions that callvirt may throw when it runs. It changes no condition under Correctness or Verifiability.

