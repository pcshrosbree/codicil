import Codicil.Augments

/-!
# Format proposal: the clauses of the worked rules

A *clause* is one thing a rule says: a condition on the stack before, a side
condition, or a definition of the result. Each clause has an identifier here,
and `ClauseId.info` gives its kind, an English line and its sources.

`ClauseId.info` is a total function, so Lean rejects this file if any clause is
left without that data.
-/

namespace Codicil.Proposal

open Codicil

/-- The clauses of the worked rules. -/
inductive ClauseId where
  -- ldloc (§III.3.43)
  | ldloc_index | ldloc_range | ldloc_init | ldloc_result
  -- stloc (§III.3.63)
  | stloc_stack | stloc_index | stloc_range | stloc_assignable | stloc_result
  -- add (§III.3.1)
  | add_stack | add_tracked | add_valid | add_verifiable | add_result
  -- call (§III.3.19)
  | call_token | call_stack | call_this | call_args | call_accessible
  | call_not_abstract | call_no_byref_return | call_result
  -- callvirt (§III.4.2)
  | callvirt_token | callvirt_has_this | callvirt_accessible | callvirt_no_byref_return
  | callvirt_stack | callvirt_this | callvirt_args | callvirt_result
  -- leave (§III.3.46)
  | leave_target | leave_src_handler | leave_src_protected | leave_src_catch
  | leave_tgt_handler | leave_tgt_protected | leave_result
  -- ldind.<type> (§III.3.42)
  | ldind_stack | ldind_address | ldind_managed | ldind_ref_not_generic
  | ldind_ref_reference | ldind_assignable | ldind_result
  -- constrained. callvirt (§III.2.1)
  | constrained_follows | constrained_type_token | constrained_method
  | constrained_has_this | constrained_accessible | constrained_no_byref_return
  | constrained_stack | constrained_ptr_byref | constrained_ptr_type
  | constrained_this | constrained_args | constrained_result
  -- volatile. (§III.2.6)
  | volatile_follows | volatile_repeat | volatile_transparent
  deriving DecidableEq, Repr

private def std (p : Partition) (sect : List Nat) (para : String) : Source :=
  .standard p sect para

/-- "Correct CIL generation always requires guaranteeing that the top items on
the stack correspond to the types shown in the stack transition diagram." -/
private def stackDiagram : Source :=
  std .III [1, 8] "paragraph 5 (\"The verifiability section of each operation description…\")"

open ClauseKind Verdict in
/-- The data attached to each clause. -/
def ClauseId.info : ClauseId → ClauseInfo
  | .ldloc_index =>
    { kind := requires invalid
      text := "indx is the index of a local variable of the method"
      sources := [std .III [3, 43] "Correctness, sentence 1"] }
  | .ldloc_range =>
    { kind := requires invalid
      text := "indx is at most 65534"
      sources := [std .III [3, 43] "Correctness, sentence 2"] }
  | .ldloc_init =>
    { kind := requires unverifiable
      text := "the method's localsinit flag is set"
      sources :=
        [ std .III [3, 43] "Verifiability, sentence 1"
        , std .III [1, 8, 1, 1] "paragraph 2 (\"verifiable methods shall have the localsinit bit set\")"
        , .convention "The standard lets a CLI accept a method without localsinit if it \
            performs definite-assignment analysis, and does not define that analysis. \
            This reading performs none. Should it?" ] }
  | .ldloc_result =>
    { kind := defines
      text := "the intermediate type of the local variable's type is pushed"
      sources :=
        [ std .III [3, 43] "Stack Transition"
        , std .III [3, 43] "Verifiability, sentence 2" ] }
  | .stloc_stack =>
    { kind := requires invalid
      text := "the stack holds at least one item, value"
      sources := [std .III [3, 63] "Stack Transition", stackDiagram] }
  | .stloc_index =>
    { kind := requires invalid
      text := "indx is the index of a local variable of the method"
      sources := [std .III [3, 63] "Correctness, sentence 1"] }
  | .stloc_range =>
    { kind := requires invalid
      text := "indx is at most 65534"
      sources := [std .III [3, 63] "Correctness, sentence 2"] }
  | .stloc_assignable =>
    { kind := requires unverifiable
      text := "the type of value is verifier-assignable-to the type of the local variable"
      sources := [std .III [3, 63] "Verifiability"] }
  | .stloc_result =>
    { kind := defines
      text := "value is popped"
      sources := [std .III [3, 63] "Stack Transition"] }
  | .add_stack =>
    { kind := requires invalid
      text := "the stack holds at least two items, value1 and value2"
      sources := [std .III [3, 1] "Stack Transition", stackDiagram] }
  | .add_tracked =>
    { kind := requires invalid
      text := "each operand has one of the six types tracked by the CLI"
      sources :=
        [ std .III [1, 5] "paragraph 1"
        , std .I [12, 1] "the sentence beginning \"User-defined value types can appear\""
        , .convention "Convention C-2 is applied: Table III.2 has no row or column for a \
            user-defined value type or a typed reference on the stack, and the sources do \
            not say whether an arithmetic instruction with such an operand is invalid or \
            only unverifiable. This reading treats it as invalid, like a cell marked ✗. \
            Finding F-007. Is that right?" ] }
  | .add_valid =>
    { kind := requires invalid
      text := "the cell of Table III.2 for the two operand types is not marked ✗, \
               and is not restricted to instructions other than add"
      sources :=
        [ std .III [3, 1] "Correctness and Verifiability"
        , std .III [1, 5] "Table III.2: Binary Numeric Operations" ] }
  | .add_verifiable =>
    { kind := requires unverifiable
      text := "the cell of Table III.2 for the two operand types is not shaded"
      sources :=
        [ std .III [3, 1] "Correctness and Verifiability"
        , std .III [1, 5] "Table III.2: Binary Numeric Operations" ] }
  | .add_result =>
    { kind := defines
      text := "both operands are popped and the result type given by Table III.2 is pushed"
      sources :=
        [ std .III [3, 1] "Stack Transition"
        , std .III [1, 5] "Table III.2: Binary Numeric Operations" ] }
  | .call_token =>
    { kind := requires invalid
      text := "method is a methodref, methoddef or methodspec token that refers to a method"
      sources :=
        [ std .III [3, 19] "Description, paragraph 1"
        , std .III [3, 19] "Verifiability, item (a)"
        , .convention "Item (a) stands in the Verifiability paragraph, which states \
            requirements of correct CIL as well as conditions of verification, and does not \
            say which this is. This reading makes it a requirement of correct CIL, because \
            the Description defines call only for a token that names a method. Finding \
            F-009. Is that right?" ] }
  | .call_stack =>
    { kind := requires invalid
      text := "the stack holds the this pointer, if the method requires one, and one item \
               for each parameter"
      sources :=
        [ std .III [3, 19] "Stack Transition"
        , std .III [3, 19] "Correctness, sentence 1" ] }
  | .call_this =>
    { kind := requires unverifiable
      text := "the type of the this pointer on the stack is verifier-assignable-to the \
               this type of the method's signature"
      sources := [std .III [3, 19] "Verifiability, item (b)"] }
  | .call_args =>
    { kind := requires unverifiable
      text := "the type of each argument on the stack is verifier-assignable-to the type \
               of the corresponding parameter"
      sources :=
        [ std .III [3, 19] "Verifiability, item (c)"
        , std .III [1, 6] "paragraph 2" ]
      leftOut := some "The Correctness paragraph of §III.3.19 also asks for \"the correct \
        number and type of arguments\". The number is the clause call_stack. No clause \
        states what the correct type is as a condition of validity: finding F-001 says \
        why." }
  | .call_accessible =>
    { kind := requires unverifiable
      text := "the method is accessible from the call site"
      sources := [std .III [3, 19] "Verifiability, item (d)"] }
  | .call_not_abstract =>
    { kind := requires invalid
      text := "the method is not abstract"
      sources :=
        [ std .II [15, 2] "the sentence beginning \"Abstract virtual methods\""
        , std .II [3] "the sentence beginning \"Note that even if a program follows the \
            syntax\""
        , std .III [3, 19] "Verifiability, item (e)"
        , .convention "Item (e) stands in the Verifiability paragraph, which states \
            requirements of correct CIL as well as conditions of verification, and does not \
            say which this is. This reading makes it a requirement of correct CIL, because \
            §II.15.2 says that an abstract virtual method shall be called only with \
            callvirt. Finding F-017. Is that right?" ] }
  | .call_no_byref_return =>
    { kind := requires unverifiable
      text := "the method does not return a managed pointer"
      sources :=
        [ std .III [1, 8, 1, 2, 1] "paragraph after the table (\"A method can be defined as \
            returning a managed pointer, but calls upon such methods are not verifiable.\")" ] }
  | .call_result =>
    { kind := defines
      text := "the this pointer and the arguments are popped; if the method returns a value, \
               the intermediate type of its return type is pushed"
      sources :=
        [ std .III [3, 19] "Stack Transition"
        , std .III [3, 19] "Description, last paragraph"
        , std .III [3, 19] "Verifiability, paragraph after item (e)" ] }
  | .leave_target =>
    { kind := requires invalid
      text := "target is the first byte of an instruction of the method"
      sources :=
        [ std .III [3, 46] "Correctness"
        , std .III [1, 7, 6] "whole section"
        , std .III [1, 7, 2] "paragraph 1" ] }
  | .leave_src_handler =>
    { kind := requires invalid
      text := "if the source is within a filter, fault handler or finally handler, the \
               target is within the same one"
      sources := [std .I [12, 4, 2, 8, 2, 8] "source, rule 1"] }
  | .leave_src_protected =>
    { kind := requires invalid
      text := "if the source is within a protected block, the target is within the same \
               protected block, within an enclosing protected block, the first instruction \
               of a disjoint protected block, or not within any protected block"
      sources := [std .I [12, 4, 2, 8, 2, 8] "source, rule 2"] }
  | .leave_src_catch =>
    { kind := requires invalid
      text := "if the source is within a catch handler or filtered handler, the target is \
               within the same handler, within the associated protected block, within a \
               protected block that encloses the handler, the first instruction of a \
               disjoint protected block, or not within any protected block"
      sources := [std .I [12, 4, 2, 8, 2, 8] "source, rule 3"] }
  | .leave_tgt_handler =>
    { kind := requires invalid
      text := "if the target is within a filter or handler, the source is within the same one"
      sources := [std .I [12, 4, 2, 8, 2, 8] "target, rule 1"] }
  | .leave_tgt_protected =>
    { kind := requires invalid
      text := "if the target is within a protected block and is not its first instruction, \
               the source is within the same protected block or within its associated catch \
               handler or filtered handler"
      sources := [std .I [12, 4, 2, 8, 2, 8] "target, rule 2"] }
  | .leave_result =>
    { kind := defines
      text := "control goes to target with an empty stack; there is no fall-through"
      sources :=
        [ std .III [3, 46] "Description, paragraphs 1 and 2"
        , std .I [12, 4, 2, 8, 1] "the note beginning \"Most instructions can allow control to fall through\"" ] }
  | .ldind_stack =>
    { kind := requires invalid
      text := "the stack holds at least one item, addr"
      sources := [std .III [3, 42] "Stack Transition", stackDiagram] }
  | .ldind_address =>
    { kind := requires invalid
      text := "addr is a managed pointer or a native int"
      sources := [std .III [3, 42] "Description, paragraph 1"] }
  | .ldind_managed =>
    { kind := requires unverifiable
      text := "addr is a managed pointer, T&"
      sources := [std .III [3, 42] "Verifiability, both paragraphs"] }
  | .ldind_ref_not_generic =>
    { kind := requires invalid
      text := "for ldind.ref, T is not a generic parameter"
      sources := [std .III [3, 42] "Correctness, sentence 2"] }
  | .ldind_ref_reference =>
    { kind := requires unverifiable
      text := "for ldind.ref, T is a reference type"
      sources := [std .III [3, 42] "Verifiability, paragraph 1"] }
  | .ldind_assignable =>
    { kind := requires unverifiable
      text := "for the other variants, T is assignable-to the type named by the instruction"
      sources := [std .III [3, 42] "Verifiability, paragraph 2"]
      leftOut := some "The Correctness paragraph of §III.3.42 asks that ldind be used \"in a \
        manner consistent with the type of the pointer\". No clause states that as a \
        condition of validity: finding F-001 says why. The Description also asks that the \
        address be aligned for the type; the state these rules read records no alignment, \
        so no clause states that either." }
  | .ldind_result =>
    { kind := defines
      text := "addr is popped; ldind.ref pushes the verification type of T, and the other \
               variants push the intermediate type of the type named by the instruction"
      sources :=
        [ std .III [3, 42] "Stack Transition"
        , std .III [3, 42] "Verifiability, both paragraphs" ] }
  | .callvirt_token =>
    { kind := requires invalid
      text := "method is a methoddef, methodref or methodspec token that refers to a method"
      sources :=
        [ std .III [4, 2] "Description, paragraph beginning \"method is a metadata token\""
        , std .III [4, 2] "Correctness, sentence 1" ] }
  | .callvirt_has_this =>
    { kind := requires invalid
      text := "the method takes a this pointer"
      sources :=
        [ std .III [4, 2] "Description, paragraph beginning \"The arguments are placed on the \
            stack\" (\"The this pointer (always required for callvirt) shall be pushed first\")" ] }
  | .callvirt_accessible =>
    { kind := requires unverifiable
      text := "the method is accessible from the call site"
      sources := [std .III [4, 2] "Verifiability, item (d)"] }
  | .callvirt_no_byref_return =>
    { kind := requires unverifiable
      text := "the method does not return a managed pointer"
      sources := [ std .III [1, 8, 1, 2, 1] "paragraph after the table (\"A method can be defined as \
            returning a managed pointer, but calls upon such methods are not verifiable.\")" ] }
  | .callvirt_stack =>
    { kind := requires invalid
      text := "the stack holds obj and one item for each parameter"
      sources :=
        [ std .III [4, 2] "Stack Transition"
        , std .III [4, 2] "Correctness, sentence 1" ] }
  | .callvirt_this =>
    { kind := requires unverifiable
      text := "the type of obj is verifier-assignable-to the this type of the method's signature"
      sources := [std .III [4, 2] "Verifiability, item (b)"] }
  | .callvirt_args =>
    { kind := requires unverifiable
      text := "the type of each argument on the stack is verifier-assignable-to the type \
               of the corresponding parameter"
      sources :=
        [ std .III [4, 2] "Verifiability, item (c)"
        , std .III [1, 6] "paragraph 2" ] }
  | .callvirt_result =>
    { kind := defines
      text := "obj and the arguments are popped; if the method returns a value, the \
               intermediate type of its return type is pushed"
      sources :=
        [ std .III [4, 2] "Stack Transition"
        , std .III [4, 2] "Description, paragraph beginning \"callvirt pops the object\""
        , std .III [4, 2] "Verifiability, paragraph after item (d)" ] }
  | .constrained_follows =>
    { kind := requires invalid
      text := "the prefix is immediately followed by a callvirt instruction"
      sources :=
        [ std .III [2, 1] "Correctness, sentence 1"
        , std .III [2, 1] "Description, sentence 1"
        , .augment "Static Interface Methods"
            "III.2.1, constrained. - (prefix) invoke a member on a value of a variable type \
              (page 316)" .III [2, 1] ]
      leftOut := some "This clause accepts only callvirt. Under the Static Interface Methods \
        heading cited, the augments document replaces the two sentences of §III.2.1 cited \
        here, and permits the prefix on call and ldftn as well as on callvirt. The call and \
        ldftn forms apply to a virtual static method of an interface. Covering them needs the \
        rules for call and ldftn as the augments document amends them, and the project has not \
        written those rules yet. Until it has, constrained. call is rejected here as invalid, \
        and that is not what the sources say. A constrained. ldftn cannot be written at all: \
        ldftn is not among the instructions written so far." }
  | .constrained_type_token =>
    { kind := requires invalid
      text := "thisType is a typedef, typeref or typespec token that refers to a type"
      sources := [std .III [2, 1] "Correctness, sentence 2"] }
  | .constrained_method =>
    { kind := requires invalid
      text := "method is a methoddef, methodref or methodspec token that refers to a method"
      sources :=
        [ std .III [4, 2] "Description, paragraph beginning \"method is a metadata token\""
        , std .III [4, 2] "Correctness, sentence 1" ] }
  | .constrained_has_this =>
    { kind := requires invalid
      text := "the method takes a this pointer"
      sources :=
        [ std .III [4, 2] "Description, paragraph beginning \"The arguments are placed on the \
            stack\" (\"The this pointer (always required for callvirt) shall be pushed first\")" ] }
  | .constrained_accessible =>
    { kind := requires unverifiable
      text := "the method is accessible from the call site"
      sources :=
        [ std .III [4, 2] "Verifiability, item (d)"
        , std .III [2, 1] "Verifiability, sentence 2" ] }
  | .constrained_no_byref_return =>
    { kind := requires unverifiable
      text := "the method does not return a managed pointer"
      sources := [ std .III [1, 8, 1, 2, 1] "paragraph after the table (\"A method can be defined as \
            returning a managed pointer, but calls upon such methods are not verifiable.\")" ] }
  | .constrained_stack =>
    { kind := requires invalid
      text := "the stack holds ptr, in the position of the this pointer, and one item for \
               each parameter"
      sources :=
        [ std .III [2, 1] "Stack Transition"
        , std .III [4, 2] "Stack Transition" ] }
  | .constrained_ptr_byref =>
    { kind := requires invalid
      text := "ptr is a managed pointer"
      sources := [std .III [2, 1] "Description, sentence 2"] }
  | .constrained_ptr_type =>
    { kind := requires unverifiable
      text := "ptr is a managed pointer to thisType"
      sources :=
        [ std .III [2, 1] "Verifiability, sentence 1"
        , std .III [2, 1] "Description, sentence 2" ] }
  | .constrained_this =>
    { kind := requires unverifiable
      text := "boxed thisType is verifier-assignable-to the type the method belongs to"
      sources :=
        [ std .III [2, 1] "Verifiability, sentence 3 (\"This is equivalent to requiring that a \
            boxed thisType must be a subclass of the class which method belongs to.\")"
        , std .III [2, 1] "Verifiability, sentence 2" ] }
  | .constrained_args =>
    { kind := requires unverifiable
      text := "the type of each argument on the stack is verifier-assignable-to the type \
               of the corresponding parameter"
      sources :=
        [ std .III [4, 2] "Verifiability, item (c)"
        , std .III [2, 1] "Verifiability, sentence 2" ] }
  | .constrained_result =>
    { kind := defines
      text := "ptr and the arguments are popped; if the method returns a value, the \
               intermediate type of its return type is pushed"
      sources :=
        [ std .III [2, 1] "Stack Transition"
        , std .III [4, 2] "Stack Transition"
        , std .III [4, 2] "Description, paragraph beginning \"callvirt pops the object\""
        , std .III [4, 2] "Verifiability, paragraph after item (d)" ] }
  | .volatile_follows =>
    { kind := requires invalid
      text := "the instruction that follows the prefix is one that volatile. may precede"
      sources :=
        [ std .III [2, 6] "Description, paragraph 2"
        , std .III [2, 6] "Correctness and Verifiability"
        , std .III [2] "paragraph 1 (\"It is not valid CIL to have a prefix without \
            immediately following it by one of the instructions it is permitted to precede.\")" ] }
  | .volatile_repeat =>
    { kind := requires invalid
      text := "the volatile. prefix appears only once on the instruction"
      sources :=
        [ .convention "Convention C-2 is applied: the sources do not say what a prefix that \
            appears twice on one instruction means, so it is invalid. Finding F-003. Should a \
            repeated prefix be accepted?" ] }
  | .volatile_transparent =>
    { kind := defines
      text := "the prefixed instruction has the stack transition of the instruction without \
               the prefix"
      sources :=
        [ std .III [2, 6] "Stack Transition"
        , std .III [1, 7, 1] "paragraph 4 (a prefixed instruction is one instruction)" ] }

/-- Every clause, in declaration order. -/
def ClauseId.all : List ClauseId :=
  [ .ldloc_index, .ldloc_range, .ldloc_init, .ldloc_result
  , .stloc_stack, .stloc_index, .stloc_range, .stloc_assignable, .stloc_result
  , .add_stack, .add_tracked, .add_valid, .add_verifiable, .add_result
  , .call_token, .call_stack, .call_this, .call_args, .call_accessible
  , .call_not_abstract, .call_no_byref_return, .call_result
  , .callvirt_token, .callvirt_has_this, .callvirt_accessible, .callvirt_no_byref_return
  , .callvirt_stack, .callvirt_this, .callvirt_args, .callvirt_result
  , .leave_target, .leave_src_handler, .leave_src_protected, .leave_src_catch
  , .leave_tgt_handler, .leave_tgt_protected, .leave_result
  , .ldind_stack, .ldind_address, .ldind_managed, .ldind_ref_not_generic
  , .ldind_ref_reference, .ldind_assignable, .ldind_result
  , .constrained_follows, .constrained_type_token, .constrained_method
  , .constrained_has_this, .constrained_accessible, .constrained_no_byref_return
  , .constrained_stack, .constrained_ptr_byref, .constrained_ptr_type
  , .constrained_this, .constrained_args, .constrained_result
  , .volatile_follows, .volatile_repeat, .volatile_transparent ]

/-- `ClauseId.all` lists every clause. -/
theorem ClauseId.mem_all (c : ClauseId) : c ∈ ClauseId.all := by
  cases c <;> decide

/-- No clause is without a source. -/
theorem ClauseId.sources_ne_nil (c : ClauseId) : c.info.sources ≠ [] := by
  cases c <;> simp [ClauseId.info]

/-- The verdict when a clause fails. A clause that only defines part of the
result cannot fail; it is given `invalid` here and never used. -/
def ClauseId.onFail (c : ClauseId) : Verdict :=
  match c.info.kind with
  | .requires v => v
  | .defines => .invalid
  | .allows => .invalid

/-- Does the clause rest on a convention: a choice the sources do not make? -/
def ClauseId.isConvention (c : ClauseId) : Bool :=
  c.info.sources.any fun s =>
    match s with
    | .convention _ => true
    | _ => false

/-- The verdict for a set of failed clauses. "Only valid programs shall be
verifiable" (§III.1.8.1, last paragraph): if any failed clause makes the code
invalid, the verdict is `invalid`; otherwise it is `unverifiable`. -/
def verdictOf (failed : List ClauseId) : Verdict :=
  if failed.any (fun c => c.onFail = .invalid) then .invalid else .unverifiable

end Codicil.Proposal
