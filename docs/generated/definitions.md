# Definitions

> Generated from the Lean source by `scripts/docs.sh`. Do not edit.

## Shared definitions, with their sources

A shared definition is a table, predicate or function that rules use and that is more than a lookup of what the instruction or the method supplies. Each records the places in the sources it is written from. These are checked, as a rule's are, so that no amendment made by the [augments document](augments.md), the .NET runtime's addendum to ECMA-335, is overlooked.

### [`addCell`](definitions.md#Codicil.addCell)

**Defines.** Table III.2, Binary Numeric Operations, as it applies to add.

**Written from.**

- §III.1.5, Table III.2: Binary Numeric Operations ([§III.1.5](by-section.md#III.1.5))
- §III.1.5, paragraph 1 (the types tracked by the CLI) ([§III.1.5](by-section.md#III.1.5))
- §III.1.5, the sentences on Table III.2 (boxes marked ✗; shaded boxes) ([§III.1.5](by-section.md#III.1.5))

**Written by.** One author, so far. Two further authors are each to draft this definition without seeing it or each other's draft. This one is then compared with their two drafts, as a third draft with no more weight than either.

## Every definition the rules use

A clause is one named condition or step of a rule, and a rule's shape gives the clauses it uses, in order, and the kind of line each stands on (`bind`, `test`, `note` or `done`). Below is every predicate, function, table and structure that a rule or a group of shared clauses mentions, as it is written in the library, found by following the rules' own references. How a rule is read (when it accepts, which clauses fail, the verdict) is defined once, for every rule, in `Codicil/Tree.lean`.

### `Codicil/Families/Add.lean`

<a id="Codicil.Add.kinds"></a>

```lean
/-- The types tracked by the CLI for two operands, if both have one. -/
def kinds {Ty : Type} (kind : Ty → Option Kind) (value1 value2 : Ty) : Option (Kind × Kind) :=
  match kind value1, kind value2 with
  | some k1, some k2 => some (k1, k2)
  | _, _ => none
```

### `Codicil/Families/Call.lean`

<a id="Codicil.Call.thisCount"></a>

```lean
/-- The number of `this` pointers the method takes: one or none. -/
def thisCount {Ty : Type} (m : Callee Ty) : Nat := m.this.toList.length
```

<a id="Codicil.Call.arity"></a>

```lean
/-- The number of items a call pops. -/
def arity {Ty : Type} (m : Callee Ty) : Nat := thisCount m + m.params.length
```

<a id="Codicil.Call.ThisAssignable"></a>

```lean
/-- If the method takes a `this` pointer, the first of the actual arguments is
verifier-assignable-to the method's `this` type. -/
def ThisAssignable {Ty : Type} (VA : Ty → Ty → Prop) (m : Callee Ty) (actuals : List Ty) : Prop :=
  ∀ tt a, m.this = some tt → actuals.head? = some a → VA a tt
```

<a id="Codicil.Call.thisAssignable"></a>

```lean
def thisAssignable {Ty : Type} (VA : Ty → Ty → Prop) [DecidableRel VA] (m : Callee Ty)
    (actuals : List Ty) : Bool :=
  match m.this, actuals.head? with
  | some tt, some a => decide (VA a tt)
  | _, _ => true
```

### `Codicil/Families/Ldind.lean`

<a id="Codicil.Ldind.IndType"></a>

```lean
/-- The type named by the suffix of an `ldind.<type>` instruction (§III.3.42,
format table). `ldind.u8` is an alias of `ldind.i8` and decodes to `i8`. -/
inductive IndType where
  | i1 | u1 | i2 | u2 | i4 | u4 | i8 | i | r4 | r8 | ref
  deriving DecidableEq, Repr
```

<a id="Codicil.Ldind.Reads"></a>

```lean
/-- What the rule reads from the definitions of types. Each field is a question
about a type that the shared definitions answer; nothing here says what the
answer is. -/
structure Reads (Ty : Type) where
  /-- For a managed pointer type `T&`, `T`. -/
  pointee : Ty → Option Ty
  /-- Is the type the stack type native int? -/
  isNativeInt : Ty → Bool
  /-- Is the type a generic parameter? -/
  isGenericParam : Ty → Bool
  /-- Is the type a reference type (§I.8.7)? -/
  isReference : Ty → Bool
  /-- The built-in type named by an `ldind` suffix other than `ref`. -/
  ofInd : IndType → Ty
  /-- The intermediate type of a type (§I.8.7). -/
  intermediate : Ty → Ty
  /-- The verification type of a type (§I.8.7). -/
  verification : Ty → Ty
  /-- `AssignableTo t u`: `t` is assignable-to `u` (§I.8.7.3). -/
  AssignableTo : Ty → Ty → Prop
  decAssignable : DecidableRel AssignableTo
```

<a id="Codicil.Ldind.IsAddress"></a>

```lean
/-- `IsAddress R addr`: addr is a managed pointer or a native int. -/
def IsAddress {Ty : Type} (R : Reads Ty) (addr : Ty) : Prop :=
  (∃ t, R.pointee addr = some t) ∨ R.isNativeInt addr = true
```

<a id="Codicil.Ldind.isAddress"></a>

```lean
/-- The executable form of `IsAddress`. -/
def isAddress {Ty : Type} (R : Reads Ty) (addr : Ty) : Bool :=
  (R.pointee addr).isSome || R.isNativeInt addr
```

<a id="Codicil.Ldind.pushed"></a>

```lean
/-- The executable form of `Pushes`. -/
def pushed {Ty : Type} (R : Reads Ty) (type : IndType) (t : Ty) : Ty :=
  match type with
  | .ref => R.verification t
  | ty => R.intermediate (R.ofInd ty)
```

### `Codicil/Families/Leave.lean`

<a id="Codicil.Leave.Region"></a>

```lean
/-- A run of addresses: `start` is the address of the first instruction and
`stop` the address just past the last. -/
structure Region where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr
```

<a id="Codicil.Leave.Region.has"></a>

```lean
/-- The address is within the region. "An instruction is considered to be within a
block even if the source of the instruction is at the very start of that block"
(§I.12.4.2.8.2). -/
def Region.has (r : Region) (a : Nat) : Bool := r.start ≤ a && a < r.stop
```

<a id="Codicil.Leave.Region.encloses"></a>

```lean
/-- `q.encloses r`: every address of `r` is an address of `q`. -/
def Region.encloses (q r : Region) : Bool := q.start ≤ r.start && r.stop ≤ q.stop
```

<a id="Codicil.Leave.Region.disjoint"></a>

```lean
/-- The two regions share no address. -/
def Region.disjoint (q r : Region) : Bool := q.stop ≤ r.start || r.stop ≤ q.start
```

<a id="Codicil.Leave.HandlerKind"></a>

```lean
/-- The kinds of handler (§I.12.4.2.7, last paragraph). A filtered handler has a
filter, which is a block of its own. -/
inductive HandlerKind where
  | catch
  | filtered (filter : Region)
  | finally
  | fault
  deriving DecidableEq, Repr
```

<a id="Codicil.Leave.Entry"></a>

```lean
/-- One exception entry (§I.12.4.2.7). `protected` is the protected block, "also
called a try block". -/
structure Entry where
  «protected» : Region
  handler : Region
  kind : HandlerKind
  deriving DecidableEq, Repr
```

<a id="Codicil.Leave.Entry.catching"></a>

```lean
/-- Is the handler a catch handler or a filtered handler? -/
def Entry.catching (e : Entry) : Bool :=
  match e.kind with
  | .catch | .filtered _ => true
  | _ => false
```

<a id="Codicil.Leave.Entry.sealed"></a>

```lean
/-- The blocks of the entry that `leave` cannot exit: its filter, if it has one,
and its handler, if that is a fault handler or a finally handler. -/
def Entry.sealed (e : Entry) : List Region :=
  match e.kind with
  | .catch => []
  | .filtered f => [f]
  | .finally | .fault => [e.handler]
```

<a id="Codicil.Leave.Entry.filterAndHandler"></a>

```lean
/-- The filter, if any, and the handler of the entry. -/
def Entry.filterAndHandler (e : Entry) : List Region :=
  match e.kind with
  | .filtered f => [f, e.handler]
  | _ => [e.handler]
```

<a id="Codicil.Leave.Entry.AssociatedWith"></a>

```lean
/-- **Associated.** The handler of `e` is associated with the protected block `b`
when it is a catch handler or filtered handler and `b` is the protected block of
`e`. Two entries can have the same protected block ("they mutually protect",
§I.12.4.2.7); the handlers of both are then associated with it. This is the one
definition of the word; both rules that use it use this. -/
def Entry.AssociatedWith (e : Entry) (b : Region) : Prop :=
  e.catching = true ∧ e.protected = b
```

<a id="Codicil.Leave.Entry.associatedWith"></a>

```lean
def Entry.associatedWith (e : Entry) (b : Region) : Bool :=
  e.catching && decide (e.protected = b)
```

<a id="Codicil.Leave.InNoProtected"></a>

```lean
/-- The address is not within any protected block. -/
def InNoProtected (entries : List Entry) (a : Nat) : Prop :=
  ∀ q ∈ entries, q.protected.has a = false
```

<a id="Codicil.Leave.SrcSealed"></a>

```lean
/-- Source, rule 1: if the source is within a filter, fault handler or finally
handler, the target is within the same one. -/
def SrcSealed (entries : List Entry) (src tgt : Nat) : Prop :=
  ∀ e ∈ entries, ∀ r ∈ e.sealed, r.has src = true → r.has tgt = true
```

<a id="Codicil.Leave.SrcProtected"></a>

```lean
/-- Source, rule 2: if the source is within a protected block, the target is
within the same protected block, within an enclosing protected block, the first
instruction of a disjoint protected block, or not within any protected block. -/
def SrcProtected (entries : List Entry) (src tgt : Nat) : Prop :=
  ∀ e ∈ entries, e.protected.has src = true →
      e.protected.has tgt = true
    ∨ (∃ q ∈ entries, q.protected.encloses e.protected = true ∧ q.protected.has tgt = true)
    ∨ (∃ q ∈ entries, q.protected.disjoint e.protected = true ∧ q.protected.start = tgt)
    ∨ InNoProtected entries tgt
```

<a id="Codicil.Leave.SrcCatch"></a>

```lean
/-- Source, rule 3: if the source is within a catch handler or filtered handler,
the target is within the same handler, within the associated protected block,
within a protected block that encloses the handler, the first instruction of a
disjoint protected block, or not within any protected block. -/
def SrcCatch (entries : List Entry) (src tgt : Nat) : Prop :=
  ∀ e ∈ entries, e.catching = true → e.handler.has src = true →
      e.handler.has tgt = true
    ∨ (∃ q ∈ entries, e.AssociatedWith q.protected ∧ q.protected.has tgt = true)
    ∨ (∃ q ∈ entries, q.protected.encloses e.handler = true ∧ q.protected.has tgt = true)
    ∨ (∃ q ∈ entries, q.protected.disjoint e.handler = true ∧ q.protected.start = tgt)
    ∨ InNoProtected entries tgt
```

<a id="Codicil.Leave.TgtHandler"></a>

```lean
/-- Target, rule 1: if the target is within a filter or handler, the source is
within the same one. -/
def TgtHandler (entries : List Entry) (src tgt : Nat) : Prop :=
  ∀ e ∈ entries, ∀ r ∈ e.filterAndHandler, r.has tgt = true → r.has src = true
```

<a id="Codicil.Leave.TgtProtected"></a>

```lean
/-- Target, rule 2: if the target is within a protected block and is not its
first instruction, the source is within the same protected block or within its
associated catch handler or filtered handler. -/
def TgtProtected (entries : List Entry) (src tgt : Nat) : Prop :=
  ∀ e ∈ entries, e.protected.has tgt = true → tgt ≠ e.protected.start →
      e.protected.has src = true
    ∨ (∃ h ∈ entries, h.AssociatedWith e.protected ∧ h.handler.has src = true)
```

<a id="Codicil.Leave.inNoProtected"></a>

```lean
def inNoProtected (entries : List Entry) (a : Nat) : Bool :=
  entries.all fun q => !q.protected.has a
```

<a id="Codicil.Leave.srcSealed"></a>

```lean
def srcSealed (entries : List Entry) (src tgt : Nat) : Bool :=
  entries.all fun e => e.sealed.all fun r => !r.has src || r.has tgt
```

<a id="Codicil.Leave.srcProtected"></a>

```lean
def srcProtected (entries : List Entry) (src tgt : Nat) : Bool :=
  entries.all fun e =>
    !e.protected.has src
    || e.protected.has tgt
    || entries.any (fun q => q.protected.encloses e.protected && q.protected.has tgt)
    || entries.any (fun q => q.protected.disjoint e.protected && decide (q.protected.start = tgt))
    || inNoProtected entries tgt
```

<a id="Codicil.Leave.srcCatch"></a>

```lean
def srcCatch (entries : List Entry) (src tgt : Nat) : Bool :=
  entries.all fun e =>
    !(e.catching && e.handler.has src)
    || e.handler.has tgt
    || entries.any (fun q => e.associatedWith q.protected && q.protected.has tgt)
    || entries.any (fun q => q.protected.encloses e.handler && q.protected.has tgt)
    || entries.any (fun q => q.protected.disjoint e.handler && decide (q.protected.start = tgt))
    || inNoProtected entries tgt
```

<a id="Codicil.Leave.tgtHandler"></a>

```lean
def tgtHandler (entries : List Entry) (src tgt : Nat) : Bool :=
  entries.all fun e => e.filterAndHandler.all fun r => !r.has tgt || r.has src
```

<a id="Codicil.Leave.tgtProtected"></a>

```lean
def tgtProtected (entries : List Entry) (src tgt : Nat) : Bool :=
  entries.all fun e =>
    !(e.protected.has tgt && decide (tgt ≠ e.protected.start))
    || e.protected.has src
    || entries.any (fun h => h.associatedWith e.protected && h.handler.has src)
```

### `Codicil/Groups/Calls.lean`

<a id="Codicil.Calls.Callee"></a>

```lean
/-- The facts about a called method that the rules for calls read. All of it is
input, supplied as data. -/
structure Callee (Ty : Type) where
  /-- The type the method belongs to. -/
  owner : Ty
  /-- The type of the `this` parameter, if the method requires one. -/
  this : Option Ty
  /-- The parameter types, in order, not counting `this`. -/
  params : List Ty
  /-- The return type; `none` for `void`. -/
  ret : Option Ty
  /-- Is the method accessible from the calling method? -/
  accessible : Bool
  /-- Is the method abstract? -/
  abstract : Bool
```

<a id="Codicil.Calls.Forall₂"></a>

```lean
/-- `Forall₂ R as bs`: the two lists have the same length, and `R` holds of each
pair of corresponding items. -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)
```

<a id="Codicil.Calls.all2"></a>

```lean
/-- Do two lists have the same length, with `p` true of each pair? -/
def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false
```

<a id="Codicil.Calls.NoByrefReturn"></a>

```lean
/-- The method does not return a managed pointer. `pointee` gives, for a managed
pointer type `T&`, `T`. -/
def NoByrefReturn {Ty : Type} (pointee : Ty → Option Ty) (m : Callee Ty) : Prop :=
  ∀ r, m.ret = some r → pointee r = none
```

<a id="Codicil.Calls.noByrefReturn"></a>

```lean
def noByrefReturn {Ty : Type} (pointee : Ty → Option Ty) (m : Callee Ty) : Bool :=
  match m.ret with
  | none => true
  | some r => (pointee r).isNone
```

<a id="Codicil.Calls.methodLines"></a>

```lean
/-- The lines about the method called through `callvirt`: the token refers to a
method, the method takes a `this` pointer, it is accessible, and it does not
return a managed pointer. The lines below may use the method and its `this`
type. -/
def methodLines (emb : Clause → D) (pointee : Ty → Option Ty) (callee : Option (Callee Ty))
    {rest : Shape D} (next : Callee Ty → Ty → Rule D σ rest) :
    Rule D σ (methodShape emb rest) :=
  .bind (emb .method) callee fun m =>
  .bind (emb .hasThis) m.this fun thisType =>
  .test (emb .accessible) (m.accessible = true) <|
  .test (emb .noByrefReturn) (NoByrefReturn pointee m) <|
  next m thisType
```

<a id="Codicil.Calls.argsLine"></a>

```lean
/-- The line about the arguments: each is verifier-assignable-to the type of its
parameter. -/
def argsLine (emb : Clause → D) (VerifierAssignableTo : Ty → Ty → Prop)
    [DecidableRel VerifierAssignableTo] (args params : List Ty) {rest : Shape D}
    (next : Rule D σ rest) : Rule D σ (.test (emb .args) rest) :=
  .test (emb .args) (Forall₂ VerifierAssignableTo args params) next
```

<a id="Codicil.Calls.noByrefReturnLine"></a>

```lean
/-- The line about the return type alone, for a rule that states the other
conditions itself. -/
def noByrefReturnLine (emb : Clause → D) (pointee : Ty → Option Ty) (m : Callee Ty)
    {rest : Shape D} (next : Rule D σ rest) : Rule D σ (.test (emb .noByrefReturn) rest) :=
  .test (emb .noByrefReturn) (NoByrefReturn pointee m) next
```

### `Codicil/Groups/Prefixes.lean`

<a id="Codicil.Prefixes.Kind"></a>

```lean
/-- The prefixes written so far. -/
inductive Kind where
  | volatile | constrained
  deriving DecidableEq, Repr
```

<a id="Codicil.Prefixes.kindLines"></a>

```lean
/-- The two lines for one prefix that is on the instruction: it stands on an
instruction it may precede, and it appears only once. `permitted` says whether
the instruction is one the prefix may precede, and `count` how many times the
prefix appears. -/
def kindLines (emb : Clause → D) (k : Kind) (permitted : Bool) (count : Nat) {rest : Shape D}
    (next : Rule D σ rest) : Rule D σ (kindShape emb k rest) :=
  .test (emb (.permitted k)) (permitted = true) <|
  .test (emb (.once k)) (count ≤ 1) <|
  next
```

<a id="Codicil.Prefixes.togetherLine"></a>

```lean
/-- The line for an instruction with two different prefixes. `combinable` says
whether the standard says the two can be combined in the order they stand in. -/
def togetherLine (emb : Clause → D) (combinable : Bool) {rest : Shape D}
    (next : Rule D σ rest) : Rule D σ (.test (emb .together) rest) :=
  .test (emb .together) (combinable = true) next
```

<a id="Codicil.Prefixes.transparentLine"></a>

```lean
/-- The line for a prefix that leaves the stack transition as it is. -/
def transparentLine (emb : Clause → D) {rest : Shape D} (next : Rule D σ rest) :
    Rule D σ (.note (emb .transparent) rest) :=
  .note (emb .transparent) next
```

### `Codicil/Instr.lean`

<a id="Codicil.Prefix"></a>

```lean
/-- A prefix. `constrained.` carries its type token. -/
inductive Prefix where
  | volatile
  | constrained (thisType : Nat)
  deriving DecidableEq, Repr
```

<a id="Codicil.Op"></a>

```lean
/-- The decoded instructions written so far. Short and long encodings decode to
the same value: `ldloc.0`, `ldloc.s 0` and `ldloc 0` are all `ldloc 0`. -/
inductive Op where
  | ldloc (index : Nat)
  | stloc (index : Nat)
  | add
  | call (token : Nat)
  | callvirt (token : Nat)
  | leave (target : Nat)
  | ldind (type : Ldind.IndType)
  deriving DecidableEq, Repr
```

<a id="Codicil.Instr"></a>

```lean
/-- An instruction with its prefixes. "An instruction having one or more prefixes
introduces only one instruction that begins at the first byte of the first
instruction prefix" (§III.1.7.1). -/
structure Instr where
  prefixes : List Prefix
  op : Op
  deriving DecidableEq, Repr
```

<a id="Codicil.Base"></a>

```lean
/-- What the prefix lines stand in front of: the operation's own rule, or, for a
`callvirt` with a `constrained.` prefix, the rule for `constrained. callvirt`
with the prefix's type token and the method token. -/
inductive Base where
  | plain (op : Op)
  | constrainedCallvirt (thisType method : Nat)
  deriving DecidableEq, Repr
```

<a id="Codicil.constrainedToken"></a>

```lean
/-- The type token of the last `constrained.` prefix, if there is one. -/
def constrainedToken : List Prefix → Option Nat
  | [] => none
  | .constrained t :: rest => (constrainedToken rest).or (some t)
  | .volatile :: rest => constrainedToken rest
```

<a id="Codicil.Instr.base"></a>

```lean
def Instr.base (i : Instr) : Base :=
  match i.op, constrainedToken i.prefixes with
  | .callvirt method, some thisType => .constrainedCallvirt thisType method
  | op, _ => .plain op
```

<a id="Codicil.Op.volatileMayPrecede"></a>

```lean
/-- May `volatile.` precede the operation (§III.2.6)? Of the operations written
so far, only `ldind`. -/
def Op.volatileMayPrecede : Op → Bool
  | .ldind _ => true
  | _ => false
```

<a id="Codicil.Op.constrainedMayPrecede"></a>

```lean
/-- May `constrained.` precede the operation? Only `callvirt`, of the forms
written so far. -/
def Op.constrainedMayPrecede : Op → Bool
  | .callvirt _ => true
  | _ => false
```

<a id="Codicil.Prefix.isConstrained"></a>

```lean
def Prefix.isConstrained : Prefix → Bool
  | .constrained _ => true
  | .volatile => false
```

<a id="Codicil.Instr.volatiles"></a>

```lean
def Instr.volatiles (i : Instr) : Nat := i.prefixes.count .volatile
```

<a id="Codicil.Instr.constraineds"></a>

```lean
def Instr.constraineds (i : Instr) : Nat := i.prefixes.countP Prefix.isConstrained
```

<a id="Codicil.Instr.hasVolatile"></a>

```lean
def Instr.hasVolatile (i : Instr) : Bool := decide (0 < i.volatiles)
```

<a id="Codicil.Instr.hasConstrained"></a>

```lean
def Instr.hasConstrained (i : Instr) : Bool := decide (0 < i.constraineds)
```

<a id="Codicil.prefixRule"></a>

```lean
def prefixRule {σ : Type} (i : Instr) :
    (v c : Bool) → {sh : Shape Clause} → Rule Clause σ sh → Rule Clause σ (prefixShape v c sh)
  | false, false, _, r => r
  | true, false, _, r =>
    Prefixes.kindLines Clause.prefixes .volatile i.op.volatileMayPrecede i.volatiles <|
    Prefixes.transparentLine Clause.prefixes r
  | false, true, _, r =>
    Prefixes.kindLines Clause.prefixes .constrained i.op.constrainedMayPrecede i.constraineds r
  | true, true, _, r =>
    Prefixes.kindLines Clause.prefixes .volatile i.op.volatileMayPrecede i.volatiles <|
    Prefixes.kindLines Clause.prefixes .constrained i.op.constrainedMayPrecede i.constraineds <|
    -- The standard says of no pair of the prefixes written so far that they can be combined.
    Prefixes.togetherLine Clause.prefixes false <|
    Prefixes.transparentLine Clause.prefixes r
```

### `Codicil/Stack.lean`

<a id="Codicil.top1"></a>

```lean
/-- The top item of a stack and the rest, if the stack is not empty. -/
def top1 {α : Type} : List α → Option (α × List α)
  | a :: rest => some (a, rest)
  | [] => none
```

<a id="Codicil.top2"></a>

```lean
/-- The top two items of a stack and the rest: the top item first. -/
def top2 {α : Type} : List α → Option (α × α × List α)
  | a :: b :: rest => some (a, b, rest)
  | _ => none
```

<a id="Codicil.popN"></a>

```lean
/-- The top `n` items of a stack, in the order they were pushed, and the rest. -/
def popN {α : Type} (n : Nat) (stack : List α) : Option (List α × List α) :=
  if n ≤ stack.length then some ((stack.take n).reverse, stack.drop n) else none
```

<a id="Codicil.popCall"></a>

```lean
/-- For a call through an object: the object, the `n` arguments above it in the
order they were pushed, and the rest of the stack. -/
def popCall {α : Type} (n : Nat) (stack : List α) : Option (α × List α × List α) :=
  match popN (n + 1) stack with
  | some (obj :: args, rest) => some (obj, args, rest)
  | _ => none
```

### `Codicil/State.lean`

<a id="Codicil.State"></a>

```lean
/-- The verification state at one instruction. The top of the stack is the head
of the list. -/
structure State (Ty : Type) where
  stack : List Ty
  deriving DecidableEq, Repr
```

<a id="Codicil.State.push"></a>

```lean
/-- The state with one more item on the stack. -/
def State.push {Ty : Type} (t : Ty) (s : State Ty) : State Ty :=
  { s with stack := t :: s.stack }
```

<a id="Codicil.State.withStack"></a>

```lean
/-- The state with the stack replaced. -/
def State.withStack {Ty : Type} (stack : List Ty) (s : State Ty) : State Ty :=
  { s with stack := stack }
```

<a id="Codicil.Succ"></a>

```lean
/-- Where control goes after an instruction, and with what state. -/
structure Succ (Ty : Type) where
  /-- The state on falling through to the next instruction; `none` when the
  instruction does not fall through. -/
  next : Option (State Ty)
  /-- The state carried to each branch target. -/
  jumps : List (Nat × State Ty)
  deriving DecidableEq, Repr
```

<a id="Codicil.Succ.fallThrough"></a>

```lean
/-- Control falls through to the next instruction, in state `s`. -/
def Succ.fallThrough {Ty : Type} (s : State Ty) : Succ Ty := ⟨some s, []⟩
```

<a id="Codicil.Succ.branchTo"></a>

```lean
/-- Control goes to `target` only, in state `s`. -/
def Succ.branchTo {Ty : Type} (target : Nat) (s : State Ty) : Succ Ty := ⟨none, [(target, s)]⟩
```

### `Codicil/Tables/Numeric.lean`

<a id="Codicil.Num"></a>

```lean
/-- The numeric types "tracked by the CLI" (§III.1.5, paragraph 1). -/
inductive Num where
  | int32 | int64 | nativeInt | F
  deriving DecidableEq, Repr
```

<a id="Codicil.Kind"></a>

```lean
/-- The six types "tracked by the CLI" (§III.1.5, paragraph 1): the row and
column headings of the operand type tables. `byref` is the tables' `&` and `obj`
their `O`. -/
inductive Kind where
  | num (n : Num) | byref | obj
  deriving DecidableEq, Repr
```

<a id="Codicil.Cell"></a>

```lean
/-- A cell of an operand type table. -/
inductive Cell where
  /-- The cell holds a result type and is not shaded. -/
  | verifiable (result : Num)
  /-- The cell is shaded: "a CIL instruction that is not verifiable". -/
  | unverifiable
  /-- The cell is marked ✗, or lists instructions that do not include this one. -/
  | invalid
  deriving DecidableEq, Repr
```

<a id="Codicil.Cell.valid?"></a>

```lean
/-- What a cell gives an instruction. A cell that holds a result type `r` and is
not shaded gives `some (some r)`. A shaded cell admits the instruction and holds
no result type that verification uses: it gives `some none`. A cell that is
marked ✗, or that does not admit the instruction, gives `none`. -/
def Cell.valid? : Cell → Option (Option Num)
  | .verifiable r => some (some r)
  | .unverifiable => some none
  | .invalid => none
```

<a id="Codicil.addCell"></a>

```lean
/-- Table III.2 as a function, for `add`. Every cell not listed is marked ✗ or
admits only another instruction. -/
def addCell : Kind → Kind → Cell
  | .num .int32,     .num .int32     => .verifiable .int32
  | .num .int32,     .num .nativeInt => .verifiable .nativeInt
  | .num .int32,     .byref          => .unverifiable
  | .num .int64,     .num .int64     => .verifiable .int64
  | .num .nativeInt, .num .int32     => .verifiable .nativeInt
  | .num .nativeInt, .num .nativeInt => .verifiable .nativeInt
  | .num .nativeInt, .byref          => .unverifiable
  | .num .F,         .num .F         => .verifiable .F
  | .byref,          .num .int32     => .unverifiable
  | .byref,          .num .nativeInt => .unverifiable
  | _,               _               => .invalid
```

