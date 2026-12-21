/-!
# Reading the evaluation stack

A stack is a list whose head is the top item. `top1` and `top2` only take a
stack apart. `popN` does more: it turns the top items round into the order they
were pushed, so it is written twice, as the relation `PopsN` and as a function,
with a proof that the two agree.
-/

namespace Codicil

/-- The top item of a stack and the rest, if the stack is not empty. -/
def top1 {α : Type} : List α → Option (α × List α)
  | a :: rest => some (a, rest)
  | [] => none

/-- The top two items of a stack and the rest: the top item first. -/
def top2 {α : Type} : List α → Option (α × α × List α)
  | a :: b :: rest => some (a, b, rest)
  | _ => none

/-- `PopsN n stack items rest`: the top `n` items of `stack` are `items`, given in
the order they were pushed (the last pushed is last), and `rest` is the stack
beneath them. -/
def PopsN {α : Type} (n : Nat) (stack items rest : List α) : Prop :=
  items.length = n ∧ stack = items.reverse ++ rest

/-- The top `n` items of a stack, in the order they were pushed, and the rest. -/
def popN {α : Type} (n : Nat) (stack : List α) : Option (List α × List α) :=
  if n ≤ stack.length then some ((stack.take n).reverse, stack.drop n) else none

/-- **`popN` computes `PopsN`.** -/
theorem popN_iff {α : Type} (n : Nat) (stack items rest : List α) :
    popN n stack = some (items, rest) ↔ PopsN n stack items rest := by
  unfold popN PopsN
  constructor
  · intro h
    by_cases hn : n ≤ stack.length
    · simp only [hn, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      constructor
      · simp [List.length_take, Nat.min_eq_left hn]
      · simp [List.take_append_drop]
    · simp [hn] at h
  · rintro ⟨h1, h2⟩
    subst h1 h2
    simp

/-- `PopsCall n stack obj args rest`: the stack holds, from the top, `n` arguments
and beneath them `obj`. `args` are the arguments in the order they were pushed. -/
def PopsCall {α : Type} (n : Nat) (stack : List α) (obj : α) (args rest : List α) : Prop :=
  PopsN (n + 1) stack (obj :: args) rest

/-- For a call through an object: the object, the `n` arguments above it in the
order they were pushed, and the rest of the stack. -/
def popCall {α : Type} (n : Nat) (stack : List α) : Option (α × List α × List α) :=
  match popN (n + 1) stack with
  | some (obj :: args, rest) => some (obj, args, rest)
  | _ => none

/-- **`popCall` computes `PopsCall`.** -/
theorem popCall_iff {α : Type} (n : Nat) (stack : List α) (obj : α) (args rest : List α) :
    popCall n stack = some (obj, args, rest) ↔ PopsCall n stack obj args rest := by
  unfold PopsCall
  rw [← popN_iff]
  unfold popCall
  cases h : popN (n + 1) stack with
  | none => simp
  | some p =>
    obtain ⟨items, r⟩ := p
    cases items with
    | nil => simp
    | cons a as => simp [and_assoc]

end Codicil
