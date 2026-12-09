module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSBitEncoding

/-!

# Classical operation semantics for the SAT wrapper

The evaluator uses immutable cons cells, finite tags and unary counters. A
transition inspects or constructs a fixed number of cells, moves a bounded
number of references, or tests/updates finite control. A shared reference
does not copy its referent. Counter loops below inspect and construct unary
cells explicitly. The step accumulator belongs to the evaluator, not to the
program. Proofs and semantic interpretations of replies are erased.

The controller uses a finite set of these programs. In a bit-tape
implementation, each reachable cell can be stored as a finite tag and a
bounded number of unary references. After T transitions the heap and
continuation contain O(input length + T) cells. A sequential tape can
therefore scan and compare all references in polynomial time per
transition. Counter magnitude is never hidden in an atomic arithmetic
operation.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace SumQLSSat.Classical

/-- A terminating classical evaluation and its transition count. -/
structure Eval (α : Type) where
  value : α
  steps : Nat

/-- Compose evaluations, accumulating the transitions of both. -/
def Eval.bind {α β : Type} (r : Eval α) (k : α → Eval β) : Eval β :=
  let s := k r.value
  ⟨s.value, r.steps + s.steps⟩

instance : Monad Eval where
  pure x := ⟨x, 0⟩
  bind := Eval.bind

/-- Execute one finite-control transition. Calls use only bounded cell operations. -/
def op {α : Type} (x : α) : Eval α := ⟨x, 1⟩

/-- Reading the result of a single transition. -/
@[simp] theorem value_op {α : Type} (x : α) : (op x).value = x := rfl
/-- A single transition consumes one step. -/
@[simp] theorem steps_op {α : Type} (x : α) : (op x).steps = 1 := rfl
/-- Sequencing evaluates the continuation on the first result. -/
@[simp] theorem value_bind {α β : Type} (r : Eval α) (k : α → Eval β) :
    (r >>= k).value = (k r.value).value := rfl
/-- Sequencing sums the counts of both executions. -/
@[simp] theorem steps_bind {α β : Type} (r : Eval α) (k : α → Eval β) :
    (r >>= k).steps = r.steps + (k r.value).steps := rfl

/-- Add unary counters by moving one counter cell per transition. -/
def add (a : Nat) : Nat → Eval Nat
  | 0 => op a
  | b + 1 => do
    let a' ← op (a + 1)
    add a' b

/-- The unary addition computes addition. -/
@[simp] theorem add_value (a b : Nat) : (add a b).value = a + b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih => simp [add, ih]; omega

/-- Each right-operand unary cell is inspected once. -/
@[simp] theorem add_steps (a b : Nat) : (add a b).steps = b + 1 := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih => simp [add, ih]; omega

/-- Compare counters by popping both until one is empty. -/
def le : Nat → Nat → Eval Bool
  | 0, _ => op true
  | _ + 1, 0 => op false
  | a + 1, b + 1 => do
    let _ ← op ()
    le a b

/-- Unary comparison computes the order test. -/
@[simp] theorem le_value (a b : Nat) : (le a b).value = decide (a ≤ b) := by
  induction a generalizing b with
  | zero => simp [le]
  | succ a ih => cases b <;> simp [le, ih]

/-- Unary comparison inspects no more than the first operand and one terminator. -/
theorem le_steps (a b : Nat) : (le a b).steps ≤ a + 1 := by
  induction a generalizing b with
  | zero => simp [le]
  | succ a ih =>
    cases b with
    | zero => simp [le]
    | succ b => simp [le]; have := ih b; omega

/-- Compare counters for equality by popping in parallel. -/
def eq : Nat → Nat → Eval Bool
  | 0, 0 => op true
  | 0, _ + 1 => op false
  | _ + 1, 0 => op false
  | a + 1, b + 1 => do
    let _ ← op ()
    eq a b

/-- Unary equality computes the equality test. -/
@[simp] theorem eq_value (a b : Nat) : (eq a b).value = (a == b) := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih => cases b <;> simp [eq, ih]

/-- The cost of comparison is bounded by the first operand. -/
theorem eq_steps (a b : Nat) : (eq a b).steps ≤ a + 1 := by
  induction a generalizing b with
  | zero => cases b <;> simp [eq]
  | succ a ih =>
    cases b with
    | zero => simp [eq]
    | succ b => simp [eq]; have := ih b; omega

/-- Divide by two and retain the low bit by consuming two cells at a time. -/
def half : Nat → Eval (Nat × Bool)
  | 0 => op (0, false)
  | 1 => op (0, true)
  | n + 2 => do
    let _ ← op ()
    let (q, b) ← half n
    op (q + 1, b)

/-- Unary halving returns quotient and remainder bit. -/
@[simp] theorem half_value (n : Nat) : (half n).value = (n / 2, n % 2 == 1) := by
  fun_induction half with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih =>
    have hq : (n + 2) / 2 = n / 2 + 1 := by omega
    have hr : (n + 2) % 2 = n % 2 := by omega
    simp [ih, hq, hr]

/-- Halving is bounded by the unary input length plus one. -/
theorem half_steps (n : Nat) : (half n).steps ≤ n + 1 := by
  fun_induction half with
  | case1 => decide
  | case2 => decide
  | case3 n ih => simp; omega

/-- Short-circuiting conjunction over a cons list. -/
def all {α : Type} (f : α → Eval Bool) : List α → Eval Bool
  | [] => op true
  | x :: xs => do
    let _ ← op ()
    let b ← f x
    if b then all f xs else op false

/-- The Boolean result agrees with the ordinary universal list scan. -/
@[simp] theorem all_value {α : Type} (f : α → Eval Bool) (xs : List α) :
    (all f xs).value = xs.all fun x => (f x).value := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (f x).value <;> simp [all, ih, h]

/-- The scan costs at most a call and a branch per cell and one final transition. -/
theorem all_steps {α : Type} (f : α → Eval Bool) (xs : List α) (b : Nat)
    (h : ∀ x ∈ xs, (f x).steps ≤ b) : (all f xs).steps ≤ xs.length * (b + 1) + 1 := by
  induction xs with
  | nil => simp [all]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih fun y hy => h y (by simp [hy])
    cases e : (f x).value <;> simp [all, e, Nat.succ_mul] <;> omega

/-- Copy the left list one cell at a time and share the suffix. -/
def append {α : Type} (ys : List α) : List α → Eval (List α)
  | [] => op ys
  | x :: xs => do
    let _ ← op ()
    let tail ← append ys xs
    op (x :: tail)

/-- Appending preserves the order of both lists. -/
@[simp] theorem append_value {α : Type} (xs ys : List α) :
    (append ys xs).value = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [append, ih]

/-- Appending reads and reconstructs the left spine. -/
@[simp] theorem append_steps {α : Type} (xs ys : List α) :
    (append ys xs).steps = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [append, ih]; omega

/-- Count the cells of a list, adding one unary cell at each transition. -/
def length {α : Type} : List α → Eval Nat
  | [] => op 0
  | _ :: xs => do
    let _ ← op ()
    let n ← length xs
    op (n + 1)

/-- Counting agrees with list length. -/
@[simp] theorem length_value {α : Type} (xs : List α) :
    (length xs).value = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [length, ih]

/-- Counting a list reads its full spine. -/
@[simp] theorem length_steps {α : Type} (xs : List α) :
    (length xs).steps = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [length, ih]; omega

/-- Read a bit by advancing the list cursor and decrementing the address. -/
def bitAt : List Bool → Nat → Eval Bool
  | [], _ => op false
  | x :: _, 0 => op x
  | _ :: xs, n + 1 => do
    let _ ← op ()
    bitAt xs n

/-- Absent measurement wires read false. -/
@[simp] theorem bitAt_value (xs : List Bool) (n : Nat) :
    (bitAt xs n).value = xs[n]?.getD false := by
  induction xs generalizing n with
  | nil => simp [bitAt]
  | cons x xs ih => cases n <;> simp [bitAt, ih]

/-- Indexed bit reads pay for each advanced measurement cell. -/
theorem bitAt_steps (xs : List Bool) (n : Nat) : (bitAt xs n).steps ≤ n + 1 := by
  induction xs generalizing n with
  | nil => simp [bitAt]
  | cons x xs ih =>
    cases n with
    | zero => simp [bitAt]
    | succ n => simp [bitAt]; have := ih n; omega

/-- Allocate a unary bit field cell by cell. -/
def field : Nat → Eval (List Bool)
  | 0 => op [false]
  | n + 1 => do
    let _ ← op ()
    let xs ← field n
    op (true :: xs)

/-- The emitted field uses the public bit format. -/
@[simp] theorem field_value (n : Nat) : (field n).value = bitField n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [field, ih, bitField, List.replicate_succ]

/-- Field emission pays for a recursive descent and a cons per payload bit. -/
@[simp] theorem field_steps (n : Nat) : (field n).steps = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [field, ih]; omega

/-- Parse unary fields by consuming the input stream bit by bit. -/
def scan (pending : Nat) : List Bool → Eval (Option (List Nat))
  | [] => op (if pending = 0 then some [] else none)
  | true :: xs => do
    let n ← op (pending + 1)
    scan n xs
  | false :: xs => do
    let _ ← op ()
    let rest ← scan 0 xs
    op (rest.map (pending :: ·))

/-- The metered scanner has the same protocol as the original parser. -/
@[simp] theorem scan_value (pending : Nat) (xs : List Bool) :
    (scan pending xs).value = scanFields pending xs := by
  induction xs generalizing pending with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [scan, scanFields, ih]

/-- Even an invalid stream has at most two transitions per bit and an EOF test. -/
theorem scan_steps (pending : Nat) (xs : List Bool) :
    (scan pending xs).steps ≤ 2 * xs.length + 1 := by
  induction xs generalizing pending with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [scan]
    · have := ih 0; omega
    · have := ih (pending + 1); omega

end SumQLSSat.Classical
