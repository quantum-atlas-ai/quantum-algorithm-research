module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.PaidScan
import Mathlib.Data.List.Range

/-!

Reversible comparison and swap instructions lowered to X, CNOT and Toffoli.
Charges below are lengths of the generated words in that fixed gate set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.BooleanSynthesis

/-- A fixed reversible Boolean gate set on named wires. -/
inductive Gate (Wire : Type) where
  | x (target : Wire)
  | cnot (control target : Wire)
  | toffoli (control₁ control₂ target : Wire)

/-- Apply one primitive gate. Malformed gates whose target is a control are
defined as identity; all synthesized gates have distinct targets and controls. -/
def step {Wire : Type} [DecidableEq Wire] : Gate Wire → (Wire → Bool) → Wire → Bool
  | .x t, s => Function.update s t (!s t)
  | .cnot c t, s => if c = t then s else Function.update s t (Bool.xor (s t) (s c))
  | .toffoli c d t, s => if c = t ∨ d = t then s
      else Function.update s t (Bool.xor (s t) (s c && s d))

/-- Apply a word of primitive gates in program order. -/
def run {Wire : Type} [DecidableEq Wire] (word : List (Gate Wire)) (s : Wire → Bool) : Wire → Bool :=
  word.foldl (fun st op => step op st) s

/-- Word concatenation is circuit composition. -/
theorem run_append {Wire : Type} [DecidableEq Wire] (x y : List (Gate Wire)) (s : Wire → Bool) :
    run (x ++ y) s = run y (run x s) := by simp [run, List.foldl_append]

/-- Each primitive gate is its own inverse. -/
theorem step_involutive {Wire : Type} [DecidableEq Wire] (g : Gate Wire) (s : Wire → Bool) :
    step g (step g s) = s := by
  cases g with
  | x t => simp [step]
  | cnot c t =>
    by_cases h : c = t
    · simp [step, h]
    · simp [step, h, Function.update_of_ne]
  | toffoli c d t =>
    by_cases hc : c = t <;> by_cases hd : d = t <;>
      simp [step, hc, hd, Function.update_of_ne]

/-- Running the reversed primitive word restores every wire. -/
theorem run_reverse {Wire : Type} [DecidableEq Wire] (word : List (Gate Wire)) (s : Wire → Bool) :
    run word.reverse (run word s) = s := by
  induction word generalizing s with
  | nil => rfl
  | cons g word ih =>
    rw [List.reverse_cons, run_append]
    change step g (run word.reverse (run word (step g s))) = s
    rw [ih, step_involutive]

/-- Registers of a comparator on two packets. Borrow and flag wires are
separate from packet bits. -/
inductive Wire where
  | left (i : ℕ)
  | right (i : ℕ)
  | borrow (i : ℕ)
  | flag
  deriving DecidableEq

/-- Borrow out of a subtraction bit. It equals the lower-bit comparison if
the current bits agree. -/
def borrowBit (a b previous : Bool) : Bool :=
  if a = b then previous else b

/-- Update the next borrow by the XOR of the three pairwise monomials of
the majority function on the complemented left bit, right bit and carry. -/
def borrowCell (i : ℕ) : List (Gate Wire) :=
  [.x (.left i),
   .toffoli (.left i) (.right i) (.borrow (i + 1)),
   .toffoli (.left i) (.borrow i) (.borrow (i + 1)),
   .toffoli (.right i) (.borrow i) (.borrow (i + 1)),
   .x (.left i)]

/-- Cell semantics, including restoration of the complemented source bit. -/
theorem borrowCell_eval (i : ℕ) (s : Wire → Bool) :
    run (borrowCell i) s = Function.update s (.borrow (i + 1))
      (Bool.xor (s (.borrow (i + 1))) (borrowBit (s (.left i)) (s (.right i)) (s (.borrow i)))) := by
  funext j
  by_cases hj : j = Wire.borrow (i + 1)
  · subst j
    cases ha : s (.left i) <;> cases hb : s (.right i) <;> cases hp : s (.borrow i) <;>
      cases hz : s (.borrow (i + 1)) <;>
      simp [run, borrowCell, step, borrowBit, ha, hb, hp, hz, Function.update_of_ne]
  · by_cases hl : j = Wire.left i
    · subst j
      simp [run, borrowCell, step, Function.update_of_ne]
    · simp [run, borrowCell, step, Function.update_of_ne, hj, hl]

/-- Prefix of the low-to-high borrow calculation. -/
def borrowWord : ℕ → List (Gate Wire)
  | 0 => []
  | w + 1 => borrowWord w ++ borrowCell w

/-- Five primitive gates are emitted per borrow cell. -/
theorem borrowWord_count (w : ℕ) : (borrowWord w).length = 5 * w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [borrowWord, borrowCell, ih, Nat.mul_succ]

/-- Recursive Boolean comparison, with the highest differing bit deciding. -/
def borrowPrefix (s : Wire → Bool) : ℕ → Bool
  | 0 => s (.borrow 0)
  | w + 1 => borrowBit (s (.left w)) (s (.right w)) (borrowPrefix s w)

/-- The borrow prefix only modifies borrow registers at indices from one
through the prefix length. -/
theorem borrowWord_preserves (s : Wire → Bool) (w : ℕ) (t : Wire)
    (ht : ∀ j : ℕ, 0 < j → j ≤ w → t ≠ .borrow j) :
    run (borrowWord w) s t = s t := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [borrowWord, run_append, borrowCell_eval, Function.update_of_ne (ht _ (by omega) le_rfl)]
    exact ih (fun j h0 h => ht j h0 (by omega))

/-- Clean borrow ancillas yield the mathematical comparison of the packet bits. -/
theorem borrowWord_output (s : Wire → Bool) (w : ℕ)
    (hclean : ∀ i, 0 < i → i ≤ w → s (.borrow i) = false) :
    run (borrowWord w) s (.borrow w) = borrowPrefix s w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [borrowWord, run_append, borrowCell_eval, Function.update_self]
    rw [borrowWord_preserves s w (.borrow (w + 1)) (by intro j _ hj h; cases h; omega),
      hclean _ (by omega) le_rfl,
      borrowWord_preserves s w (.left w) (by intro j _ _; simp),
      borrowWord_preserves s w (.right w) (by intro j _ _; simp),
      ih (fun i hi h => hclean i hi (by omega))]
    simp [borrowPrefix]

/-- Natural value of a packet prefix (least significant bit first). -/
def natPrefix (bits : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | w + 1 => natPrefix bits w + if bits w then 2 ^ w else 0

/-- A width-w prefix is always below the next power of two. -/
theorem natPrefix_lt (bits : ℕ → Bool) (w : ℕ) : natPrefix bits w < 2 ^ w := by
  induction w with
  | zero => simp [natPrefix]
  | succ w ih =>
    rw [natPrefix, pow_succ]
    cases bits w <;> simp <;> omega

/-- A clean initial borrow makes the top carry test the unsigned order. -/
theorem borrowPrefix_lt (s : Wire → Bool) (w : ℕ) (h0 : s (.borrow 0) = false) :
    borrowPrefix s w = decide
      (natPrefix (fun i => s (.left i)) w < natPrefix (fun i => s (.right i)) w) := by
  induction w with
  | zero => simpa [borrowPrefix, natPrefix] using h0
  | succ w ih =>
    have hl := natPrefix_lt (fun i => s (.left i)) w
    have hr := natPrefix_lt (fun i => s (.right i)) w
    rw [borrowPrefix, ih, natPrefix, natPrefix]
    cases ha : s (.left w) <;> cases hb : s (.right w) <;> simp_all [borrowBit] <;> omega

/-- The comparison word copies the final borrow to the logged flag then
uncomputes the borrow workspace. -/
def compareWord (w : ℕ) : List (Gate Wire) :=
  borrowWord w ++ [.cnot (.borrow w) .flag] ++ (borrowWord w).reverse


private theorem borrowWord_updateFlag (w : ℕ) (s : Wire → Bool) (v : Bool) :
    run (borrowWord w) (Function.update s .flag v) =
      Function.update (run (borrowWord w) s) .flag v := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [borrowWord, run_append, run_append, ih, borrowCell_eval, borrowCell_eval]
    have hb (i : ℕ) : Wire.borrow i ≠ .flag := by intro h; cases h
    have hl : Wire.left w ≠ .flag := by intro h; cases h
    have hr : Wire.right w ≠ .flag := by intro h; cases h
    simp only [Function.update_of_ne (hb _), Function.update_of_ne hl, Function.update_of_ne hr]
    exact (Function.update_comm (hb _) _ _ _).symm

/-- The comparator sets its log bit to its old value XOR the unsigned order
test. It restores all other wires, including the borrow register. -/
theorem compareWord_eval (s : Wire → Bool) (w : ℕ)
    (hclean : ∀ i, i ≤ w → s (.borrow i) = false) :
    run (compareWord w) s = Function.update s .flag (Bool.xor (s .flag)
      (decide (natPrefix (fun i => s (.left i)) w < natPrefix (fun i => s (.right i)) w))) := by
  unfold compareWord
  rw [run_append, run_append]
  change run (borrowWord w).reverse (step (.cnot (.borrow w) .flag) (run (borrowWord w) s)) = _
  have hb : Wire.borrow w ≠ .flag := by intro h; cases h
  simp only [step, ite_eq_right hb]
  rw [borrowWord_preserves s w .flag (by intro j _ _; simp),
    borrowWord_output s w (fun i _ hi => hclean i hi), borrowPrefix_lt s w (hclean 0 (Nat.zero_le w)),
    ← borrowWord_updateFlag, run_reverse]

/-- A comparison uses a forward and reverse borrow word and one output copy. -/
theorem compareWord_count (w : ℕ) : (compareWord w).length = 10 * w + 1 := by
  simp [compareWord, borrowWord_count]
  omega

/-- A controlled swap of packet bit i, compiled into two CNOTs and one Toffoli. -/
def swapCell (i : ℕ) : List (Gate Wire) :=
  [.cnot (.left i) (.right i), .toffoli .flag (.right i) (.left i), .cnot (.left i) (.right i)]

/-- Bit swap semantics on both payload registers and all other bits. -/
theorem swapCell_eval (i : ℕ) (s : Wire → Bool) :
    run (swapCell i) s = if s .flag then
      Function.update (Function.update s (.left i) (s (.right i))) (.right i) (s (.left i))
      else s := by
  funext t
  by_cases hl : t = .left i
  · subst t
    cases ha : s (.left i) <;> cases hb : s (.right i) <;> cases hf : s .flag <;>
      simp [run, step, swapCell, ha, hb, hf, Function.update_of_ne]
  · by_cases hr : t = .right i
    · subst t
      cases ha : s (.left i) <;> cases hb : s (.right i) <;> cases hf : s .flag <;>
        simp [run, step, swapCell, ha, hb, hf, Function.update_of_ne]
    · cases hf : s .flag <;> simp [run, step, swapCell, hl, hr, hf, Function.update_of_ne]


/-- A sequence of Fredkin cells uses one flag and swaps both packets up to width. -/
theorem swapWord_eval (s : Wire → Bool) (w : ℕ) (t : Wire) :
    run ((List.range w).flatMap swapCell) s t =
      if s .flag then
        match t with
        | .left i => if i < w then s (.right i) else s t
        | .right i => if i < w then s (.left i) else s t
        | _ => s t
      else s t := by
  induction w generalizing t with
  | zero => cases t <;> simp [run]
  | succ w ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [run_append, swapCell_eval]
    have hf : run ((List.range w).flatMap swapCell) s .flag = s .flag := by simpa using ih .flag
    rw [hf]
    cases t with
    | left i =>
      by_cases h : i = w
      · subst i
        split <;> simp_all [Function.update_of_ne]
      · split <;> simp_all [Function.update_of_ne, show i < w + 1 ↔ i < w by omega]
    | right i =>
      by_cases h : i = w
      · subst i
        split <;> simp_all
      · split <;> simp_all [Function.update_of_ne, show i < w + 1 ↔ i < w by omega]
    | borrow i => split <;> simp_all [Function.update_of_ne]
    | flag => split <;> simp_all [Function.update_of_ne]

/-- One logged compare-and-swap, with every payload bit included in the output. -/
def comparatorWord (keyWidth payloadWidth : ℕ) : List (Gate Wire) :=
  compareWord keyWidth ++ (List.range payloadWidth).flatMap swapCell

/-- The gate count of a logged comparator, from its emitted primitive instructions. -/
theorem comparatorWord_count (keyWidth payloadWidth : ℕ) :
    (comparatorWord keyWidth payloadWidth).length = 10 * keyWidth + 1 + 3 * payloadWidth := by
  have h (xs : List ℕ) : (xs.flatMap swapCell).length = 3 * xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp [swapCell, ih, Nat.mul_succ, Nat.add_comm]
      omega
  simp [comparatorWord, compareWord_count, h]


/-- On clean comparator work, the actual primitive word logs the comparison
and uses it to route both packets, including any attached target bits. -/
theorem comparatorWord_eval (s : Wire → Bool) (keyWidth payloadWidth : ℕ)
    (hclean : ∀ i, i ≤ keyWidth → s (.borrow i) = false) (hflag : s .flag = false)
    (t : Wire) :
    let flag := decide (natPrefix (fun i => s (.left i)) keyWidth <
      natPrefix (fun i => s (.right i)) keyWidth)
    run (comparatorWord keyWidth payloadWidth) s t =
      match t with
      | .flag => flag
      | .left i => if flag && decide (i < payloadWidth) then s (.right i) else s t
      | .right i => if flag && decide (i < payloadWidth) then s (.left i) else s t
      | .borrow _ => s t := by
  rw [comparatorWord, run_append, swapWord_eval, compareWord_eval s keyWidth hclean, hflag]
  cases t <;> simp [Function.update_of_ne] <;> split <;> simp_all

end ExplicitQLS.BooleanSynthesis
