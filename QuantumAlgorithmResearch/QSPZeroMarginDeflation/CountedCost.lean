module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CountedModel
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Exact primitive counts of the actual rational profile program

Every counter below is derived by recursion over the executed `ratSum`,
`ratTraverse`, and `convexSuffixRun`.  The value returned by the program is not
assumed correct here.  This ledger counts only rational addition and
multiplication primitives, not indexing, comparisons, integer/GCD bit work,
or storage.
-/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem rat_sum_products_multiplications {α : Type}
    (f g : α → ℚ) (xs : List α) :
    (ratSum (xs.map fun x => ratMul (f x) (g x))).multiplications = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [ratMul] at ih
    simp [ratSum, ratBind, ratMul, ratAdd, ih, Nat.add_comm]

private theorem rat_sum_products_additions {α : Type}
    (f g : α → ℚ) (xs : List α) :
    (ratSum (xs.map fun x => ratMul (f x) (g x))).additions = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [ratMul] at ih
    simp [ratSum, ratBind, ratMul, ratAdd, ih]

private theorem rat_traverse_multiplications {α β : Type}
    (f : α → RatRun β) (xs : List α) :
    (ratTraverse f xs).multiplications =
      (xs.map fun x => (f x).multiplications).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ratTraverse, ratBind, ratReturn, ih]

private theorem rat_traverse_additions {α β : Type}
    (f : α → RatRun β) (xs : List α) :
    (ratTraverse f xs).additions = (xs.map fun x => (f x).additions).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ratTraverse, ratBind, ratReturn, ih]

private theorem rat_traverse_value_length {α β : Type}
    (f : α → RatRun β) (xs : List α) :
    (ratTraverse f xs).value.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ratTraverse, ratBind, ratReturn, ih]

private theorem convex_suffix_multiplications (xs : List ℚ) :
    (convexSuffixRun xs).multiplications = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [convexSuffixRun, ratBind, ratAdd, ratReturn, ih]

private theorem convex_suffix_additions (xs : List ℚ) :
    (convexSuffixRun xs).additions = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [convexSuffixRun, ratBind, ratAdd, ratReturn, ih,
      Nat.mul_add]

private theorem descending_range_sum_mul_two (m : ℕ) :
    ((List.range m).map fun k => m - k).sum * 2 = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hrec : ((List.range (m + 1)).map fun k => m + 1 - k).sum =
        (m + 1) + ((List.range m).map fun k => m - k).sum := by
      rw [List.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [hrec, Nat.add_mul, ih]
    ring

private theorem descending_range_sum (m : ℕ) :
    ((List.range m).map fun k => m - k).sum = m * (m + 1) / 2 := by
  rw [← descending_range_sum_mul_two m]
  exact (Nat.mul_div_cancel _ Nat.zero_lt_two).symm

private theorem convex_autocorrelation_multiplications {n : ℕ}
    (p : Fin (n + 2) → ℚ) :
    (convexAutocorrelationRun p).multiplications = (n + 1) * (n + 2) / 2 := by
  unfold convexAutocorrelationRun
  rw [rat_traverse_multiplications]
  simp only [rat_sum_products_multiplications, List.length_range]
  simpa [Nat.add_assoc] using descending_range_sum (n + 1)

private theorem convex_autocorrelation_additions {n : ℕ}
    (p : Fin (n + 2) → ℚ) :
    (convexAutocorrelationRun p).additions = (n + 1) * (n + 2) / 2 := by
  unfold convexAutocorrelationRun
  rw [rat_traverse_additions]
  simp only [rat_sum_products_additions, List.length_range]
  simpa [Nat.add_assoc] using descending_range_sum (n + 1)

private theorem convex_autocorrelation_length {n : ℕ}
    (p : Fin (n + 2) → ℚ) :
    (convexAutocorrelationRun p).value.length = n + 1 := by
  unfold convexAutocorrelationRun
  rw [rat_traverse_value_length, List.length_range]

/-- The exact rational multiplication/addition ledger of the same actual run.
No semantic-correctness theorem or certificate input is used. -/
theorem convex_coefficients_run_cost (n : ℕ) (p : Fin (n + 2) → ℚ) :
    (convexCoefficientsRun p).multiplications = (n + 1) * (n + 2) / 2 ∧
    (convexCoefficientsRun p).additions = (n + 1) * (n + 2) / 2 + 2 * (n + 1) := by
  constructor
  · simp [convexCoefficientsRun, ratBind, ratReturn,
      convex_suffix_multiplications, convex_autocorrelation_multiplications]
  · simp [convexCoefficientsRun, ratBind, ratReturn,
      convex_suffix_additions, convex_autocorrelation_additions,
      convex_autocorrelation_length]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
