import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-!
# Exact costs of a dyadic Ramsey schedule

The factor eight counts two readout axes and four ordinary oracle calls
per pulse block. This arithmetic does not assert a readout probability law.
-/

set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators

def dyadicWeightedSum (L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (L + 1), (L + 1 - j) * 2 ^ j

def dyadicQueryCount (L : ℕ) (shots : ℕ → ℕ) : ℕ :=
  8 * ∑ j ∈ Finset.range (L + 1), shots j * 2 ^ j

theorem dyadic_geometric_sum (L : ℕ) :
    (∑ j ∈ Finset.range (L + 1), (2 : ℕ) ^ j) + 1 = 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem dyadic_weighted_sum_add (L : ℕ) :
    dyadicWeightedSum L + L + 3 = 2 ^ (L + 2) := by
  induction L with
  | zero => simp [dyadicWeightedSum]
  | succ L ih =>
    have hs : ∑ j ∈ Finset.range (L + 1), (L + 2 - j) * 2 ^ j =
        dyadicWeightedSum L + ∑ j ∈ Finset.range (L + 1), 2 ^ j := by
      unfold dyadicWeightedSum
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have he : L + 2 - j = (L + 1 - j) + 1 := by omega
      rw [he, add_mul, one_mul]
    have hr : dyadicWeightedSum (L + 1) = dyadicWeightedSum L +
        (∑ j ∈ Finset.range (L + 1), 2 ^ j) + 2 ^ (L + 1) := by
      unfold dyadicWeightedSum
      rw [Finset.sum_range_succ]
      simpa only [Nat.add_sub_cancel_left, one_mul] using! congrArg (· + 2 ^ (L + 1)) hs
    have hg := dyadic_geometric_sum L
    rw [show L + 1 + 2 = (L + 2) + 1 by omega, pow_succ]
    rw [hr]
    have hp : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [pow_succ]; omega
    omega

theorem dyadic_weighted_sum (L : ℕ) :
    dyadicWeightedSum L = 2 ^ (L + 2) - L - 3 := by
  have := dyadic_weighted_sum_add L
  omega

theorem dyadic_query_count_bound (L A B : ℕ) (shots : ℕ → ℕ)
    (hshots : ∀ j ≤ L, shots j ≤ A + B * (L + 1 - j)) :
    dyadicQueryCount L shots ≤ 16 * 2 ^ L * (A + 2 * B) := by
  have hs : (∑ j ∈ Finset.range (L + 1), shots j * 2 ^ j) ≤
      A * (∑ j ∈ Finset.range (L + 1), 2 ^ j) + B * dyadicWeightedSum L := by
    calc
      _ ≤ ∑ j ∈ Finset.range (L + 1), (A + B * (L + 1 - j)) * 2 ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        exact Nat.mul_le_mul_right _ (hshots j (by have := Finset.mem_range.mp hj; omega))
      _ = _ := by simp [dyadicWeightedSum, add_mul, mul_assoc, Finset.sum_add_distrib,
        Finset.mul_sum]
  have hg : (∑ j ∈ Finset.range (L + 1), 2 ^ j) ≤ 2 * 2 ^ L := by
    have := dyadic_geometric_sum L
    rw [pow_succ] at this
    omega
  have hw : dyadicWeightedSum L ≤ 4 * 2 ^ L := by
    have := dyadic_weighted_sum_add L
    rw [pow_add] at this
    norm_num at this
    omega
  unfold dyadicQueryCount
  calc
    _ ≤ 8 * (A * (2 * 2 ^ L) + B * (4 * 2 ^ L)) :=
      Nat.mul_le_mul_left _ (hs.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hg)
        (Nat.mul_le_mul_left _ hw)))
    _ = _ := by ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
