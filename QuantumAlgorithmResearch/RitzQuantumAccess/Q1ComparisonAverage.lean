import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonPhaseData
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-!
# Exact signed uniform average of the actual comparison predicate

The complete bit-register equivalence reduces the average to finite threshold
counting. The two real Hadamard amplitude factors give exactly the dyadic
normalization, including width zero.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators

private theorem threshold_indicator_sum (n : ℕ) (m : Fin n) :
    (∑ u : Fin n, if u < m then (1 : ℂ) else 0) = (m.val : ℂ) := by
  have hf : (Finset.univ.filter fun u : Fin n => u < m) = Finset.Iio m := by
    ext u
    simp
  rw [← Finset.sum_filter, hf]
  simp

private theorem threshold_sign_sum (n : ℕ) (m : Fin n) :
    (∑ u : Fin n, if m.val ≤ u.val then (-1 : ℂ) else 1) =
      (2 : ℂ) * (m.val : ℂ) - (n : ℂ) := by
  calc
    _ = ∑ u : Fin n, ((2 : ℂ) * (if u < m then (1 : ℂ) else 0) - 1) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : m.val ≤ u.val
      · have hn : ¬ u < m := by change ¬ u.val < m.val; omega
        simp [h,hn]
      · have hl : u < m := by change u.val < m.val; omega
        norm_num [h,hl]
    _ = (2 : ℂ) * (∑ u : Fin n, if u < m then (1 : ℂ) else 0) - (n : ℂ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    _ = _ := by rw [threshold_indicator_sum]

/-- Exact sum of the actual comparison signs over all sample basis values. -/
theorem q1_comparison_sign_sum (b : ℕ) (m : Reg b) :
    (∑ u : Reg b, if (bitVecEquiv b m).val ≤ (bitVecEquiv b u).val
      then (-1 : ℂ) else 1) =
      (2 : ℂ) * ((bitVecEquiv b m).val : ℂ) - ((2^b : ℕ) : ℂ) := by
  calc
    _ = ∑ u : Fin (2^b), if (bitVecEquiv b m).val ≤ u.val then (-1 : ℂ) else 1 :=
      Equiv.sum_comp (bitVecEquiv b) _
    _ = _ := threshold_sign_sum (2^b) (bitVecEquiv b m)

/-- The two actual uniform-Hadamard amplitude factors give exactly `1/2^b`. -/
theorem q1_comparison_uniform_factor (b : ℕ) :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ (2*b) = ((2^b : ℕ) : ℂ)⁻¹ := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = (2 : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  calc
    _ = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹)^2)^b := pow_mul _ _ _
    _ = ((2 : ℂ)⁻¹)^b := by rw [inv_pow,hs]
    _ = ((2 : ℂ)^b)⁻¹ := by rw [inv_pow]
    _ = _ := by simp only [Nat.cast_pow,Nat.cast_ofNat]

/-- Normalized actual comparison average is the declared dyadic threshold value. -/
theorem q1_comparison_sign_mean (b : ℕ) (m : Reg b) :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ (2*b) *
      (∑ u : Reg b, if (bitVecEquiv b m).val ≤ (bitVecEquiv b u).val
        then (-1 : ℂ) else 1) = (q1ComparisonValue b m : ℂ) := by
  rw [q1_comparison_uniform_factor,q1_comparison_sign_sum]
  unfold q1ComparisonValue
  push_cast
  have hn : (2 : ℂ)^b ≠ 0 := pow_ne_zero b (by norm_num)
  field_simp [hn]

/-- Same normalization in the squared-preparation-amplitude form used by corners. -/
theorem q1_comparison_sign_mean_square (b : ℕ) (m : Reg b) :
    ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹)^b)^2 *
      (∑ u : Reg b, if (bitVecEquiv b m).val ≤ (bitVecEquiv b u).val
        then (-1 : ℂ) else 1) = (q1ComparisonValue b m : ℂ) := by
  rw [← pow_mul, Nat.mul_comm b 2]
  exact q1_comparison_sign_mean b m

end QuantumAlgorithmResearch.RitzQuantumAccess
