import QuantumAlgorithmResearch.LCHSCommutatorScaling.RetryModel
/-! Finite geometric control of the actual expected number of fresh trials. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped ENNReal

theorem rational_retry_geometric_sum (fuel : ℕ) :
    (∑ k ∈ Finset.range fuel, (ENNReal.ofReal (7 / 8 : ℝ)) ^ k) ≤ 8 := by
  induction fuel with
  | zero => simp
  | succ fuel ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ, pow_zero, ← Finset.sum_mul]
    calc
      _ ≤ 8 * ENNReal.ofReal (7 / 8 : ℝ) + 1 :=
        add_le_add (mul_le_mul' ih le_rfl) le_rfl
      _ = 8 := by
        have hh : ENNReal.ofReal ((8 : ℝ) * (7 / 8) + 1) = 8 := by norm_num
        rw [ENNReal.ofReal_add (by positivity) (by norm_num),
          ENNReal.ofReal_mul (by norm_num)] at hh
        simpa only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one] using hh

end QuantumAlgorithmResearch.LCHSCommutatorScaling
