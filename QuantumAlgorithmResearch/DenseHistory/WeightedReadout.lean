import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Finite weighted readout and its integral error budget. These results do not
construct a history state or prove a time-complexity improvement. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

noncomputable def weightedReadout {C : Type*} [Fintype C]
    (w f : C → ℝ) : ℝ := ∑ j, w j * f j

/-- Only the sampled local expectation errors enter a diagonal-clock readout. -/
theorem weighted_readout_error {C : Type*} [Fintype C]
    (w f g e : C → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hfg : ∀ j, |f j - g j| ≤ e j) :
    |weightedReadout w f - weightedReadout w g| ≤ weightedReadout w e := by
  unfold weightedReadout
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ j, (w j * f j - w j * g j)| ≤
        ∑ j, |w j * f j - w j * g j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, w j * e j := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (hfg j) (hw j)

/-- Uniform local error is preserved by nonnegative normalized clock weights. -/
theorem weighted_readout_uniform_error {C : Type*} [Fintype C]
    (w f g : C → ℝ) (δ : ℝ) (hw : ∀ j, 0 ≤ w j)
    (hsum : ∑ j, w j = 1) (hfg : ∀ j, |f j - g j| ≤ δ) :
    |weightedReadout w f - weightedReadout w g| ≤ δ := by
  have h := weighted_readout_error w f g (fun _ => δ) hw hfg
  simpa [weightedReadout, ← Finset.sum_mul, hsum] using h

/-- The physical duration multiplies both spatial and estimator error;
quadrature error is already measured in integral units. -/
theorem integral_readout_error_budget {C : Type*} [Fintype C]
    (w f g e : C → ℝ) (T J estimate εq εa : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hT : 0 ≤ T)
    (hfg : ∀ j, |f j - g j| ≤ e j)
    (hq : |J - T * weightedReadout w f| ≤ εq)
    (ha : |estimate - weightedReadout w g| ≤ εa) :
    |J - T * estimate| ≤ εq + T * (weightedReadout w e + εa) := by
  have hs := weighted_readout_error w f g e hw hfg
  have ha' : |weightedReadout w g - estimate| ≤ εa := by
    simpa only [abs_sub_comm] using ha
  calc
    |J - T * estimate| =
        |(J - T * weightedReadout w f) +
          T * ((weightedReadout w f - weightedReadout w g) +
            (weightedReadout w g - estimate))| := by congr 1; ring
    _ ≤ |J - T * weightedReadout w f| +
        |T * ((weightedReadout w f - weightedReadout w g) +
          (weightedReadout w g - estimate))| := abs_add_le _ _
    _ ≤ εq + T * (weightedReadout w e + εa) := by
      rw [abs_mul, abs_of_nonneg hT]
      have hb := abs_add_le (weightedReadout w f - weightedReadout w g)
        (weightedReadout w g - estimate)
      exact add_le_add hq (mul_le_mul_of_nonneg_left (by linarith) hT)

end QuantumAlgorithmResearch.DenseHistory
