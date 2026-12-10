module

public import QuantumAlgorithmResearch.NsdeWiener.ItoIntegratedStability

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumers for the integrated Itô stability budget
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerItoIntegratedStabilityRegression

open QuantumAlgorithmResearch.NsdeWiener
open MeasureTheory
open scoped BigOperators

/-- The concrete noise-and-nonlinearity inequality certifies the drift
margin for the Lyapunov exponent chosen from the damping and noise. -/
theorem small_excitation_certifies_lyapunov_drift
    (a c beta r : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hSmall : 4 * beta ^ 2 * c ≤ a ^ 3) :
    (a / 4 - (a / (4 * c)) * a * r ^ 2) + (-a + beta * r + a / 2) ≤ 0 := by
  have hFourC : 0 < 4 * c := mul_pos (by norm_num) hc
  apply ito_exponential_drift_margin a (a / (4 * c)) beta r ha (div_pos ha hFourC)
  rw [show (a / (4 * c)) * a ^ 2 = a ^ 3 / (4 * c) by ring]
  apply (le_div_iff₀ hFourC).mpr
  calc
    beta ^ 2 * (4 * c) = 4 * beta ^ 2 * c := by ring
    _ ≤ a ^ 3 := hSmall

/-- The all-interval envelope bounds each restart defect by its
remaining-time decay. The prefactor is paid once for each term. -/
theorem ito_checkpoint_decay_budget
    (grid err defect : ℕ → ℝ) (rate : ℝ → ℝ) (a E : ℝ) (m : ℕ)
    (hInitial : 0 ≤ err 0) (hDefect : ∀ j, 0 ≤ defect j)
    (hIntegrable : ∀ j, IntervalIntegrable rate volume (grid j) (grid (j + 1)))
    (hStep : ∀ j, err (j + 1) ≤
      Real.exp (∫ t in grid j..grid (j + 1), rate t) * err j + defect j)
    (hEnvelope : ∀ j ≤ m, Real.exp (∫ t in grid j..grid m, rate t) ≤
      E * Real.exp (-(a / 4) * (grid m - grid j))) :
    err m ≤ err 0 * (E * Real.exp (-(a / 4) * (grid m - grid 0))) +
      ∑ j ∈ Finset.Ico 0 m, defect j * (E * Real.exp (-(a / 4) * (grid m - grid (j + 1)))) := by
  refine (restart_integrated_kernel_bound grid err defect rate hIntegrable hStep m).trans ?_
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (hEnvelope 0 (Nat.zero_le m)) hInitial
  · apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hEnvelope (j + 1) (Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2))
      (hDefect j)

end QuantumAlgorithmResearchTests.NsdeWienerItoIntegratedStabilityRegression
