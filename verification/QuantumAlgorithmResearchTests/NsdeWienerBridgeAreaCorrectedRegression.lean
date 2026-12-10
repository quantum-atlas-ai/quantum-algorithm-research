module

public import QuantumAlgorithmResearch.NsdeWiener.BridgeAreaCorrected
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.Positivity

/-!
# Strict consumer for the compensated additive Itô cell

The input area equality removes the frozen linear term from the integral.
The quadratic term keeps its sign before the Brownian centering step.
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerBridgeAreaCorrectedRegression

open MeasureTheory
open QuantumAlgorithmResearch.NsdeWiener

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a cell with exact mean matching, the integrated drift discrepancy
plus the integrated quadratic perturbation is bounded by the product of
the state and noise oscillations and the cell length. -/
theorem ito_area_matched_cell_compensation
    (L : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (β B R : ℝ) (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (hQ : ∀ x y, ‖Q x y‖ ≤ β * ‖x‖ * ‖y‖)
    (z : E) (stateMove noiseDiff : ℝ → E) (s t : ℝ) (hst : s ≤ t)
    (hstate : ∀ v ∈ Set.Ioc s t, ‖stateMove v‖ ≤ B)
    (hnoise : ∀ v ∈ Set.Ioc s t, ‖noiseDiff v‖ ≤ R)
    (A : E →L[ℝ] E) (hA : ∀ u, A u = L u + Q z u + Q u z)
    (hNoiseInt : IntervalIntegrable noiseDiff volume s t)
    (hArea : (∫ v in s..t, noiseDiff v) = 0)
    (hQuadInt : IntervalIntegrable (fun v => Q (noiseDiff v) (noiseDiff v)) volume s t)
    (hDriftInt : IntervalIntegrable
      (fun v => (L (z + stateMove v) + Q (z + stateMove v) (z + stateMove v)) -
        (L (z + stateMove v - noiseDiff v) +
          Q (z + stateMove v - noiseDiff v) (z + stateMove v - noiseDiff v))) volume s t) :
    ‖(∫ v in s..t, (L (z + stateMove v) + Q (z + stateMove v) (z + stateMove v)) -
        (L (z + stateMove v - noiseDiff v) +
          Q (z + stateMove v - noiseDiff v) (z + stateMove v - noiseDiff v))) +
      (∫ v in s..t, Q (noiseDiff v) (noiseDiff v))‖ ≤
      2 * β * B * R * (t - s) := by
  have hAInt : IntervalIntegrable (fun v => A (noiseDiff v)) volume s t :=
    ⟨A.integrable_comp hNoiseInt.1, A.integrable_comp hNoiseInt.2⟩
  have hpoint : ∀ v ∈ Set.uIoc s t,
      ‖((L (z + stateMove v) + Q (z + stateMove v) (z + stateMove v)) -
        (L (z + stateMove v - noiseDiff v) +
          Q (z + stateMove v - noiseDiff v) (z + stateMove v - noiseDiff v))) -
        A (noiseDiff v) + Q (noiseDiff v) (noiseDiff v)‖ ≤ 2 * β * B * R := by
    intro v hv
    rw [Set.uIoc_of_le hst] at hv
    rw [hA]
    refine (norm_area_matched_quadratic_drift_error L Q β hQ z (stateMove v) (noiseDiff v)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hstate v hv) (by positivity))
      (hnoise v hv) (norm_nonneg _) (by positivity)
  have hcell := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [intervalIntegral.integral_add (hDriftInt.sub hAInt) hQuadInt,
    intervalIntegral.integral_sub hDriftInt hAInt, A.intervalIntegral_comp_comm hNoiseInt,
    hArea, map_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr hst)] at hcell
  exact hcell

end QuantumAlgorithmResearchTests.NsdeWienerBridgeAreaCorrectedRegression
