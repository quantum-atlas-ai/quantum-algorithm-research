module

public import QuantumAlgorithmResearch.NsdeWiener.BridgeAreaMidpoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.Positivity

/-!
# Strict consumer for a Wiener grid cell

This consumer applies the frozen quadratic drift bound to the integrated
forcing error. The leading term acts on the signed area of the forcing
error over the cell.
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerBridgeAreaMidpointRegression

open MeasureTheory
open QuantumAlgorithmResearch.NsdeWiener

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The cell integral of the drift change differs from the frozen drift
applied to the signed forcing area by a second-order local error. -/
theorem ito_cell_integrated_frozen_drift_error
    (L : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (β B R : ℝ) (hβ : 0 ≤ β) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hQ : ∀ x y, ‖Q x y‖ ≤ β * ‖x‖ * ‖y‖)
    (X Δ : ℝ → E) (s t : ℝ) (hst : s ≤ t)
    (hX : ∀ v ∈ Set.Ioc s t, ‖X v - X s‖ ≤ B)
    (hΔ : ∀ v ∈ Set.Ioc s t, ‖Δ v‖ ≤ R)
    (A : E →L[ℝ] E) (hA : ∀ u, A u = L u + Q (X s) u + Q u (X s))
    (hΔInt : IntervalIntegrable Δ volume s t)
    (hDriftInt : IntervalIntegrable
      (fun v => L (X v + Δ v) + Q (X v + Δ v) (X v + Δ v) -
        (L (X v) + Q (X v) (X v))) volume s t) :
    ‖(∫ v in s..t, L (X v + Δ v) + Q (X v + Δ v) (X v + Δ v) -
        (L (X v) + Q (X v) (X v))) - A (∫ v in s..t, Δ v)‖ ≤
      (2 * β * B + β * R) * R * (t - s) := by
  have hAInt : IntervalIntegrable (fun v => A (Δ v)) volume s t :=
    ⟨A.integrable_comp hΔInt.1, A.integrable_comp hΔInt.2⟩
  have hpoint : ∀ v ∈ Set.uIoc s t,
      ‖(L (X v + Δ v) + Q (X v + Δ v) (X v + Δ v) -
        (L (X v) + Q (X v) (X v))) - A (Δ v)‖ ≤ (2 * β * B + β * R) * R := by
    intro v hv
    rw [Set.uIoc_of_le hst] at hv
    rw [hA]
    refine (norm_frozen_quadratic_drift_error L Q β hQ (X v) (X s) (Δ v)).trans ?_
    exact mul_le_mul
      (add_le_add (mul_le_mul_of_nonneg_left (hX v hv) (by positivity))
        (mul_le_mul_of_nonneg_left (hΔ v hv) hβ))
      (hΔ v hv) (norm_nonneg _) (by positivity)
  have hc := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [intervalIntegral.integral_sub hDriftInt hAInt, A.intervalIntegral_comp_comm hΔInt,
    abs_of_nonneg (sub_nonneg.mpr hst)] at hc
  exact hc

end QuantumAlgorithmResearchTests.NsdeWienerBridgeAreaMidpointRegression
