module

public import QuantumAlgorithmResearch.NsdeWiener.UpstreamNormGuard

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict consumer for the projected terminal covariance of both drives
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerUpstreamNormGuardRegression

open QuantumAlgorithmResearch.NsdeWiener

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same terminal cells yield linear-in-window variance for the Itô
kernel and cubic-in-window variance for the integrated forcing kernel. -/
theorem ito_and_drift_last_window_variance
    {ι : Type*} (s : Finset ι) (w lag : ι → ℝ) (ito drift : ι → E)
    (direction : E) (σ τ : ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hdir : σ ≤ ‖direction‖)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hcover : τ / 4 ≤ ∑ i ∈ s, w i)
    (hlag : ∀ i ∈ s, τ / 2 ≤ lag i)
    (hIto : ∀ i ∈ s, ‖ito i - direction‖ ≤ σ / 2)
    (hDrift : ∀ i ∈ s, ‖drift i - lag i • direction‖ ≤ lag i * (σ / 2)) :
    (σ ^ 2 * τ / 16 ≤ ∑ i ∈ s, w i * ‖ito i‖ ^ 2) ∧
      (σ ^ 2 * τ ^ 3 / 64 ≤ ∑ i ∈ s, w i * ‖drift i‖ ^ 2) := by
  have hτ2 : 0 ≤ τ / 2 := by positivity
  have hLagNonneg : ∀ i ∈ s, 0 ≤ lag i := fun i hi => hτ2.trans (hlag i hi)
  have hσ2 : 0 ≤ σ ^ 2 / 4 := by positivity
  constructor
  · have hEnergy := projected_window_energy_ge s w (fun _ => 1) ito
      direction σ hσ hdir hw (fun _ _ => by norm_num) (fun i hi => by
        simpa only [one_smul, one_mul] using hIto i hi)
    calc
      _ = (σ ^ 2 / 4) * (τ / 4) := by ring
      _ ≤ (σ ^ 2 / 4) * (∑ i ∈ s, w i) := mul_le_mul_of_nonneg_left hcover hσ2
      _ ≤ _ := by simpa only [one_pow, mul_one] using hEnergy
  · have hLagSum : (τ / 2) ^ 2 * (∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i * lag i ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ = w i * (τ / 2) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ2 (hlag i hi) 2) (hw i hi)
    have hMin : (τ / 2) ^ 2 * (τ / 4) ≤ ∑ i ∈ s, w i * lag i ^ 2 :=
      (mul_le_mul_of_nonneg_left hcover (sq_nonneg _)).trans hLagSum
    calc
      _ = (σ ^ 2 / 4) * ((τ / 2) ^ 2 * (τ / 4)) := by ring
      _ ≤ (σ ^ 2 / 4) * (∑ i ∈ s, w i * lag i ^ 2) := mul_le_mul_of_nonneg_left hMin hσ2
      _ ≤ _ := projected_window_energy_ge s w lag drift direction σ hσ hdir hw hLagNonneg hDrift

end QuantumAlgorithmResearchTests.NsdeWienerUpstreamNormGuardRegression
