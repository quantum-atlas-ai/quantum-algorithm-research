module

public import QuantumAlgorithmResearch.NsdeWiener.BridgeEndpointCorrection

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumers for the two endpoint corrections and the odd bridge
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerBridgeEndpointCorrectionRegression

open QuantumAlgorithmResearch.NsdeWiener

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Applying the endpoint theorem to two actual microcell means gives
the centered Gram correction with its exact coefficient and the signed
Taylor response evaluated at the physical starting point. -/
theorem two_microcell_ito_endpoint_correction
    (A : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) (h : ℝ)
    (u₁ u₂ first f₀ residual : E) :
    let mean := (1 / 2 : ℝ) • (u₁ + u₂)
    let midpoint := (h ^ 2 / 2) • mean
    let moment := first - midpoint
    let shared := h • f₀ + A (h • mean) + (h ^ 2 / 2) • A f₀
    (shared + ((h / 2) • (Q u₁ u₁ + Q u₂ u₂) + residual) +
        A (A (h • (h • mean) - first)) + Q first f₀ + Q f₀ first) -
      (shared + h • Q mean mean + A (A midpoint) + Q midpoint f₀ + Q f₀ midpoint) =
    ((h / 4) • Q (u₁ - u₂) (u₁ - u₂) + residual) -
      A (A moment) + Q moment f₀ + Q f₀ moment := by
  let mean := (1 / 2 : ℝ) • (u₁ + u₂)
  let gram := (h / 2) • (Q u₁ u₁ + Q u₂ u₂) + residual
  let centered := (h / 4) • Q (u₁ - u₂) (u₁ - u₂) + residual
  let shared := h • f₀ + A (h • mean) + (h ^ 2 / 2) • A f₀
  have hSplit : (h / 2) • (Q u₁ u₁ + Q u₂ u₂) =
      h • Q mean mean + (h / 4) • Q (u₁ - u₂) (u₁ - u₂) :=
    two_microcell_gram_decomposition Q h u₁ u₂
  have hGram : gram = h • Q mean mean + centered := by
    dsimp only [gram, centered]
    rw [hSplit]
    abel
  exact additive_ito_endpoint_defect A Q h mean first f₀ shared gram centered hGram

/-- A linear restoring drift gives a positive signed time-moment
coefficient in the random-forcing correction. -/
theorem linear_random_forcing_signed_endpoint (a h mean first : ℝ) :
    (-a) * (h * (h * mean) - first) - (-a) * ((h ^ 2 / 2) * mean) =
      a * (first - (h ^ 2 / 2) * mean) := by
  let A : ℝ →ₗ[ℝ] ℝ := (-a) • LinearMap.id
  have hDefect := random_forcing_endpoint_defect A h mean first (0 : ℝ)
  simpa only [A, zero_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, neg_mul,
    neg_neg] using hDefect

/-- After scaling by the exact variance, the odd time kernel has unit
energy and zero covariance against both retained Gaussian kernels. -/
theorem standardized_odd_bridge_kernel :
    let kernel := fun x : ℝ => Real.sqrt 720 * ((-1 / 12 : ℝ) * (6 * x ^ 2 - 6 * x + 1))
    (∫ x in (0 : ℝ)..1, kernel x) = 0 ∧
    (∫ x in (0 : ℝ)..1, (1 / 2 - x) * kernel x) = 0 ∧
    (∫ x in (0 : ℝ)..1, (kernel x) ^ 2) = 1 := by
  dsimp only
  obtain ⟨hEnd, hArea, hVar⟩ := odd_bridge_time_kernel_moments
  have hSq : (Real.sqrt 720) ^ 2 = 720 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul, hEnd, mul_zero]
  · calc
      _ = ∫ x in (0 : ℝ)..1, Real.sqrt 720 *
          ((1 / 2 - x) * ((-1 / 12 : ℝ) * (6 * x ^ 2 - 6 * x + 1))) := by
        congr 1
        funext x
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, hArea, mul_zero]
  · calc
      _ = (Real.sqrt 720) ^ 2 *
          (∫ x in (0 : ℝ)..1, ((-1 / 12 : ℝ) * (6 * x ^ 2 - 6 * x + 1)) ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext x
        ring
      _ = _ := by rw [hSq, hVar]; norm_num

end QuantumAlgorithmResearchTests.NsdeWienerBridgeEndpointCorrectionRegression
