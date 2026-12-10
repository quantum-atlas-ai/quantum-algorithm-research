module

public import QuantumAlgorithmResearch.NsdeWiener.BridgeAreaCorrected
public import QuantumAlgorithmResearch.NsdeWiener.TriangularBridgeInformation

import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Endpoint corrections from signed bridge moments

The two frozen endpoint polynomials use a common linear response.
The remaining correction retains signed time moments and centered
quadratic terms. A normalized odd bridge kernel supplies the time moment.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For random forcing, the difference of the weighted linear responses
is the negative derivative applied to the centered time moment. -/
public theorem random_forcing_endpoint_defect
    (A : E →ₗ[ℝ] E) (h : ℝ) (mean first shared : E) :
    (shared + A (h • (h • mean) - first)) -
        (shared + A ((h ^ 2 / 2) • mean)) =
      -A (first - (h ^ 2 / 2) • mean) := by
  simp only [map_sub, map_smul, smul_smul]
  module

/-- The true additive-noise Taylor polynomial minus the constant-shift
polynomial is the centered quadratic integral, the negative double
derivative response, and the two mixed signed-moment terms. -/
public theorem additive_ito_endpoint_defect
    (A : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) (h : ℝ)
    (mean first f₀ shared gram centered : E)
    (hGram : gram = h • Q mean mean + centered) :
    let midpoint := (h ^ 2 / 2) • mean
    let moment := first - midpoint
    (shared + gram + A (A (h • (h • mean) - first)) + Q first f₀ + Q f₀ first) -
        (shared + h • Q mean mean + A (A midpoint) + Q midpoint f₀ + Q f₀ midpoint) =
      centered - A (A moment) + Q moment f₀ + Q f₀ moment := by
  dsimp only
  simp only [hGram, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_smul]
  module

/-- For two equal microcells the uncentered Gram contributions of their
means decompose into the macro mean and a quadratic difference of the
microcell means. This identity holds for nonsymmetric bilinear maps. -/
public theorem two_microcell_gram_decomposition
    (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) (h : ℝ) (u₁ u₂ : E) :
    let mean := (1 / 2 : ℝ) • (u₁ + u₂)
    (h / 2) • (Q u₁ u₁ + Q u₂ u₂) =
      h • Q mean mean + (h / 4) • Q (u₁ - u₂) (u₁ - u₂) := by
  dsimp only
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_smul]
  module

/-- The signed time moment of a unit bridge has a Wiener kernel
orthogonal to the endpoint and ordinary area kernels. Its squared
kernel integral is the coefficient of the variance on the unit cell. -/
public theorem odd_bridge_time_kernel_moments :
    (∫ x in (0 : ℝ)..1, (-1 / 12 : ℝ) * (6 * x ^ 2 - 6 * x + 1)) = 0 ∧
    (∫ x in (0 : ℝ)..1, (1 / 2 - x) * ((-1 / 12 : ℝ) * (6 * x ^ 2 - 6 * x + 1))) = 0 ∧
    (∫ x in (0 : ℝ)..1, ((-1 / 12 : ℝ) * (6 * x ^ 2 - 6 * x + 1)) ^ 2) = 1 / 720 := by
  obtain ⟨hEnd, hArea, hSq, _⟩ := hidden_bridge_legendre_integrals
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul, hEnd, mul_zero]
  · calc
      _ = ∫ x in (0 : ℝ)..1, (-1 / 12 : ℝ) * ((1 / 2 - x) * (6 * x ^ 2 - 6 * x + 1)) := by
        congr 1
        funext x
        ring
      _ = 0 := by rw [intervalIntegral.integral_const_mul, hArea, mul_zero]
  · calc
      _ = ∫ x in (0 : ℝ)..1, (1 / 144 : ℝ) * (6 * x ^ 2 - 6 * x + 1) ^ 2 := by
        congr 1
        funext x
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, hSq]; norm_num

end QuantumAlgorithmResearch.NsdeWiener
