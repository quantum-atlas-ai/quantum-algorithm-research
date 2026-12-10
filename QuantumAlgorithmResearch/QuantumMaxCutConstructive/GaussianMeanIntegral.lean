import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianMeanLaplace
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianParameterIntegral
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianHalfLineChange
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CorrelationUpperBound
set_option backward.isDefEq.respectTransparency false
/-! Close the actual Gaussian direction-mean identity. The independent
weighted moments, absolute Fubini and both analytic integrals are inputs with
proofs, not assumptions of the theorem. No graph algorithm is asserted. -/

open MeasureTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianLaplaceFubini

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianMeanIntegral

noncomputable section

theorem det_factor (s a b : ℝ) :
    GaussianWeightedPair.standardDet s a b =
      (1 + 2 * a ^ 2) + (2 + 4 * (1 - s ^ 2) * a ^ 2) * b ^ 2 := by
  unfold GaussianWeightedPair.standardDet
  ring

theorem momentKernel_inner_integral (s : ℝ) (hs : |s| < 1) (a : ℝ) :
    (∫ b in Set.Ioi (0 : ℝ), GaussianMeanLaplace.momentKernel s (a, b)) =
      (2 / 3 : ℝ) * GaussianHalfLineChange.halfLineKernel s a := by
  have hA : 0 < 1 + 2 * a ^ 2 := by positivity
  have hB : 0 < 2 + 4 * (1 - s ^ 2) * a ^ 2 := by
    have hsSq := GaussianWeightedPair.one_sub_sq_pos s hs
    positivity
  have hfun : (fun b : ℝ => GaussianMeanLaplace.momentKernel s (a, b)) =
      fun b : ℝ => 1 / (((1 + 2 * a ^ 2) +
        (2 + 4 * (1 - s ^ 2) * a ^ 2) * b ^ 2) ^ 2 *
        Real.sqrt ((1 + 2 * a ^ 2) +
          (2 + 4 * (1 - s ^ 2) * a ^ 2) * b ^ 2)) := by
    funext b
    simp only [GaussianMeanLaplace.momentKernel, det_factor, one_div]
  rw [hfun, GaussianParameterIntegral.parameterKernel_integral_Ioi _ _ hA hB]
  unfold GaussianHalfLineChange.halfLineKernel
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem directionCorrelation_eq_halfLine_integral (s : ℝ) (hs : |s| < 1) :
    directionCorrelation s = (8 * s / Real.pi) *
      ∫ a in Set.Ioi (0 : ℝ), GaussianHalfLineChange.halfLineKernel s a := by
  by_cases hs0 : s = 0
  · subst s
    rw [GaussianMeanLaplace.directionCorrelation_zero]
    simp
  · rw [GaussianMeanLaplace.directionCorrelation_eq_double_integral s hs]
    change (12 * s / Real.pi) *
      (∫ q : ℝ × ℝ, GaussianMeanLaplace.momentKernel s q
        ∂(GaussianLaplaceRepresentation.halfLineMeasure.prod
          GaussianLaplaceRepresentation.halfLineMeasure)) = _
    rw [integral_prod _ (GaussianMeanLaplace.integrable_momentKernel_of_ne_zero s hs hs0)]
    change (12 * s / Real.pi) *
      (∫ a in Set.Ioi (0 : ℝ), ∫ b in Set.Ioi (0 : ℝ),
        GaussianMeanLaplace.momentKernel s (a, b)) = _
    simp_rw [momentKernel_inner_integral s hs]
    rw [integral_const_mul]
    ring

theorem halfLineKernel_abs (s : ℝ) :
    GaussianHalfLineChange.halfLineKernel |s| = GaussianHalfLineChange.halfLineKernel s := by
  funext a
  simp only [GaussianHalfLineChange.halfLineKernel, sq_abs]

theorem corrKernel_abs (s : ℝ) : CorrelationIntegral.corrKernel |s| =
    CorrelationIntegral.corrKernel s := by
  funext u
  simp only [CorrelationIntegral.corrKernel, sq_abs]

/-- The actual normalized Gaussian direction expectation equals the explicit
interval integral on the full nondegenerate correlation range. -/
theorem directionCorrelation_eq_corrIntegral (s : ℝ) (hs : |s| < 1) :
    directionCorrelation s = CorrelationIntegral.corrIntegral s := by
  rw [directionCorrelation_eq_halfLine_integral s hs, ← halfLineKernel_abs s]
  unfold GaussianHalfLineChange.halfLineKernel
  rw [GaussianHalfLineChange.halfLineKernel_integral_eq_corrKernel |s| (abs_nonneg s) hs,
    corrKernel_abs]
  unfold CorrelationIntegral.corrIntegral
  ring

theorem correlationLower_le_directionCorrelation (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    correlationLower r ≤ directionCorrelation r := by
  rw [directionCorrelation_eq_corrIntegral r (by simpa only [abs_of_nonneg hr0] using hr1)]
  exact CorrelationIntegral.correlationLower_le_corrIntegral r hr0 hr1

theorem directionCorrelation_le_self (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 3) :
    directionCorrelation s ≤ s := by
  have hs : |s| < 1 := by rw [abs_of_nonneg hs0]; linarith
  rw [directionCorrelation_eq_corrIntegral s hs]
  exact CorrelationUpperBound.corrIntegral_le_self s hs0 hs1

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianMeanIntegral
