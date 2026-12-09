import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianWeightedVector
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianLaplaceFubini
set_option backward.isDefEq.respectTransparency false
/-!
# The actual Gaussian direction mean as a double parameter integral

The weighted vector moment and absolute Fubini are independent checked inputs.
This bridge still does not evaluate the parameter integral as `corrIntegral`.
-/

open MeasureTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianLaplaceFubini

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianMeanLaplace

noncomputable section

def momentKernel (s : ℝ) (q : ℝ × ℝ) : ℝ :=
  (GaussianWeightedPair.standardDet s q.1 q.2 ^ 2 *
    Real.sqrt (GaussianWeightedPair.standardDet s q.1 q.2))⁻¹

theorem signedKernel_base_integral (s : ℝ) (hs : |s| < 1) (q : ℝ × ℝ) :
    (∫ p, signedKernel s p q ∂baseMeasure) = 3 * s * momentKernel s q := by
  have hfun : (fun p => signedKernel s p q) =
      GaussianWeightedVector.baseCrossKernel s q.1 q.2 := by
    funext p
    simp only [signedKernel, signedLaplaceKernel, GaussianWeightedVector.baseCrossKernel,
      GaussianWeightedVector.baseKernel, neg_mul]
  rw [hfun, GaussianWeightedVector.integral_baseCrossKernel s q.1 q.2 hs]
  rfl

/-- The integrability conclusion is derived from actual joint Fubini, rather
than assumed in the moment formula. At zero correlation a separate analytic
integrability proof will be supplied by the parameter-integral theorem. -/
theorem integrable_momentKernel_of_ne_zero (s : ℝ) (hs : |s| < 1) (hs0 : s ≠ 0) :
    Integrable (momentKernel s) parameterMeasure := by
  have hactual := (integrable_signedKernel s).integral_prod_right
  have hmoment : Integrable (fun q => 3 * s * momentKernel s q) parameterMeasure :=
    hactual.congr (Filter.Eventually.of_forall (signedKernel_base_integral s hs))
  have h3 : (3 : ℝ) * s ≠ 0 := mul_ne_zero (by norm_num) hs0
  apply (hmoment.const_mul ((3 * s)⁻¹)).congr
  exact Filter.Eventually.of_forall fun q => by
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ h3, one_mul]

/-- R08 (10), on the genuine Gaussian model, with no density, coordinate
independence, expectation, or Fubini hypothesis. -/
theorem directionCorrelation_eq_double_integral (s : ℝ) (hs : |s| < 1) :
    directionCorrelation s = (12 * s / Real.pi) *
      ∫ q : ℝ × ℝ, momentKernel s q ∂parameterMeasure := by
  rw [directionCorrelation_eq_laplace_integral s hs]
  change (4 / Real.pi) *
    (∫ q : ℝ × ℝ, ∫ p : E × E, signedKernel s p q ∂baseMeasure ∂parameterMeasure) = _
  simp_rw [signedKernel_base_integral s hs]
  rw [integral_const_mul]
  ring

@[simp]
theorem directionCorrelation_zero : directionCorrelation 0 = 0 := by
  rw [directionCorrelation_eq_double_integral 0 (by norm_num)]
  simp

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianMeanLaplace
