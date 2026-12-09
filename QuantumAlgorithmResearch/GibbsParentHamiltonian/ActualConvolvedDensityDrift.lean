import QuantumAlgorithmResearch.GibbsParentHamiltonian.MidpointDensityDrift
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechShiftMixtureRegularity
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechGaussianConvolution

/-!
# Midpoint drift for the actual normalized dimensionless convolved clock

The convolution in the physical source uses the half-mass sech density.
At unit time scale, twice that density convolved with the phase Gaussian
is precisely the normalized probability density used in the cell certificates.
-/

open Set Filter MeasureTheory
open scoped Interval

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The shift law is the actual phase Gaussian of variance 1/8, not the
proposal Gaussian of variance 1/4. The factor two removes the half mass. -/
theorem actualGaussian_Sech_mixture_density_eq (t : ℝ) :
    sechShiftMixture (ckgPhaseMeasure 1) (2*Real.pi) t = 2*sechGaussianConvolution 1 t := by
  unfold sechShiftMixture sechGaussianConvolution
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  simp [sechTimeDensity, div_eq_mul_inv]

/-- Exact signed first-moment bound for the true normalized convolved clock
on any compact dimensionless cell, including a cell of zero width. -/
theorem actualGaussian_Sech_mixture_density_drift (a b : ℝ) (hab : a ≤ b) :
    |∫ t in a..b, (t-(a+b)/2)*(2*sechGaussianConvolution 1 t)| ≤
      (2*Real.pi)*(b-a)^2/8 * (∫ t in a..b, 2*sechGaussianConvolution 1 t) := by
  have hr := sechShiftMixture_regular (ckgPhaseMeasure 1) (2*Real.pi) (by positivity)
  have hm := midpointDensityDrift (sechShiftMixture (ckgPhaseMeasure 1) (2*Real.pi))
    hr.1 a b (2*Real.pi) hab (fun t _ => hr.2 t)
  simpa only [actualGaussian_Sech_mixture_density_eq] using hm

end QuantumAlgorithmResearch.GibbsParentHamiltonian
