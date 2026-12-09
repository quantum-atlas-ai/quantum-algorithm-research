import QuantumAlgorithmResearch.GibbsParentHamiltonian.ConvolvedClockDensity

open MeasureTheory Set
open scoped ENNReal
open QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- On the entire line the real kernel has exactly unit density mass. -/
example : (∫⁻ u : ℝ, ENNReal.ofReal (2 * sechGaussianConvolution 1 u)) = 1 := by
  let :=  physicalConvolvedTimeLaw_probability (by norm_num : (0:ℝ)<1)
  have h := physicalConvolvedTimeLaw_one_apply (U := univ) MeasurableSet.univ
  simpa using h.symm

/-- The scalar density computes the same right tail used by the physical law. -/
example (R : ℝ) : physicalConvolvedTimeLaw 1 (Ioi R) =
    ∫⁻ u in Ioi R, ENNReal.ofReal (2 * sechGaussianConvolution 1 u) :=
  physicalConvolvedTimeLaw_one_apply measurableSet_Ioi

#print axioms physicalConvolvedTimeLaw_one_eq_convolution
#print axioms physicalConvolvedTimeLaw_one_eq_withDensity
#print axioms physicalConvolvedTimeLaw_one_apply
