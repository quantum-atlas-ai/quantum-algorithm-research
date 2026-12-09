module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutritModel

@[expose] public section

/-! The internal algebraic obligations for the fixed qutrit endpoints.
Final error theorems must construct this certificate from the frozen root;
no certificate is an input premise of G48/G49. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit

def cubicPolynomial (a : ℝ) : ℝ :=
  (2-a)*sharpError^2-(2-a)*sharpError*jumpProbability*a/2+
    (algebraicParameter^2/2)*jumpProbability*a^2*(2-a)/2-
    a*(1-a)*(algebraicParameter-1)^2-jumpProbability*a^2/2

def factorSlope : ℝ :=
  (algebraicParameter^2/2)*jumpProbability*sourceMass^2/(4*sharpError^2)

structure AlgebraicCertificate : Prop where
  source_pos : 0 < sourceMass
  source_lt_one : sourceMass < 1
  error_lower : (1397/10000 : ℝ) < sharpError
  error_upper : sharpError < (699/5000 : ℝ)
  jump_lt_error : jumpProbability < sharpError
  ratio_pos : 0 < testRatioSquared
  ratio_lt_half : testRatioSquared < (1/2 : ℝ)
  witness_sum_pos : 0 < sharpError+witnessDiagonal
  same_phase_pos : 0 < 2-algebraicParameter*(2-sourceMass)
  center_square :
    (algebraicParameter^2/2)*((1/2 : ℝ)-testRatioSquared)^2*sourceMass =
      testRatioSquared*(1-sourceMass)
  eigen_square :
    2*(2-sourceMass)^2*testRatioSquared*(witnessDiagonal+sharpError)^2 =
      (2-algebraicParameter*(2-sourceMass))^2*sourceMass*(1-sourceMass)
  factor : ∀ a : ℝ, cubicPolynomial a =
    2*sharpError^2*(1-a/sourceMass)^2*(1-factorSlope*a)
  slope_nonneg : 0 ≤ factorSlope
  slope_le_one : factorSlope ≤ 1

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQutrit
