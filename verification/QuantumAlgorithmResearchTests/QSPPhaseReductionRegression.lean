import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReduction
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicResources
set_option backward.isDefEq.respectTransparency false
/-! Full frozen contracts and signed boundary consumers for finite-pi reduction.
Large-angle examples test input magnitude, not large-grid QSP performance. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPPhaseReductionRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G156: full frozen type, without added premises.
example :
  ∀ (a K : ℕ) (y : ℤ),
    let pi := gaussianIntegerPi K
    let r := gaussianPhaseReduction a y pi
    0 < r.denominator ∧ 0 ≤ r.remainder ∧ (r.remainder : ℝ) / r.denominator < 8 ∧
    (y : ℝ) / (2 : ℝ) ^ a = (r.remainder : ℝ) / r.denominator +
      2 * (r.quotient : ℝ) * ((pi.numerator : ℝ) / pi.denominator) ∧
    r.quotient.natAbs ≤ y.natAbs := gaussian_phase_reduction_correct

-- G157: full frozen type, without added premises.
example :
  ∀ (a b : ℕ) (y : ℤ),
    let r := gaussianPhaseReduction a y (gaussianIntegerPi (b + y.natAbs.size + 2))
    ‖Complex.exp ((((r.remainder : ℝ) / r.denominator : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((((y : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) * Complex.I)‖ ≤
      (1 / 8 : ℝ) / (2 : ℝ) ^ b := gaussian_phase_reduction_error

-- G158: full frozen type, without added premises.
example :
  ∀ (a b : ℕ) (y : ℤ),
    let v := gaussianReducedAngle a y b
    0 ≤ v ∧ (v : ℝ) / (2 : ℝ) ^ (b + 3) ≤ 8 ∧
    ‖Complex.exp ((((v : ℝ) / (2 : ℝ) ^ (b + 3) : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((((y : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) * Complex.I)‖ ≤
      (1 / 4 : ℝ) / (2 : ℝ) ^ b := gaussian_reduced_angle_error

-- G159: full frozen type, without added premises.
example :
  ∀ (a b : ℕ) (y : ℤ),
    ‖gaussianScalarDecode b (gaussianReducedPhase a y b) -
      Complex.exp ((((y : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / (2 : ℝ) ^ b ∧
    GaussianScalarBound (gaussianReducedPhase a y b) (2 ^ b) := gaussian_reduced_phase_error

-- Literal Euclidean behavior at and across an approximate-period boundary.
example :
    let r := gaussianPhaseReduction 0 (-1) ⟨3, 1⟩
    r.quotient = -1 ∧ r.remainder = 5 ∧ r.denominator = 1 := by decide
example :
    let r := gaussianPhaseReduction 0 6 ⟨3, 1⟩
    r.quotient = 1 ∧ r.remainder = 0 := by decide
example :
    let r := gaussianPhaseReduction 0 (-6) ⟨3, 1⟩
    r.quotient = -1 ∧ r.remainder = 0 := by decide
example :
    let r := gaussianPhaseReduction 2 (-1) ⟨3, 1⟩
    r.quotient = -1 ∧ r.remainder = 23 ∧ r.denominator = 4 := by decide
example : gaussianReducedAngle 0 0 4 = 0 := by decide
set_option maxRecDepth 4096 in
example : gaussianReducedPhase 0 0 4 = (16, 0) := by decide

-- No a priori bound on the imaginary numerator is supplied.
example :
    ‖gaussianScalarDecode 16 (gaussianReducedPhase 0 (-((2 : ℤ)^128 + 19)) 16) -
      Complex.exp (((-((2 : ℤ)^128 + 19) : ℤ) : ℂ) * Complex.I)‖ ≤ 2 / (2 : ℝ)^16 := by
  simpa only [pow_zero, div_one, Complex.ofReal_intCast] using
    (gaussian_reduced_phase_error 0 16 (-((2 : ℤ)^128 + 19))).1

-- Positive large angle and zero output precision are separate consumers.
example :
    ‖gaussianScalarDecode 16 (gaussianReducedPhase 0 ((2 : ℤ)^128 + 19) 16) -
      Complex.exp ((((2 : ℤ)^128 + 19 : ℤ) : ℂ) * Complex.I)‖ ≤ 2 / (2 : ℝ)^16 := by
  simpa only [pow_zero, div_one, Complex.ofReal_intCast] using
    (gaussian_reduced_phase_error 0 16 ((2 : ℤ)^128 + 19)).1
example : GaussianScalarBound (gaussianReducedPhase 0 (-7) 0) 1 := by
  simpa only [pow_zero] using (gaussian_reduced_phase_error 0 0 (-7)).2
example (b : ℕ) : gaussianExpScale 8 = 5 ∧ gaussianExpTerms 8 (b + 3 + 2) = b + 77 := by
  constructor <;> rfl

-- The actual third-FFT imaginary sample is a consumer, not a promised angle.
example (d k s v b : ℕ) (input : GaussianDyadicInput d) (j : Fin (2 ^ k)) :
    let a := (gaussianCompactPrecisions k s v).half
    let y := (gaussianFamilyExpInputs gaussianDirectTwiddles d k s v input)[j.val].2
    ‖gaussianScalarDecode b (gaussianReducedPhase a y b) -
      Complex.exp ((((y : ℝ) / (2 : ℝ)^a : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / (2 : ℝ)^b :=
  (gaussian_reduced_phase_error _ _ _).1

-- The input could have tiny magnitude but negative sign: do not truncate toward zero.
example :
    let r := gaussianPhaseReduction 8 (-1) (gaussianIntegerPi 4)
    r.quotient = -1 ∧ 0 < r.remainder := by decide

#print axioms gaussian_phase_reduction_correct
#print axioms gaussian_phase_reduction_error
#print axioms gaussian_reduced_angle_error
#print axioms gaussian_reduced_phase_error

end Qatlib.Tests.QSPPhaseReductionRegression
