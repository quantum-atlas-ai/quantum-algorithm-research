import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitResources
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPSplitResourcesRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Complete frozen G200, rather than a special instance.
example : ∀ (a b : ℕ) (y : ℤ), ∀ z ∈ gaussianReducedAngleWork a y b,
  z.natAbs.size ≤ a + b + y.natAbs.size + 16 * (b + y.natAbs.size + 10) ^ 2 + 16 := gaussian_reduced_angle_work_bits
#print axioms gaussian_reduced_angle_work_bits

-- Complete frozen G201, rather than a special instance.
example : ∀ (a b : ℕ) (y : ℤ), ∀ z ∈ gaussianPhaseFinishWork a y b,
  z.natAbs.size ≤ 2 * b + 16 := gaussian_phase_finish_work_bits
#print axioms gaussian_phase_finish_work_bits

-- Complete frozen G202, rather than a special instance.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  |(gaussianScalarDecode a x).re| ≤ (B : ℝ) →
  GaussianSplitAllWorkBounded a x B b (65536 * (gaussianSplitSize a B b x) ^ 3) := gaussian_split_all_work_bits
#print axioms gaussian_split_all_work_bits

-- Complete frozen G203, rather than a special instance.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  |(gaussianScalarDecode a x).re| ≤ (B : ℝ) →
  let r := gaussianCountedSplitExp a x B b
  ‖gaussianScalarDecode b r.value - Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b ∧
  GaussianSplitAllWorkBounded a x B b (65536 * (gaussianSplitSize a B b x) ^ 3) ∧
  GaussianScalarBits r.value (b + 2 * B + 3) ∧
  r.realTerms + r.phaseTerms + r.piTerms ≤ 4 * b + 20 * B + 2 * x.2.natAbs.size + 128 := gaussian_counted_split_certificate
#print axioms gaussian_counted_split_certificate

-- The rescaled pre-division numerator is explicitly a consumer of G200.
example (a b : ℕ) (y : ℤ) :
    let r := gaussianPhaseReduction a y (gaussianIntegerPi (b + y.natAbs.size + 2))
    (((2 : ℤ) ^ (b + 3)) * r.remainder).natAbs.size ≤
      a + b + y.natAbs.size + 16 * (b + y.natAbs.size + 10) ^ 2 + 16 := by
  apply gaussian_reduced_angle_work_bits a b y
  simp [gaussianReducedAngleWork]

-- Both shift lists and the clamp's intermediate min values are retained.
example (a b : ℕ) (y : ℤ) : (gaussianPhaseFinishWork a y b).length = 12 := by
  simp [gaussianPhaseFinishWork, gaussianShiftWork]
example : ∀ z ∈ gaussianPhaseFinishWork 3 (-1) 0, z.natAbs.size ≤ 16 :=
  gaussian_phase_finish_work_bits 3 0 (-1)
example : ∀ z ∈ gaussianReducedAngleWork 0 (-((2 : ℤ)^128 + 19)) 8,
    z.natAbs.size ≤ 0 + 8 + (-((2 : ℤ)^128 + 19)).natAbs.size +
      16 * (8 + (-((2 : ℤ)^128 + 19)).natAbs.size + 10)^2 + 16 :=
  gaussian_reduced_angle_work_bits 0 8 _

-- Real amplitude, not imaginary magnitude, supplies the local premise.
example : GaussianSplitAllWorkBounded 0 (-1, (2 : ℤ)^128 + 19) 1 8
    (65536 * (gaussianSplitSize 0 1 8 (-1, (2 : ℤ)^128 + 19))^3) := by
  apply gaussian_split_all_work_bits
  norm_num [gaussianScalarDecode]
example : GaussianSplitAllWorkBounded 0 (0, 0) 0 0
    (65536 * (gaussianSplitSize 0 0 0 (0, 0))^3) := by
  apply gaussian_split_all_work_bits
  norm_num [gaussianScalarDecode]

-- Original finite input discharges the premise for a real executed third FFT.
example (d k s v b : ℕ) (input : GaussianDyadicInput d) (hfit : d + 1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1)
    (j : Fin (2^k)) :
    let a := (gaussianCompactPrecisions k s v).half
    let x := (gaussianFamilyExpInputs gaussianDirectTwiddles d k s v input)[j.val]
    GaussianSplitAllWorkBounded a x (s + 2) b (65536 * (gaussianSplitSize a (s + 2) b x)^3) := by
  apply gaussian_split_all_work_bits
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    gaussian_family_exp_real_abs_bound gaussianDirectTwiddles gaussian_direct_family_accurate
      d k s v input hfit hP j

end Qatlib.Tests.QSPSplitResourcesRegression
