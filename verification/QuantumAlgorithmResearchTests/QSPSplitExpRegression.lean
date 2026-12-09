import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitExp
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPSplitExpRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

-- G160: complete frozen type.
example :
  ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    |(gaussianScalarDecode a x).re| ≤ (B : ℝ) →
    ‖gaussianScalarDecode b (gaussianSplitExp a x B b) - Complex.exp (gaussianScalarDecode a x)‖ ≤
      2 / (2 : ℝ) ^ b := gaussian_split_exp_error

-- G161: complete frozen type.
example :
  ∀ (T : GaussianTableFamily), GaussianTableFamilyAccurate T →
    ∀ (d k s v : ℕ) (input : GaussianDyadicInput d), d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    ∀ j : Fin (2 ^ k),
      |(gaussianScalarDecode (gaussianCompactPrecisions k s v).half
        (gaussianFamilyExpInputs T d k s v input)[j.val]).re| ≤ (s : ℝ) + 2 := gaussian_family_exp_real_abs_bound

-- G162: complete frozen type.
example :
  ∀ (d k s a b : ℕ) (p : Fin (d + 1) → ℂ),
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    ∀ (j : Fin (2 ^ k)) (x : GaussianDyadicScalar),
      ‖gaussianScalarDecode a x - (sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j‖ ≤
        1 / (2 : ℝ) ^ (b + 2 * (s + 1) + 3) →
      ‖gaussianScalarDecode b (gaussianSplitExp a x (s + 2) b) -
        Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j)‖ ≤
        3 / (2 : ℝ) ^ b := gaussian_split_exp_of_half_approx

-- Arbitrarily large signed imaginary inputs: no complete-modulus promise.
example (a b : ℕ) (y : ℤ) :
    ‖gaussianScalarDecode b (gaussianSplitExp a (0, y) 0 b) -
      Complex.exp (gaussianScalarDecode a (0, y))‖ ≤ 2 / (2 : ℝ) ^ b := by
  apply gaussian_split_exp_error
  norm_num [gaussianScalarDecode]

example : gaussianScalarDecode 8 (gaussianIntegerMul (-7, 9) (11, -13)) =
    gaussianScalarDecode 3 (-7, 9) * gaussianScalarDecode 5 (11, -13) :=
  gaussian_integer_mul_decode 3 5 (-7, 9) (11, -13)

-- A true non-real saturated finite input, not only a local accuracy premise.
private def input : GaussianDyadicInput 1 := ⟨1, ![1, 0], ![0, 1]⟩
private theorem input_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode input)).eval z = (1 + Complex.I * z) / 2 := by
  apply Complex.ext <;>
    norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
      Fin.sum_univ_succ, gaussianDyadicDecode, input, Complex.mul_re, Complex.mul_im] <;> ring
private theorem input_circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1 := by
  rw [input_eval, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (1 : ℂ) (Complex.I * z)
  simp only [norm_mul, norm_one, Complex.norm_I, hz, mul_one] at h
  apply (div_le_one (by norm_num)).mpr
  linarith
example : ‖(generalFloorInput (gaussianDyadicDecode input)).eval (-Complex.I)‖ = 1 := by
  rw [input_eval]
  norm_num

example (k s v b : ℕ) (hfit : 2 ≤ 2 ^ k) (j : Fin (2 ^ k)) :
    let P := gaussianCompactPrecisions k s v
    let x := (gaussianFamilyExpInputs gaussianDirectTwiddles 1 k s v input)[j.val]
    ‖gaussianScalarDecode b (gaussianSplitExp P.half x (s + 2) b) -
      Complex.exp (gaussianScalarDecode P.half x)‖ ≤ 2 / (2 : ℝ) ^ b := by
  dsimp only
  apply gaussian_split_exp_error
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    gaussian_family_exp_real_abs_bound gaussianDirectTwiddles gaussian_direct_family_accurate
      1 k s v input hfit input_circle j

#print axioms gaussian_split_exp_error
#print axioms gaussian_family_exp_real_abs_bound
#print axioms gaussian_split_exp_of_half_approx
-- G163: full frozen contract.
example :
  ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    let p := gaussianSplitPrecision B b
    let r := gaussianCountedSplitExp a x B b
    r.value = gaussianSplitExp a x B b ∧
    r.realTerms = gaussianExpTerms B (p + 2) ∧ r.phaseTerms = p + 77 ∧
    r.piTerms = 2 * (p + x.2.natAbs.size + 5) := gaussian_counted_split_exp_correct
#print axioms gaussian_counted_split_exp_correct

-- G164: full frozen contract.
example :
  ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    let r := gaussianCountedSplitExp a x B b
    r.realTerms + r.phaseTerms + r.piTerms ≤ 4 * b + 20 * B + 2 * x.2.natAbs.size + 128 := gaussian_split_exp_terms_bound
#print axioms gaussian_split_exp_terms_bound

-- G165: full frozen contract.
example :
  ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    |(gaussianScalarDecode a x).re| ≤ (B : ℝ) →
    GaussianScalarBits (gaussianSplitExp a x B b) (b + 2 * B + 3) := gaussian_split_exp_output_bits
#print axioms gaussian_split_exp_output_bits

-- G166: full frozen contract.
example :
  ∀ (a K : ℕ) (y : ℤ), ∀ z ∈ gaussianPhaseReductionWork a K y,
    z.natAbs.size ≤ a + y.natAbs.size + 16 * (K + 8) ^ 2 + 8 := gaussian_phase_reduction_work_bits
#print axioms gaussian_phase_reduction_work_bits

-- G167: full frozen contract.
example :
  ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    |(gaussianScalarDecode a x).re| ≤ (B : ℝ) →
    ∀ z ∈ gaussianSplitProductWork a x B b,
      z.natAbs.size ≤ 4 * gaussianSplitPrecision B b + 2 * B + 8 := gaussian_split_product_work_bits
#print axioms gaussian_split_product_work_bits

-- G168: full frozen contract.
example :
  ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    |(gaussianScalarDecode a x).re| ≤ (B : ℝ) →
    gaussianIntegerExpBits a (x.1, 0) B (gaussianSplitPrecision B b) ≤
      8192 * (a + b + B + 16) ^ 3 := gaussian_split_real_exp_work_bound
#print axioms gaussian_split_real_exp_work_bound

-- G169: full frozen contract.
example :
  ∀ (a b : ℕ) (y : ℤ),
    let p := b + 3
    let angle := gaussianReducedAngle a y b
    gaussianIntegerExpBits p (0, angle) 8 p ≤ 512 * (b + 80) ^ 2 := gaussian_reduced_phase_exp_work_bound
#print axioms gaussian_reduced_phase_exp_work_bound

-- The local bridge is consumed by the actual old third FFT, with no external
-- intermediate certificate. It does not replace the old complete driver.
example (k s v : ℕ) (hfit : 2 ≤ 2 ^ k) (j : Fin (2 ^ k)) :
    let P := gaussianCompactPrecisions k s v
    let x := (gaussianFamilyExpInputs gaussianDirectTwiddles 1 k s v input)[j.val]
    ‖gaussianScalarDecode P.last (gaussianSplitExp P.half x (s + 2) P.last) -
      Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j)‖ ≤
        3 / (2 : ℝ) ^ P.last := by
  let P := gaussianCompactPrecisions k s v
  let u := P.last + 2 * (2 ^ k * (s + 1)) + 4
  dsimp only
  apply gaussian_split_exp_of_half_approx 1 k s P.half P.last (gaussianDyadicDecode input) input_circle j
  have he : ‖gaussianScalarDecode P.half
      (gaussianFamilyExpInputs gaussianDirectTwiddles 1 k s v input)[j.val] -
      (sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j‖ ≤
        1 / (2 : ℝ) ^ u := by
    rw [gaussian_family_exp_inputs_eq]
    exact general_floor_integer_half_error 1 k s u (gaussianDirectTwiddles P.first k)
      (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
      (gaussianReencode input P.first) (gaussianDyadicDecode input) hfit input_circle
      (gaussian_reencode_error 1 P.first input)
      (fun l i => (gaussian_direct_twiddles_error P.first k l i).1)
      (fun l i => (gaussian_direct_twiddles_error P.log k l i).1)
      (fun l i => (gaussian_direct_twiddles_error P.half k l i).1) j
  apply he.trans
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  have hN : 1 ≤ (2 : ℕ) ^ k := one_le_pow₀ (by norm_num)
  dsimp only [u]
  nlinarith

-- Every raw real-exp intermediate is covered by the new public polynomial budget.
example (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : |(gaussianScalarDecode a x).re| ≤ (B : ℝ)) :
    ∀ z ∈ gaussianIntegerExpWork a (x.1, 0) B (gaussianSplitPrecision B b),
      z.natAbs.size ≤ 8192 * (a + b + B + 16) ^ 3 := by
  intro z hz
  exact ((gaussian_integer_exp_work_bits a (x.1, 0) B (gaussianSplitPrecision B b)).2.2 z hz).trans
    (gaussian_split_real_exp_work_bound a B b x hx)

-- Likewise, after a huge signed-angle reduction, every final exp division datum.
example (a b : ℕ) (y : ℤ) :
    ∀ z ∈ gaussianIntegerExpWork (b + 3) (0, gaussianReducedAngle a y b) 8 (b + 3),
      z.natAbs.size ≤ 512 * (b + 80) ^ 2 := by
  intro z hz
  exact ((gaussian_integer_exp_work_bits (b + 3) (0, gaussianReducedAngle a y b) 8 (b + 3)).2.2 z hz).trans
    (gaussian_reduced_phase_exp_work_bound a b y)

-- Zero amplitude and zero precision retain a nonempty actual schedule.
example :
    (gaussianCountedSplitExp 0 (0, 0) 0 0).realTerms = 19 ∧
    (gaussianCountedSplitExp 0 (0, 0) 0 0).phaseTerms = 81 ∧
    (gaussianCountedSplitExp 0 (0, 0) 0 0).piTerms = 18 := by
  have h := gaussian_counted_split_exp_correct 0 0 0 (0, 0)
  exact ⟨h.2.1.trans (by decide), h.2.2.1, h.2.2.2⟩

-- Positive real input must not be incorrectly clipped to the unit disk.
set_option maxRecDepth 8192 in
example : gaussianSplitExp 0 (1, 0) 1 0 = (2, 0) := by decide

-- Return-word theorem on a large negative imaginary input.
example : GaussianScalarBits (gaussianSplitExp 0 (1, -((2 : ℤ)^128+19)) 1 16) 21 := by
  apply gaussian_split_exp_output_bits
  norm_num only [gaussianScalarDecode, pow_zero, div_one, Int.cast_one, abs_one, Nat.cast_one]

end Qatlib.Tests.QSPSplitExpRegression
