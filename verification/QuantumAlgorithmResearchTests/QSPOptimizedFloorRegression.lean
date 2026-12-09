import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimized
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedResources
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArray
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPOptimizedFloorRegression
open Polynomial Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

-- G170: complete literal frozen contract.
example : ∀ (k s v : ℕ),
  let P := gaussianOptimizedPrecisions k s v
  P.first ≤ 32 * (k + s + v + 16) ∧ P.log ≤ 32 * (k + s + v + 16) ∧
  P.half ≤ 32 * (k + s + v + 16) ∧ P.last ≤ 32 * (k + s + v + 16) := gaussian_optimized_precision_envelope

-- G171: complete literal frozen contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let P := gaussianOptimizedPrecisions k s v
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  ∀ j : Fin (2 ^ k),
    ‖gaussianScalarDecode P.half third.values[j.val] -
      (sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j‖ ≤
      1 / (2 : ℝ) ^ (P.last + 2 * (s + 1) + 3) := gaussian_optimized_half_error

-- G172: complete literal frozen contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let P := gaussianOptimizedPrecisions k s v
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  ∀ j : Fin (2 ^ k), |(gaussianScalarDecode P.half third.values[j.val]).re| ≤ (s : ℝ) + 2 := gaussian_optimized_half_real_bound

-- G173: complete literal frozen contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let P := gaussianOptimizedPrecisions k s v
  let samples := generalFloorOptimizedExpSamples d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  ∀ j : Fin (2 ^ k),
    ‖gaussianScalarDecode P.last samples[j.val] -
      Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s
        (gaussianDyadicDecode input))).1 j)‖ ≤ 3 / (2 : ℝ) ^ P.last := gaussian_optimized_exp_error

-- G174: complete literal frozen contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let P := gaussianOptimizedPrecisions k s v
  let a := generalFloorOptimizedOutput d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianDirectTwiddles P.last k) (gaussianShortShiftReencode input P.first)
  (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
  (∑ i : Fin (d + 1), ‖(generalFloorOutput (gaussianDyadicDecode input)
    (1 / (2 : ℝ) ^ s) k).coeff i.val - gaussianDyadicDecode a i‖) ≤
      (d + 1 : ℕ) / (2 : ℝ) ^ (v + k) := gaussian_optimized_output_error

-- G175: complete literal frozen contract.
example : ∀ (d t : ℕ) (input : GaussianDyadicInput d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let a := generalFloorOptimizedFiniteOutput d t input
  (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (generalFloorInput (gaussianDyadicDecode input))
      (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
      (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
      circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
    (a.imagNumerator i).natAbs.size ≤ a.precision + 2) := general_floor_optimized_finite_residual

-- The new selector executes a few integer operations even for the grid
-- used in the frontier diagnosis; this does not execute that huge grid.
example : gaussianOptimizedPrecisions 29 5 9 = ⟨317, 239, 269, 88⟩ := by rfl
example : (gaussianCompactPrecisions 29 5 9).last = 6442451019 := by decide

private def saturated : GaussianDyadicInput 1 := ⟨1, ![1, 0], ![0, 1]⟩
private theorem saturated_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode saturated)).eval z = (1 + Complex.I * z) / 2 := by
  apply Complex.ext <;>
    norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
      Fin.sum_univ_succ, gaussianDyadicDecode, saturated, Complex.mul_re, Complex.mul_im] <;> ring
private theorem saturated_circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode saturated)).eval z‖ ≤ 1 := by
  rw [saturated_eval, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (1 : ℂ) (Complex.I * z)
  simp only [norm_mul, norm_one, Complex.norm_I, hz, mul_one] at h
  apply (div_le_one (by norm_num)).mpr
  linarith
example : ‖(generalFloorInput (gaussianDyadicDecode saturated)).eval (-Complex.I)‖ = 1 := by
  rw [saturated_eval]
  norm_num

-- The whole generated program preserves the original saturated input;
-- no stage-accuracy or exp-amplitude certificate is supplied by this consumer.
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode saturated))
      (generalFloorInput (gaussianDyadicDecode (generalFloorOptimizedFiniteOutput 1 t saturated))) z ≤
        1 / (2 : ℝ) ^ t :=
  ((general_floor_optimized_finite_residual 1 t saturated (by decide) saturated_circle).2.1 z hz).1

example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode saturated))
      (generalFloorInput (gaussianDyadicDecode (generalFloorOptimizedFiniteOutput 1 t saturated))) z)ᴴ *
      circleCompletion (generalFloorInput (gaussianDyadicDecode saturated))
        (generalFloorInput (gaussianDyadicDecode (generalFloorOptimizedFiniteOutput 1 t saturated))) z - 1‖ ≤
          1 / (2 : ℝ) ^ t :=
  ((general_floor_optimized_finite_residual 1 t saturated (by decide) saturated_circle).2.1 z hz).2

-- Zero input and the one-point transform use the same generic three-FFT theorem.
private def zeroInput : GaussianDyadicInput 0 := ⟨0, fun _ => 0, fun _ => 0⟩
example (s v : ℕ) :
    let P := gaussianOptimizedPrecisions 0 s v
    let r := generalFloorOptimizedHalfRun 0 0 s v (gaussianDirectTwiddles P.first 0)
      (gaussianDirectTwiddles P.log 0) (gaussianDirectTwiddles P.half 0)
      (gaussianShortShiftReencode zeroInput P.first)
    ‖gaussianScalarDecode P.half r.values[0] -
      (sampleHalfProjectionRun 0 (generalFloorLogReference 0 s (gaussianDyadicDecode zeroInput))).1 0‖ ≤
        1 / (2 : ℝ) ^ (P.last + 2 * (s + 1) + 3) := by
  exact gaussian_optimized_half_error 0 0 s v zeroInput (by decide)
    (by intro z _; simp [generalFloorInput, gaussianDyadicDecode, zeroInput,
      Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval]
        ; change ‖(0 : ℂ)‖ ≤ 1; norm_num) 0

#print axioms gaussian_optimized_precision_envelope
#print axioms gaussian_optimized_half_error
#print axioms gaussian_optimized_half_real_bound
#print axioms gaussian_optimized_exp_error
#print axioms gaussian_optimized_output_error
#print axioms general_floor_optimized_finite_residual
-- G176: complete literal frozen contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let P := gaussianOptimizedPrecisions k s v
  let third := generalFloorOptimizedHalfRun d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianShortShiftReencode input P.first)
  ∀ j : Fin (2 ^ k), GaussianScalarBits third.values[j.val] (P.half + k + (s + 2).size + 2) := gaussian_optimized_half_bits

#print axioms gaussian_optimized_half_bits
-- G177: complete literal frozen contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let P := gaussianOptimizedPrecisions k s v
  let run := generalFloorOptimizedCountedRun d k s v input
  run.output = generalFloorOptimizedOutput d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianDirectTwiddles P.last k) (gaussianShortShiftReencode input P.first) ∧
  run.splitTerms = (∑ j : Fin (2 ^ k),
    (run.splitRuns[j.val].realTerms + run.splitRuns[j.val].phaseTerms + run.splitRuns[j.val].piTerms)) ∧
  run.splitTerms ≤ 512 * (2 ^ k) * (k + s + v + 16) := gaussian_optimized_counted_terms

#print axioms gaussian_optimized_counted_terms
-- G178: complete literal frozen contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  GaussianOptimizedSplitWorkBounded d k s v input (8192 * (128 * (k + s + v + 16)) ^ 3) := gaussian_optimized_split_work

#print axioms gaussian_optimized_split_work
-- G179: complete literal frozen contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  128 * (k + s + v + 16) < 2 ^ k * (s + 1) →
  (generalFloorOptimizedCountedRun d k s v input).splitTerms <
    (generalFloorShortJoinedRun d k s v input).kernel.expTerms := gaussian_optimized_terms_strict_improvement

example : 128 * (29 + 5 + 9 + 16) < 2 ^ 29 * (5 + 1) := by decide

-- Same raw non-real saturated input, with all three new loop families charged.
example : (generalFloorOptimizedCountedRun 1 29 5 9 saturated).splitTerms <
    (generalFloorShortJoinedRun 1 29 5 9 saturated).kernel.expTerms :=
  gaussian_optimized_terms_strict_improvement 1 29 5 9 saturated (by decide)
    saturated_circle (by decide)

#print axioms gaussian_optimized_terms_strict_improvement
-- G180: complete literal frozen resource contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  let P := gaussianOptimizedPrecisions k s v
  let r := generalFloorOptimizedResourceRun d k s v input
  r.output = generalFloorOptimizedOutput d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianDirectTwiddles P.last k) (gaussianShortShiftReencode input P.first) := gaussian_optimized_resource_output_eq
#print axioms gaussian_optimized_resource_output_eq

-- G181: complete literal frozen resource contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  GaussianOptimizedFourFFTWorkBounded d k s v input (256 * (k + s + v + 16)) := gaussian_optimized_four_fft_work
#print axioms gaussian_optimized_four_fft_work

-- G182: complete literal frozen resource contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let P := gaussianOptimizedPrecisions k s v
  let r := generalFloorOptimizedResourceRun d k s v input
  ∀ j : Fin (2 ^ k),
    let u := (gaussianIntegerDefect P.first s r.first.values[j.val]).toNat
    0 < u ∧ u.size ≤ 128 * (k + s + v + 16) ∧
    r.logs[j.val].terms ≤ 512 * (k + s + v + 16) ∧
    GaussianLogWorkBounded (2 * P.first + s) u P.log
      (65536 * (128 * (k + s + v + 16)) ^ 2) := gaussian_optimized_log_work
#print axioms gaussian_optimized_log_work

-- A true saturated non-real input consumes the same output and the
-- four FFT data bound on the internally sufficient grid, not a tiny grid.
example (t : ℕ) :
    let s := t + 5
    let k := gaussianSqrtGrid 1 s
    let v := s + (1 + 1 : ℕ).size + 2
    let r := generalFloorOptimizedResourceRun 1 k s v saturated
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode saturated))
        (generalFloorInput (gaussianDyadicDecode r.output)) z ≤ 1 / (2 : ℝ) ^ t) ∧
    GaussianOptimizedFourFFTWorkBounded 1 k s v saturated (256 * (k + s + v + 16)) := by
  dsimp only
  constructor
  · rw [gaussian_optimized_resource_output_eq]
    exact fun z hz => ((general_floor_optimized_finite_residual 1 t saturated
      (by decide) saturated_circle).2.1 z hz).1
  · apply gaussian_optimized_four_fft_work
    · have h := (gaussian_sqrt_grid_sufficient 1 (t + 5) (by decide) (by omega)).2.1
      omega
    · exact saturated_circle

-- G183: complete literal frozen contract.
example : ∀ (k s v : ℕ),
  let P := gaussianOptimizedPrecisions k s v
  ∀ b ∈ [P.first, P.log, P.half, P.last],
    GaussianDirectTableWorkBounded b k (512 * (128 * (k + s + v + 16)) ^ 2) := gaussian_optimized_tables_work
#print axioms gaussian_optimized_tables_work

-- G184: complete literal frozen contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  GaussianOptimizedNumericalWorkBounded d k s v input (65536 * (128 * (k + s + v + 16)) ^ 3) ∧
  GaussianSourceWorkBounded input (gaussianOptimizedPrecisions k s v).first := gaussian_optimized_numerical_work
#print axioms gaussian_optimized_numerical_work

-- G185: complete literal frozen contract.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
  let A := k + s + v + 16
  let r := generalFloorOptimizedResourceRun d k s v input
  r.coreArithmetic.multiplications ≤ 16384 * (2 ^ k) * A ∧
  r.coreArithmetic.additions ≤ 8192 * (2 ^ k) * A ∧
  r.coreArithmetic.divisions ≤ 128 * (2 ^ k) * A ∧
  r.phaseRemainders = 2 ^ k := gaussian_optimized_resource_core_bound
#print axioms gaussian_optimized_resource_core_bound

-- G186: complete literal frozen contract.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let r := generalFloorOptimizedArrayResourceRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode r.output)
  gaussianArrayMaterialize r.output = gaussianArrayFiniteOutput d t input ∧
  q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  GaussianOptimizedNumericalWorkBounded d k s v (gaussianArrayInput input)
    (65536 * (128 * A) ^ 3) ∧
  GaussianSourceWorkBounded (gaussianArrayInput input) (gaussianOptimizedPrecisions k s v).first ∧
  r.coreArithmetic.multiplications ≤ 16384 * (2 ^ k) * A ∧
  r.coreArithmetic.additions ≤ 8192 * (2 ^ k) * A ∧
  r.coreArithmetic.divisions ≤ 128 * (2 ^ k) * A ∧
  r.phaseRemainders = 2 ^ k := gaussian_optimized_array_resource_certificate
#print axioms gaussian_optimized_array_resource_certificate

-- The same saturated, non-real original input uses the internally sufficient
-- grid, an explicit array, the original Gram bound and this run's counts.
private def saturatedArray : GaussianDyadicArray 1 := gaussianArrayMaterialize saturated
private theorem saturated_array_circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturatedArray))).eval z‖ ≤ 1 := by
  rw [show gaussianArrayInput saturatedArray = saturated from gaussian_array_input_materialize 1 saturated]
  exact saturated_circle z hz
example (t : ℕ) :
    let k := gaussianSqrtGrid 1 (t + 5)
    let A := k + (t + 5) + ((t + 5) + (1 + 1 : ℕ).size + 2) + 16
    let r := generalFloorOptimizedArrayResourceRun 1 t saturatedArray
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturatedArray)))
        (generalFloorInput (gaussianDyadicDecode r.output)) z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturatedArray)))
        (generalFloorInput (gaussianDyadicDecode r.output)) z)ᴴ *
        circleCompletion (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturatedArray)))
          (generalFloorInput (gaussianDyadicDecode r.output)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    r.coreArithmetic.multiplications ≤ 16384 * (2 ^ k) * A ∧
    r.phaseRemainders = 2 ^ k ∧ gaussianArrayMaterialize r.output = gaussianArrayFiniteOutput 1 t saturatedArray := by
  have h := gaussian_optimized_array_resource_certificate 1 t saturatedArray (by decide) saturated_array_circle
  rcases h with ⟨hout, _hdegree, hcircle, _hwork, _hsource, hmul, _hadd, _hdiv, hrem⟩
  exact ⟨hcircle, hmul, hrem, hout⟩

end Qatlib.Tests.QSPOptimizedFloorRegression
