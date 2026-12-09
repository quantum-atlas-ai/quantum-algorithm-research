import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralDegreeBound
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralInputAccuracy
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicResources
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Complete frozen endpoint types and consumers outside the old convex-input
family. No unknown factor, root or accuracy certificate is supplied.
-/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPGeneralFloorRegression
open Polynomial Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

-- G39: preserve every parameter and hypothesis of the preregistered endpoint.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ),
    0 < d → 0 < ε → ε < 1 →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    let M := generalFloorScale p
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε *
        (1 + Real.log (((d + 1 : ℕ) : ℝ) * M / ε)) ∧
      (generalFloorOutput p (ε / 8) k).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z ≤ ε ∧
        ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z)ᴴ *
          circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z - 1‖ ≤ ε) :=
  general_zero_margin_floor_fft_residual

-- G40 includes the final N-wide scale and excludes separate real/bit costs.
example :
  ∀ (d k : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ),
    (generalFloorRun p η k).multiplications = 4 * (k * 2 ^ k / 2) + 3 * 2 ^ k + 1 ∧
    (generalFloorRun p η k).additions = 4 * k * 2 ^ k ∧
    (generalFloorRun p η k).logarithms = 2 ^ k ∧
    (generalFloorRun p η k).exponentials = 2 ^ k ∧
    (generalFloorOutput p η k).natDegree ≤ d := general_floor_run_cost

-- G41: the same output also has an unconditional degree/tolerance sample majorant.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ),
    0 < d → 0 < ε → ε < 1 →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 1048576 * (d : ℝ) * (d + 1 : ℕ) / Real.sqrt ε *
        (1 + Real.log (((d + 1 : ℕ) : ℝ) / ε)) ∧
      (generalFloorOutput p (ε / 8) k).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z ≤ ε ∧
        ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z)ᴴ *
          circleCompletion (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z - 1‖ ≤ ε) :=
  general_zero_margin_floor_fft_degree_bound

private def complexInput : Fin 3 → ℂ :=
  ![(Real.sqrt 5 : ℂ)⁻¹, Complex.I * (Real.sqrt 5 : ℂ)⁻¹, (Real.sqrt 5 : ℂ)⁻¹]

private theorem complex_input_eval (z : ℂ) :
    (generalFloorInput complexInput).eval z =
      ((Real.sqrt 5 : ℝ)⁻¹ : ℂ) * (1 + Complex.I * z + z ^ 2) := by
  simp [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    complexInput, Fin.sum_univ_succ]
  ring

private theorem complex_input_norm_sq (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput complexInput).eval z‖ ^ 2 = (4 * z.re ^ 2 + 1) / 5 := by
  have hconj : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hpair : z + star z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have hfactor : 1 + Complex.I * z + z ^ 2 = z * (((2 * z.re : ℝ) : ℂ) + Complex.I) := by
    rw [← hpair]
    linear_combination -hconj
  have hcoords : ‖(((2 * z.re : ℝ) : ℂ) + Complex.I)‖ ^ 2 = 4 * z.re ^ 2 + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hs : (Real.sqrt (5 : ℝ)) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hscale : ‖((Real.sqrt 5 : ℝ)⁻¹ : ℂ)‖ ^ 2 = 1 / 5 := by
    rw [norm_inv, inv_pow, Complex.norm_real, Real.norm_of_nonneg hspos.le, hs]
    norm_num
  rw [complex_input_eval, hfactor, norm_mul, norm_mul, mul_pow, mul_pow, hz, one_pow,
    hscale, hcoords]
  ring

private theorem complex_input_circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput complexInput).eval z‖ ≤ 1 := by
  have he := complex_input_norm_sq z hz
  have habs : |z.re| ≤ 1 := by simpa only [hz] using Complex.abs_re_le_norm z
  have hsq : z.re ^ 2 ≤ 1 := by nlinarith [abs_le.mp habs]
  nlinarith [norm_nonneg ((generalFloorInput complexInput).eval z)]

-- The example has imaginary coefficients and two saturation points, ±1.
-- It cannot satisfy the old accepted positive-real convex coefficient model.
example : (complexInput 1).im ≠ 0 := by
  have hspos : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  change (Complex.I * (Real.sqrt 5 : ℂ)⁻¹).im ≠ 0
  rw [← Complex.ofReal_inv]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
  exact inv_ne_zero hspos.ne'

example : ‖(generalFloorInput complexInput).eval 1‖ = 1 ∧
    ‖(generalFloorInput complexInput).eval (-1)‖ = 1 := by
  constructor
  · have he := complex_input_norm_sq 1 (by simp)
    norm_num at he
    rcases he with he | he
    · exact he
    · linarith [norm_nonneg ((generalFloorInput complexInput).eval 1)]
  · have he := complex_input_norm_sq (-1) (by simp)
    norm_num at he
    rcases he with he | he
    · exact he
    · linarith [norm_nonneg ((generalFloorInput complexInput).eval (-1))]

example : ∃ k : ℕ, 2 * 2 < 2 ^ k ∧
    (generalFloorOutput complexInput (1 / 800) k).natDegree ≤ 2 ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput complexInput) (generalFloorOutput complexInput (1 / 800) k) z ≤ 1 / 100 ∧
      ‖(circleCompletion (generalFloorInput complexInput) (generalFloorOutput complexInput (1 / 800) k) z)ᴴ *
        circleCompletion (generalFloorInput complexInput) (generalFloorOutput complexInput (1 / 800) k) z - 1‖ ≤ 1 / 100 := by
  obtain ⟨k, _, hfit, _, hd, herr⟩ := general_zero_margin_floor_fft_residual 2 complexInput (1 / 100)
    (by norm_num) (by norm_num) (by norm_num) complex_input_circle
  norm_num at hd herr
  exact ⟨k, hfit, hd, herr⟩

-- G42: the grid precedes every possible true input.
example :
  ∀ (d : ℕ) (q : Fin (d + 1) → ℂ) (ε : ℝ),
    0 < d → 0 < ε → ε < 1 →
    let M := generalFloorScale q
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε *
        (1 + Real.log (((d + 1 : ℕ) : ℝ) * M / ε)) ∧
      (generalFloorOutput q (ε / 4) k).natDegree ≤ d ∧
      (∀ p : Fin (d + 1) → ℂ,
        (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
        (∑ i, ‖p i - q i‖) ≤ ε / 64 →
        ∀ z : ℂ, ‖z‖ = 1 →
          circleResidual (generalFloorInput p) (generalFloorOutput q (ε / 4) k) z ≤ ε ∧
          ‖(circleCompletion (generalFloorInput p) (generalFloorOutput q (ε / 4) k) z)ᴴ *
            circleCompletion (generalFloorInput p) (generalFloorOutput q (ε / 4) k) z - 1‖ ≤ ε) := general_floor_fft_input_robust

private def trueSaturatedInput : Fin 2 → ℂ := ![1, 0]
private def roundedSaturatedInput : Fin 2 → ℂ := ![((1 + 1 / 12800 : ℝ) : ℂ), 0]

private theorem true_saturated_circle (z : ℂ) (_hz : ‖z‖ = 1) :
    ‖(generalFloorInput trueSaturatedInput).eval z‖ ≤ 1 := by
  simp [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    trueSaturatedInput, Fin.sum_univ_succ]

private theorem rounded_saturated_distance :
    (∑ i, ‖trueSaturatedInput i - roundedSaturatedInput i‖) ≤ (1 / 100 : ℝ) / 64 := by
  norm_num [trueSaturatedInput, roundedSaturatedInput, Fin.sum_univ_succ,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

-- Outward rounding violates the input promise of G39 for q.
example (z : ℂ) : 1 < ‖(generalFloorInput roundedSaturatedInput).eval z‖ := by
  norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    roundedSaturatedInput, Fin.sum_univ_succ, Complex.norm_real, Real.norm_eq_abs]

-- Nevertheless the actual producer reading q controls the true saturated p.
example : ∃ k : ℕ, 2 < 2 ^ k ∧
    (generalFloorOutput roundedSaturatedInput (1 / 400) k).natDegree ≤ 1 ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput trueSaturatedInput)
        (generalFloorOutput roundedSaturatedInput (1 / 400) k) z ≤ 1 / 100 ∧
      ‖(circleCompletion (generalFloorInput trueSaturatedInput)
        (generalFloorOutput roundedSaturatedInput (1 / 400) k) z)ᴴ *
        circleCompletion (generalFloorInput trueSaturatedInput)
          (generalFloorOutput roundedSaturatedInput (1 / 400) k) z - 1‖ ≤ 1 / 100 := by
  obtain ⟨k, _, hfit, _, hout, herr⟩ := general_floor_fft_input_robust 1 roundedSaturatedInput
    (1 / 100) (by norm_num) (by norm_num) (by norm_num)
  have htrue := herr trueSaturatedInput true_saturated_circle rounded_saturated_distance
  norm_num at hout htrue hfit
  exact ⟨k, hfit, hout, htrue⟩

-- G43: bind the literal rounding, exponent and numerator magnitude bounds.
example :
  ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ),
    0 < ε → ε < 1 →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    let a := gaussianDyadicRound p (gaussianDyadicPrecision d ε)
    (a.precision : ℝ) ≤ 1 + Real.log (128 * ((d + 1 : ℕ) : ℝ) / ε) / Real.log 2 ∧
    (∑ i, ‖p i - gaussianDyadicDecode a i‖) ≤ ε / 64 ∧
    (∀ i : Fin (d + 1), (a.realNumerator i).natAbs ≤ 2 ^ a.precision ∧
      (a.imagNumerator i).natAbs ≤ 2 ^ a.precision) := gaussian_dyadic_input_precision

private def finiteBinaryInput : GaussianDyadicInput 1 :=
  ⟨14, ![16385, 0], ![0, 0]⟩

private theorem finite_binary_decode (i : Fin 2) :
    gaussianDyadicDecode finiteBinaryInput i = ![((16385 / 16384 : ℝ) : ℂ), 0] i := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [gaussianDyadicDecode, finiteBinaryInput]

private theorem finite_binary_distance :
    (∑ i, ‖trueSaturatedInput i - gaussianDyadicDecode finiteBinaryInput i‖) ≤
      (1 / 100 : ℝ) / 64 := by
  simp_rw [finite_binary_decode]
  norm_num [trueSaturatedInput, Fin.sum_univ_succ,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

-- This is a concrete finite integer encoding, again outside G39's promise.
example (z : ℂ) : 1 < ‖(generalFloorInput (gaussianDyadicDecode finiteBinaryInput)).eval z‖ := by
  simp only [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval]
  simp_rw [finite_binary_decode]
  norm_num [Fin.sum_univ_succ, Complex.norm_real, Real.norm_eq_abs]

example : ∃ k : ℕ, 2 < 2 ^ k ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput trueSaturatedInput)
        (generalFloorOutput (gaussianDyadicDecode finiteBinaryInput) (1 / 400) k) z ≤ 1 / 100 ∧
      ‖(circleCompletion (generalFloorInput trueSaturatedInput)
        (generalFloorOutput (gaussianDyadicDecode finiteBinaryInput) (1 / 400) k) z)ᴴ *
        circleCompletion (generalFloorInput trueSaturatedInput)
          (generalFloorOutput (gaussianDyadicDecode finiteBinaryInput) (1 / 400) k) z - 1‖ ≤ 1 / 100 := by
  obtain ⟨k, _, hfit, _, _, herr⟩ := general_floor_fft_input_robust 1
    (gaussianDyadicDecode finiteBinaryInput) (1 / 100) (by norm_num) (by norm_num) (by norm_num)
  have htrue := herr trueSaturatedInput true_saturated_circle finite_binary_distance
  norm_num at htrue hfit
  exact ⟨k, hfit, htrue⟩

-- Any bounded true input has a finite encoding that meets the same producer's
-- input promise. This is existence/accuracy, not an exact-real acquisition algorithm.
example (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ)
    (hd : 0 < d) (hε : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    let a := gaussianDyadicRound p (gaussianDyadicPrecision d ε)
    ∃ k : ℕ, 2 * d < 2 ^ k ∧
      (generalFloorOutput (gaussianDyadicDecode a) (ε / 4) k).natDegree ≤ d ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p)
          (generalFloorOutput (gaussianDyadicDecode a) (ε / 4) k) z ≤ ε ∧
        ‖(circleCompletion (generalFloorInput p)
          (generalFloorOutput (gaussianDyadicDecode a) (ε / 4) k) z)ᴴ *
          circleCompletion (generalFloorInput p)
            (generalFloorOutput (gaussianDyadicDecode a) (ε / 4) k) z - 1‖ ≤ ε := by
  let a := gaussianDyadicRound p (gaussianDyadicPrecision d ε)
  have hdata := (gaussian_dyadic_input_precision d p ε hε hε1 hP).2.1
  obtain ⟨k, _, hfit, _, hout, herr⟩ := general_floor_fft_input_robust d
    (gaussianDyadicDecode a) ε hd hε hε1
  exact ⟨k, hfit, hout, herr p hP hdata⟩

-- G44: bind the complete preregistered type, including the sample bound,
-- the same rounded output, finite numerator sizes and the quantifier order.
example :
  ∀ (d : ℕ) (q : Fin (d + 1) → ℂ) (ε : ℝ),
    0 < d → 0 < ε → ε < 1 →
    let M := generalFloorScale q
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt (ε / 2) *
        (1 + Real.log (((d + 1 : ℕ) : ℝ) * M / (ε / 2))) ∧
      let a := generalFloorDyadicOutput q ε k
      (a.precision : ℝ) ≤ 1 + Real.log (128 * ((d + 1 : ℕ) : ℝ) / ε) / Real.log 2 ∧
      (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
      (∑ i : Fin (d + 1), ‖(generalFloorOutput q (ε / 8) k).coeff i.val -
        gaussianDyadicDecode a i‖) ≤ ε / 64 ∧
      (∀ p : Fin (d + 1) → ℂ,
        (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
        (∑ i, ‖p i - q i‖) ≤ ε / 128 →
        (∀ i : Fin (d + 1), (a.realNumerator i).natAbs ≤ 2 ^ (a.precision + 1) ∧
          (a.imagNumerator i).natAbs ≤ 2 ^ (a.precision + 1)) ∧
        (∀ z : ℂ, ‖z‖ = 1 →
          circleResidual (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode a)) z ≤ ε ∧
          ‖(circleCompletion (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
            circleCompletion (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ ε)) :=
  general_floor_fft_dyadic_output

-- The existing outward-rounded integer input meets the stricter G44 budget.
private theorem finite_binary_output_distance :
    (∑ i, ‖trueSaturatedInput i - gaussianDyadicDecode finiteBinaryInput i‖) ≤
      (1 / 100 : ℝ) / 128 := by
  simp_rw [finite_binary_decode]
  norm_num [trueSaturatedInput, Fin.sum_univ_succ,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

-- Finite integers in and finite integers out, including the actual rounded
-- FFT output's size bound. The true input saturates the whole unit circle.
example : ∃ k : ℕ, 2 < 2 ^ k ∧
    let a := generalFloorDyadicOutput (gaussianDyadicDecode finiteBinaryInput) (1 / 100) k
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ 1 ∧
    (∀ i : Fin 2, (a.realNumerator i).natAbs ≤ 2 ^ (a.precision + 1) ∧
      (a.imagNumerator i).natAbs ≤ 2 ^ (a.precision + 1)) ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput trueSaturatedInput)
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / 100 ∧
      ‖(circleCompletion (generalFloorInput trueSaturatedInput)
        (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
        circleCompletion (generalFloorInput trueSaturatedInput)
          (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / 100 := by
  obtain ⟨k, _, hfit, _, _, hdegree, _, htrue⟩ := general_floor_fft_dyadic_output 1
    (gaussianDyadicDecode finiteBinaryInput) (1 / 100) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨k, hfit, hdegree, htrue trueSaturatedInput true_saturated_circle
    finite_binary_output_distance⟩

-- The input precision must use ε/2, not ε, to supply G44's ε/128 budget.
-- This consumer composes the actual specified rounding at both ends.
private theorem finite_input_output_consumer
    (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ)
    (hd : 0 < d) (hε : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    let input := gaussianDyadicRound p (gaussianDyadicPrecision d (ε / 2))
    ∃ k : ℕ, 2 * d < 2 ^ k ∧
      let output := generalFloorDyadicOutput (gaussianDyadicDecode input) ε k
      (generalFloorInput (gaussianDyadicDecode output)).natDegree ≤ d ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode output)) z ≤ ε ∧
        ‖(circleCompletion (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode output)) z)ᴴ *
          circleCompletion (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode output)) z - 1‖ ≤ ε := by
  let input := gaussianDyadicRound p (gaussianDyadicPrecision d (ε / 2))
  have hinput := gaussian_dyadic_input_precision d p (ε / 2) (by positivity) (by linarith) hP
  have hdist : (∑ i, ‖p i - gaussianDyadicDecode input i‖) ≤ ε / 128 := by
    convert hinput.2.1 using 1; ring
  obtain ⟨k, _, hfit, _, _, hdegree, _, herr⟩ := general_floor_fft_dyadic_output d
    (gaussianDyadicDecode input) ε hd hε hε1
  exact ⟨k, hfit, hdegree, (herr p hP hdist).2⟩

-- Non-real input with saturation at ±1, now with both finite representations.
example :
    let input := gaussianDyadicRound complexInput (gaussianDyadicPrecision 2 (1 / 200))
    ∃ k : ℕ, 4 < 2 ^ k ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput complexInput)
          (generalFloorInput (gaussianDyadicDecode
            (generalFloorDyadicOutput (gaussianDyadicDecode input) (1 / 100) k))) z ≤ 1 / 100 := by
  obtain ⟨k, hfit, _, herr⟩ := finite_input_output_consumer 2 complexInput (1 / 100)
    (by norm_num) (by norm_num) (by norm_num) complex_input_circle
  refine ⟨k, hfit, ?_⟩
  intro z hz
  simpa only [show (1 / 100 : ℝ) / 2 = 1 / 200 by norm_num] using (herr z hz).1

-- Downward rounding of a negative noninteger must not truncate toward zero.
example :
    let a := gaussianDyadicRound (![⟨-(1 / 3), 1 / 3⟩] : Fin 1 → ℂ) 1
    a.realNumerator 0 = -1 ∧ a.imagNumerator 0 = 0 := by
  norm_num [gaussianDyadicRound]

-- The reconstruction bridge also retains the zero-polynomial/degree-zero case.
example : generalFloorInput (fun i : Fin 1 => (0 : Polynomial ℂ).coeff i.val) = 0 :=
  general_floor_input_of_coefficients 0 0 (by simp)

-- G45: every assumption is local to the input or supplied twiddle table.
example :
  ∀ (b k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) (f : Fin (2 ^ k) → ℂ) (B E : ℝ),
    1 ≤ b → 0 ≤ B → 0 ≤ E →
    (∀ j, ‖f j‖ ≤ B) →
    (∀ j, ‖gaussianScalarDecode b (x j) - f j‖ ≤ E) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode b (t level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ b) →
    ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode b (gaussianDyadicFFT b k t x).values[j.val] -
        (radixTwoFourier k f).1 j‖ ≤
        (3 : ℝ) ^ k * (E + (k : ℝ) * (B + 1) * (2 / (2 : ℝ) ^ b)) :=
  gaussian_dyadic_fft_error

-- G46 counts the same materialized integer execution.
example :
  ∀ (b k : ℕ) (t : GaussianTwiddleTable k) (x : Fin (2 ^ k) → GaussianDyadicScalar),
    (gaussianDyadicFFT b k t x).products = k * 2 ^ k / 2 ∧
    (gaussianDyadicFFT b k t x).additions = k * 2 ^ k := gaussian_dyadic_fft_cost

-- Kernel-checked integer fixtures: no native_decide or assumed real oracle.
example : gaussianScalarMul 1 (-1, 0) (1, 0) = (-1, 0) := by decide
example : gaussianScalarMul 3 (5, -6) (5, -6) = (-2, -8) := by decide

-- Downward rounding does not commute with conjugation. The positive FFT
-- therefore conjugates the actual run, rather than rewriting rounded products.
example : gaussianScalarConj (gaussianScalarMul 1 (1, 1) (1, 0)) ≠
    gaussianScalarMul 1 (gaussianScalarConj (1, 1)) (gaussianScalarConj (1, 0)) := by decide

private def integerTwiddlesTwo (b : ℕ) : GaussianTwiddleTable 2 :=
  fun level j => if level.val = 1 ∧ j.val = 1 then (0, -(2 : ℤ) ^ b)
    else ((2 : ℤ) ^ b, 0)

example : (gaussianDyadicFFT 3 0 (fun l => Fin.elim0 l) (fun _ => (-3, 5))).values.toList =
    [(-3, 5)] := by decide

example : (gaussianDyadicFFT 3 1 (fun _ _ => (8, 0)) ![(8, 0), (0, 8)]).values.toList =
    [(8, 8), (8, -8)] := by decide

-- A nonzero-frequency impulse distinguishes transform signs and output order.
example : (gaussianDyadicFFT 3 2 (integerTwiddlesTwo 3)
    ![(0, 0), (8, 0), (0, 0), (0, 0)]).values.toList =
      [(8, 0), (0, -8), (-8, 0), (0, 8)] := by decide

example : (gaussianDyadicPositiveFFT 3 2 (integerTwiddlesTwo 3)
    ![(0, 0), (8, 0), (0, 0), (0, 0)]).values.toList =
      [(8, 0), (0, 8), (-8, 0), (0, -8)] := by
  simp only [gaussianDyadicPositiveFFT, Vector.toList_map]
  decide

example :
    let run := gaussianDyadicFFT 3 2 (integerTwiddlesTwo 3) (fun _ => (8, 0))
    run.values.toList = [(32, 0), (0, 0), (0, 0), (0, 0)] ∧
      run.products = 4 ∧ run.additions = 8 := by decide

-- Coarse rounded samples can destroy positivity: the precision hypothesis is
-- essential, and this fixture is not asserted to meet G48's chosen precision.
example : gaussianIntegerDefect 3 4 (-6, -6) = -64 := by decide

-- G47 binds the full integer selector and all three transform conventions.
example :
  ∀ (k B s : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) (f : Fin (2 ^ k) → ℂ),
    let b := gaussianFFTPrecision k B s
    (∀ j, ‖f j‖ ≤ (B : ℝ)) →
    (∀ j, ‖gaussianScalarDecode b (x j) - f j‖ ≤ 2 / (2 : ℝ) ^ b) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode b (t level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ b) →
    ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode b (gaussianDyadicFFT b k t x).values[j.val] -
        (radixTwoFourier k f).1 j‖ ≤ 1 / (2 : ℝ) ^ s ∧
      ‖gaussianScalarDecode b (gaussianDyadicPositiveFFT b k t x).values[j.val] -
        (radixTwoPositiveFourier k f).1 j‖ ≤ 1 / (2 : ℝ) ^ s ∧
      ‖gaussianScalarDecode (b + k) (gaussianDyadicFFT b k t x).values[j.val] -
        (radixTwoNormalisedFourier k f).1 j‖ ≤ 1 / (2 : ℝ) ^ (s + k) :=
  gaussian_dyadic_fft_precision

-- G48 derives the first-FFT sample accuracy and integer defect positivity
-- from original coefficient/twiddle promises, not an output-error premise.
example :
  ∀ (d k s : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ),
    d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    let b := gaussianFFTPrecision k 1 (s + 4)
    (∀ i, ‖gaussianScalarDecode b (x i) - p i‖ ≤ 2 / (2 : ℝ) ^ b) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode b (t level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ b) →
    let run := generalFloorIntegerSamples d k b t x
    ∀ j : Fin (2 ^ k),
      let z := (Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val
      let v := gaussianIntegerDefect b s run.values[j.val]
      ‖gaussianScalarDecode b run.values[j.val] - (generalFloorInput p).eval z‖ ≤
        1 / (2 : ℝ) ^ (s + 4) ∧
      0 < v ∧
      (1 / (2 : ℝ) ^ s) / 2 ≤ (v : ℝ) / (2 : ℝ) ^ (2 * b + s) ∧
      |(v : ℝ) / (2 : ℝ) ^ (2 * b + s) -
        (1 + 1 / (2 : ℝ) ^ s - ‖(generalFloorInput p).eval z‖ ^ 2)| ≤
          (1 / (2 : ℝ) ^ s) / 2 := general_floor_integer_samples_positive

-- A compatible finite table and data exist for the non-real ±1-saturated
-- input. Their mathematical specification is not a table-generation oracle.
example :
    let b := gaussianFFTPrecision 2 1 (7 + 4)
    let t := gaussianRoundedTwiddles b 2
    let x := fun i => gaussianScalarRound b (complexInput i)
    let run := generalFloorIntegerSamples 2 2 b t x
    ∀ j : Fin 4, 0 < gaussianIntegerDefect b 7 run.values[j.val] := by
  intro b t x run j
  have h := general_floor_integer_samples_positive 2 2 7 t x complexInput
    (by norm_num) complex_input_circle
    (fun i => gaussian_scalar_round_error b (complexInput i))
    (gaussian_rounded_twiddles_error b 2) j
  exact h.2.1

private def literalOutwardInput : Fin 2 → GaussianDyadicScalar := ![(524289, 0), (0, 0)]
private def literalTwiddlesOne : GaussianTwiddleTable 1 := fun _ _ => (524288, 0)

example : gaussianFFTPrecision 1 1 (7 + 4) = 19 := by decide

private theorem literal_outward_input_error (i : Fin 2) :
    ‖gaussianScalarDecode 19 (literalOutwardInput i) - trueSaturatedInput i‖ ≤
      2 / (2 : ℝ) ^ 19 := by
  fin_cases i <;>
    norm_num [literalOutwardInput, trueSaturatedInput, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem literal_twiddle_error (level : Fin 1) (j : Fin (2 ^ level.val)) :
    ‖gaussianScalarDecode 19 (literalTwiddlesOne level j) -
      gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ) ^ 19 := by
  fin_cases level
  fin_cases j
  norm_num [literalTwiddlesOne, gaussianExactTwiddle]

-- This theorem consumes only literal finite input/table data at runtime.
-- The benchmark p is exactly saturated; the supplied q is rounded outward.
example :
    let run := generalFloorIntegerSamples 1 1 19 literalTwiddlesOne literalOutwardInput
    ∀ j : Fin 2,
      0 < gaussianIntegerDefect 19 7 run.values[j.val] ∧
      (1 / 128 : ℝ) / 2 ≤
        (gaussianIntegerDefect 19 7 run.values[j.val] : ℝ) / (2 : ℝ) ^ 45 := by
  intro run j
  have h := general_floor_integer_samples_positive 1 1 7 literalTwiddlesOne
    literalOutwardInput trueSaturatedInput (by norm_num) true_saturated_circle
    (by simpa only [show gaussianFFTPrecision 1 1 (7 + 4) = 19 by decide] using literal_outward_input_error)
    (by simpa only [show gaussianFFTPrecision 1 1 (7 + 4) = 19 by decide] using literal_twiddle_error) j
  refine ⟨h.2.1, ?_⟩
  simpa only [show gaussianFFTPrecision 1 1 (7 + 4) = 19 by decide,
    show (2 : ℝ) ^ 7 = 128 by norm_num] using h.2.2.1

-- A normalized output is decoded at b+k, not at the unchanged b.
example : gaussianScalarDecode (3 + 2) (32, 0) = 1 := by
  apply Complex.ext <;> norm_num [gaussianScalarDecode]

-- k=0, d=0 and zero original input remain legal in the actual first stage.
example :
    let b := gaussianFFTPrecision 0 1 (0 + 4)
    let run := generalFloorIntegerSamples 0 0 b (fun l => Fin.elim0 l) (fun _ => (0, 0))
    0 < gaussianIntegerDefect b 0 run.values[0] := by
  simp only [generalFloorIntegerSamples, gaussianDyadicPositiveFFT, Vector.getElem_map]
  decide

-- G49: magnitude bit lengths of actual returned numerators, not only b.
example :
  ∀ (k B s : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) (f : Fin (2 ^ k) → ℂ),
    let b := gaussianFFTPrecision k B s
    (∀ j, ‖f j‖ ≤ (B : ℝ)) →
    (∀ j, ‖gaussianScalarDecode b (x j) - f j‖ ≤ 2 / (2 : ℝ) ^ b) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode b (t level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ b) →
    ∀ j : Fin (2 ^ k),
      let v := (gaussianDyadicFFT b k t x).values[j.val]
      v.1.natAbs.size ≤ b + k + (B + 1).size ∧
      v.2.natAbs.size ≤ b + k + (B + 1).size := gaussian_dyadic_fft_output_bits

example (j : Fin 2) :
    let v := (gaussianDyadicFFT 19 1 literalTwiddlesOne literalOutwardInput).values[j.val]
    v.1.natAbs.size ≤ 22 ∧ v.2.natAbs.size ≤ 22 := by
  have hf : ∀ i : Fin 2, ‖trueSaturatedInput i‖ ≤ (1 : ℝ) :=
    general_floor_input_coefficient_bound 1 trueSaturatedInput true_saturated_circle
  have h := gaussian_dyadic_fft_output_bits 1 1 11 literalTwiddlesOne literalOutwardInput
    trueSaturatedInput (by intro i; simpa only [Nat.cast_one] using hf i)
    (by intro i; change ‖gaussianScalarDecode 19 (literalOutwardInput i) - trueSaturatedInput i‖ ≤ _; exact literal_outward_input_error i)
    (by simpa only [show gaussianFFTPrecision 1 1 11 = 19 by decide] using literal_twiddle_error) j
  simpa only [show gaussianFFTPrecision 1 1 11 = 19 by decide,
    show 19 + 1 + (1 + 1 : ℕ).size = 22 by decide] using h

private def integerTwiddlesThree : GaussianTwiddleTable 3 := fun level j =>
  if level.val = 2 then
    if j.val = 0 then (8, 0) else if j.val = 1 then (5, -6)
      else if j.val = 2 then (0, -8) else (-6, -6)
  else if level.val = 1 ∧ j.val = 1 then (0, -8) else (8, 0)

-- Nontrivial rounded twiddle products inside an eight-point execution.
-- In particular (-11)/8=-2 and (-66)/8=-9, not truncation toward zero.
example :
    let run := gaussianDyadicFFT 3 3 integerTwiddlesThree
      (fun j => if j.val = 1 then (5, -6) else (0, 0))
    run.values.toList = [(5, -6), (-2, -8), (-6, -5), (-9, 0),
      (-5, 6), (2, 8), (6, 5), (9, 0)] ∧
      run.products = 12 ∧ run.additions = 24 := by decide

-- G50/G51 bind the actual rational loop and integer conversion.
example : ∀ (e v s : ℕ), 0 < v →
    |(gaussianLogApprox e v s : ℝ) - Real.log ((v : ℝ) / (2 : ℝ) ^ e)| ≤
      1 / (2 : ℝ) ^ s := gaussian_log_approx_error

example : ∀ (e v b : ℕ), 0 < v →
    ‖gaussianScalarDecode b (gaussianDyadicLog e v b) -
      ((Real.log ((v : ℝ) / (2 : ℝ) ^ e) : ℝ) : ℂ)‖ ≤ 2 / (2 : ℝ) ^ b :=
  gaussian_dyadic_log_error

-- Concrete arithmetic is proved by norm_num; no native_decide axiom is used.
example : gaussianLogSeriesRun (1 / 2) 3 = (1 / 8, 2 / 3) := by
  norm_num [gaussianLogSeriesRun]
example : gaussianLogApprox 3 8 4 = 0 := by
  norm_num [gaussianLogApprox, show (8 : ℕ).size = 4 by decide]
example : gaussianDyadicLog 0 2 8 = (177, 0) := by
  simp only [gaussianDyadicLog, gaussian_rational_round_eq_floor]
  norm_num [gaussianLogApprox, gaussianLogTerms, gaussianLogSeriesRun, show (2 : ℕ).size = 2 by decide,
    show (3 : ℕ).size = 2 by decide]
example : gaussianDyadicLog 1 1 8 = (-178, 0) := by
  simp only [gaussianDyadicLog, gaussian_rational_round_eq_floor]
  norm_num [gaussianLogApprox, gaussianLogTerms, gaussianLogSeriesRun, show (1 : ℕ).size = 1 by decide,
    show (3 : ℕ).size = 2 by decide]
example : gaussianRationalRound 3 (-1 / 3) = -3 := by
  rw [gaussian_rational_round_eq_floor]
  norm_num

-- Small positive values and zero target bits remain within the same contract.
example : |(gaussianLogApprox 1000 1 0 : ℝ) - Real.log (1 / (2 : ℝ) ^ 1000)| ≤ 1 := by
  simpa only [Nat.cast_one, pow_zero, div_one] using gaussian_log_approx_error 1000 1 0 (by decide)

-- The zero numerator is outside the positive logarithm domain, not silently certified.
example : ¬ 0 < (0 : ℕ) := by decide

-- G52: local input promises imply positivity and original-input log accuracy.
example :
  ∀ (d k s b : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ),
    d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    let a := gaussianFFTPrecision k 1 (s + b + 6)
    (∀ i, ‖gaussianScalarDecode a (x i) - p i‖ ≤ 2 / (2 : ℝ) ^ a) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode a (t level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ a) →
    ∀ j : Fin (2 ^ k),
      0 < gaussianIntegerDefect a s (generalFloorIntegerSamples d k a t x).values[j.val] ∧
      ‖gaussianScalarDecode b (generalFloorIntegerLogSamples d k s b t x)[j.val] -
        generalFloorLogReference k s p j‖ ≤ 2 / (2 : ℝ) ^ b :=
  general_floor_integer_log_samples_error

-- G53 includes both actual FFTs and the finite logarithm in between.
example :
  ∀ (d k s u : ℕ) (firstTable logTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ),
    d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    let b := gaussianFFTPrecision k (s + 1) u
    let a := gaussianFFTPrecision k 1 (s + b + 6)
    (∀ i, ‖gaussianScalarDecode a (x i) - p i‖ ≤ 2 / (2 : ℝ) ^ a) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode a (firstTable level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ a) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode b (logTable level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ b) →
    ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode (b + k) (generalFloorIntegerLogFFT d k s u firstTable logTable x).values[j.val] -
        (radixTwoNormalisedFourier k (generalFloorLogReference k s p)).1 j‖ ≤
          1 / (2 : ℝ) ^ (u + k) := general_floor_integer_log_fft_error

private def logInput : Fin 2 → GaussianDyadicScalar := ![((2 : ℤ)^35+1, 0), (0, 0)]
private def logFirstTable : GaussianTwiddleTable 1 := fun _ _ => ((2 : ℤ)^35, 0)
private def logSecondTable : GaussianTwiddleTable 1 := fun _ _ => ((2 : ℤ)^14, 0)

private theorem log_input_error (i : Fin 2) :
    ‖gaussianScalarDecode 35 (logInput i) - trueSaturatedInput i‖ ≤ 2 / (2 : ℝ)^35 := by
  fin_cases i <;> norm_num [logInput, trueSaturatedInput, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem one_level_twiddle_error (b : ℕ) (level : Fin 1) (j : Fin (2^level.val)) :
    ‖gaussianScalarDecode b ((2^b : ℤ), 0) - gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ)^b := by
  fin_cases level
  fin_cases j
  simp only [gaussian_scalar_decode_real, Int.cast_pow, Int.cast_ofNat,
    div_self (by positivity : (2 : ℝ)^b ≠ 0), gaussianExactTwiddle, pow_zero,
    Complex.ofReal_one, sub_self, norm_zero]
  positivity

-- Finite literal coefficients rounded outward from P=1, with two finite
-- twiddle tables. The conclusion is about the same executed second FFT.
example (j : Fin 2) :
    ‖gaussianScalarDecode 15 (generalFloorIntegerLogFFT 1 1 7 4
        logFirstTable logSecondTable logInput).values[j.val] -
      (radixTwoNormalisedFourier 1 (generalFloorLogReference 1 7 trueSaturatedInput)).1 j‖ ≤
        1 / 32 := by
  have h := general_floor_integer_log_fft_error 1 1 7 4 logFirstTable logSecondTable
    logInput trueSaturatedInput (by norm_num) true_saturated_circle
    (by simpa only [show gaussianFFTPrecision 1 1 (7 + gaussianFFTPrecision 1 (7 + 1) 4 + 6) = 35 by decide] using log_input_error)
    (by simpa only [show gaussianFFTPrecision 1 1 (7 + gaussianFFTPrecision 1 (7 + 1) 4 + 6) = 35 by decide, logFirstTable] using one_level_twiddle_error 35)
    (by simpa only [show gaussianFFTPrecision 1 (7 + 1) 4 = 14 by decide, logSecondTable] using one_level_twiddle_error 14) j
  simpa only [show gaussianFFTPrecision 1 (7+1) 4 = 14 by decide,
    show (2 : ℝ)^(4+1) = 32 by norm_num] using h

-- Non-real, two-saturation input: the same full chain accepts compatible
-- mathematical roundings, without pretending these generate runtime tables.
example (j : Fin 4) :
    let b := gaussianFFTPrecision 2 8 4
    let a := gaussianFFTPrecision 2 1 (7 + b + 6)
    let run := generalFloorIntegerLogFFT 2 2 7 4 (gaussianRoundedTwiddles a 2)
      (gaussianRoundedTwiddles b 2) (fun i => gaussianScalarRound a (complexInput i))
    ‖gaussianScalarDecode (b+2) run.values[j.val] -
      (radixTwoNormalisedFourier 2 (generalFloorLogReference 2 7 complexInput)).1 j‖ ≤ 1 / 64 := by
  intro b a run
  have h := general_floor_integer_log_fft_error 2 2 7 4 (gaussianRoundedTwiddles a 2)
    (gaussianRoundedTwiddles b 2) (fun i => gaussianScalarRound a (complexInput i))
    complexInput (by norm_num) complex_input_circle (fun i => gaussian_scalar_round_error a _)
    (gaussian_rounded_twiddles_error a 2) (gaussian_rounded_twiddles_error b 2) j
  simpa only [show (2 : ℝ)^(4+2) = 64 by norm_num] using h

-- The two-stage theorem retains d=k=0 and a zero polynomial (F=2 when s=0).
example (j : Fin 1) :
    let b := gaussianFFTPrecision 0 1 0
    let run := generalFloorIntegerLogFFT 0 0 0 0 (fun l => Fin.elim0 l)
      (fun l => Fin.elim0 l) (fun _ => (0, 0))
    ‖gaussianScalarDecode b run.values[j.val] -
      (radixTwoNormalisedFourier 0 (generalFloorLogReference 0 0 (fun _ : Fin 1 => 0))).1 j‖ ≤ 1 := by
  intro b run
  have hp : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (fun _ : Fin 1 => 0)).eval z‖ ≤ 1 := by
    intro z _
    simp [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval]
  have h := general_floor_integer_log_fft_error 0 0 0 0 (fun l => Fin.elim0 l)
    (fun l => Fin.elim0 l) (fun _ => (0, 0)) (fun _ : Fin 1 => 0) (by norm_num) hp
    (by intro i; simp only [gaussian_scalar_decode_real, Int.cast_zero, zero_div,
      Complex.ofReal_zero, sub_self, norm_zero]; positivity)
    (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) j
  simpa only [Nat.add_zero, pow_zero, div_one] using h

#print axioms gaussian_log_approx_error
#print axioms gaussian_dyadic_log_error
#print axioms general_floor_integer_log_samples_error
#print axioms general_floor_integer_log_fft_error

-- G54 binds the exact extra-bit projection, including DC and Nyquist.
example :
  ∀ (b k : ℕ) (v : Vector GaussianDyadicScalar (2 ^ k)) (j : Fin (2 ^ k)),
    gaussianScalarDecode (b + 1) (gaussianHalfBins k v)[j.val] =
      gaussianHalfReference k (fun i => gaussianScalarDecode b v[i.val]) j :=
  gaussian_half_bins_exact

-- G55 keeps every stage precision and all three local table promises.
example :
  ∀ (d k s u : ℕ) (firstTable logTable halfTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ),
    d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    let r := gaussianFFTPrecision k (s + 1) u
    let b := gaussianFFTPrecision k (s + 1) r
    let a := gaussianFFTPrecision k 1 (s + b + 6)
    let c := b + k + 1
    (∀ i, ‖gaussianScalarDecode a (x i) - p i‖ ≤ 2 / (2 : ℝ) ^ a) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode a (firstTable level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ a) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode b (logTable level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ b) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode c (halfTable level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ c) →
    ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode c (generalFloorIntegerHalfRun d k s u firstTable logTable halfTable x).values[j.val] -
        (sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j‖ ≤ 1 / (2 : ℝ) ^ u :=
  general_floor_integer_half_error

-- Odd negative DC is divided exactly, Nyquist is retained, and high bins vanish.
example : (gaussianHalfBins 2 #v[(3, -3), (5, 7), (-5, 3), (99, 99)]).toList =
    [(3, -3), (10, 14), (-10, 6), (0, 0)] := by decide
example : (gaussianHalfBins 0 #v[(-3, 5)]).toList = [(-3, 5)] := by decide

-- G56/G57: executable finite exp and its actual integer rounding.
example :
  ∀ (a B s : ℕ) (x : GaussianDyadicScalar),
    ‖gaussianScalarDecode a x‖ ≤ (B : ℝ) →
    ‖gaussianRatComplex (gaussianExpApprox a x B s) - Complex.exp (gaussianScalarDecode a x)‖ ≤
      1 / (2 : ℝ) ^ s := gaussian_exp_approx_error

example :
  ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    ‖gaussianScalarDecode a x‖ ≤ (B : ℝ) →
    ‖gaussianScalarDecode b (gaussianDyadicExp a x B b) - Complex.exp (gaussianScalarDecode a x)‖ ≤
      2 / (2 : ℝ) ^ b := gaussian_dyadic_exp_error

-- G58 compares executed exponentials to the original half-spectrum, not to
-- an approximate intermediate that was assumed accurate by the caller.
example :
  ∀ (d k s b : ℕ) (firstTable logTable halfTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ),
    d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    let H := 2 ^ k * (s + 1)
    let u := b + 2 * H + 4
    let r := gaussianFFTPrecision k (s + 1) u
    let q := gaussianFFTPrecision k (s + 1) r
    let a := gaussianFFTPrecision k 1 (s + q + 6)
    let c := q + k + 1
    (∀ i, ‖gaussianScalarDecode a (x i) - p i‖ ≤ 2 / (2 : ℝ) ^ a) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode a (firstTable level j) - gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ) ^ a) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode q (logTable level j) - gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ) ^ q) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode c (halfTable level j) - gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ) ^ c) →
    ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode b (generalFloorIntegerExpSamples d k s b firstTable logTable halfTable x)[j.val] -
        Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j)‖ ≤ 2 / (2 : ℝ) ^ b :=
  general_floor_integer_exp_samples_error

-- G59: complete numerical producer, including the actual fourth FFT.
example :
  ∀ (d k s v : ℕ) (firstTable logTable halfTable lastTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ),
    d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    let H := 2 ^ k * (s + 1)
    let b := gaussianFFTPrecision k (2 ^ (2 * H)) v
    let u := b + 2 * H + 4
    let r := gaussianFFTPrecision k (s + 1) u
    let q := gaussianFFTPrecision k (s + 1) r
    let a := gaussianFFTPrecision k 1 (s + q + 6)
    let c := q + k + 1
    (∀ i, ‖gaussianScalarDecode a (x i) - p i‖ ≤ 2 / (2 : ℝ) ^ a) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode a (firstTable level j) - gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ) ^ a) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode q (logTable level j) - gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ) ^ q) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode c (halfTable level j) - gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ) ^ c) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode b (lastTable level j) - gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ) ^ b) →
    ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode (b + k) (generalFloorIntegerFourierRun d k s v firstTable logTable halfTable lastTable x).values[j.val] -
        (radixTwoNormalisedFourier k (fun l => Complex.exp
          ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 l))).1 j‖ ≤ 1 / (2 : ℝ) ^ (v + k) :=
  general_floor_integer_fourier_error



-- Taylor recurrence actually uses complex multiplication, including i^2=-1.
example : gaussianExpSeriesRun (0, 1) 3 = ((0, -1 / 6), (1 / 2, 1)) := by
  norm_num [gaussianExpSeriesRun, gmul, gadd, gone, gzero]

-- The zero-radius case is an executed value, not excluded by B>0.
example : gaussianExpApprox 0 (0, 0) 0 0 = (1, 0) := by
  norm_num [gaussianExpApprox, gaussianExpScale, gaussianExpTerms, gaussianExpSeriesRun,
    squareLoop, squareGaussianRat, gmul, gadd, gone, gzero,
    show (1 : ℕ).size = 1 by decide]

private theorem complex_exp_input_bound : ‖gaussianScalarDecode 3 (3, -4)‖ ≤ (1 : ℝ) := by
  calc
    _ ≤ |(gaussianScalarDecode 3 (3, -4)).re| + |(gaussianScalarDecode 3 (3, -4)).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 := by norm_num [gaussianScalarDecode]

-- Genuine non-real exp at a negative imaginary argument consumes the actual
-- rational/square-loop output and the actual integer rounding theorem.
example : ‖gaussianScalarDecode 8 (gaussianDyadicExp 3 (3, -4) 1 8) -
    Complex.exp (gaussianScalarDecode 3 (3, -4))‖ ≤ 1 / 128 := by
  simpa only [show 2 / (2 : ℝ) ^ 8 = 1 / 128 by norm_num] using
    gaussian_dyadic_exp_error 3 1 8 (3, -4) (by simpa only [Nat.cast_one] using complex_exp_input_bound)

private def fourInput : Fin 2 → GaussianDyadicScalar := ![((2 : ℤ) ^ 62 + 1, 0), (0, 0)]
private def oneTable (b : ℕ) : GaussianTwiddleTable 1 := fun _ _ => ((2 : ℤ) ^ b, 0)

private theorem four_input_error (i : Fin 2) :
    ‖gaussianScalarDecode 62 (fourInput i) - trueSaturatedInput i‖ ≤ 2 / (2 : ℝ) ^ 62 := by
  fin_cases i <;> norm_num [fourInput, trueSaturatedInput, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

-- All runtime data are finite literal integers; the true P=1 is saturated
-- and the supplied coefficient is rounded outward, so it violates q≤1.
example (j : Fin 2) :
    ‖gaussianScalarDecode 20 (generalFloorIntegerFourierRun 1 1 1 4
        (oneTable 62) (oneTable 47) (oneTable 49) (oneTable 19) fourInput).values[j.val] -
      (radixTwoNormalisedFourier 1 (fun l => Complex.exp
        ((sampleHalfProjectionRun 1 (generalFloorLogReference 1 1 trueSaturatedInput)).1 l))).1 j‖ ≤
          1 / 32 := by
  have h := general_floor_integer_fourier_error 1 1 1 4
    (oneTable 62) (oneTable 47) (oneTable 49) (oneTable 19) fourInput trueSaturatedInput
    (by norm_num) true_saturated_circle
    (by intro i; change ‖gaussianScalarDecode 62 (fourInput i) - trueSaturatedInput i‖ ≤ 2 / (2 : ℝ)^62; exact four_input_error i)
    (by intro l i; change ‖gaussianScalarDecode 62 ((2 : ℤ)^62, 0) - gaussianExactTwiddle l.val i‖ ≤ 2 / (2 : ℝ)^62; exact one_level_twiddle_error 62 l i)
    (by intro l i; change ‖gaussianScalarDecode 47 ((2 : ℤ)^47, 0) - gaussianExactTwiddle l.val i‖ ≤ 2 / (2 : ℝ)^47; exact one_level_twiddle_error 47 l i)
    (by intro l i; change ‖gaussianScalarDecode 49 ((2 : ℤ)^49, 0) - gaussianExactTwiddle l.val i‖ ≤ 2 / (2 : ℝ)^49; exact one_level_twiddle_error 49 l i)
    (by intro l i; change ‖gaussianScalarDecode 19 ((2 : ℤ)^19, 0) - gaussianExactTwiddle l.val i‖ ≤ 2 / (2 : ℝ)^19; exact one_level_twiddle_error 19 l i) j
  simpa only [show gaussianFFTPrecision 1 (2 ^ (2 * (2 ^ 1 * (1 + 1)))) 4 = 19 by decide,
    show (2 : ℝ) ^ (4 + 1) = 32 by norm_num] using h

-- Non-real ±1-saturated input, with all four finite tables. These roundings
-- certify compatible representations; they are not a table-generation oracle.
example (j : Fin 4) :
    let H := 2 ^ 2 * (1 + 1)
    let b := gaussianFFTPrecision 2 (2 ^ (2 * H)) 4
    let u := b + 2 * H + 4
    let r := gaussianFFTPrecision 2 2 u
    let q := gaussianFFTPrecision 2 2 r
    let a := gaussianFFTPrecision 2 1 (1 + q + 6)
    let c := q + 2 + 1
    let run := generalFloorIntegerFourierRun 2 2 1 4
      (gaussianRoundedTwiddles a 2) (gaussianRoundedTwiddles q 2)
      (gaussianRoundedTwiddles c 2) (gaussianRoundedTwiddles b 2)
      (fun i => gaussianScalarRound a (complexInput i))
    ‖gaussianScalarDecode (b + 2) run.values[j.val] -
      (radixTwoNormalisedFourier 2 (fun l => Complex.exp
        ((sampleHalfProjectionRun 2 (generalFloorLogReference 2 1 complexInput)).1 l))).1 j‖ ≤
          1 / 64 := by
  intro H b u r q a c run
  have h := general_floor_integer_fourier_error 2 2 1 4
    (gaussianRoundedTwiddles a 2) (gaussianRoundedTwiddles q 2)
    (gaussianRoundedTwiddles c 2) (gaussianRoundedTwiddles b 2)
    (fun i => gaussianScalarRound a (complexInput i)) complexInput (by norm_num) complex_input_circle
    (fun i => gaussian_scalar_round_error a _) (gaussian_rounded_twiddles_error a 2)
    (gaussian_rounded_twiddles_error q 2) (gaussian_rounded_twiddles_error c 2)
    (gaussian_rounded_twiddles_error b 2) j
  simpa only [show (2 : ℝ) ^ (4 + 2) = 64 by norm_num] using h

-- The complete four-stage contract also retains d=k=0 and the zero input.
example (j : Fin 1) :
    let b := gaussianFFTPrecision 0 4 0
    let run := generalFloorIntegerFourierRun 0 0 0 0
      (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
      (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun _ => (0, 0))
    ‖gaussianScalarDecode b run.values[j.val] -
      (radixTwoNormalisedFourier 0 (fun l => Complex.exp
        ((sampleHalfProjectionRun 0 (generalFloorLogReference 0 0 (fun _ : Fin 1 => 0))).1 l))).1 j‖ ≤ 1 := by
  intro b run
  have hp : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (fun _ : Fin 1 => 0)).eval z‖ ≤ 1 := by
    intro z _
    simp [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval]
  have h := general_floor_integer_fourier_error 0 0 0 0
    (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
    (fun _ => (0, 0)) (fun _ : Fin 1 => 0) (by norm_num) hp
    (by intro i; simp only [gaussian_scalar_decode_real, Int.cast_zero, zero_div,
      Complex.ofReal_zero, sub_self, norm_zero]; positivity)
    (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) j
  simpa only [Nat.add_zero, pow_zero, div_one, b, run,
    show (2 : ℕ) ^ (2 * (1 * (0 + 1))) = 4 by decide] using h

#print axioms gaussian_half_bins_exact
#print axioms general_floor_integer_half_error
#print axioms gaussian_exp_approx_error
#print axioms gaussian_dyadic_exp_error
#print axioms general_floor_integer_exp_samples_error
#print axioms general_floor_integer_fourier_error

-- G60 identifies the new unscaled benchmark with the old scaled producer.
example :
  ∀ (d k s : ℕ) (p : Fin (d + 1) → ℂ),
    d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    ∀ j : Fin (2 ^ k),
      (radixTwoNormalisedFourier k (fun l => Complex.exp
        ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 l))).1 j =
          (generalFloorRun p (1 / (2 : ℝ) ^ s) k).coefficients j :=
  general_floor_unscaled_coefficients

-- G61 consumes retained integer coefficients, not a rounded exact output.
example :
  ∀ (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ),
    d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    GaussianFourierDataAccurate d k s v t1 t2 t3 t4 x p →
    let a := generalFloorIntegerOutput d k s v t1 t2 t3 t4 x
    let Q := generalFloorOutput p (1 / (2 : ℝ) ^ s) k
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∑ i : Fin (d + 1), ‖Q.coeff i.val - gaussianDyadicDecode a i‖) ≤
      (d + 1 : ℕ) / (2 : ℝ) ^ (v + k) ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖Q.eval z - (generalFloorInput (gaussianDyadicDecode a)).eval z‖ ≤
        (d + 1 : ℕ) / (2 : ℝ) ^ (v + k)) := general_floor_integer_output_error

-- G62: preserve the sufficient-grid bound and the actual whole-circle target.
example :
  ∀ (d s : ℕ) (p : Fin (d + 1) → ℂ), 0 < d → 5 ≤ s →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
    ∃ k : ℕ, 1 ≤ k ∧ 2 * d < 2 ^ k ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 1048576 * (d : ℝ) * (d + 1 : ℕ) /
        Real.sqrt (8 / (2 : ℝ) ^ s) *
          (1 + Real.log (((d + 1 : ℕ) : ℝ) / (8 / (2 : ℝ) ^ s))) ∧
      ∀ (t1 t2 t3 t4 : GaussianTwiddleTable k) (x : Fin (d + 1) → GaussianDyadicScalar),
        GaussianFourierDataAccurate d k s (s + (d + 1).size + 2) t1 t2 t3 t4 x p →
        let a := generalFloorIntegerOutput d k s (s + (d + 1).size + 2) t1 t2 t3 t4 x
        (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
        (∀ z : ℂ, ‖z‖ = 1 →
          circleResidual (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode a)) z ≤
            16 / (2 : ℝ) ^ s ∧
          ‖(circleCompletion (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
            circleCompletion (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤
              16 / (2 : ℝ) ^ s) := general_floor_integer_circle_residual

-- Complex constant shifts also obey the DC half-weight on a one-point grid.
example (c : ℂ) : (sampleHalfProjectionRun 0 (fun _ => c)).1 0 = c / 2 := by
  simp [sampleHalfProjectionRun, radixTwoNormalisedFourier, radixTwoPositiveFourier,
    radixTwoFourier, div_eq_mul_inv, mul_comm]

-- The scale bridge includes zero degree, saturation, and a non-real constant.
example (s : ℕ) :
    (radixTwoNormalisedFourier 0 (fun l => Complex.exp
      ((sampleHalfProjectionRun 0 (generalFloorLogReference 0 s (fun _ : Fin 1 => Complex.I))).1 l))).1 0 =
        (generalFloorRun (fun _ : Fin 1 => Complex.I) (1 / (2 : ℝ) ^ s) 0).coefficients 0 := by
  apply general_floor_unscaled_coefficients 0 0 s _ (by norm_num)
  intro z _
  simp [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial]

private theorem four_data_accurate :
    GaussianFourierDataAccurate 1 1 1 4 (oneTable 62) (oneTable 47) (oneTable 49) (oneTable 19)
      fourInput trueSaturatedInput := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change ‖gaussianScalarDecode 62 (fourInput i) - trueSaturatedInput i‖ ≤ 2 / (2 : ℝ)^62
    exact four_input_error i
  · intro l i
    change ‖gaussianScalarDecode 62 ((2 : ℤ)^62, 0) - gaussianExactTwiddle l.val i‖ ≤ 2 / (2 : ℝ)^62
    exact one_level_twiddle_error 62 l i
  · intro l i
    change ‖gaussianScalarDecode 47 ((2 : ℤ)^47, 0) - gaussianExactTwiddle l.val i‖ ≤ 2 / (2 : ℝ)^47
    exact one_level_twiddle_error 47 l i
  · intro l i
    change ‖gaussianScalarDecode 49 ((2 : ℤ)^49, 0) - gaussianExactTwiddle l.val i‖ ≤ 2 / (2 : ℝ)^49
    exact one_level_twiddle_error 49 l i
  · intro l i
    change ‖gaussianScalarDecode 19 ((2 : ℤ)^19, 0) - gaussianExactTwiddle l.val i‖ ≤ 2 / (2 : ℝ)^19
    exact one_level_twiddle_error 19 l i

-- Literal outward input now controls all circle points relative to the old
-- scaled polynomial, not just the two FFT nodes. This grid is not claimed
-- sufficient for G62's much stronger final residual at a small tolerance.
example :
    let a := generalFloorIntegerOutput 1 1 1 4
      (oneTable 62) (oneTable 47) (oneTable 49) (oneTable 19) fourInput
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorOutput trueSaturatedInput (1 / 2) 1).eval z -
        (generalFloorInput (gaussianDyadicDecode a)).eval z‖ ≤ 1 / 16) := by
  intro a
  have h := general_floor_integer_output_error 1 1 1 4
    (oneTable 62) (oneTable 47) (oneTable 49) (oneTable 19) fourInput trueSaturatedInput
    (by norm_num) true_saturated_circle four_data_accurate
  refine ⟨h.1, ?_⟩
  simpa only [pow_one, show ((1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (4 + 1) = 1 / 16 by norm_num] using h.2.2

-- The full residual contract has compatible finite data, so it is nonvacuous.
-- The data/table existence proof is not a certified executable generator.
example : ∃ (k : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin 3 → GaussianDyadicScalar),
    GaussianFourierDataAccurate 2 k 8 12 t1 t2 t3 t4 x complexInput ∧
    let a := generalFloorIntegerOutput 2 k 8 12 t1 t2 t3 t4 x
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ 2 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput complexInput) (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / 16 ∧
      ‖(circleCompletion (generalFloorInput complexInput) (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
        circleCompletion (generalFloorInput complexInput) (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / 16) := by
  obtain ⟨k, _hk, _hfit, _hN, h⟩ := general_floor_integer_circle_residual 2 8 complexInput
    (by norm_num) (by norm_num) complex_input_circle
  obtain ⟨t1, t2, t3, t4, x, hdata⟩ := gaussian_fourier_compatible_data_exists 2 k 8 12 complexInput
  refine ⟨k, t1, t2, t3, t4, x, hdata, ?_⟩
  simpa only [show 8 + (2 + 1 : ℕ).size + 2 = 12 by decide,
    show 16 / (2 : ℝ) ^ 8 = 1 / 16 by norm_num] using h t1 t2 t3 t4 x hdata

#print axioms general_floor_unscaled_coefficients
#print axioms general_floor_integer_output_error
#print axioms general_floor_integer_circle_residual
#print axioms gaussian_fourier_compatible_data_exists

-- G63: the actual integer-only uniform selector precedes every true input.
example :
  ∀ (d s : ℕ), 0 < d → 5 ≤ s →
    let k := gaussianUniformGrid d s
    1 ≤ k ∧ 2 * d < 2 ^ k ∧
    2 ^ k ≤ 1073741824 * (d + 1) ^ 6 * 2 ^ (2 * s) ∧
    ∀ p : Fin (d + 1) → ℂ,
      (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
      (generalFloorOutput p (1 / (2 : ℝ) ^ s) k).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p) (generalFloorOutput p (1 / (2 : ℝ) ^ s) k) z ≤
          8 / (2 : ℝ) ^ s) := gaussian_uniform_grid_sufficient

-- G64 binds the generated table, not a rounded-exact-twiddle specification.
example :
  ∀ (b k : ℕ) (level : Fin k) (j : Fin (2 ^ level.val)),
    ‖gaussianScalarDecode b (gaussianComputedTwiddles b k level j) -
      gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ) ^ b ∧
    (gaussianComputedTwiddles b k level j).1.natAbs ≤ 2 ^ b ∧
    (gaussianComputedTwiddles b k level j).2.natAbs ≤ 2 ^ b := gaussian_computed_twiddles_error

-- G65: the same output is fixed before all compatible true inputs.
example :
  ∀ (d s : ℕ), 0 < d → 5 ≤ s →
    ∀ (x : Fin (d + 1) → GaussianDyadicScalar),
      let a := generalFloorGeneratedOutput d s x
      (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
      (∀ p : Fin (d + 1) → ℂ,
        (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
        (∀ i, ‖gaussianScalarDecode (gaussianGeneratedInputPrecision d s) (x i) - p i‖ ≤
          2 / (2 : ℝ) ^ gaussianGeneratedInputPrecision d s) →
        ∀ z : ℂ, ‖z‖ = 1 →
          circleResidual (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode a)) z ≤
            16 / (2 : ℝ) ^ s ∧
          ‖(circleCompletion (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
            circleCompletion (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤
              16 / (2 : ℝ) ^ s) := general_floor_generated_circle_residual

-- G66: arbitrary source precision, including downward conversion.
example :
  ∀ (d b : ℕ) (input : GaussianDyadicInput d) (i : Fin (d + 1)),
    ‖gaussianScalarDecode b (gaussianReencode input b i) - gaussianDyadicDecode input i‖ ≤
      2 / (2 : ℝ) ^ b := gaussian_reencode_error

-- G67: finite input defines the polynomial; no output-accuracy premise.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let a := generalFloorFiniteOutput d t input
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
        circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) :=
  general_floor_finite_input_residual

-- G68: magnitude bits of the actual returned integer coefficients.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let a := generalFloorFiniteOutput d t input
    ∀ i : Fin (d + 1),
      (a.realNumerator i).natAbs ≤ 2 ^ (a.precision + 1) ∧
      (a.imagNumerator i).natAbs ≤ 2 ^ (a.precision + 1) ∧
      (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
      (a.imagNumerator i).natAbs.size ≤ a.precision + 2 := general_floor_finite_output_bits

-- G69: preserve the sharper explicit sample bound and universal grid choice.
example :
  ∀ (d s : ℕ), 0 < d → 5 ≤ s →
    let k := gaussianSqrtGrid d s
    1 ≤ k ∧ 2 * d < 2 ^ k ∧
    2 ^ k ≤ 2097152 * (d + 1) ^ 2 * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) ∧
    ∀ p : Fin (d + 1) → ℂ,
      (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
      (generalFloorOutput p (1 / (2 : ℝ) ^ s) k).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p) (generalFloorOutput p (1 / (2 : ℝ) ^ s) k) z ≤
          8 / (2 : ℝ) ^ s) := gaussian_sqrt_grid_sufficient

-- G70: raw finite input, generated sharper grid/tables, full circle and bits.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let a := generalFloorSqrtGridOutput d t input
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
        circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
      (a.imagNumerator i).natAbs.size ≤ a.precision + 2) := general_floor_sqrt_grid_finite_residual

-- Integer selectors: odd/even half exponents and binary-length boundaries.
example : gaussianUniformGrid 1 5 = 46 ∧ gaussianSqrtGrid 1 5 = 29 ∧
    gaussianSqrtGrid 1 6 = 30 ∧ gaussianSqrtGrid 1 9 = 32 := by decide

-- Shared finite rational powers, not evaluation of a mathematical exponential.
example : (gaussianTwiddlePowers (0, -1) 4).toList =
    [(1, 0), (0, -1), (-1, 0), (0, 1), (1, 0)] := by
  norm_num [gaussianTwiddlePowers, gmul, gone]

-- Nontrivial generated eighth-root table: first and last nonzero frequencies.
example :
    ‖gaussianScalarDecode 3 (gaussianComputedTwiddles 3 3 2 1) - gaussianExactTwiddle 2 1‖ ≤ 1 / 4 := by
  have h := (gaussian_computed_twiddles_error 3 3 2 1).1
  change ‖gaussianScalarDecode 3 (gaussianComputedTwiddles 3 3 2 1) -
    gaussianExactTwiddle 2 1‖ ≤ 2 / (2 : ℝ) ^ 3 at h
  exact h.trans_eq (by norm_num)
example :
    (gaussianComputedTwiddles 3 3 2 3).1.natAbs ≤ 8 ∧
    (gaussianComputedTwiddles 3 3 2 3).2.natAbs ≤ 8 := by
  simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using
    (gaussian_computed_twiddles_error 3 3 2 3).2

private def reencodeFixture : GaussianDyadicInput 0 := ⟨3, fun _ => -3, fun _ => 5⟩
example : gaussianReencode reencodeFixture 1 0 = (-1, 1) := by
  simp only [gaussianReencode, reencodeFixture, gaussian_rational_round_eq_floor]
  norm_num
example : gaussianReencode reencodeFixture 5 0 = (-12, 20) := by
  simp only [gaussianReencode, reencodeFixture, gaussian_rational_round_eq_floor]
  norm_num

-- G65 still accepts outward approximations; the true P is not scaled down.
private def generatedOutward (s : ℕ) : Fin 2 → GaussianDyadicScalar :=
  ![((2 : ℤ) ^ gaussianGeneratedInputPrecision 1 s + 1, 0), (0, 0)]
private theorem generated_outward_error (s : ℕ) (i : Fin 2) :
    ‖gaussianScalarDecode (gaussianGeneratedInputPrecision 1 s) (generatedOutward s i) -
      trueSaturatedInput i‖ ≤ 2 / (2 : ℝ) ^ gaussianGeneratedInputPrecision 1 s := by
  let b := gaussianGeneratedInputPrecision 1 s
  fin_cases i
  · change ‖gaussianScalarDecode b ((2 : ℤ) ^ b + 1, 0) - (1 : ℂ)‖ ≤ _
    rw [gaussian_scalar_decode_real, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    push_cast
    have hp : (0 : ℝ) < 2 ^ b := by positivity
    rw [show ((2 : ℝ) ^ b + 1) / 2 ^ b - 1 = 1 / 2 ^ b by field_simp; ring,
      abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by norm_num) hp.le
  · change ‖gaussianScalarDecode b (0, 0) - (0 : ℂ)‖ ≤ 2 / (2 : ℝ) ^ b
    simp only [gaussian_scalar_decode_real, Int.cast_zero, zero_div, Complex.ofReal_zero, sub_self, norm_zero]
    positivity

example (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput trueSaturatedInput)
      (generalFloorInput (gaussianDyadicDecode (generalFloorGeneratedOutput 1 8 (generatedOutward 8)))) z ≤ 1 / 16 := by
  have h := (general_floor_generated_circle_residual 1 8 (by norm_num) (by norm_num)
    (generatedOutward 8)).2 trueSaturatedInput true_saturated_circle (generated_outward_error 8) z hz
  simpa only [show 16 / (2 : ℝ) ^ 8 = 1 / 16 by norm_num] using h.1

-- Literal finite non-real input P(z)=(1+i*z)/2, saturated at z=-i.
private def finiteComplexInput : GaussianDyadicInput 1 := ⟨1, ![1, 0], ![0, 1]⟩
private theorem finite_complex_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode finiteComplexInput)).eval z = (1 + Complex.I * z) / 2 := by
  apply Complex.ext <;>
    norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
      Fin.sum_univ_succ, gaussianDyadicDecode, finiteComplexInput, Complex.mul_re, Complex.mul_im] <;>
    ring
private theorem finite_complex_circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode finiteComplexInput)).eval z‖ ≤ 1 := by
  rw [finite_complex_eval, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (1 : ℂ) (Complex.I * z)
  simp only [norm_mul, norm_one, Complex.norm_I, hz, mul_one] at h
  apply (div_le_one (by norm_num)).mpr
  linarith
example : ‖(generalFloorInput (gaussianDyadicDecode finiteComplexInput)).eval (-Complex.I)‖ = 1 := by
  rw [finite_complex_eval]
  norm_num

-- The sharp generated-grid API consumes only this finite input; neither
-- tables nor an externally obtained grid appear in the theorem application.
example (t : ℕ) :
    let a := generalFloorSqrtGridOutput 1 t finiteComplexInput
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
        (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
        circleCompletion (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
          (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    (∀ i : Fin 2, (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
      (a.imagNumerator i).natAbs.size ≤ a.precision + 2) :=
  general_floor_sqrt_grid_finite_residual 1 t finiteComplexInput (by norm_num) finite_complex_circle

-- The conservative and sharp APIs coexist; t=0 remains a valid target.
example (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
      (generalFloorInput (gaussianDyadicDecode (generalFloorFiniteOutput 1 0 finiteComplexInput))) z ≤ 1 := by
  simpa only [pow_zero, div_one] using
    ((general_floor_finite_input_residual 1 0 finiteComplexInput (by norm_num) finite_complex_circle).2 z hz).1

#print axioms gaussian_uniform_grid_sufficient
#print axioms gaussian_computed_twiddles_error
#print axioms general_floor_generated_circle_residual
#print axioms gaussian_reencode_error
#print axioms general_floor_finite_input_residual
#print axioms general_floor_finite_output_bits
#print axioms gaussian_sqrt_grid_sufficient
#print axioms general_floor_sqrt_grid_finite_residual

-- G71/G72 preserve every working precision and the complete returned data.
example : ∀ (k s v : ℕ), gaussianCompactPrecisions k s v = gaussianFourierPrecisions k s v :=
  gaussian_compact_precisions_eq
example : ∀ (d t : ℕ) (input : GaussianDyadicInput d),
    generalFloorCompactOutput d t input = generalFloorSqrtGridOutput d t input :=
  general_floor_compact_output_eq

-- G73: compact parameter execution, not a renamed mathematical specification.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let a := generalFloorCompactOutput d t input
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
        circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
      (a.imagNumerator i).natAbs.size ≤ a.precision + 2) := general_floor_compact_finite_residual

example :
    let P := gaussianCompactPrecisions 1 1 4
    P.first = 62 ∧ P.log = 47 ∧ P.half = 49 ∧ P.last = 19 := by decide
-- No 2^6442450944 integer is constructed to prove this computation.
example : (gaussianCompactPrecisions 29 5 9).last = 6442451019 := by decide

example (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
      (generalFloorInput (gaussianDyadicDecode (generalFloorCompactOutput 1 4 finiteComplexInput))) z ≤ 1 / 16 := by
  simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using
    ((general_floor_compact_finite_residual 1 4 finiteComplexInput (by norm_num) finite_complex_circle).2.1 z hz).1

#print axioms gaussian_compact_precisions_eq
#print axioms general_floor_compact_output_eq
#print axioms general_floor_compact_finite_residual

-- G74: complete frozen resource/execution contract.
example :
  ∀ (b k : ℕ) (t : GaussianTwiddleTable k) (x : Fin (2 ^ k) → GaussianDyadicScalar),
    gaussianSharedFFT ((2 : ℤ) ^ b) k t x = gaussianDyadicFFT b k t x ∧
    gaussianSharedPositiveFFT ((2 : ℤ) ^ b) k t x = gaussianDyadicPositiveFFT b k t x := gaussian_shared_fft_both_eq

-- G75: complete frozen resource/execution contract.
example :
  ∀ (b k L : ℕ) (t : GaussianTwiddleTable k) (x : Fin (2 ^ k) → GaussianDyadicScalar),
    1 ≤ L → (∀ j, GaussianScalarBound (x j) L) →
    (∀ (l : Fin k) (j : Fin (2 ^ l.val)), GaussianScalarBound (t l j) (2 ^ b)) →
    (∀ j : Fin (2 ^ k), GaussianScalarBound (gaussianSharedFFT ((2 : ℤ) ^ b) k t x).values[j.val]
      (3 ^ k * L)) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ b) k t x (4 * 2 ^ b * 3 ^ k * L) := gaussian_shared_fft_integer_bounds

-- G76: complete frozen resource/execution contract.
example :
  ∀ (b k L : ℕ) (t : GaussianTwiddleTable k) (x : Fin (2 ^ k) → GaussianDyadicScalar),
    1 ≤ L → (∀ j, GaussianScalarBound (x j) L) →
    (∀ (l : Fin k) (j : Fin (2 ^ l.val)), GaussianScalarBound (t l j) (2 ^ b)) →
    GaussianFFTIntegerBounded ((2 : ℤ) ^ b) k t x (2 ^ (b + 2 * k + L.size + 2) - 1) := gaussian_shared_fft_integer_bits

-- G77: complete frozen resource/execution contract.
example :
  ∀ (b k : ℕ), gaussianArrayTwiddles b k = gaussianComputedTwiddles b k ∧
    (∑ l : Fin k, ((gaussianTwiddleArrays b k)[l.val]).size) = 2 ^ k - 1 := gaussian_array_twiddles_storage

-- G78: complete frozen resource/execution contract.
example :
  ∀ (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar),
    (generalFloorSharedPipeline d k s v t1 t2 t3 t4 x).output =
      generalFloorIntegerOutput d k s v t1 t2 t3 t4 x := general_floor_shared_pipeline_eq

-- G79: complete frozen resource/execution contract.
example :
  ∀ (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar),
    let c := (generalFloorSharedPipeline d k s v t1 t2 t3 t4 x).fftArithmetic
    c.multiplications = 8 * k * 2 ^ k ∧ c.additions = 12 * k * 2 ^ k ∧
    c.divisions = 4 * k * 2 ^ k := general_floor_shared_fft_arithmetic

-- G80: complete frozen resource/execution contract.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d),
    generalFloorSharedOutput d t input = generalFloorCompactOutput d t input ∧
    (0 < d →
      (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
      let a := generalFloorSharedOutput d t input
      (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
        ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
          circleCompletion (generalFloorInput (gaussianDyadicDecode input))
            (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
      (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
        (a.imagNumerator i).natAbs.size ≤ a.precision + 2)) := general_floor_shared_finite_residual

-- G81: complete frozen resource/execution contract.
example :
  ∀ (d k b : ℕ) (input : GaussianDyadicInput d),
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let x := gaussianReencode input b
    let f : Fin (2 ^ k) → GaussianDyadicScalar := fun j => gaussianScalarConj
      (if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
    GaussianFFTIntegerBounded ((2 : ℤ) ^ b) k (gaussianArrayTwiddles b k) f
      (2 ^ (2 * b + 2 * k + 3) - 1) := gaussian_generated_first_fft_bits

-- The audit includes all four products, signed numerators and floor quotients.
example : gaussianMulWork 8 (5, -6) (5, -6) =
    [8, 5, -6, 5, -6, 25, 36, -30, -30, -11, -60, -2, -8] := by decide
example : gaussianScalarMulShared 2 (-1, 0) (1, 0) = (-1, 0) := by decide
example : gaussianScalarMulShared 8 (8, 8) (-3, -3) = (0, -6) := by decide

private def resourceInput : Fin 4 → GaussianDyadicScalar := ![(1, 2), (-3, 4), (5, -6), (-7, -8)]
private theorem resource_input_bound (j : Fin 4) : GaussianScalarBound (resourceInput j) 8 := by
  fin_cases j <;> norm_num [resourceInput, GaussianScalarBound]
private theorem resource_table_bound (l : Fin 2) (j : Fin (2 ^ l.val)) :
    GaussianScalarBound (integerTwiddlesTwo 2 l j) 4 := by
  unfold integerTwiddlesTwo
  split_ifs <;> norm_num [GaussianScalarBound]

-- Actual denominator-sharing execution: both signs retain all integer values.
example : (gaussianSharedFFT 4 2 (integerTwiddlesTwo 2) resourceInput).values.toList =
    [(-4, -8), (8, 4), (16, 0), (-16, 12)] := by decide
example : (gaussianSharedPositiveFFT 4 2 (integerTwiddlesTwo 2) resourceInput).values.toList =
    [(-4, -8), (-16, 12), (16, 0), (8, 4)] := by
  simp only [gaussianSharedPositiveFFT, Vector.toList_map]
  decide

-- G76 audits all recursive operations, not just these four returned pairs.
example : GaussianFFTIntegerBounded 4 2 (integerTwiddlesTwo 2) resourceInput (2 ^ 12 - 1) := by
  simpa only [show (2 : ℤ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 2 = 4 by decide,
    show 2 + 2 * 2 + (8 : ℕ).size + 2 = 12 by decide] using
    gaussian_shared_fft_integer_bits 2 2 8 (integerTwiddlesTwo 2) resourceInput
      (by norm_num) resource_input_bound resource_table_bound

-- Empty table and one-point FFT remain valid; no positivity margin is assumed.
example : GaussianFFTIntegerBounded 1 0 (fun l => Fin.elim0 l) (fun _ => (-1, 1)) (2 ^ 3 - 1) := by
  have h := gaussian_shared_fft_integer_bits 0 0 1 (fun l => Fin.elim0 l) (fun _ => (-1, 1))
    (by norm_num) (by intro j; norm_num [GaussianScalarBound]) (fun l => Fin.elim0 l)
  simpa only [pow_zero, Nat.zero_add, Nat.mul_zero, Nat.size_one] using h

example : (gaussianTwiddleArrays 0 0).toList = [] := by rfl
example : (∑ l : Fin 3, ((gaussianTwiddleArrays 1 3)[l.val]).size) = 7 := by
  simpa only [show (2 : ℕ) ^ 3 - 1 = 7 by decide] using (gaussian_array_twiddles_storage 1 3).2

-- Same generated raw-input driver, with full-circle and actual return-bit guarantees.
example (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
      (generalFloorInput (gaussianDyadicDecode (generalFloorSharedOutput 1 4 finiteComplexInput))) z ≤ 1 / 16 := by
  simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using
    (((general_floor_shared_finite_residual 1 4 finiteComplexInput).2
      (by norm_num) finite_complex_circle).2.1 z hz).1

-- Re-encoded saturated non-real input supplies the first-stage size premise.
example :
    let f : Fin 4 → GaussianDyadicScalar := fun j => gaussianScalarConj
      (if h : j.val < 2 then gaussianReencode finiteComplexInput 3 ⟨j.val, h⟩ else (0, 0))
    GaussianFFTIntegerBounded 8 2 (gaussianArrayTwiddles 3 2) f (2 ^ 13 - 1) := by
  convert gaussian_generated_first_fft_bits 1 2 3 finiteComplexInput finite_complex_circle using 1
  rfl

#print axioms gaussian_shared_fft_both_eq
#print axioms gaussian_shared_fft_integer_bounds
#print axioms gaussian_shared_fft_integer_bits
#print axioms gaussian_array_twiddles_storage
#print axioms general_floor_shared_pipeline_eq
#print axioms general_floor_shared_fft_arithmetic
#print axioms general_floor_shared_finite_residual
#print axioms gaussian_generated_first_fft_bits

-- G82: complete frozen word/payload/defect contract.
example :
  ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
    d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let P := gaussianCompactPrecisions k s v
    GaussianFourFFTIntegerBounded d k s v (gaussianArrayTwiddles P.first k)
      (gaussianArrayTwiddles P.log k) (gaussianArrayTwiddles P.half k)
      (gaussianArrayTwiddles P.last k) (gaussianReencode input P.first)
      (2 ^ gaussianSharedWorkBits k s v - 1) := gaussian_generated_four_fft_bits

-- G83: complete frozen word/payload/defect contract.
example :
  ∀ (b k : ℕ), gaussianTwiddlePayloadBits b k ≤ (2 ^ k - 1) * (2 * b + 4) := gaussian_twiddle_payload_bound

-- G84: complete frozen word/payload/defect contract.
example :
  ∀ (k s v : ℕ), gaussianSharedWorkBits k s v =
    30 * 2 ^ k * (s + 1) + 48 * k + 8 * v + 2 * s + 22 * (k + 1).size +
      12 * (s + 2).size + (s + 3).size + 99 := gaussian_shared_work_bits_formula

-- G85: complete frozen word/payload/defect contract.
example :
  ∀ (b k s : ℕ) (x : GaussianDyadicScalar), GaussianScalarBound x (2 ^ (b + 2 * k)) →
    ∀ n ∈ gaussianDefectWork b s x, n.natAbs.size ≤ 2 * b + s + 4 * k + 3 := gaussian_defect_integer_bits

-- G86: complete frozen word/payload/defect contract.
example :
  ∀ (d k s b : ℕ) (input : GaussianDyadicInput d),
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let x := gaussianReencode input b
    let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ b) k (gaussianArrayTwiddles b k)
      (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
    ∀ j : Fin (2 ^ k), ∀ n ∈ gaussianDefectWork b s first.values[j.val],
      n.natAbs.size ≤ 2 * b + s + 4 * k + 3 := gaussian_generated_defect_bits

-- All four actual generated-table FFT paths, not only the first stage.
example :
    let P := gaussianCompactPrecisions 1 0 0
    GaussianFourFFTIntegerBounded 1 1 0 0 (gaussianArrayTwiddles P.first 1)
      (gaussianArrayTwiddles P.log 1) (gaussianArrayTwiddles P.half 1)
      (gaussianArrayTwiddles P.last 1) (gaussianReencode finiteComplexInput P.first)
      (2 ^ 277 - 1) := by
  simpa only [show gaussianSharedWorkBits 1 0 0 = 277 by decide] using
    gaussian_generated_four_fft_bits 1 1 0 0 finiteComplexInput (by norm_num) finite_complex_circle

example : gaussianTwiddlePayloadBits 1 3 ≤ 42 := by
  simpa only [show ((2 : ℕ) ^ 3 - 1) * (2 * 1 + 4) = 42 by decide] using
    gaussian_twiddle_payload_bound 1 3
example : gaussianSharedWorkBits 1 1 4 = 372 := by decide
example : gaussianSharedWorkBits 0 0 0 = 177 := by decide

-- This negative defect is correctly bounded, not incorrectly certified positive.
example : gaussianDefectWork 3 4 (-6, -6) =
    [-6, -6, 16, 64, 1024, 36, 36, 72, 1152, 1088, -64] := by decide
example (n : ℤ) (hn : n ∈ gaussianDefectWork 3 4 (-6, -6)) : n.natAbs.size ≤ 13 := by
  exact gaussian_defect_integer_bits 3 0 4 (-6, -6) (by norm_num [GaussianScalarBound]) n hn

example :
    let first := gaussianSharedPositiveFFT 8 1 (gaussianArrayTwiddles 3 1)
      (fun j => if h : j.val < 2 then gaussianReencode finiteComplexInput 3 ⟨j.val, h⟩ else (0, 0))
    ∀ j : Fin 2, ∀ n ∈ gaussianDefectWork 3 4 first.values[j.val], n.natAbs.size ≤ 17 := by
  convert gaussian_generated_defect_bits 1 1 4 3 finiteComplexInput finite_complex_circle using 1
  rfl

#print axioms gaussian_generated_four_fft_bits
#print axioms gaussian_twiddle_payload_bound
#print axioms gaussian_shared_work_bits_formula
#print axioms gaussian_defect_integer_bits
#print axioms gaussian_generated_defect_bits

-- G87: full frozen fraction-free-log contract.
example :
  ∀ (A D n : ℕ), 0 < D →
    let r := gaussianLogIntegerRun A D n
    r.power = A ^ n ∧ r.factorial = n.factorial ∧
    r.denominator = D ^ n * n.factorial ∧
    (r.numerator : ℚ) / (r.denominator : ℚ) = (gaussianLogSeriesRun ((A : ℚ) / D) n).2 ∧
    r.multiplications = 6 * n ∧ r.additions = n := gaussian_log_integer_run_correct

-- G88: full frozen fraction-free-log contract.
example :
  ∀ (e v b : ℕ), gaussianIntegerDyadicLog e v b = gaussianDyadicLog e v b := gaussian_integer_dyadic_log_eq

-- G89: full frozen fraction-free-log contract.
example :
  ∀ (e v b : ℕ), 0 < v →
    ‖gaussianScalarDecode b (gaussianIntegerDyadicLog e v b) -
      ((Real.log ((v : ℝ) / (2 : ℝ) ^ e) : ℝ) : ℂ)‖ ≤ 2 / (2 : ℝ) ^ b := gaussian_integer_dyadic_log_error

-- G90: full frozen fraction-free-log contract.
example :
  ∀ (A D n : ℕ), 0 < D → A ≤ D →
    ∀ j : ℕ, j ≤ n → ∀ z ∈ gaussianLogIntegerWork A D j,
      z.size ≤ gaussianLogLoopBits D n := gaussian_log_integer_work_bits

-- G91: full frozen fraction-free-log contract.
example :
  ∀ (e v b : ℕ),
    let n := gaussianLogTerms e v (b + 2)
    let W := gaussianIntegerLogBits e v b
    (∀ j : ℕ, j ≤ n → ∀ z ∈ gaussianLogIntegerWork (2 ^ v.size - v) (2 ^ v.size) j, z.size ≤ W) ∧
    (∀ j : ℕ, j ≤ n → ∀ z ∈ gaussianLogIntegerWork 1 2 j, z.size ≤ W) ∧
    (∀ z ∈ gaussianIntegerLogWork e v b, z.natAbs.size ≤ W) := gaussian_integer_log_work_bits

-- G92: full frozen fraction-free-log contract.
example :
  ∀ (e v b : ℕ),
    let r := gaussianCountedIntegerLog e v b
    r.value = gaussianDyadicLog e v b ∧ r.terms = gaussianLogTerms e v (b + 2) ∧
    r.arithmetic.multiplications = 12 * r.terms + 5 ∧
    r.arithmetic.additions = 2 * r.terms + 2 ∧ r.arithmetic.divisions = 1 := gaussian_counted_integer_log_correct

-- G93: full frozen fraction-free-log contract.
example :
  ∀ (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar),
    (generalFloorLogIntegerPipeline d k s v t1 t2 t3 t4 x).output =
      (generalFloorSharedPipeline d k s v t1 t2 t3 t4 x).output ∧
    (generalFloorLogIntegerPipeline d k s v t1 t2 t3 t4 x).fftArithmetic =
      (generalFloorSharedPipeline d k s v t1 t2 t3 t4 x).fftArithmetic := general_floor_log_integer_pipeline_eq

-- G94: full frozen fraction-free-log contract.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d),
    generalFloorLogIntegerOutput d t input = generalFloorSharedOutput d t input ∧
    (0 < d →
      (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
      let a := generalFloorLogIntegerOutput d t input
      (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
        ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
          circleCompletion (generalFloorInput (gaussianDyadicDecode input))
            (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
      (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
        (a.imagNumerator i).natAbs.size ≤ a.precision + 2)) := general_floor_log_integer_finite_residual

-- G95: full frozen fraction-free-log contract.
example :
  ∀ (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar),
    let r := generalFloorLogIntegerPipeline d k s v t1 t2 t3 t4 x
    r.logArithmetic.multiplications = 12 * r.logTerms + 5 * 2 ^ k ∧
    r.logArithmetic.additions = 2 * r.logTerms + 2 * 2 ^ k ∧
    r.logArithmetic.divisions = 2 ^ k := general_floor_integer_log_arithmetic

-- G96: full frozen fraction-free-log contract.
example :
  ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let P := gaussianCompactPrecisions k s v
    ∀ j : Fin (2 ^ k),
      let u := (gaussianLogStageInputs d k s v input)[j.val]
      u.size ≤ gaussianLogStageInputBits k s v ∧
      gaussianLogTerms (2 * P.first + s) u (P.log + 2) ≤ gaussianLogStageTerms k s v ∧
      gaussianIntegerLogBits (2 * P.first + s) u P.log ≤ gaussianLogStageBits k s v := gaussian_generated_log_stage_bounds

-- G97: full frozen fraction-free-log contract.
example :
  ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let P := gaussianCompactPrecisions k s v
    ∀ j : Fin (2 ^ k),
      let u := (gaussianLogStageInputs d k s v input)[j.val]
      let n := gaussianLogTerms (2 * P.first + s) u (P.log + 2)
      let W := gaussianLogStageBits k s v
      (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork (2 ^ u.size - u) (2 ^ u.size) i, z.size ≤ W) ∧
      (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork 1 2 i, z.size ≤ W) ∧
      (∀ z ∈ gaussianIntegerLogWork (2 * P.first + s) u P.log, z.natAbs.size ≤ W) := gaussian_generated_log_stage_work_bits

-- G98: full frozen fraction-free-log contract.
example :
  ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let P := gaussianCompactPrecisions k s v
    let r := generalFloorLogIntegerPipeline d k s v (gaussianArrayTwiddles P.first k)
      (gaussianArrayTwiddles P.log k) (gaussianArrayTwiddles P.half k)
      (gaussianArrayTwiddles P.last k) (gaussianReencode input P.first)
    r.logTerms ≤ 2 ^ k * gaussianLogStageTerms k s v ∧
    r.logArithmetic.multiplications ≤ 2 ^ k * (12 * gaussianLogStageTerms k s v + 5) ∧
    r.logArithmetic.additions ≤ 2 ^ k * (2 * gaussianLogStageTerms k s v + 2) ∧
    r.logArithmetic.divisions = 2 ^ k := gaussian_generated_log_stage_arithmetic

-- Literal fraction-free states: no rational normalization is executed.
example :
    let r := gaussianLogIntegerRun 1 2 3
    r.power = 1 ∧ r.factorial = 6 ∧ r.denominator = 48 ∧ r.numerator = 32 ∧
      r.multiplications = 18 ∧ r.additions = 3 := by decide
example :
    let r := gaussianLogIntegerRun 5 5 3
    r.denominator = 750 ∧ r.numerator = 1375 := by decide
example : (gaussianLogIntegerRun 0 7 5).numerator = 0 := by decide
-- Algebraic equality holds outside A≤D; the word-bound premise is separate.
example : (gaussianLogIntegerRun 7 2 3).numerator = 1148 := by decide
example : gaussianLogIntegerWork 1 2 2 =
    [1, 2, 2, 1, 1, 2, 1, 1, 2, 4, 8, 1, 4, 5] := by decide

-- Positive and negative logarithms retain the same final floor rounding.
example : gaussianIntegerDyadicLog 0 2 8 = (177, 0) := by decide
example : gaussianIntegerDyadicLog 1 1 8 = (-178, 0) := by decide
example : gaussianIntegerDyadicLog 0 1 8 = (0, 0) := by decide
example : gaussianIntegerDyadicLog 0 0 3 = gaussianDyadicLog 0 0 3 :=
  gaussian_integer_dyadic_log_eq 0 0 3
-- The total zero case is not assigned a log-accuracy certificate.
example : gaussianIntegerDyadicLog 0 0 3 = (-22, 0) := by decide
example : ((2 : ℤ) ^ 1 * (-3)) / 8 = gaussianRationalRound 1 ((-3 : ℚ) / 8) :=
  gaussian_unreduced_round_eq (-3) 8 1

-- Every visited step, not just the retained return state, satisfies the bound.
example (j z : ℕ) (hj : j ≤ 20) (hz : z ∈ gaussianLogIntegerWork 5 5 j) :
    z.size ≤ gaussianLogLoopBits 5 20 :=
  gaussian_log_integer_work_bits 5 5 20 (by norm_num) (by norm_num) j hj z hz
example (z : ℤ) (hz : z ∈ gaussianIntegerLogWork 7 3 8) :
    z.natAbs.size ≤ gaussianIntegerLogBits 7 3 8 :=
  (gaussian_integer_log_work_bits 7 3 8).2.2 z hz
example :
    let r := gaussianCountedIntegerLog 1 1 8
    r.value = (-178, 0) ∧ r.terms = 14 ∧ r.arithmetic.multiplications = 173 ∧
      r.arithmetic.additions = 30 ∧ r.arithmetic.divisions = 1 := by decide

-- Public pipeline budgets are computed from parameters, not by probing samples.
example : gaussianLogStageInputBits 1 0 0 = 105 ∧ gaussianLogStageTerms 1 0 0 = 47 ∧
    gaussianLogStageBits 1 0 0 = 6228 := by decide
example (j : Fin 2) :
    let P := gaussianCompactPrecisions 1 0 0
    let u := (gaussianLogStageInputs 1 1 0 0 finiteComplexInput)[j.val]
    u.size ≤ gaussianLogStageInputBits 1 0 0 ∧
    gaussianLogTerms (2 * P.first) u (P.log + 2) ≤ 47 ∧
    gaussianIntegerLogBits (2 * P.first) u P.log ≤ 6228 := by
  simpa only [Nat.add_zero, show gaussianLogStageTerms 1 0 0 = 47 by decide,
    show gaussianLogStageBits 1 0 0 = 6228 by decide] using
    gaussian_generated_log_stage_bounds 1 1 0 0 finiteComplexInput finite_complex_circle j

example (j : Fin 2) :
    let P := gaussianCompactPrecisions 1 0 0
    let u := (gaussianLogStageInputs 1 1 0 0 finiteComplexInput)[j.val]
    ∀ z ∈ gaussianIntegerLogWork (2 * P.first) u P.log, z.natAbs.size ≤ 6228 := by
  simpa only [Nat.add_zero, show gaussianLogStageBits 1 0 0 = 6228 by decide] using
    (gaussian_generated_log_stage_work_bits 1 1 0 0 finiteComplexInput finite_complex_circle j).2.2

-- Same finite saturated complex input and no caller-supplied tables or errors.
example (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
      (generalFloorInput (gaussianDyadicDecode (generalFloorLogIntegerOutput 1 4 finiteComplexInput))) z ≤ 1 / 16 := by
  simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using
    (((general_floor_log_integer_finite_residual 1 4 finiteComplexInput).2
      (by norm_num) finite_complex_circle).2.1 z hz).1

example :
    let P := gaussianCompactPrecisions 1 0 0
    let r := generalFloorLogIntegerPipeline 1 1 0 0 (gaussianArrayTwiddles P.first 1)
      (gaussianArrayTwiddles P.log 1) (gaussianArrayTwiddles P.half 1)
      (gaussianArrayTwiddles P.last 1) (gaussianReencode finiteComplexInput P.first)
    r.logTerms ≤ 94 ∧ r.logArithmetic.multiplications ≤ 1138 ∧
      r.logArithmetic.additions ≤ 192 ∧ r.logArithmetic.divisions = 2 := by
  simpa only [show gaussianLogStageTerms 1 0 0 = 47 by decide, pow_one,
    show 2 * (12 * 47 + 5) = 1138 by decide, show 2 * (2 * 47 + 2) = 192 by decide] using
    gaussian_generated_log_stage_arithmetic 1 1 0 0 finiteComplexInput finite_complex_circle

#print axioms gaussian_log_integer_run_correct
#print axioms gaussian_integer_dyadic_log_eq
#print axioms gaussian_integer_dyadic_log_error
#print axioms gaussian_log_integer_work_bits
#print axioms gaussian_integer_log_work_bits
#print axioms gaussian_counted_integer_log_correct
#print axioms general_floor_log_integer_pipeline_eq
#print axioms general_floor_log_integer_finite_residual
#print axioms general_floor_integer_log_arithmetic
#print axioms gaussian_generated_log_stage_bounds
#print axioms gaussian_generated_log_stage_work_bits
#print axioms gaussian_generated_log_stage_arithmetic

-- G99: complete frozen integer-exp and pipeline contract.
example :
  ∀ (x : GaussianDyadicScalar) (D n : ℕ), 0 < D →
    let r := gaussianExpIntegerRun x D n
    r.denominator = D ^ n * n.factorial ∧
    gaussianFractionValue r.power r.denominator = (gaussianExpSeriesRun (gaussianFractionValue x D) n).1 ∧
    gaussianFractionValue r.numerator r.denominator = (gaussianExpSeriesRun (gaussianFractionValue x D) n).2 ∧
    r.multiplications = 8 * n ∧ r.additions = 4 * n := gaussian_exp_integer_run_correct

-- G100: complete frozen integer-exp and pipeline contract.
example :
  ∀ (x : GaussianIntegerFraction) (h : ℕ), 0 < x.denominator →
    let r := gaussianIntegerSquareRun x h
    r.value.denominator = x.denominator ^ (2 ^ h) ∧
    gaussianFractionValue r.value.numerator r.value.denominator =
      (squareLoop (gaussianFractionValue x.numerator x.denominator) h).1 ∧
    r.multiplications = 5 * h ∧ r.additions = 2 * h := gaussian_integer_square_run_correct

-- G101: complete frozen integer-exp and pipeline contract.
example :
  ∀ (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ),
    gaussianIntegerDyadicExp a x B b = gaussianDyadicExp a x B b := gaussian_integer_dyadic_exp_eq

-- G102: complete frozen integer-exp and pipeline contract.
example :
  ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
    ‖gaussianScalarDecode a x‖ ≤ (B : ℝ) →
    ‖gaussianScalarDecode b (gaussianIntegerDyadicExp a x B b) -
      Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b := gaussian_integer_dyadic_exp_error

-- G103: complete frozen integer-exp and pipeline contract.
example :
  ∀ (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ),
    let r := gaussianCountedIntegerExp a x B b
    r.value = gaussianDyadicExp a x B b ∧ r.terms = gaussianExpTerms B (b + 2) ∧
    r.squarings = gaussianExpScale B ∧
    r.arithmetic.multiplications = 8 * r.terms + 5 * r.squarings + 2 ∧
    r.arithmetic.additions = 4 * r.terms + 2 * r.squarings ∧ r.arithmetic.divisions = 2 := gaussian_counted_integer_exp_correct

-- G104: complete frozen integer-exp and pipeline contract.
example :
  ∀ (x : GaussianDyadicScalar) (D n : ℕ),
    (∀ j : ℕ, j ≤ n → GaussianExpStateBits (gaussianExpIntegerRun x D j) (gaussianExpLoopBits x D n)) ∧
    (∀ j : ℕ, j < n → ∀ z ∈ gaussianExpIntegerWork x D j, z.natAbs.size ≤ gaussianExpLoopBits x D n) := gaussian_exp_integer_work_bits

-- G105: complete frozen integer-exp and pipeline contract.
example :
  ∀ (x : GaussianIntegerFraction) (L h : ℕ), GaussianFractionBits x L →
    (∀ j : ℕ, j ≤ h → GaussianFractionBits (gaussianIntegerSquareRun x j).value (2 ^ h * (L + 1))) ∧
    (∀ j : ℕ, j < h → ∀ z ∈ gaussianIntegerSquareWork x j, z.natAbs.size ≤ 2 ^ h * (L + 1)) := gaussian_integer_square_work_bits

-- G106: complete frozen integer-exp and pipeline contract.
example :
  ∀ (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ),
    let h := gaussianExpScale B
    let n := gaussianExpTerms B (b + 2)
    let D := 2 ^ (a + h)
    let r := gaussianExpIntegerRun x D n
    let W := gaussianIntegerExpBits a x B b
    (∀ j : ℕ, j < n → ∀ z ∈ gaussianExpIntegerWork x D j, z.natAbs.size ≤ W) ∧
    (∀ j : ℕ, j < h → ∀ z ∈ gaussianIntegerSquareWork ⟨r.numerator, r.denominator⟩ j, z.natAbs.size ≤ W) ∧
    (∀ z ∈ gaussianIntegerExpWork a x B b, z.natAbs.size ≤ W) := gaussian_integer_exp_work_bits

-- G107: complete frozen integer-exp and pipeline contract.
example :
  ∀ (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k) (x : Fin (d + 1) → GaussianDyadicScalar),
    let r := generalFloorIntegerKernelsPipeline d k s v t1 t2 t3 t4 x
    let q := generalFloorLogIntegerPipeline d k s v t1 t2 t3 t4 x
    r.output = q.output ∧ r.fftArithmetic = q.fftArithmetic ∧
      r.logArithmetic = q.logArithmetic ∧ r.logTerms = q.logTerms := general_floor_integer_kernels_pipeline_eq

-- G108: complete frozen integer-exp and pipeline contract.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d),
    generalFloorIntegerKernelsOutput d t input = generalFloorLogIntegerOutput d t input ∧
    (0 < d →
      (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
      let a := generalFloorIntegerKernelsOutput d t input
      (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
        ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
          circleCompletion (generalFloorInput (gaussianDyadicDecode input))
            (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
      (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
        (a.imagNumerator i).natAbs.size ≤ a.precision + 2)) := general_floor_integer_kernels_finite_residual

-- G109: complete frozen integer-exp and pipeline contract.
example :
  ∀ (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k) (x : Fin (d + 1) → GaussianDyadicScalar),
    let P := gaussianCompactPrecisions k s v
    let B := 2 ^ k * (s + 1) + 1
    let n := gaussianExpTerms B (P.last + 2)
    let h := gaussianExpScale B
    let r := generalFloorIntegerKernelsPipeline d k s v t1 t2 t3 t4 x
    r.expTerms = 2 ^ k * n ∧ r.expSquarings = 2 ^ k * h ∧
    r.expArithmetic.multiplications = 2 ^ k * (8 * n + 5 * h + 2) ∧
    r.expArithmetic.additions = 2 ^ k * (4 * n + 2 * h) ∧ r.expArithmetic.divisions = 2 * 2 ^ k := general_floor_integer_exp_arithmetic

-- G110: complete frozen integer-exp and pipeline contract.
example :
  ∀ (B b : ℕ), 2 ^ gaussianExpScale B ≤ 4 * (B + 1) ∧
    gaussianExpTerms B (b + 2) ≤ b + 8 * (B + 1) + (B + 1).size + 6 := gaussian_exp_parameter_bounds

-- G111: complete frozen integer-exp and pipeline contract.
example :
  ∀ (d k s v : ℕ) (input : GaussianDyadicInput d), d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let P := gaussianCompactPrecisions k s v
    ∀ j : Fin (2 ^ k),
      let x := (gaussianExpStageInputs d k s v input)[j.val]
      GaussianScalarBits x (gaussianExpStageInputBits k s v) ∧
      gaussianIntegerExpBits P.half x (2 ^ k * (s + 1) + 1) P.last ≤ gaussianExpStageBits k s v := gaussian_generated_exp_stage_bounds

-- G112: complete frozen integer-exp and pipeline contract.
example :
  ∀ (d k s v : ℕ) (input : GaussianDyadicInput d), d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let P := gaussianCompactPrecisions k s v
    let B := 2 ^ k * (s + 1) + 1
    let h := gaussianExpScale B
    let n := gaussianExpTerms B (P.last + 2)
    ∀ j : Fin (2 ^ k),
      let x := (gaussianExpStageInputs d k s v input)[j.val]
      let r := gaussianExpIntegerRun x (2 ^ (P.half + h)) n
      let W := gaussianExpStageBits k s v
      (∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x (2 ^ (P.half + h)) i, z.natAbs.size ≤ W) ∧
      (∀ i : ℕ, i < h → ∀ z ∈ gaussianIntegerSquareWork ⟨r.numerator, r.denominator⟩ i, z.natAbs.size ≤ W) ∧
      (∀ z ∈ gaussianIntegerExpWork P.half x B P.last, z.natAbs.size ≤ W) := gaussian_generated_exp_stage_work_bits

-- Integer Taylor stores both current term and sum over one denominator.
example :
    let r := gaussianExpIntegerRun (0, 1) 2 4
    r.power = (1, 0) ∧ r.numerator = (336, 184) ∧ r.denominator = 384 ∧
      r.multiplications = 32 ∧ r.additions = 16 := by decide
example : (gaussianExpIntegerRun (-3, 5) 0 0).denominator = 1 := by rfl
example : gaussianIntegerMul (1, -2) (3, 4) = (11, -2) := by decide

-- The signed fourth power is retained unreduced, not rounded between squares.
example :
    let r := gaussianIntegerSquareRun ⟨(3, 4), 5⟩ 2
    r.value.numerator = (-527, -336) ∧ r.value.denominator = 625 ∧
      r.multiplications = 10 ∧ r.additions = 4 := by decide

example : gaussianIntegerDyadicExp 0 (0, 0) 0 3 = (8, 0) := by decide
example : gaussianIntegerDyadicExp 1 (0, -1) 1 4 = (14, -8) := by decide
example : gaussianIntegerDyadicExp 0 (-1, 0) 1 4 = (5, 0) := by decide
example :
    let r := gaussianCountedIntegerExp 1 (0, -1) 1 4
    r.value = (14, -8) ∧ r.terms = 28 ∧ r.squarings = 3 ∧
      r.arithmetic.multiplications = 241 ∧ r.arithmetic.additions = 118 ∧ r.arithmetic.divisions = 2 := by decide

-- Work bounds audit every step, including signed unreduced products.
example (j : ℕ) (hj : j < 8) (z : ℤ) (hz : z ∈ gaussianExpIntegerWork (-5, 7) 4 j) :
    z.natAbs.size ≤ gaussianExpLoopBits (-5, 7) 4 8 :=
  (gaussian_exp_integer_work_bits (-5, 7) 4 8).2 j hj z hz
example (z : ℤ) (hz : z ∈ gaussianIntegerExpWork 1 (0, -1) 1 4) :
    z.natAbs.size ≤ 3030 := by
  simpa only [show gaussianIntegerExpBits 1 (0, -1) 1 4 = 3030 by decide] using
    (gaussian_integer_exp_work_bits 1 (0, -1) 1 4).2.2 z hz
example : gaussianExpStageInputBits 1 0 0 = 40 ∧ gaussianExpStageBits 1 0 0 = 110269 := by decide

-- The original literal non-real saturated input supplies all exp word bounds.
example (j : Fin 2) :
    let P := gaussianCompactPrecisions 1 0 0
    let x := (gaussianExpStageInputs 1 1 0 0 finiteComplexInput)[j.val]
    GaussianScalarBits x 40 ∧ gaussianIntegerExpBits P.half x 3 P.last ≤ 110269 := by
  simpa only [show gaussianExpStageInputBits 1 0 0 = 40 by decide,
    show gaussianExpStageBits 1 0 0 = 110269 by decide, show (2 : ℕ) ^ 1 * (0 + 1) + 1 = 3 by decide] using
    gaussian_generated_exp_stage_bounds 1 1 0 0 finiteComplexInput (by norm_num) finite_complex_circle j

-- Actual integer log and exp kernels retain the original full-circle target.
example (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
      (generalFloorInput (gaussianDyadicDecode (generalFloorIntegerKernelsOutput 1 4 finiteComplexInput))) z ≤ 1 / 16 := by
  simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using
    (((general_floor_integer_kernels_finite_residual 1 4 finiteComplexInput).2
      (by norm_num) finite_complex_circle).2.1 z hz).1

#print axioms gaussian_exp_integer_run_correct
#print axioms gaussian_integer_square_run_correct
#print axioms gaussian_integer_dyadic_exp_eq
#print axioms gaussian_integer_dyadic_exp_error
#print axioms gaussian_counted_integer_exp_correct
#print axioms gaussian_exp_integer_work_bits
#print axioms gaussian_integer_square_work_bits
#print axioms gaussian_integer_exp_work_bits
#print axioms general_floor_integer_kernels_pipeline_eq
#print axioms general_floor_integer_kernels_finite_residual
#print axioms general_floor_integer_exp_arithmetic
#print axioms gaussian_exp_parameter_bounds
#print axioms gaussian_generated_exp_stage_bounds
#print axioms gaussian_generated_exp_stage_work_bits

-- G113: full integer input-conversion contract.
example :
  ∀ (d b : ℕ) (input : GaussianDyadicInput d), gaussianShiftReencode input b = gaussianReencode input b := gaussian_shift_reencode_eq

-- G114: full integer input-conversion contract.
example :
  ∀ (e b : ℕ) (n : ℤ), (gaussianShiftScalar e b n).natAbs.size ≤ n.natAbs.size + (b - e) := gaussian_shift_scalar_bits

-- G115: full integer input-conversion contract.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d),
    generalFloorShiftIntegerOutput d t input = generalFloorIntegerKernelsOutput d t input ∧
    (0 < d →
      (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
      let a := generalFloorShiftIntegerOutput d t input
      (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
        ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
          circleCompletion (generalFloorInput (gaussianDyadicDecode input))
            (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
      (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
        (a.imagNumerator i).natAbs.size ≤ a.precision + 2)) := general_floor_shift_integer_finite_residual

-- G116: full integer input-conversion contract.
example :
  ∀ (e b : ℕ) (n : ℤ), ∀ z ∈ gaussianShiftWork e b n,
    z.natAbs.size ≤ n.natAbs.size + (b - e) + (e - b) + 1 := gaussian_shift_work_bits

-- Source conversion tests distinguish floor from truncation toward zero.
example : gaussianShiftScalar 8 0 (-1) = -1 := by decide
example : gaussianShiftScalar 3 10 (-3) = -384 := by decide
example : gaussianShiftScalar 7 7 (-19) = -19 := by decide
example : gaussianShiftScalar 3 1 5 = 1 := by decide
example : gaussianShiftReencode reencodeFixture 1 0 = (-1, 1) := by decide
example : gaussianShiftReencode reencodeFixture 5 0 = (-12, 20) := by decide
example : (gaussianShiftScalar 3 10 (-3)).natAbs.size = 9 := by decide
example (n : ℤ) (hn : n ∈ gaussianShiftWork 3 10 (-3)) : n.natAbs.size ≤ 10 := by
  simpa only [show (-3 : ℤ).natAbs.size + (10 - 3 : ℕ) + (3 - 10 : ℕ) + 1 = 10 by decide] using
    gaussian_shift_work_bits 3 10 (-3) n hn

-- An actual exp-input instance consumes all three work audits, not only the cutoff.
example (j : Fin 2) :
    let P := gaussianCompactPrecisions 1 0 0
    let x := (gaussianExpStageInputs 1 1 0 0 finiteComplexInput)[j.val]
    ∀ z ∈ gaussianIntegerExpWork P.half x 3 P.last, z.natAbs.size ≤ 110269 := by
  simpa only [show gaussianExpStageBits 1 0 0 = 110269 by decide,
    show (2 : ℕ) ^ 1 * (0 + 1) + 1 = 3 by decide] using
    (gaussian_generated_exp_stage_work_bits 1 1 0 0 finiteComplexInput (by norm_num) finite_complex_circle j).2.2

example (t1 t2 t3 t4 : GaussianTwiddleTable 1) (x : Fin 2 → GaussianDyadicScalar) :
    let r := generalFloorIntegerKernelsPipeline 1 1 0 0 t1 t2 t3 t4 x
    r.expTerms = 104 ∧ r.expSquarings = 8 ∧ r.expArithmetic.multiplications = 876 ∧
      r.expArithmetic.additions = 432 ∧ r.expArithmetic.divisions = 4 := by
  simpa only [pow_one,
    show gaussianExpTerms (2 * (0 + 1) + 1) ((gaussianCompactPrecisions 1 0 0).last + 2) = 52 by decide,
    show gaussianExpScale (2 * (0 + 1) + 1) = 4 by decide,
    show 2 * 52 = 104 by decide, show 2 * 4 = 8 by decide,
    show 2 * (8 * 52 + 5 * 4 + 2) = 876 by decide,
    show 2 * (4 * 52 + 2 * 4) = 432 by decide, show 2 * 2 = 4 by decide] using
    general_floor_integer_exp_arithmetic 1 1 0 0 t1 t2 t3 t4 x

example (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
      (generalFloorInput (gaussianDyadicDecode (generalFloorShiftIntegerOutput 1 4 finiteComplexInput))) z ≤ 1 / 16 := by
  simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using
    (((general_floor_shift_integer_finite_residual 1 4 finiteComplexInput).2
      (by norm_num) finite_complex_circle).2.1 z hz).1

#print axioms gaussian_shift_reencode_eq
#print axioms gaussian_shift_scalar_bits
#print axioms general_floor_shift_integer_finite_residual
#print axioms gaussian_shift_work_bits

-- G117: full public polynomial numerical word contract.
example :
  ∀ (k s v : ℕ),
    let P := gaussianCompactPrecisions k s v
    let A := gaussianKernelSize k s v
    P.first ≤ 16 * A ∧ P.log ≤ 16 * A ∧ P.half ≤ 16 * A ∧ P.last ≤ 16 * A ∧
    gaussianSharedWorkBits k s v ≤ 128 * A := gaussian_kernel_precision_envelope

-- G118: full public polynomial numerical word contract.
example :
  ∀ (k s v : ℕ),
    let P := gaussianCompactPrecisions k s v
    let A := gaussianKernelSize k s v
    gaussianLogStageTerms k s v ≤ 128 * A ∧
    gaussianLogStageBits k s v ≤ 65536 * A ^ 2 ∧
    gaussianExpTerms (2 ^ k * (s + 1) + 1) (P.last + 2) ≤ 32 * A ∧
    gaussianExpStageBits k s v ≤ 16384 * A ^ 3 := gaussian_kernel_word_envelopes

example : gaussianKernelSize 1 0 0 = 19 := by decide

-- The polynomial envelope bounds actual exp data from a literal valid input.
example (k s v : ℕ) (hfit : 2 ≤ 2 ^ k) (j : Fin (2 ^ k)) :
    let P := gaussianCompactPrecisions k s v
    let x := (gaussianExpStageInputs 1 k s v finiteComplexInput)[j.val]
    ∀ z ∈ gaussianIntegerExpWork P.half x (2 ^ k * (s + 1) + 1) P.last,
      z.natAbs.size ≤ 16384 * (gaussianKernelSize k s v) ^ 3 := by
  dsimp only
  intro z hz
  exact ((gaussian_generated_exp_stage_work_bits 1 k s v finiteComplexInput hfit
    finite_complex_circle j).2.2 z hz).trans (gaussian_kernel_word_envelopes k s v).2.2.2

-- And it separately bounds actual signed integer log work from that same input.
example (k s v : ℕ) (j : Fin (2 ^ k)) :
    let P := gaussianCompactPrecisions k s v
    let u := (gaussianLogStageInputs 1 k s v finiteComplexInput)[j.val]
    ∀ z ∈ gaussianIntegerLogWork (2 * P.first + s) u P.log,
      z.natAbs.size ≤ 65536 * (gaussianKernelSize k s v) ^ 2 := by
  dsimp only
  intro z hz
  exact ((gaussian_generated_log_stage_work_bits 1 k s v finiteComplexInput
    finite_complex_circle j).2.2 z hz).trans (gaussian_kernel_word_envelopes k s v).2.1

#print axioms gaussian_kernel_precision_envelope
#print axioms gaussian_kernel_word_envelopes

-- G119: complete frozen integer Cayley contract.
example :
  ∀ (a : ℤ) (D : ℕ), 0 < D →
    let r := gaussianIntegerCayleySeed a D
    0 < r.denominator ∧
    gaussianFractionValue r.numerator r.denominator = cayleyRat ((a : ℚ) / D) ∧
    ‖gaussianRatComplex (gaussianFractionValue r.numerator r.denominator)‖ = 1 := gaussian_integer_cayley_seed_correct

-- G120: complete frozen integer Cayley contract.
example :
  ∀ (a : ℤ) (D : ℕ),
    GaussianFractionBits (gaussianIntegerCayleySeed a D) (gaussianCayleySeedBits a D) ∧
    (∀ z ∈ gaussianCayleySeedWork a D, z.natAbs.size ≤ gaussianCayleySeedBits a D) := gaussian_integer_cayley_seed_bits

-- G121: complete frozen integer Cayley contract.
example :
  ∀ (a : ℤ) (D k : ℕ), 0 < D →
    let r := gaussianIntegerCayleyPhase a D k
    gaussianFractionValue r.value.numerator r.value.denominator =
      (countedCayleyPhase ((a : ℚ) / D) k).1 ∧
    ‖gaussianRatComplex (gaussianFractionValue r.value.numerator r.value.denominator)‖ = 1 ∧
    GaussianFractionBits r.value
      (2 ^ k * (2 * (a.natAbs.size + D.size + k + 2) + 4)) := gaussian_integer_cayley_phase_correct

-- Literal signed seeds, including zero data outside the positive-domain theorem.
example :
    let r := gaussianIntegerCayleySeed (-3) 4
    r.numerator = (7, -24) ∧ r.denominator = 25 := by decide
example :
    let r := gaussianIntegerCayleySeed 0 1
    r.numerator = (1, 0) ∧ r.denominator = 1 := by decide
example : (gaussianIntegerCayleySeed 0 0).denominator = 0 := by decide
example : gaussianCayleySeedWork (-3) 4 = [-3, 4, 3, 2, 9, 16, -12, -24, 7, 25] := by decide
example (z : ℤ) (hz : z ∈ gaussianCayleySeedWork (-3) 4) : z.natAbs.size ≤ 13 := by
  exact (gaussian_integer_cayley_seed_bits (-3) 4).2 z hz

-- The old Cayley phase divides the angle by 2^(k+1), including k=0.
example :
    let r := gaussianIntegerCayleyPhase 1 1 0
    r.value.numerator = (3, 4) ∧ r.value.denominator = 5 := by decide
example :
    let r := gaussianIntegerCayleyPhase 1 1 1
    r.value.numerator = (161, 240) ∧ r.value.denominator = 289 ∧
      r.multiplications = 5 ∧ r.additions = 2 := by decide

-- The numerical dyadic-root backend really uses this rational input to its
-- counted phase; this is a semantic consumer, not a substituted twiddle driver.
example (j b : ℕ) :
    let q := numericalPhaseRat j true b / 8
    let r := gaussianIntegerCayleyPhase q.num q.den (b + 4)
    gaussianFractionValue r.value.numerator r.value.denominator =
      (countedCayleyPhase q (b + 4)).1 := by
  dsimp only
  have h := gaussian_integer_cayley_phase_correct
    (numericalPhaseRat j true b / 8).num (numericalPhaseRat j true b / 8).den
    (b + 4) (Rat.den_pos _)
  simpa only [Rat.num_div_den] using h.1

#print axioms gaussian_integer_cayley_seed_correct
#print axioms gaussian_integer_cayley_seed_bits
#print axioms gaussian_integer_cayley_phase_correct

-- G122: exact signed reciprocal-arctan recurrence and its core counters.
example :
  ∀ (D n : ℕ), 0 < D →
    let r := gaussianAtanIntegerRun D n
    0 < r.weight ∧ r.denominator = D ^ (2 * n) * r.weight ∧
    r.sign = (-1 : ℤ) ^ n ∧
    (r.numerator : ℚ) / (r.denominator : ℚ) = atanRatSeries (1 / (D : ℚ)) n ∧
    r.multiplications = 7 * n ∧ r.additions = n := gaussian_atan_integer_correct

-- G123: the computed integer pi fraction, not an external angle certificate.
example :
  ∀ k : ℕ,
    let r := gaussianIntegerPi k
    0 < r.denominator ∧ (r.numerator : ℚ) / r.denominator = piRatApprox k ∧
    0 < (r.numerator : ℚ) / r.denominator ∧ (r.numerator : ℚ) / r.denominator < 4 ∧
    |(r.numerator : ℝ) / r.denominator - Real.pi| ≤ 1 / (2 : ℝ) ^ (k + 2) := gaussian_integer_pi_correct

-- G124: table angle accuracy and its constant amplitude bound.
example :
  ∀ (p level : ℕ) (j : Fin (2 ^ level)),
    let y := gaussianIntegerPhaseAngle (gaussianIntegerPi p) p level j.val
    |(y : ℝ) / (2 : ℝ) ^ p - (-2 * Real.pi * j.val / (2 ^ (level + 1) : ℕ))| ≤ 2 / (2 : ℝ) ^ p ∧
    |(y : ℝ) / (2 : ℝ) ^ p| ≤ 8 := gaussian_integer_phase_angle_error

-- G125: clipping contracts distance to every unit-disk target.
example :
  ∀ (b : ℕ) (x : GaussianDyadicScalar) (z : ℂ), ‖z‖ ≤ 1 →
    ‖gaussianScalarDecode b (gaussianClampPair b x) - z‖ ≤ ‖gaussianScalarDecode b x - z‖ ∧
    GaussianScalarBound (gaussianClampPair b x) (2 ^ b) := gaussian_clamp_pair_error

-- G126: actual fully integer-generated array entries.
example :
  ∀ (b k : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)),
    ‖gaussianScalarDecode b (gaussianDirectTwiddles b k l j) - gaussianExactTwiddle l.val j‖ ≤ 2 / (2 : ℝ) ^ b ∧
    GaussianScalarBound (gaussianDirectTwiddles b k l j) (2 ^ b) := gaussian_direct_twiddles_error

-- G127: complete original-input contract for the new generated tables.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let a := generalFloorDirectPhaseOutput d t input
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
        circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
      (a.imagNumerator i).natAbs.size ≤ a.precision + 2) := general_floor_direct_phase_residual

-- G128/G129: every integer Machin step, not only the return values.
example :
  ∀ (D n : ℕ),
    (∀ j : ℕ, j ≤ n → GaussianAtanStateBits (gaussianAtanIntegerRun D j) (gaussianAtanBits D n)) ∧
    (∀ j : ℕ, j < n → ∀ z ∈ gaussianAtanIntegerWork D j, z.natAbs.size ≤ gaussianAtanBits D n) :=
  gaussian_atan_integer_work_bits
example :
  ∀ k : ℕ,
    (gaussianIntegerPi k).numerator.natAbs.size ≤ gaussianPiBits k ∧
    (gaussianIntegerPi k).denominator.size ≤ gaussianPiBits k ∧
    (∀ z ∈ gaussianPiWork k, z.natAbs.size ≤ gaussianPiBits k) ∧
    gaussianPiBits k ≤ 16 * (k + 8) ^ 2 := gaussian_integer_pi_bits

example :
    let r := gaussianAtanIntegerRun 5 3
    r.weight = 15 ∧ r.denominator = 234375 ∧ r.numerator = 46265 ∧
    r.sign = -1 ∧ r.multiplications = 21 ∧ r.additions = 3 := by decide
example : (gaussianAtanIntegerRun 1 3).numerator = 13 := by decide
example : gaussianClampPair 1 (-8, 5) = (-2, 2) := by decide
example : gaussianIntegerPhaseAngle (gaussianIntegerPi 8) 8 2 1 = -202 := by decide

-- Literal non-real saturated input directly consumes the new finite driver.
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
      (generalFloorInput (gaussianDyadicDecode (generalFloorDirectPhaseOutput 1 t finiteComplexInput))) z ≤
        1 / (2 : ℝ) ^ t :=
  ((general_floor_direct_phase_residual 1 t finiteComplexInput (by norm_num) finite_complex_circle).2.1 z hz).1

#print axioms gaussian_atan_integer_correct
#print axioms gaussian_integer_pi_correct
#print axioms gaussian_integer_phase_angle_error
#print axioms gaussian_clamp_pair_error
#print axioms gaussian_direct_twiddles_error
#print axioms general_floor_direct_phase_residual
#print axioms gaussian_atan_integer_work_bits
#print axioms gaussian_integer_pi_bits

-- G130: bound the pre-division angle numerator, not only the angle result.
example :
  ∀ (p level : ℕ) (j : Fin (2 ^ level)),
    ∀ z ∈ gaussianPhaseAngleWork (gaussianIntegerPi p) p level j.val,
      z.natAbs.size ≤ gaussianPiBits p + p + level + 4 := gaussian_phase_angle_work_bits

-- G131: the phase exponential's restoration count does not grow with precision.
example :
  ∀ (b level : ℕ) (j : Fin (2 ^ level)),
    let p := b + 4
    let y := gaussianIntegerPhaseAngle (gaussianIntegerPi p) p level j.val
    y.natAbs.size ≤ p + 4 ∧ gaussianIntegerExpBits p (0, y) 8 p ≤ 512 * (b + 80) ^ 2 :=
  gaussian_direct_phase_exp_bits

-- G132: all pi/angle/exp/precision-drop work on the actual generated entry.
example :
  ∀ (b level : ℕ) (j : Fin (2 ^ level)),
    GaussianDirectPhaseWorkBounded b level j.val (gaussianDirectPhaseBits b level) := gaussian_direct_phase_work_bits

-- G133: exact same-run pi core ledger.
example :
  ∀ k : ℕ,
    (gaussianCountedPi k).value = gaussianIntegerPi k ∧
    (gaussianCountedPi k).arithmetic.multiplications = 14 * (k + 3) + 5 ∧
    (gaussianCountedPi k).arithmetic.additions = 2 * (k + 3) + 1 ∧
    (gaussianCountedPi k).arithmetic.divisions = 0 := gaussian_counted_pi_correct

-- G134: exact same-run entry core ledger, including angle and output division.
example :
  ∀ (r : GaussianLogFraction) (b level j : ℕ),
    (gaussianCountedPhaseEntry r b level j).value = gaussianDirectTwiddle r b level j ∧
    (gaussianCountedPhaseEntry r b level j).arithmetic.multiplications = 8 * (b + 78) + 31 ∧
    (gaussianCountedPhaseEntry r b level j).arithmetic.additions = 4 * (b + 78) + 10 ∧
    (gaussianCountedPhaseEntry r b level j).arithmetic.divisions = 5 := gaussian_counted_phase_entry_correct

-- G135: the actual stored table and ledger share one pi computation.
example :
  ∀ (b k : ℕ),
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k ∧
    (gaussianCountedDirectTable b k).arithmetic.multiplications =
      14 * (b + 7) + 5 + (2 ^ k - 1) * (8 * (b + 78) + 31) ∧
    (gaussianCountedDirectTable b k).arithmetic.additions =
      2 * (b + 7) + 1 + (2 ^ k - 1) * (4 * (b + 78) + 10) ∧
    (gaussianCountedDirectTable b k).arithmetic.divisions = 5 * (2 ^ k - 1) :=
  gaussian_counted_direct_table_correct

#print axioms gaussian_phase_angle_work_bits
#print axioms gaussian_direct_phase_exp_bits
#print axioms gaussian_direct_phase_work_bits
#print axioms gaussian_counted_pi_correct
#print axioms gaussian_counted_phase_entry_correct
#print axioms gaussian_counted_direct_table_correct

-- The word theorem covers a nonzero-frequency generated entry end to end.
example : GaussianDirectPhaseWorkBounded 8 2 3 (512 * (8 + 2 + 80) ^ 2) :=
  gaussian_direct_phase_work_bits 8 2 3
example : gaussianExpScale 8 = 5 ∧ gaussianExpTerms 8 (12 + 2) = 86 := by decide

-- Empty-table execution still pays for the actual shared pi computation.
example :
    (gaussianCountedDirectTable 8 0).arithmetic.multiplications = 215 ∧
    (gaussianCountedDirectTable 8 0).arithmetic.additions = 31 ∧
    (gaussianCountedDirectTable 8 0).arithmetic.divisions = 0 := by
  have h := (gaussian_counted_direct_table_correct 8 0).2
  norm_num at h
  exact h

example :
    (gaussianCountedDirectTable 8 3).arithmetic.multiplications = 5248 ∧
    (gaussianCountedDirectTable 8 3).arithmetic.additions = 2509 ∧
    (gaussianCountedDirectTable 8 3).arithmetic.divisions = 35 := by
  have h := (gaussian_counted_direct_table_correct 8 3).2
  norm_num at h
  exact h

-- Counted table values themselves retain the proved numerical error contract.
example :
    ‖gaussianScalarDecode 8 ((gaussianCountedDirectTable 8 3).table 2 3) - gaussianExactTwiddle 2 3‖ ≤
      2 / (2 : ℝ) ^ 8 := by
  rw [(gaussian_counted_direct_table_correct 8 3).1]
  exact (gaussian_direct_twiddles_error 8 3 2 3).1

-- Clipping is not an exact-unitary certificate: a corner is retained.
example : gaussianClampPair 0 (1, 1) = (1, 1) := by decide
example : gaussianClampPair 3 (-8, 8) = (-8, 8) := by decide
example : gaussianClampPair 0 (-5, -3) = (-1, -1) := by decide

-- G136: the complete frozen type, including every parameter and premise.
example :
  ∀ (T : GaussianTableFamily) (_hT : GaussianTableFamilyAccurate T) (d k s v : ℕ) (input : GaussianDyadicInput d)
    (_hfit : d + 1 ≤ 2 ^ k)
    (_hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1),
    let P := gaussianCompactPrecisions k s v
    GaussianFourFFTIntegerBounded d k s v (T P.first k)
      (T P.log k) (T P.half k)
      (T P.last k) (gaussianReencode input P.first)
      (2 ^ gaussianSharedWorkBits k s v - 1) := gaussian_family_four_fft_bits

-- G137: the complete frozen type, including every parameter and premise.
example :
  ∀ (T : GaussianTableFamily) (_hT : GaussianTableFamilyAccurate T) (d k s v : ℕ) (input : GaussianDyadicInput d)
    (_hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1),
    let P := gaussianCompactPrecisions k s v
    ∀ j : Fin (2 ^ k),
      let u := (gaussianFamilyLogInputs T d k s v input)[j.val]
      let n := gaussianLogTerms (2 * P.first + s) u (P.log + 2)
      let W := gaussianLogStageBits k s v
      (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork (2 ^ u.size - u) (2 ^ u.size) i, z.size ≤ W) ∧
      (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork 1 2 i, z.size ≤ W) ∧
      (∀ z ∈ gaussianIntegerLogWork (2 * P.first + s) u P.log, z.natAbs.size ≤ W) := gaussian_family_log_stage_work_bits

-- G138: the complete frozen type, including every parameter and premise.
example :
  ∀ (T : GaussianTableFamily) (_hT : GaussianTableFamilyAccurate T) (d k s v : ℕ) (input : GaussianDyadicInput d)
    (_hfit : d + 1 ≤ 2 ^ k)
    (_hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1),
    let P := gaussianCompactPrecisions k s v
    let B := 2 ^ k * (s + 1) + 1
    let h := gaussianExpScale B
    let n := gaussianExpTerms B (P.last + 2)
    ∀ j : Fin (2 ^ k),
      let x := (gaussianFamilyExpInputs T d k s v input)[j.val]
      let r := gaussianExpIntegerRun x (2 ^ (P.half + h)) n
      let W := gaussianExpStageBits k s v
      (∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x (2 ^ (P.half + h)) i, z.natAbs.size ≤ W) ∧
      (∀ i : ℕ, i < h → ∀ z ∈ gaussianIntegerSquareWork ⟨r.numerator, r.denominator⟩ i, z.natAbs.size ≤ W) ∧
      (∀ z ∈ gaussianIntegerExpWork P.half x B P.last, z.natAbs.size ≤ W) := gaussian_family_exp_stage_work_bits

-- G139: the complete frozen type, including every parameter and premise.
example :
  ∀ (T : GaussianTableFamily) (_hT : GaussianTableFamilyAccurate T) (d k s v : ℕ) (input : GaussianDyadicInput d)
    (_hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1),
    let P := gaussianCompactPrecisions k s v
    let r := generalFloorLogIntegerPipeline d k s v (T P.first k)
      (T P.log k) (T P.half k)
      (T P.last k) (gaussianReencode input P.first)
    r.logTerms ≤ 2 ^ k * gaussianLogStageTerms k s v ∧
    r.logArithmetic.multiplications ≤ 2 ^ k * (12 * gaussianLogStageTerms k s v + 5) ∧
    r.logArithmetic.additions ≤ 2 ^ k * (2 * gaussianLogStageTerms k s v + 2) ∧
    r.logArithmetic.divisions = 2 ^ k := gaussian_family_log_stage_arithmetic

-- G140: the complete frozen type, including every parameter and premise.
example :
  ∀ (T : GaussianTableFamily), GaussianTableFamilyAccurate T →
    ∀ (d k s v : ℕ) (input : GaussianDyadicInput d), d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    GaussianNumericalWorkBounded T d k s v input (gaussianJoinedWorkBits k s v) := gaussian_family_numerical_work_bits

-- G141: the complete frozen type, including every parameter and premise.
example :
  ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
    let P := gaussianCompactPrecisions k s v
    (generalFloorJoinedRun d k s v input).kernel =
      generalFloorIntegerKernelsPipeline d k s v (gaussianDirectTwiddles P.first k)
        (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
        (gaussianDirectTwiddles P.last k) (gaussianShiftReencode input P.first) := general_floor_joined_kernel_eq

-- G142: the complete frozen type, including every parameter and premise.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d),
    (generalFloorResourceRun d t input).kernel.output = generalFloorDirectPhaseOutput d t input ∧
    (0 < d →
      (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
      let a := (generalFloorResourceRun d t input).kernel.output
      (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
        ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
          circleCompletion (generalFloorInput (gaussianDyadicDecode input))
            (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
      (∀ i : Fin (d + 1), (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
        (a.imagNumerator i).natAbs.size ≤ a.precision + 2)) := general_floor_resource_residual

-- G143: the complete frozen type, including every parameter and premise.
example :
  ∀ (d k s v : ℕ) (input : GaussianDyadicInput d), d + 1 ≤ 2 ^ k →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let P := gaussianCompactPrecisions k s v
    let W := gaussianJoinedWorkBits k s v
    GaussianNumericalWorkBounded gaussianDirectTwiddles d k s v input W ∧
    (∀ b ∈ [P.first, P.log, P.half, P.last], GaussianDirectTableWorkBounded b k W) := gaussian_joined_direct_work_bits

-- G144: the complete frozen type, including every parameter and premise.
example :
  ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
    let P := gaussianCompactPrecisions k s v
    let S := P.first + P.log + P.half + P.last
    let N := 2 ^ k
    let r := generalFloorJoinedRun d k s v input
    let L := r.kernel.logTerms
    let E := r.kernel.expTerms
    let Q := r.kernel.expSquarings
    r.tableArithmetic.multiplications = 14 * S + 412 + (N - 1) * (8 * S + 2620) ∧
    r.tableArithmetic.additions = 2 * S + 60 + (N - 1) * (4 * S + 1288) ∧
    r.tableArithmetic.divisions = 20 * (N - 1) ∧
    r.coreArithmetic.multiplications = 14 * S + 412 + (N - 1) * (8 * S + 2620) +
      8 * k * N + 12 * L + 8 * E + 5 * Q + 7 * N ∧
    r.coreArithmetic.additions = 2 * S + 60 + (N - 1) * (4 * S + 1288) +
      12 * k * N + 2 * L + 4 * E + 2 * Q + 2 * N ∧
    r.coreArithmetic.divisions = 20 * (N - 1) + 4 * k * N + 3 * N := general_floor_joined_arithmetic

-- G145: the complete frozen type, including every parameter and premise.
example :
  ∀ (d k s v : ℕ) (input : GaussianDyadicInput d),
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let A := gaussianKernelSize k s v
    let r := generalFloorJoinedRun d k s v input
    r.coreArithmetic.multiplications ≤ 4096 * 2 ^ k * A ∧
    r.coreArithmetic.additions ≤ 2048 * 2 ^ k * A ∧
    r.coreArithmetic.divisions ≤ 6 * 2 ^ k * A := general_floor_joined_core_bound

-- This finite saturated complex input uses direct, not old Cayley tables.
example : GaussianNumericalWorkBounded gaussianDirectTwiddles 1 2 0 0 finiteComplexInput
    (gaussianJoinedWorkBits 2 0 0) :=
  (gaussian_joined_direct_work_bits 1 2 0 0 finiteComplexInput (by norm_num) finite_complex_circle).1

-- The old family is another valid instance; it is not equated to the new table.
example : GaussianNumericalWorkBounded gaussianArrayTwiddles 1 2 0 0 finiteComplexInput
    (gaussianJoinedWorkBits 2 0 0) :=
  gaussian_family_numerical_work_bits gaussianArrayTwiddles gaussian_array_family_accurate
    1 2 0 0 finiteComplexInput (by norm_num) finite_complex_circle

-- Empty tables still have a shared-pi data audit, rather than a vacuous entry bound.
example : GaussianDirectTableWorkBounded 8 0 (gaussianDirectPhaseBits 8 0) :=
  gaussian_direct_table_work_bits 8 0

example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
      (generalFloorInput (gaussianDyadicDecode (generalFloorResourceRun 1 t finiteComplexInput).kernel.output)) z ≤
      1 / (2 : ℝ) ^ t :=
  ((((general_floor_resource_residual 1 t finiteComplexInput).2 (by norm_num) finite_complex_circle).2.1 z hz).1)

-- A numerically wrong all-zero family does not satisfy the local contract.
example : ¬ GaussianTableFamilyAccurate (fun _ _ _ _ => (0, 0)) := by
  intro h
  have hh := (h 3 1 0 0).1
  norm_num [gaussianScalarDecode, gaussianExactTwiddle] at hh
  change ‖(0 : ℂ) - 1‖ ≤ 1 / 4 at hh
  norm_num at hh

#print axioms gaussian_family_four_fft_bits
#print axioms gaussian_family_log_stage_work_bits
#print axioms gaussian_family_exp_stage_work_bits
#print axioms gaussian_family_log_stage_arithmetic
#print axioms gaussian_family_numerical_work_bits
#print axioms general_floor_joined_kernel_eq
#print axioms general_floor_resource_residual
#print axioms gaussian_joined_direct_work_bits
#print axioms general_floor_joined_arithmetic
#print axioms general_floor_joined_core_bound

-- G146: complete frozen source-conversion or final resource contract.
example :
  ∀ (e b : ℕ) (n : ℤ), gaussianShortShiftScalar e b n = gaussianShiftScalar e b n := gaussian_short_shift_scalar_eq

-- G147: complete frozen source-conversion or final resource contract.
example :
  ∀ (d b : ℕ) (input : GaussianDyadicInput d), GaussianSourceWorkBounded input b := gaussian_source_work_bits

-- G148: complete frozen source-conversion or final resource contract.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d),
    generalFloorShortResourceRun d t input = generalFloorResourceRun d t input := general_floor_short_resource_eq

-- G149: complete frozen source-conversion or final resource contract.
example :
  ∀ (d t : ℕ) (input : GaussianDyadicInput d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) →
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianCompactPrecisions k s v
    let A := gaussianKernelSize k s v
    let W := gaussianJoinedWorkBits k s v
    let r := generalFloorShortResourceRun d t input
    let a := r.kernel.output
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
        circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    GaussianNumericalWorkBounded gaussianDirectTwiddles d k s v input W ∧
    (∀ b ∈ [P.first, P.log, P.half, P.last], GaussianDirectTableWorkBounded b k W) ∧
    GaussianSourceWorkBounded input P.first ∧
    r.coreArithmetic.multiplications ≤ 4096 * 2 ^ k * A ∧
    r.coreArithmetic.additions ≤ 2048 * 2 ^ k * A ∧
    r.coreArithmetic.divisions ≤ 6 * 2 ^ k * A := general_floor_short_resource_certificate

-- A huge binary source exponent must not force construction of 2^exponent.
example : gaussianShortShiftScalar (2 ^ 128) 8 (-19) = -1 := by decide
example : gaussianShortShiftScalar (2 ^ 128) 8 19 = 0 := by decide
example : gaussianShortShiftScalar (2 ^ 128) 8 0 = 0 := by decide
-- The exact threshold and the first genuinely nontrivial negative quotient.
example : gaussianShortShiftScalar 7 4 (-7) = -1 := by decide
example : gaussianShortShiftScalar 7 4 (-8) = -1 := by decide
example : gaussianShortShiftScalar 7 4 (-9) = -2 := by decide
example : gaussianShortShiftScalar 4 7 (-19) = -152 := by decide
example : gaussianShortShiftScalar 7 7 (-19) = -19 := by decide

example (e b : ℕ) (n z : ℤ) (hz : z ∈ gaussianShortShiftWork e b n) :
    z.natAbs.size ≤ n.natAbs.size + b + e.size + b.size + 4 :=
  gaussian_short_shift_work_bits e b n z hz

-- Complete returned result, not only a comparison of the polynomial values.
example : generalFloorShortJoinedRun 1 2 0 0 finiteComplexInput =
    generalFloorJoinedRun 1 2 0 0 finiteComplexInput := general_floor_short_joined_eq _ _ _ _ _

example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (generalFloorInput (gaussianDyadicDecode finiteComplexInput))
      (generalFloorInput (gaussianDyadicDecode (generalFloorShortResourceRun 1 t finiteComplexInput).kernel.output)) z ≤
      1 / (2 : ℝ) ^ t :=
  (((general_floor_short_resource_certificate 1 t finiteComplexInput (by norm_num) finite_complex_circle).2.1 z hz).1)

private def resourceZeroInput : GaussianDyadicInput 0 := ⟨0, fun _ => 0, fun _ => 0⟩
private theorem resource_zero_input_valid (z : ℂ) (_hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode resourceZeroInput)).eval z‖ ≤ 1 := by
  norm_num [resourceZeroInput, gaussianDyadicDecode, generalFloorInput,
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial]
  change ‖(0 : ℂ)‖ ≤ 1
  norm_num

-- k=0 is allowed for resource bounds, although the sufficient-grid endpoint uses d>0.
example : GaussianNumericalWorkBounded gaussianDirectTwiddles 0 0 0 0 resourceZeroInput
    (gaussianJoinedWorkBits 0 0 0) :=
  (gaussian_joined_direct_work_bits 0 0 0 0 resourceZeroInput (by norm_num) resource_zero_input_valid).1

example : (generalFloorJoinedRun 0 0 0 0 resourceZeroInput).tableArithmetic.multiplications =
    14 * ((gaussianCompactPrecisions 0 0 0).first + (gaussianCompactPrecisions 0 0 0).log +
      (gaussianCompactPrecisions 0 0 0).half + (gaussianCompactPrecisions 0 0 0).last) + 412 := by
  simpa using (gaussian_joined_table_arithmetic 0 0 0 0 resourceZeroInput).1

#print axioms gaussian_short_shift_scalar_eq
#print axioms gaussian_source_work_bits
#print axioms general_floor_short_resource_eq
#print axioms general_floor_short_resource_certificate

-- Diagnostic for the deferred real-part improvement; no new QSP accuracy claim.
example (a b : ℂ) : (sampleHalfProjectionRun 1 ![a, b]).1 0 = (3 * a - b) / 4 := by
  norm_num [sampleHalfProjectionRun, radixTwoNormalisedFourier, radixTwoPositiveFourier,
    radixTwoFourier]
  simp only [map_ofNat]
  ring
example (a b : ℂ) : (sampleHalfProjectionRun 1 ![a, b]).1 1 = (3 * b - a) / 4 := by
  norm_num [sampleHalfProjectionRun, radixTwoNormalisedFourier, radixTwoPositiveFourier,
    radixTwoFourier]
  simp only [map_ofNat]
  ring
example : ((sampleHalfProjectionRun 1 ![(0 : ℂ), -1]).1 0).re = 1 / 4 := by
  norm_num [sampleHalfProjectionRun, radixTwoNormalisedFourier, radixTwoPositiveFourier,
    radixTwoFourier]

-- The same Nyquist risk occurs for the actual log samples of P(z)=(1+z)/2.
private theorem nyquistHalfSecond (a b : ℂ) : (sampleHalfProjectionRun 1 ![a,b]).1 1 = (3*b-a)/4 := by
  norm_num [sampleHalfProjectionRun, radixTwoNormalisedFourier, radixTwoPositiveFourier, radixTwoFourier]
  simp only [map_ofNat]
  ring
private def nyquistInput : Fin 2 → ℂ := ![1/2,1/2]
private theorem nyquist_input_eval (z : ℂ) : (generalFloorInput nyquistInput).eval z = (1+z)/2 := by
  norm_num [nyquistInput, generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval, Fin.sum_univ_succ]
  ring
private theorem nyquist_log_samples : generalFloorLogReference 1 1 nyquistInput =
    ![((Real.log (1/2) : ℝ) : ℂ), ((Real.log (3/2) : ℝ) : ℂ)] := by
  funext j
  fin_cases j <;> norm_num [generalFloorLogReference, nyquist_input_eval, Complex.exp_pi_mul_I]
example : ((sampleHalfProjectionRun 1 (generalFloorLogReference 1 1 nyquistInput)).1 1).re =
    (3 * Real.log (3/2) - Real.log (1/2))/4 := by
  rw [nyquist_log_samples, nyquistHalfSecond]
  norm_num [Complex.div_re, Complex.mul_re, Complex.sub_re]
example : Real.log (3/2) / 2 < ((sampleHalfProjectionRun 1 (generalFloorLogReference 1 1 nyquistInput)).1 1).re := by
  rw [nyquist_log_samples, nyquistHalfSecond]
  norm_num [Complex.div_re, Complex.mul_re, Complex.sub_re]
  have h : Real.log (1/2) < Real.log (3/2) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

-- This is a valid saturated input, not arbitrary unrelated log data.
example (z : ℂ) (hz : ‖z‖ = 1) : ‖(generalFloorInput nyquistInput).eval z‖ ≤ 1 := by
  rw [nyquist_input_eval, norm_div, Complex.norm_ofNat]
  apply (div_le_one (by norm_num)).mpr
  have h := norm_add_le (1 : ℂ) z
  simp only [norm_one, hz] at h
  linarith
example : ‖(generalFloorInput nyquistInput).eval 1‖ = 1 := by
  rw [nyquist_input_eval]
  norm_num

end Qatlib.Tests.QSPGeneralFloorRegression
