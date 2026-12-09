module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralDegreeBound
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralInputAccuracy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteGatePhaseBoundary
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Gaussian dyadic representation and actual integer-FFT accuracy.
G43/G44 concern mathematical input/output rounding of the exact-analytic
four-FFT producer. G45-G49 separately certify executed integer butterflies,
finite twiddle errors, a natural-arithmetic precision choice, the original
input's first-FFT/positive-defect samples, and returned numerator bit lengths.
G50-G53 add range-reduced rational log and the first two integer FFTs.
G54-G59 give exact half projection, finite complex exp, and the complete
four-FFT coefficient error against the original unscaled discrete benchmark.
G60-G62 identify the old restored M-scale, assemble retained integer output,
and prove its whole-circle residual and Bool Gram bound on a sufficient grid.
G63-G70 generate sufficient uniform grids and rational/integer twiddles,
re-encode raw finite input, and prove whole-circle residual and returned bits.
G71-G73 preserve that output through compact parameter arithmetic.
G74-G86 prove shared-denominator and array-table execution equivalence,
all four FFT data-word and exact-defect bounds, retained table payload,
and the same four FFTs' scalar-integer arithmetic ledger. G87-G98 substitute
a fraction-free integer log and bound all its actual data and core counts.
G99-G112 do the same for complex exp, including range-restoration squaring.
G113-G116 retain all outputs through integer-only input precision conversion;
G117-G118 give polynomial public numerical-kernel word envelopes.
G119-G121 retain the exact Cayley seed route. G122-G135 construct an alternate
all-integer Machin/direct-exp phase table, prove its own local and whole-circle
accuracy, bound its data words and count the same shared table execution.
The old numerical word consumers are table-specific; their generic combination
with the new table, total bit-time, peak space and physical output remain separate.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix Qatlib
open scoped BigOperators Matrix.Norms.L2Operator

private theorem dyadic_real_round_error (b : ℕ) (x : ℝ) :
    |x - (Int.floor ((2 : ℝ) ^ b * x) : ℝ) / (2 : ℝ) ^ b| ≤
      1 / (2 : ℝ) ^ b := by
  have hR : 0 < (2 : ℝ) ^ b := by positivity
  have hf := Int.floor_le ((2 : ℝ) ^ b * x)
  have ht := Int.lt_floor_add_one ((2 : ℝ) ^ b * x)
  have hdown : (Int.floor ((2 : ℝ) ^ b * x) : ℝ) / (2 : ℝ) ^ b ≤ x :=
    (div_le_iff₀ hR).mpr (by simpa only [mul_comm] using hf)
  rw [abs_of_nonneg (sub_nonneg.mpr hdown)]
  apply (le_div_iff₀ hR).mpr
  rw [sub_mul, div_mul_cancel₀ _ hR.ne']
  linarith

/-- The literal decoder has coefficient ℓ1 error at most two units of the
common denominator per coefficient, for every complex input. -/
theorem gaussian_dyadic_round_error (d : ℕ) (p : Fin (d + 1) → ℂ) (b : ℕ) :
    (∑ i, ‖p i - gaussianDyadicDecode (gaussianDyadicRound p b) i‖) ≤
      2 * ((d + 1 : ℕ) : ℝ) / (2 : ℝ) ^ b := by
  have hterm (i : Fin (d + 1)) :
      ‖p i - gaussianDyadicDecode (gaussianDyadicRound p b) i‖ ≤ 2 / (2 : ℝ) ^ b := by
    have hn := Complex.norm_le_abs_re_add_abs_im
      (p i - gaussianDyadicDecode (gaussianDyadicRound p b) i)
    simp only [Complex.sub_re, Complex.sub_im, gaussianDyadicDecode, gaussianDyadicRound] at hn
    have hr := dyadic_real_round_error b (p i).re
    have hi := dyadic_real_round_error b (p i).im
    exact hn.trans (by
      calc
        _ ≤ 1 / (2 : ℝ) ^ b + 1 / (2 : ℝ) ^ b := add_le_add hr hi
        _ = _ := by ring)
  calc
    _ ≤ ∑ _i : Fin (d + 1), (2 / (2 : ℝ) ^ b) := Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by simp; ring

private theorem dyadic_round_numerator_bound (b : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    (Int.floor ((2 : ℝ) ^ b * x)).natAbs ≤ 2 ^ b := by
  have hR : 0 < (2 : ℝ) ^ b := by positivity
  have hx' := abs_le.mp hx
  have hlo : -(2 ^ b : ℤ) ≤ Int.floor ((2 : ℝ) ^ b * x) := by
    calc
      _ = Int.floor (-((2 : ℝ) ^ b)) := by
        rw [show -((2 : ℝ) ^ b) = ((-(2 ^ b : ℤ) : ℤ) : ℝ) by push_cast; rfl,
          Int.floor_intCast]
      _ ≤ _ := Int.floor_mono (by nlinarith [hx'.1])
  have hhi : Int.floor ((2 : ℝ) ^ b * x) ≤ (2 ^ b : ℤ) := by
    calc
      _ ≤ Int.floor ((2 : ℝ) ^ b) := Int.floor_mono (by nlinarith [hx'.2])
      _ = _ := by
        rw [show (2 : ℝ) ^ b = ((2 ^ b : ℤ) : ℝ) by push_cast; rfl,
          Int.floor_intCast]
  have habs : |Int.floor ((2 : ℝ) ^ b * x)| ≤ (2 ^ b : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
  have hnat : ((Int.floor ((2 : ℝ) ^ b * x)).natAbs : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using habs
  exact_mod_cast hnat

/-- The specified precision gives an absolute coefficient error budget for
arbitrary complex data; no unit-circle input promise is needed here. -/
theorem gaussian_dyadic_precision_error
    (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) :
    let a := gaussianDyadicRound p (gaussianDyadicPrecision d ε)
    (a.precision : ℝ) ≤ 1 + Real.log (128 * ((d + 1 : ℕ) : ℝ) / ε) / Real.log 2 ∧
    (∑ i, ‖p i - gaussianDyadicDecode a i‖) ≤ ε / 64 := by
  let D : ℝ := (d + 1 : ℕ)
  let A := 128 * D / ε
  let b := gaussianDyadicPrecision d ε
  have hD1 : 1 ≤ D := by dsimp only [D]; exact_mod_cast (show 1 ≤ d + 1 by omega)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    apply (le_div_iff₀ hε).mpr
    linarith
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hceil : Real.log A / Real.log 2 ≤ (b : ℝ) := Nat.le_ceil _
  have hlog : Real.log A ≤ Real.log 2 * (b : ℝ) := by
    have hh := (div_le_iff₀ hl2).mp hceil
    nlinarith only [hh]
  have hpower : A ≤ (2 : ℝ) ^ b := by
    calc
      _ = Real.exp (Real.log A) := (Real.exp_log hA).symm
      _ ≤ Real.exp (Real.log 2 * (b : ℝ)) := Real.exp_le_exp.mpr hlog
      _ = _ := by rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  have hb : (b : ℝ) ≤ 1 + Real.log A / Real.log 2 := by
    have hh := (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hA1) hl2.le)).le
    change (b : ℝ) ≤ Real.log A / Real.log 2 + 1 at hh
    linarith
  have hR : 0 < (2 : ℝ) ^ b := by positivity
  have hbudget : 2 * D / (2 : ℝ) ^ b ≤ ε / 64 := by
    apply (div_le_iff₀ hR).mpr
    have hh := (div_le_iff₀ hε).mp hpower
    nlinarith only [hh]
  exact ⟨hb, (gaussian_dyadic_round_error d p b).trans hbudget⟩

/-- G43: the fixed precision selector and literal rounding meet G42's input
budget. Numerator magnitudes require at most b+1 unsigned binary digits.
No computational acquisition of exact p or bit-time claim is made. -/
theorem gaussian_dyadic_input_precision
    (d : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    let a := gaussianDyadicRound p (gaussianDyadicPrecision d ε)
    (a.precision : ℝ) ≤ 1 + Real.log (128 * ((d + 1 : ℕ) : ℝ) / ε) / Real.log 2 ∧
    (∑ i, ‖p i - gaussianDyadicDecode a i‖) ≤ ε / 64 ∧
    (∀ i : Fin (d + 1), (a.realNumerator i).natAbs ≤ 2 ^ a.precision ∧
      (a.imagNumerator i).natAbs ≤ 2 ^ a.precision) := by
  have hprecision := gaussian_dyadic_precision_error d p ε hε hε1
  refine ⟨hprecision.1, hprecision.2, ?_⟩
  intro i
  have hi := general_floor_input_coefficient_bound d p hP i
  exact ⟨dyadic_round_numerator_bound (gaussianDyadicPrecision d ε)
      (p i).re ((Complex.abs_re_le_norm _).trans hi),
    dyadic_round_numerator_bound (gaussianDyadicPrecision d ε)
      (p i).im ((Complex.abs_im_le_norm _).trans hi)⟩

private theorem dyadic_round_numerator_bound_two (b : ℕ) (x : ℝ) (hx : |x| ≤ 2) :
    (Int.floor ((2 : ℝ) ^ b * x)).natAbs ≤ 2 ^ (b + 1) := by
  have hhalf : |x / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_one (by norm_num)).mpr hx
  have hh := dyadic_round_numerator_bound (b + 1) (x / 2) hhalf
  have hid : (2 : ℝ) ^ (b + 1) * (x / 2) = (2 : ℝ) ^ b * x := by
    rw [pow_succ]
    ring
  simpa only [hid] using hh

/-- G44: a finite integer representation of the same actual four-FFT output
has whole-circle residual and the same Bool Gram defect at most ε. The grid
and output data depend only on q and ε, before all compatible true inputs.
The rounding is a specification, not a finite-bit implementation of the run. -/
theorem general_floor_fft_dyadic_output
    (d : ℕ) (q : Fin (d + 1) → ℂ) (ε : ℝ)
    (hd : 0 < d) (hε : 0 < ε) (hε1 : ε < 1) :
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
            circleCompletion (generalFloorInput p) (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ ε)) := by
  obtain ⟨k, hk, hfit, hN, hQ, hres⟩ := general_floor_fft_input_robust d q (ε / 2)
    hd (by positivity) (by linarith)
  rw [show ε / 2 / 4 = ε / 8 by ring] at hQ hres
  let Q := generalFloorOutput q (ε / 8) k
  let c : Fin (d + 1) → ℂ := fun i => Q.coeff i.val
  let a := generalFloorDyadicOutput q ε k
  have hdata := gaussian_dyadic_precision_error d c ε hε hε1
  refine ⟨k, hk, hfit, hN, hdata.1, laurentCoefficientPolynomial_degree _, hdata.2, ?_⟩
  intro p hP hdist
  have hp := hres p hP (by convert hdist using 1; ring)
  have hres' : ∀ z : ℂ, ‖z‖ = 1 → circleResidual (generalFloorInput p) Q z ≤ ε / 2 :=
    fun z hz => (hp z hz).1
  have hc (i : Fin (d + 1)) : ‖c i‖ ≤ 2 := by
    apply general_floor_input_coefficient_bound_of_bound d c 2 (by norm_num) ?_ i
    intro z hz
    rw [general_floor_input_of_coefficients d Q hQ]
    exact circle_residual_output_norm_le_two _ Q z ε hε1 (hres' z hz)
  refine ⟨?_, general_output_rounding_residual d _ Q (gaussianDyadicDecode a)
    ε hε hε1 hQ hres' hdata.2⟩
  intro i
  exact ⟨dyadic_round_numerator_bound_two (gaussianDyadicPrecision d ε)
      (c i).re ((Complex.abs_re_le_norm _).trans (hc i)),
    dyadic_round_numerator_bound_two (gaussianDyadicPrecision d ε)
      (c i).im ((Complex.abs_im_le_norm _).trans (hc i))⟩

/-- Exact integer addition and subtraction do not incur fixed-point error. -/
@[simp] theorem gaussian_scalar_decode_add (b : ℕ) (x y : GaussianDyadicScalar) :
    gaussianScalarDecode b (gaussianScalarAdd x y) =
      gaussianScalarDecode b x + gaussianScalarDecode b y := by
  apply Complex.ext <;> simp [gaussianScalarDecode, gaussianScalarAdd, add_div]

@[simp] theorem gaussian_scalar_decode_sub (b : ℕ) (x y : GaussianDyadicScalar) :
    gaussianScalarDecode b (gaussianScalarSub x y) =
      gaussianScalarDecode b x - gaussianScalarDecode b y := by
  apply Complex.ext <;> simp [gaussianScalarDecode, gaussianScalarSub, sub_div]

@[simp] theorem gaussian_scalar_decode_conj (b : ℕ) (x : GaussianDyadicScalar) :
    gaussianScalarDecode b (gaussianScalarConj x) = star (gaussianScalarDecode b x) := by
  apply Complex.ext <;> simp [gaussianScalarDecode, gaussianScalarConj, neg_div]

/-- Integer Euclidean division implements the same downward rounding on both
components, including negative products. This equality is not an execution oracle. -/
theorem gaussian_scalar_mul_eq_round (b : ℕ) (x y : GaussianDyadicScalar) :
    gaussianScalarMul b x y = gaussianScalarRound b
      (gaussianScalarDecode b x * gaussianScalarDecode b y) := by
  have hdiv (n : ℤ) : n / (2 : ℤ) ^ b = Int.floor ((n : ℝ) / (2 : ℝ) ^ b) := by
    simpa only [Int.cast_pow, Int.cast_ofNat, Int.floor_intCast] using
      (Int.floor_div_cast_of_nonneg (show 0 ≤ (2 : ℤ) ^ b by positivity) (n : ℝ)).symm
  apply Prod.ext
  · simp only [gaussianScalarMul, gaussianScalarRound, gaussianScalarDecode, Complex.mul_re,
      hdiv, Int.cast_sub, Int.cast_mul]
    congr 1
    field_simp
  · simp only [gaussianScalarMul, gaussianScalarRound, gaussianScalarDecode, Complex.mul_im,
      hdiv, Int.cast_add, Int.cast_mul]
    congr 1
    field_simp

/-- Uniform absolute scalar rounding error, with no magnitude restriction. -/
theorem gaussian_scalar_round_error (b : ℕ) (z : ℂ) :
    ‖gaussianScalarDecode b (gaussianScalarRound b z) - z‖ ≤ 2 / (2 : ℝ) ^ b := by
  rw [norm_sub_rev]
  have hn := Complex.norm_le_abs_re_add_abs_im
    (z - gaussianScalarDecode b (gaussianScalarRound b z))
  simp only [Complex.sub_re, Complex.sub_im, gaussianScalarDecode, gaussianScalarRound] at hn
  exact hn.trans (by
    calc
      _ ≤ 1 / (2 : ℝ) ^ b + 1 / (2 : ℝ) ^ b :=
        add_le_add (dyadic_real_round_error b z.re) (dyadic_real_round_error b z.im)
      _ = _ := by ring)

/-- Every executed integer complex multiplication has a proved local error. -/
theorem gaussian_scalar_mul_error (b : ℕ) (x y : GaussianDyadicScalar) :
    ‖gaussianScalarDecode b (gaussianScalarMul b x y) -
      gaussianScalarDecode b x * gaussianScalarDecode b y‖ ≤ 2 / (2 : ℝ) ^ b := by
  rw [gaussian_scalar_mul_eq_round]
  exact gaussian_scalar_round_error b _

@[simp] theorem gaussian_exact_twiddle_norm (level : ℕ) (j : Fin (2 ^ level)) :
    ‖gaussianExactTwiddle level j‖ = 1 := by
  rw [gaussianExactTwiddle, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]

private theorem gaussian_round_unit_le_one (b : ℕ) (hb : 1 ≤ b) :
    2 / (2 : ℝ) ^ b ≤ 1 := by
  apply (div_le_one (by positivity)).mpr
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb

/-- The exact benchmark FFT has the usual unnormalised sup-norm bound. -/
theorem gaussian_fft_reference_norm (k : ℕ) (f : Fin (2 ^ k) → ℂ) (B : ℝ)
    (hf : ∀ j, ‖f j‖ ≤ B) (j : Fin (2 ^ k)) :
    ‖(radixTwoFourier k f).1 j‖ ≤ (2 : ℝ) ^ k * B := by
  rw [radixTwoFourier_semantics]
  calc
    _ ≤ ∑ l : Fin (2 ^ k), ‖f l *
        Complex.exp ((-2 * Real.pi * j.val * l.val / (2 ^ k : ℕ) : ℝ) * Complex.I)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _l : Fin (2 ^ k), B := by
      apply Finset.sum_le_sum
      intro l _
      simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using hf l
    _ = _ := by simp

private theorem gaussian_mul_perturbation (b : ℕ) (t x : GaussianDyadicScalar)
    (w y : ℂ) (C E : ℝ) (hb : 1 ≤ b) (_hE : 0 ≤ E)
    (hw : ‖w‖ = 1) (hy : ‖y‖ ≤ C)
    (ht : ‖gaussianScalarDecode b t - w‖ ≤ 2 / (2 : ℝ) ^ b)
    (hx : ‖gaussianScalarDecode b x - y‖ ≤ E) :
    ‖gaussianScalarDecode b (gaussianScalarMul b t x) - w * y‖ ≤
      2 * E + (2 / (2 : ℝ) ^ b) * C + 2 / (2 : ℝ) ^ b := by
  let δ := 2 / (2 : ℝ) ^ b
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have ht2 : ‖gaussianScalarDecode b t‖ ≤ 2 := by
    have hh := norm_le_norm_sub_add (gaussianScalarDecode b t) w
    rw [hw] at hh
    linarith [gaussian_round_unit_le_one b hb]
  have hp : ‖gaussianScalarDecode b t * gaussianScalarDecode b x - w * y‖ ≤
      2 * E + δ * C := by
    rw [show gaussianScalarDecode b t * gaussianScalarDecode b x - w * y =
      gaussianScalarDecode b t * (gaussianScalarDecode b x - y) +
        (gaussianScalarDecode b t - w) * y by ring]
    calc
      _ ≤ ‖gaussianScalarDecode b t * (gaussianScalarDecode b x - y)‖ +
          ‖(gaussianScalarDecode b t - w) * y‖ := norm_add_le _ _
      _ ≤ 2 * E + δ * C := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul ht2 hx (norm_nonneg _) (by norm_num))
          (mul_le_mul ht hy (norm_nonneg _) hδ)
  calc
    _ = ‖(gaussianScalarDecode b (gaussianScalarMul b t x) -
          gaussianScalarDecode b t * gaussianScalarDecode b x) +
        (gaussianScalarDecode b t * gaussianScalarDecode b x - w * y)‖ := by
      congr 1
      ring
    _ ≤ ‖gaussianScalarDecode b (gaussianScalarMul b t x) -
          gaussianScalarDecode b t * gaussianScalarDecode b x‖ +
        ‖gaussianScalarDecode b t * gaussianScalarDecode b x - w * y‖ := norm_add_le _ _
    _ ≤ δ + (2 * E + δ * C) := add_le_add (gaussian_scalar_mul_error b t x) hp
    _ = _ := by ring

/-- G46: the returned counters follow the materialized recursive execution. -/
theorem gaussian_dyadic_fft_cost (b k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) :
    (gaussianDyadicFFT b k t x).products = k * 2 ^ k / 2 ∧
    (gaussianDyadicFFT b k t x).additions = k * 2 ^ k := by
  have aux : ∀ k (t : GaussianTwiddleTable k) (x : Fin (2 ^ k) → GaussianDyadicScalar),
      2 * (gaussianDyadicFFT b k t x).products = k * 2 ^ k ∧
      (gaussianDyadicFFT b k t x).additions = k * 2 ^ k := by
    intro k
    induction k with
    | zero => intro t x; simp [gaussianDyadicFFT]
    | succ k ih =>
      intro t x
      have he := ih (fun l => t l.castSucc)
        (fun j => x ⟨2 * j.val, by rw [pow_succ]; have := j.isLt; omega⟩)
      have ho := ih (fun l => t l.castSucc)
        (fun j => x ⟨2 * j.val + 1, by rw [pow_succ]; have := j.isLt; omega⟩)
      change 2 * (_ + _ + 2 ^ k) = (k + 1) * 2 ^ (k + 1) ∧
        _ + _ + 2 ^ (k + 1) = (k + 1) * 2 ^ (k + 1)
      constructor <;> nlinarith [he.1, he.2, ho.1, ho.2, pow_succ 2 k]
  obtain ⟨hm, ha⟩ := aux k t x
  refine ⟨?_, ha⟩
  rw [← hm]
  omega

private theorem gaussian_fft_error_step (k : ℕ) (B E δ : ℝ)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    3 * ((3 : ℝ) ^ k * (E + (k : ℝ) * (B + 1) * δ)) +
      δ * ((2 : ℝ) ^ k * B) + δ ≤
        (3 : ℝ) ^ (k + 1) * (E + ((k + 1 : ℕ) : ℝ) * (B + 1) * δ) := by
  have h23 : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h31 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h23 hB) hδ
  have hn := mul_le_mul_of_nonneg_right h31 hδ
  have hp : 0 ≤ (3 : ℝ) ^ k * (B + 1) * δ := by positivity
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  nlinarith only [hm, hn, hp]

/-- G45: roundoff and finite twiddle errors propagate through the actual
materialized integer butterflies, not a substituted exact transform. -/
theorem gaussian_dyadic_fft_error
    (b k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) (f : Fin (2 ^ k) → ℂ) (B E : ℝ)
    (hb : 1 ≤ b) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ j, ‖f j‖ ≤ B)
    (hx : ∀ j, ‖gaussianScalarDecode b (x j) - f j‖ ≤ E)
    (ht : ∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode b (t level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ b) :
    ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode b (gaussianDyadicFFT b k t x).values[j.val] -
        (radixTwoFourier k f).1 j‖ ≤
        (3 : ℝ) ^ k * (E + (k : ℝ) * (B + 1) * (2 / (2 : ℝ) ^ b)) := by
  induction k with
  | zero =>
    intro j
    simpa only [gaussianDyadicFFT, radixTwoFourier, Vector.getElem_ofFn, pow_zero,
      Nat.cast_zero, zero_mul, zero_add, add_zero, one_mul] using hx j
  | succ k ih =>
    intro j
    let ev : Fin (2 ^ k) → Fin (2 ^ (k + 1)) :=
      fun i => ⟨2 * i.val, by rw [pow_succ]; have := i.isLt; omega⟩
    let od : Fin (2 ^ k) → Fin (2 ^ (k + 1)) :=
      fun i => ⟨2 * i.val + 1, by rw [pow_succ]; have := i.isLt; omega⟩
    let lower : GaussianTwiddleTable k := fun l => t l.castSucc
    let e := gaussianDyadicFFT b k lower (fun i => x (ev i))
    let o := gaussianDyadicFFT b k lower (fun i => x (od i))
    let fe := (radixTwoFourier k (fun i => f (ev i))).1
    let fo := (radixTwoFourier k (fun i => f (od i))).1
    let j' : Fin (2 ^ k) := ⟨j.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
    let w := gaussianExactTwiddle k j'
    let v := gaussianScalarMul b (t (Fin.last k) j') o.values[j'.val]
    let δ : ℝ := 2 / (2 : ℝ) ^ b
    let A := (3 : ℝ) ^ k * (E + (k : ℝ) * (B + 1) * δ)
    have hA : 0 ≤ A := by dsimp [A, δ]; positivity
    have he : ‖gaussianScalarDecode b e.values[j'.val] - fe j'‖ ≤ A :=
      ih lower (fun i => x (ev i)) (fun i => f (ev i))
        (fun i => hf (ev i)) (fun i => hx (ev i)) (fun l i => ht l.castSucc i) j'
    have ho : ‖gaussianScalarDecode b o.values[j'.val] - fo j'‖ ≤ A :=
      ih lower (fun i => x (od i)) (fun i => f (od i))
        (fun i => hf (od i)) (fun i => hx (od i)) (fun l i => ht l.castSucc i) j'
    have hn : ‖fo j'‖ ≤ (2 : ℝ) ^ k * B :=
      gaussian_fft_reference_norm k (fun i => f (od i)) B (fun i => hf (od i)) j'
    have hv : ‖gaussianScalarDecode b v - w * fo j'‖ ≤
        2 * A + δ * ((2 : ℝ) ^ k * B) + δ :=
      gaussian_mul_perturbation b (t (Fin.last k) j') o.values[j'.val]
        w (fo j') ((2 : ℝ) ^ k * B) A hb hA
        (gaussian_exact_twiddle_norm k j') hn (ht (Fin.last k) j') ho
    have hstep := gaussian_fft_error_step k B E δ hB (by dsimp [δ]; positivity)
    have hvalue : (gaussianDyadicFFT b (k + 1) t x).values[j.val] =
        if j.val < 2 ^ k then gaussianScalarAdd e.values[j'.val] v
          else gaussianScalarSub e.values[j'.val] v := by
      simp only [gaussianDyadicFFT, Vector.getElem_ofFn]
      rfl
    have href : (radixTwoFourier (k + 1) f).1 j =
        fe j' + (if j.val < 2 ^ k then w * fo j' else -(w * fo j')) := rfl
    rw [hvalue, href]
    by_cases hj : j.val < 2 ^ k
    · simp only [if_pos hj, gaussian_scalar_decode_add]
      rw [show gaussianScalarDecode b e.values[j'.val] + gaussianScalarDecode b v -
        (fe j' + w * fo j') = (gaussianScalarDecode b e.values[j'.val] - fe j') +
          (gaussianScalarDecode b v - w * fo j') by ring]
      exact ((norm_add_le _ _).trans (add_le_add he hv)).trans (by
        change A + (2 * A + δ * ((2 : ℝ) ^ k * B) + δ) ≤ _
        linarith only [hstep])
    · simp only [if_neg hj, gaussian_scalar_decode_sub, ← sub_eq_add_neg]
      rw [show gaussianScalarDecode b e.values[j'.val] - gaussianScalarDecode b v -
        (fe j' - w * fo j') = (gaussianScalarDecode b e.values[j'.val] - fe j') -
          (gaussianScalarDecode b v - w * fo j') by ring]
      exact ((norm_sub_le _ _).trans (add_le_add he hv)).trans (by
        change A + (2 * A + δ * ((2 : ℝ) ^ k * B) + δ) ≤ _
        linarith only [hstep])

/-- Exact normalisation is a denominator-exponent shift, with no rounding. -/
theorem gaussian_scalar_decode_shift (b k : ℕ) (x : GaussianDyadicScalar) :
    gaussianScalarDecode (b + k) x = (2 ^ k : ℂ)⁻¹ * gaussianScalarDecode b x := by
  rw [show (2 ^ k : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) by simp, ← Complex.ofReal_inv]
  apply Complex.ext <;>
    simp only [gaussianScalarDecode, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, pow_add] <;>
    field_simp

/-- Positive-sign accuracy follows from exact integer conjugation, using the
same supplied negative-sign table and the same multiplication error proof. -/
theorem gaussian_dyadic_positive_fft_error
    (b k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) (f : Fin (2 ^ k) → ℂ) (B E : ℝ)
    (hb : 1 ≤ b) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ j, ‖f j‖ ≤ B)
    (hx : ∀ j, ‖gaussianScalarDecode b (x j) - f j‖ ≤ E)
    (ht : ∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode b (t level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ b) (j : Fin (2 ^ k)) :
    ‖gaussianScalarDecode b (gaussianDyadicPositiveFFT b k t x).values[j.val] -
      (radixTwoPositiveFourier k f).1 j‖ ≤
      (3 : ℝ) ^ k * (E + (k : ℝ) * (B + 1) * (2 / (2 : ℝ) ^ b)) := by
  have hc : ∀ j, ‖gaussianScalarDecode b (gaussianScalarConj (x j)) - star (f j)‖ ≤ E := by
    intro i
    rw [gaussian_scalar_decode_conj, ← star_sub, norm_star]
    exact hx i
  have hn : ∀ j, ‖star (f j)‖ ≤ B := by simpa only [norm_star] using hf
  have h := gaussian_dyadic_fft_error b k t (fun i => gaussianScalarConj (x i))
    (fun i => star (f i)) B E hb hB hE hn hc ht j
  simpa only [gaussianDyadicPositiveFFT, Vector.getElem_map,
    gaussian_scalar_decode_conj, radixTwoPositiveFourier, ← star_sub, norm_star] using h

/-- Dividing a proved FFT error by N is exact in the integer representation. -/
theorem gaussian_dyadic_normalised_fft_transport
    (b k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) (f : Fin (2 ^ k) → ℂ) (E : ℝ)
    (h : ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode b (gaussianDyadicFFT b k t x).values[j.val] -
        (radixTwoFourier k f).1 j‖ ≤ E) (j : Fin (2 ^ k)) :
    ‖gaussianScalarDecode (b + k) (gaussianDyadicFFT b k t x).values[j.val] -
      (radixTwoNormalisedFourier k f).1 j‖ ≤ E / (2 : ℝ) ^ k := by
  rw [gaussian_scalar_decode_shift]
  change ‖(2 ^ k : ℂ)⁻¹ * gaussianScalarDecode b _ -
    (2 ^ k : ℂ)⁻¹ * (radixTwoFourier k f).1 j‖ ≤ _
  rw [← mul_sub, norm_mul, norm_inv]
  have hn : ‖(2 ^ k : ℂ)‖ = (2 : ℝ) ^ k := by rw [norm_pow]; norm_num
  rw [hn]
  calc
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * E := mul_le_mul_of_nonneg_left (h j) (by positivity)
    _ = _ := by ring

/-- Binary lengths make the precision choice entirely integral. The
conservative 3^k amplification is dominated by 2^(2k). -/
theorem gaussian_fft_precision_budget (k B s : ℕ) :
    let b := gaussianFFTPrecision k B s
    (3 : ℝ) ^ k * (2 / (2 : ℝ) ^ b +
      (k : ℝ) * ((B : ℝ) + 1) * (2 / (2 : ℝ) ^ b)) ≤ 1 / (2 : ℝ) ^ s := by
  let b := gaussianFFTPrecision k B s
  have h3 : (3 : ℕ) ^ k ≤ 2 ^ (2 * k) := by
    calc
      _ ≤ ((2 : ℕ) ^ 2) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = _ := by rw [← pow_mul]
  have hc : 1 + k * (B + 1) ≤ (k + 1) * (B + 1) := by nlinarith
  have hsize : (k + 1) * (B + 1) ≤ 2 ^ (k + 1).size * 2 ^ (B + 1).size :=
    Nat.mul_le_mul (Nat.lt_size_self (k + 1)).le (Nat.lt_size_self (B + 1)).le
  have hm := Nat.mul_le_mul h3 (hc.trans hsize)
  have hnum : 2 * (3 : ℕ) ^ k * (1 + k * (B + 1)) * 2 ^ s ≤ 2 ^ b := by
    calc
      _ = 2 * (3 ^ k * (1 + k * (B + 1))) * 2 ^ s := by ring
      _ ≤ 2 * (2 ^ (2 * k) * (2 ^ (k + 1).size * 2 ^ (B + 1).size)) * 2 ^ s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm)
      _ = 2 ^ (2 * k + s + (k + 1).size + (B + 1).size + 1) := by
        simp only [pow_add, pow_one]
        ring
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) (by dsimp [b, gaussianFFTPrecision]; omega)
  have hr : 2 * (3 : ℝ) ^ k * (1 + (k : ℝ) * ((B : ℝ) + 1)) * (2 : ℝ) ^ s ≤
      (2 : ℝ) ^ b := by exact_mod_cast hnum
  calc
    _ = (2 * (3 : ℝ) ^ k * (1 + (k : ℝ) * ((B : ℝ) + 1))) / (2 : ℝ) ^ b := by ring
    _ ≤ 1 / (2 : ℝ) ^ s :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hr)

/-- G47: the executable precision selector gives both FFT signs and exact
normalisation the stated absolute tolerance. Table/data accuracy is local. -/
theorem gaussian_dyadic_fft_precision
    (k B s : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) (f : Fin (2 ^ k) → ℂ) :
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
        (radixTwoNormalisedFourier k f).1 j‖ ≤ 1 / (2 : ℝ) ^ (s + k) := by
  dsimp only
  let b := gaussianFFTPrecision k B s
  intro hf hx ht j
  have hb : 1 ≤ b := by dsimp [b, gaussianFFTPrecision]; omega
  have hbound := gaussian_fft_precision_budget k B s
  have hneg (i : Fin (2 ^ k)) :
      ‖gaussianScalarDecode b (gaussianDyadicFFT b k t x).values[i.val] -
        (radixTwoFourier k f).1 i‖ ≤ 1 / (2 : ℝ) ^ s :=
    (gaussian_dyadic_fft_error b k t x f B (2 / (2 : ℝ) ^ b) hb
      (Nat.cast_nonneg B) (by positivity) hf hx ht i).trans hbound
  refine ⟨hneg j, ?_, ?_⟩
  · exact (gaussian_dyadic_positive_fft_error b k t x f B (2 / (2 : ℝ) ^ b) hb
      (Nat.cast_nonneg B) (by positivity) hf hx ht j).trans hbound
  · simpa only [pow_add, div_div] using
      gaussian_dyadic_normalised_fft_transport b k t x f (1 / (2 : ℝ) ^ s) hneg j

/-- The computed integer defect is exactly the squared-modulus expression
of the computed sample, at the advertised dyadic denominator. -/
theorem gaussian_integer_defect_value (b s : ℕ) (u : GaussianDyadicScalar) :
    (gaussianIntegerDefect b s u : ℝ) / (2 : ℝ) ^ (2 * b + s) =
      1 + 1 / (2 : ℝ) ^ s - ‖gaussianScalarDecode b u‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [gaussianIntegerDefect, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, gaussianScalarDecode]
  rw [show 2 * b = b * 2 by omega, pow_add, pow_mul]
  field_simp

/-- A proved sample error leaves a positive floored defect, even at exact
saturation. This is a local arithmetic kernel consumed by G48 below. -/
theorem gaussian_integer_defect_positive (b s : ℕ) (u : GaussianDyadicScalar) (z : ℂ)
    (hz : ‖z‖ ≤ 1)
    (he : ‖gaussianScalarDecode b u - z‖ ≤ 1 / (2 : ℝ) ^ (s + 4)) :
    0 < gaussianIntegerDefect b s u ∧
    (1 / (2 : ℝ) ^ s) / 2 ≤
      (gaussianIntegerDefect b s u : ℝ) / (2 : ℝ) ^ (2 * b + s) ∧
    |(gaussianIntegerDefect b s u : ℝ) / (2 : ℝ) ^ (2 * b + s) -
      (1 + 1 / (2 : ℝ) ^ s - ‖z‖ ^ 2)| ≤ (1 / (2 : ℝ) ^ s) / 2 := by
  let η : ℝ := 1 / (2 : ℝ) ^ s
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact one_le_pow₀ (by norm_num)
  have hδ : 1 / (2 : ℝ) ^ (s + 4) = η / 16 := by
    dsimp [η]
    rw [pow_add]
    norm_num
    ring
  rw [hδ] at he
  have hs := squared_norm_error_of_norm_error z (gaussianScalarDecode b u) 1 (η / 16)
    (by positivity) hz (by rwa [norm_sub_rev])
  have hsmall : 2 * 1 * (η / 16) + (η / 16) ^ 2 ≤ η / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hη1 hη.le]
  have herr : |(gaussianIntegerDefect b s u : ℝ) / (2 : ℝ) ^ (2 * b + s) -
      (1 + η - ‖z‖ ^ 2)| ≤ η / 2 := by
    rw [gaussian_integer_defect_value]
    change |1 + η - ‖gaussianScalarDecode b u‖ ^ 2 - (1 + η - ‖z‖ ^ 2)| ≤ _
    rw [show 1 + η - ‖gaussianScalarDecode b u‖ ^ 2 - (1 + η - ‖z‖ ^ 2) =
      ‖z‖ ^ 2 - ‖gaussianScalarDecode b u‖ ^ 2 by ring, abs_sub_comm]
    exact hs.trans hsmall
  have hgap : η / 2 ≤ (gaussianIntegerDefect b s u : ℝ) / (2 : ℝ) ^ (2 * b + s) := by
    have hzsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    linarith [(abs_le.mp herr).1]
  refine ⟨?_, hgap, herr⟩
  have hd : 0 < (2 : ℝ) ^ (2 * b + s) := by positivity
  have hpos : (0 : ℝ) < (gaussianIntegerDefect b s u : ℝ) :=
    lt_of_lt_of_le (mul_pos (by positivity : (0 : ℝ) < η / 2) hd)
      ((le_div_iff₀ hd).mp hgap)
  exact_mod_cast hpos

/-- G48: the first actual integer FFT and its integer squared-defect stage
are accurate and strictly positive for every bounded original input, including
saturation. The subsequent logarithm and three FFT stages are not asserted. -/
theorem general_floor_integer_samples_positive
    (d k s : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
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
          (1 / (2 : ℝ) ^ s) / 2 := by
  dsimp only
  let b := gaussianFFTPrecision k 1 (s + 4)
  let bins : Fin (2 ^ k) → GaussianDyadicScalar :=
    fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0)
  let run := generalFloorIntegerSamples d k b t x
  intro hx ht j
  let z := (Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hf : ∀ i : Fin (2 ^ k), ‖generalFloorInputBins p k i‖ ≤ (1 : ℝ) := by
    intro i
    unfold generalFloorInputBins
    split_ifs with hi
    · exact general_floor_input_coefficient_bound d p hP ⟨i.val, hi⟩
    · simp
  have hdist : ∀ i : Fin (2 ^ k),
      ‖gaussianScalarDecode b (bins i) - generalFloorInputBins p k i‖ ≤ 2 / (2 : ℝ) ^ b := by
    intro i
    dsimp only [bins, generalFloorInputBins]
    split_ifs with hi
    · exact hx ⟨i.val, hi⟩
    · have hzero : gaussianScalarDecode b (0, 0) = 0 := by
        apply Complex.ext <;> simp [gaussianScalarDecode]
      rw [hzero, sub_self, norm_zero]
      positivity
  have hfft := (gaussian_dyadic_fft_precision k 1 (s + 4) t bins
    (generalFloorInputBins p k) (by simpa only [Nat.cast_one] using hf) hdist ht j).2.1
  change ‖gaussianScalarDecode b run.values[j.val] -
    (generalFloorRun p 0 k).inputSamples j‖ ≤ 1 / (2 : ℝ) ^ (s + 4) at hfft
  rw [general_floor_input_samples d k p hfit j] at hfft
  exact ⟨hfft, gaussian_integer_defect_positive b s run.values[j.val]
    ((generalFloorInput p).eval z) (hP z hz) hfft⟩

/-- Compatible twiddle tables exist at each precision; this mathematical
rounding specification is separate from a certified table-generation program. -/
theorem gaussian_rounded_twiddles_error (b k : ℕ) (level : Fin k)
    (j : Fin (2 ^ level.val)) :
    ‖gaussianScalarDecode b (gaussianRoundedTwiddles b k level j) -
      gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ) ^ b :=
  gaussian_scalar_round_error b _

@[simp] theorem gaussian_scalar_decode_real (b : ℕ) (n : ℤ) :
    gaussianScalarDecode b (n, 0) = (((n : ℝ) / (2 : ℝ) ^ b : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [gaussianScalarDecode, Complex.ofReal_re, Complex.ofReal_im, Int.cast_zero, zero_div]

/-- A decoded magnitude bound controls both stored integer numerators. -/
theorem gaussian_scalar_numerator_bound (b L : ℕ) (u : GaussianDyadicScalar)
    (hu : ‖gaussianScalarDecode b u‖ ≤ (L : ℝ)) :
    u.1.natAbs ≤ 2 ^ b * L ∧ u.2.natAbs ≤ 2 ^ b * L := by
  have hR : 0 < (2 : ℝ) ^ b := by positivity
  have component (n : ℤ) (hn : |(n : ℝ) / (2 : ℝ) ^ b| ≤ (L : ℝ)) :
      n.natAbs ≤ 2 ^ b * L := by
    rw [abs_div, abs_of_pos hR] at hn
    have hr : |(n : ℝ)| ≤ (2 : ℝ) ^ b * (L : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hR).mp hn
    have hi : |n| ≤ (2 : ℤ) ^ b * (L : ℤ) := by exact_mod_cast hr
    have hc : (n.natAbs : ℤ) ≤ ((2 ^ b * L : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hi
    exact_mod_cast hc
  exact ⟨component u.1 ((Complex.abs_re_le_norm _).trans hu),
    component u.2 ((Complex.abs_im_le_norm _).trans hu)⟩

/-- G49: the returned numerator magnitude bit lengths are bounded separately
from precision. This does not assert peak recursion space or total bit time. -/
theorem gaussian_dyadic_fft_output_bits
    (k B s : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) (f : Fin (2 ^ k) → ℂ) :
    let b := gaussianFFTPrecision k B s
    (∀ j, ‖f j‖ ≤ (B : ℝ)) →
    (∀ j, ‖gaussianScalarDecode b (x j) - f j‖ ≤ 2 / (2 : ℝ) ^ b) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode b (t level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ b) →
    ∀ j : Fin (2 ^ k),
      let v := (gaussianDyadicFFT b k t x).values[j.val]
      v.1.natAbs.size ≤ b + k + (B + 1).size ∧
      v.2.natAbs.size ≤ b + k + (B + 1).size := by
  dsimp only
  let b := gaussianFFTPrecision k B s
  intro hf hx ht j
  let v := (gaussianDyadicFFT b k t x).values[j.val]
  have he := (gaussian_dyadic_fft_precision k B s t x f hf hx ht j).1
  have hs : 1 / (2 : ℝ) ^ s ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hN : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hn : ‖gaussianScalarDecode b v‖ ≤ ((2 ^ k * (B + 1) : ℕ) : ℝ) := by
    have hh := norm_le_norm_sub_add (gaussianScalarDecode b v) ((radixTwoFourier k f).1 j)
    have hr := gaussian_fft_reference_norm k f B hf j
    push_cast
    nlinarith only [hh, he, hs, hN, hr]
  have hnum := gaussian_scalar_numerator_bound b (2 ^ k * (B + 1)) v hn
  have hstrict : 2 ^ b * (2 ^ k * (B + 1)) < 2 ^ (b + k + (B + 1).size) := by
    calc
      _ = 2 ^ (b + k) * (B + 1) := by rw [pow_add]; ring
      _ < 2 ^ (b + k) * 2 ^ (B + 1).size :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self (B + 1)) (by positivity)
      _ = _ := (pow_add _ _ _).symm
  exact ⟨Nat.size_le.mpr (hnum.1.trans_lt hstrict), Nat.size_le.mpr (hnum.2.trans_lt hstrict)⟩

/-- The executable shared-power loop equals the finite Taylor sum. -/
theorem gaussian_log_series_value (x : ℚ) (n : ℕ) :
    (gaussianLogSeriesRun x n).1 = x ^ n ∧
    (gaussianLogSeriesRun x n).2 = ∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1 : ℕ) := by
  induction n with
  | zero => simp [gaussianLogSeriesRun]
  | succ n ih =>
    simp [gaussianLogSeriesRun, ih.1, ih.2, Finset.sum_range_succ, pow_succ]

private theorem gaussian_log_series_cast (x : ℚ) (n : ℕ) :
    ((gaussianLogSeriesRun x n).2 : ℝ) =
      ∑ i ∈ Finset.range n, (x : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
  rw [(gaussian_log_series_value x n).2]
  push_cast
  rfl

/-- Uniform remainder on the reduced interval, including both endpoints.
This applies the fixed Mathlib Taylor remainder, not a supplied error oracle. -/
theorem gaussian_log_series_error (x : ℚ) (n : ℕ)
    (hx0 : (0 : ℝ) ≤ x) (hxhalf : (x : ℝ) ≤ 1 / 2) :
    |((gaussianLogSeriesRun x n).2 : ℝ) + Real.log (1 - (x : ℝ))| ≤
      1 / (2 : ℝ) ^ n := by
  have hx1 : |(x : ℝ)| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 n
  rw [abs_of_nonneg hx0] at h
  rw [gaussian_log_series_cast]
  apply h.trans
  have hp := pow_le_pow_left₀ hx0 hxhalf (n + 1)
  have hm := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - (x : ℝ) by linarith)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)
  have ht : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / (2 : ℝ) ^ n) * (1 - (x : ℝ)) := by
    simpa only [pow_succ, div_pow, one_pow] using hm
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < 1 - (x : ℝ))).mpr
  exact hp.trans ht

/-- Binary length performs the range reduction without real logarithms. -/
theorem gaussian_log_range (v : ℕ) (hv : 0 < v) :
    (1 / 2 : ℝ) ≤ (v : ℝ) / (2 : ℝ) ^ v.size ∧
      (v : ℝ) / (2 : ℝ) ^ v.size < 1 := by
  have hm : 0 < v.size := Nat.size_pos.mpr hv
  have hlo : 2 ^ (v.size - 1) ≤ v := Nat.lt_size.mp (by omega)
  have hhi : v < 2 ^ v.size := Nat.lt_size_self v
  have htwice : 2 ^ v.size ≤ 2 * v := by
    calc
      _ = 2 ^ (v.size - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (v.size - 1) := by rw [pow_succ]; omega
      _ ≤ 2 * v := Nat.mul_le_mul_left 2 hlo
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    have hreal : (2 : ℝ) ^ v.size ≤ 2 * (v : ℝ) := by exact_mod_cast htwice
    linarith
  · apply (div_lt_one (by positivity)).mpr
    exact_mod_cast hhi

private theorem gaussian_log_cutoff_budget (e v s : ℕ) :
    (1 + |(v.size : ℝ) - (e : ℝ)|) / (2 : ℝ) ^ gaussianLogTerms e v s ≤
      1 / (2 : ℝ) ^ s := by
  let C := v.size + e + 1
  have hc : 1 + |(v.size : ℝ) - (e : ℝ)| ≤ (C : ℝ) := by
    have ha : |(v.size : ℝ) - (e : ℝ)| ≤ (v.size : ℝ) + (e : ℝ) :=
      abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ v.size by positivity],
        by linarith [show (0 : ℝ) ≤ e by positivity]⟩
    dsimp [C]
    push_cast
    linarith
  have hnat : C * 2 ^ s ≤ 2 ^ gaussianLogTerms e v s := by
    calc
      _ ≤ 2 ^ C.size * 2 ^ s := Nat.mul_le_mul_right _ (Nat.lt_size_self C).le
      _ = 2 ^ (s + C.size) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp [gaussianLogTerms, C]; omega)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hr : (C : ℝ) * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ gaussianLogTerms e v s := by
    exact_mod_cast hnat
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right hc (by positivity)).trans hr

/-- G50: the actual finite rational log has its advertised absolute accuracy.
The output and cutoff read only the positive integer and denominator exponent. -/
theorem gaussian_log_approx_error (e v s : ℕ) (hv : 0 < v) :
    |(gaussianLogApprox e v s : ℝ) - Real.log ((v : ℝ) / (2 : ℝ) ^ e)| ≤
      1 / (2 : ℝ) ^ s := by
  let n := gaussianLogTerms e v s
  let r : ℝ := (v : ℝ) / (2 : ℝ) ^ v.size
  let x : ℚ := 1 - (v : ℚ) / 2 ^ v.size
  let a : ℝ := (gaussianLogSeriesRun x n).2
  let c : ℝ := (gaussianLogSeriesRun (1 / 2) n).2
  let w : ℝ := (v.size : ℝ) - (e : ℝ)
  have hxr : (x : ℝ) = 1 - r := by dsimp [x, r]; push_cast; rfl
  have hr := gaussian_log_range v hv
  have ha := gaussian_log_series_error x n (by rw [hxr]; linarith [hr.2])
    (by rw [hxr]; linarith [hr.1])
  have hlogr : 1 - (x : ℝ) = r := by rw [hxr]; ring
  rw [hlogr] at ha
  have hc : |c - Real.log 2| ≤ 1 / (2 : ℝ) ^ n := by
    have h := gaussian_log_series_error (1 / 2) n (by norm_num) (by norm_num)
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    rw [one_div (2 : ℝ), Real.log_inv] at h
    exact h
  have hidentity : Real.log ((v : ℝ) / (2 : ℝ) ^ e) = Real.log r + w * Real.log 2 := by
    dsimp [r, w]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  have hvalue : (gaussianLogApprox e v s : ℝ) = -a + w * c := by
    dsimp [gaussianLogApprox, a, c, x, n, w]
    push_cast
    rfl
  rw [hvalue, hidentity]
  calc
    _ = |-(a + Real.log r) + w * (c - Real.log 2)| := by congr 1; ring
    _ ≤ |a + Real.log r| + |w| * |c - Real.log 2| := by
      simpa only [abs_neg, abs_mul] using abs_add_le (-(a + Real.log r)) (w * (c - Real.log 2))
    _ ≤ 1 / (2 : ℝ) ^ n + |w| * (1 / (2 : ℝ) ^ n) :=
      add_le_add ha (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
    _ = (1 + |w|) / (2 : ℝ) ^ n := by ring
    _ ≤ _ := gaussian_log_cutoff_budget e v s

/-- The executable rational conversion equals mathematical downward rounding. -/
theorem gaussian_rational_round_eq_floor (b : ℕ) (q : ℚ) :
    gaussianRationalRound b q = Int.floor ((2 : ℝ) ^ b * (q : ℝ)) := by
  have h := (Int.floor_div_natCast ((((2 : ℤ) ^ b * q.num : ℤ) : ℝ)) q.den).symm
  simp only [Int.floor_intCast] at h
  change gaussianRationalRound b q = _ at h
  rw [h]
  congr 1
  rw [Rat.cast_def]
  push_cast
  ring

/-- Actual rational-to-dyadic integer division has one real-component ulp error. -/
theorem gaussian_rational_round_error (b : ℕ) (q : ℚ) :
    |(gaussianRationalRound b q : ℝ) / (2 : ℝ) ^ b - (q : ℝ)| ≤ 1 / (2 : ℝ) ^ b := by
  rw [gaussian_rational_round_eq_floor, abs_sub_comm]
  exact dyadic_real_round_error b (q : ℝ)

/-- Keep separate rational approximation and final integer-rounding budgets. -/
theorem gaussian_dyadic_log_error_split (e v b : ℕ) (hv : 0 < v) :
    ‖gaussianScalarDecode b (gaussianDyadicLog e v b) -
      ((Real.log ((v : ℝ) / (2 : ℝ) ^ e) : ℝ) : ℂ)‖ ≤
        1 / (2 : ℝ) ^ b + 1 / (2 : ℝ) ^ (b + 2) := by
  rw [gaussianDyadicLog, gaussian_scalar_decode_real, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |(gaussianRationalRound b (gaussianLogApprox e v (b + 2)) : ℝ) / (2 : ℝ) ^ b -
          (gaussianLogApprox e v (b + 2) : ℝ)| +
        |(gaussianLogApprox e v (b + 2) : ℝ) - Real.log ((v : ℝ) / (2 : ℝ) ^ e)| :=
      abs_sub_le _ _ _
    _ ≤ 1 / (2 : ℝ) ^ b + 1 / (2 : ℝ) ^ (b + 2) :=
      add_le_add (gaussian_rational_round_error b _) (gaussian_log_approx_error e v (b + 2) hv)

/-- G51: executable log and integer rounding meet the local integer-FFT budget. -/
theorem gaussian_dyadic_log_error (e v b : ℕ) (hv : 0 < v) :
    ‖gaussianScalarDecode b (gaussianDyadicLog e v b) -
      ((Real.log ((v : ℝ) / (2 : ℝ) ^ e) : ℝ) : ℂ)‖ ≤ 2 / (2 : ℝ) ^ b := by
  apply (gaussian_dyadic_log_error_split e v b hv).trans
  rw [pow_add]
  have hR : 0 < (2 : ℝ) ^ b := by positivity
  apply (le_div_iff₀ hR).mpr
  field_simp
  norm_num

/-- A positive lower bound controls log sensitivity on both sides. -/
theorem gaussian_log_lipschitz (x y a : ℝ) (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  have upper (x y : ℝ) (hx : a ≤ x) (hy : a ≤ y) :
      Real.log x - Real.log y ≤ |x - y| / a := by
    have hx0 := ha.trans_le hx
    have hy0 := ha.trans_le hy
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg (abs_nonneg (x - y)) ha.le)
    rw [div_mul_cancel₀ _ ha.ne'] at hmul
    have hquot : x / y ≤ 1 + |x - y| / a := by
      apply (div_le_iff₀ hy0).mpr
      nlinarith [le_abs_self (x - y)]
    linarith
  have hxy := upper x y hx hy
  have hyx := upper y x hy hx
  rw [abs_sub_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, hxy⟩

/-- Parameterised first-stage accuracy, so later log sensitivity can
request a smaller sample error than G48's positivity-only budget. -/
theorem general_floor_integer_sample_error (d k r : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    let a := gaussianFFTPrecision k 1 r
    (∀ i, ‖gaussianScalarDecode a (x i) - p i‖ ≤ 2 / (2 : ℝ) ^ a) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode a (t level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ a) →
    ∀ j : Fin (2 ^ k),
      ‖gaussianScalarDecode a (generalFloorIntegerSamples d k a t x).values[j.val] -
        (generalFloorInput p).eval
          ((Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val)‖ ≤
            1 / (2 : ℝ) ^ r := by
  dsimp only
  let a := gaussianFFTPrecision k 1 r
  let bins : Fin (2 ^ k) → GaussianDyadicScalar :=
    fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0)
  intro hx ht j
  have hf : ∀ i : Fin (2 ^ k), ‖generalFloorInputBins p k i‖ ≤ (1 : ℝ) := by
    intro i
    unfold generalFloorInputBins
    split_ifs with hi
    · exact general_floor_input_coefficient_bound d p hP ⟨i.val, hi⟩
    · simp
  have hdist : ∀ i : Fin (2 ^ k),
      ‖gaussianScalarDecode a (bins i) - generalFloorInputBins p k i‖ ≤ 2 / (2 : ℝ) ^ a := by
    intro i
    dsimp only [bins, generalFloorInputBins]
    split_ifs with hi
    · exact hx ⟨i.val, hi⟩
    · simp only [gaussian_scalar_decode_real, Int.cast_zero, zero_div, Complex.ofReal_zero,
        sub_self, norm_zero]
      positivity
  have h := (gaussian_dyadic_fft_precision k 1 r t bins (generalFloorInputBins p k)
    (by simpa only [Nat.cast_one] using hf) hdist ht j).2.1
  change ‖gaussianScalarDecode a (generalFloorIntegerSamples d k a t x).values[j.val] -
    (generalFloorRun p 0 k).inputSamples j‖ ≤ _ at h
  rwa [general_floor_input_samples d k p hfit j] at h

/-- Finite log of an actually computed defect, with sample uncertainty
transported to the true floored log. The sample premise is discharged by G52. -/
theorem gaussian_integer_log_of_sample (a s b : ℕ) (u : GaussianDyadicScalar) (z : ℂ)
    (hz : ‖z‖ ≤ 1)
    (he : ‖gaussianScalarDecode a u - z‖ ≤ 1 / (2 : ℝ) ^ (s + b + 6)) :
    0 < gaussianIntegerDefect a s u ∧
    ‖gaussianScalarDecode b (gaussianDyadicLog (2 * a + s)
        (gaussianIntegerDefect a s u).toNat b) -
      ((Real.log (1 + 1 / (2 : ℝ) ^ s - ‖z‖ ^ 2) : ℝ) : ℂ)‖ ≤ 2 / (2 : ℝ) ^ b := by
  let η : ℝ := 1 / (2 : ℝ) ^ s
  let T : ℝ := 1 / (2 : ℝ) ^ b
  let δ : ℝ := 1 / (2 : ℝ) ^ (s + b + 6)
  let v := gaussianIntegerDefect a s u
  let q : ℝ := (v.toNat : ℝ) / (2 : ℝ) ^ (2 * a + s)
  let F : ℝ := 1 + η - ‖z‖ ^ 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hδeq : δ = η * T / 64 := by
    dsimp [δ, η, T]
    rw [pow_add, pow_add]
    norm_num
    ring
  have hcoarse : δ ≤ 1 / (2 : ℝ) ^ (s + 4) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hpos := gaussian_integer_defect_positive a s u z hz (he.trans hcoarse)
  have hv : (v.toNat : ℝ) = (v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hpos.1.le
  have hq : q = 1 + η - ‖gaussianScalarDecode a u‖ ^ 2 := by
    dsimp [q]
    rw [hv, gaussian_integer_defect_value]
  have hgap : η / 2 ≤ q := by dsimp [q]; rw [hv]; exact hpos.2.1
  have hF : η / 2 ≤ F := by
    dsimp [F]
    nlinarith [norm_nonneg z]
  have hs := squared_norm_error_of_norm_error z (gaussianScalarDecode a u) 1 δ hδ hz
    (by rwa [norm_sub_rev])
  have hdiff : |q - F| ≤ 3 * δ := by
    rw [hq]
    dsimp only [F]
    rw [show 1 + η - ‖gaussianScalarDecode a u‖ ^ 2 - (1 + η - ‖z‖ ^ 2) =
      ‖z‖ ^ 2 - ‖gaussianScalarDecode a u‖ ^ 2 by ring, abs_sub_comm]
    exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hδ1 hδ])
  have hlog : |Real.log q - Real.log F| ≤ T / 4 := by
    apply (gaussian_log_lipschitz q F (η / 2) (by positivity) hgap hF).trans
    calc
      _ ≤ (3 * δ) / (η / 2) := div_le_div_of_nonneg_right hdiff (by positivity)
      _ ≤ T / 4 := by rw [hδeq]; field_simp; nlinarith
  have hvI : 0 < v := hpos.1
  have happrox := gaussian_dyadic_log_error_split (2 * a + s) v.toNat b (by omega)
  have hqtr : 1 / (2 : ℝ) ^ (b + 2) = T / 4 := by
    dsimp [T]
    rw [pow_add]
    norm_num
    ring
  refine ⟨hpos.1, ?_⟩
  calc
    _ = ‖(gaussianScalarDecode b (gaussianDyadicLog (2 * a + s) v.toNat b) - (Real.log q : ℂ)) +
        ((Real.log q : ℂ) - (Real.log F : ℂ))‖ := by congr 1; ring
    _ ≤ ‖gaussianScalarDecode b (gaussianDyadicLog (2 * a + s) v.toNat b) - (Real.log q : ℂ)‖ +
        ‖(Real.log q : ℂ) - (Real.log F : ℂ)‖ := norm_add_le _ _
    _ ≤ (T + 1 / (2 : ℝ) ^ (b + 2)) + T / 4 := add_le_add happrox (by
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hlog)
    _ ≤ _ := by
      rw [hqtr, show 2 / (2 : ℝ) ^ b = 2 * T by dsimp [T]; ring]
      linarith

/-- G52: first integer FFT plus executed finite log, with original-input
accuracy rather than accuracy only relative to the computed defect. -/
theorem general_floor_integer_log_samples_error
    (d k s b : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    let a := gaussianFFTPrecision k 1 (s + b + 6)
    (∀ i, ‖gaussianScalarDecode a (x i) - p i‖ ≤ 2 / (2 : ℝ) ^ a) →
    (∀ (level : Fin k) (j : Fin (2 ^ level.val)),
      ‖gaussianScalarDecode a (t level j) - gaussianExactTwiddle level.val j‖ ≤
        2 / (2 : ℝ) ^ a) →
    ∀ j : Fin (2 ^ k),
      0 < gaussianIntegerDefect a s (generalFloorIntegerSamples d k a t x).values[j.val] ∧
      ‖gaussianScalarDecode b (generalFloorIntegerLogSamples d k s b t x)[j.val] -
        generalFloorLogReference k s p j‖ ≤ 2 / (2 : ℝ) ^ b := by
  dsimp only
  let a := gaussianFFTPrecision k 1 (s + b + 6)
  intro hx ht j
  have he := general_floor_integer_sample_error d k (s + b + 6) t x p hfit hP hx ht j
  let z := (Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val
  have hz : ‖z‖ = 1 := by dsimp [z]; rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  have h := gaussian_integer_log_of_sample a s b
    (generalFloorIntegerSamples d k a t x).values[j.val] ((generalFloorInput p).eval z)
    (hP z hz) he
  refine ⟨h.1, ?_⟩
  simpa only [generalFloorIntegerLogSamples, Vector.getElem_map, generalFloorLogReference] using h.2

/-- The original floored log has a degree-independent magnitude budget.
The logarithm remains defined even when the original input saturates. -/
theorem gaussian_floor_log_bound (s : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    |Real.log (1 + 1 / (2 : ℝ) ^ s - ‖z‖ ^ 2)| ≤ (s : ℝ) + 1 := by
  let η : ℝ := 1 / (2 : ℝ) ^ s
  let F : ℝ := 1 + η - ‖z‖ ^ 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hlo : η ≤ F := by dsimp [F]; nlinarith [norm_nonneg z]
  have hhi : F ≤ 2 := by dsimp [F]; nlinarith [sq_nonneg ‖z‖]
  have hF : 0 < F := hη.trans_le hlo
  have hl2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlower := Real.log_le_log hη hlo
  have hupper := (Real.log_le_log hF hhi).trans hl2
  have hηlog : Real.log η = -(s : ℝ) * Real.log 2 := by
    dsimp [η]
    rw [one_div, Real.log_inv, Real.log_pow]
    ring
  rw [hηlog] at hlower
  have hm := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ s by positivity)
  change |Real.log F| ≤ _
  exact abs_le.mpr ⟨by nlinarith, by linarith [show (0 : ℝ) ≤ s by positivity]⟩

/-- G53: the second actual integer FFT consumes the first stage's finite log
values and approximates the original floored log Fourier coefficients. -/
theorem general_floor_integer_log_fft_error
    (d k s u : ℕ) (firstTable logTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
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
          1 / (2 : ℝ) ^ (u + k) := by
  dsimp only
  let b := gaussianFFTPrecision k (s + 1) u
  let logs := generalFloorIntegerLogSamples d k s b firstTable x
  intro hx htFirst htLog j
  have he : ∀ i : Fin (2 ^ k),
      ‖gaussianScalarDecode b logs[i.val] - generalFloorLogReference k s p i‖ ≤ 2 / (2 : ℝ) ^ b :=
    fun i => (general_floor_integer_log_samples_error d k s b firstTable x p hfit hP hx htFirst i).2
  have hf : ∀ i : Fin (2 ^ k), ‖generalFloorLogReference k s p i‖ ≤ ((s + 1 : ℕ) : ℝ) := by
    intro i
    rw [generalFloorLogReference, Complex.norm_real, Real.norm_eq_abs, Nat.cast_add, Nat.cast_one]
    apply gaussian_floor_log_bound s _ (hP _ ?_)
    rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  exact (gaussian_dyadic_fft_precision k (s + 1) u logTable (fun i => logs[i.val])
    (generalFloorLogReference k s p) hf he htLog j).2.2

/-- G54: integer half-spectrum projection introduces no roundoff. -/
theorem gaussian_half_bins_exact (b k : ℕ) (v : Vector GaussianDyadicScalar (2 ^ k))
    (j : Fin (2 ^ k)) :
    gaussianScalarDecode (b + 1) (gaussianHalfBins k v)[j.val] =
      gaussianHalfReference k (fun i => gaussianScalarDecode b v[i.val]) j := by
  simp only [gaussianHalfBins, Vector.getElem_ofFn, gaussianHalfReference]
  split_ifs with hzero hkeep
  · simpa only [pow_one] using gaussian_scalar_decode_shift b 1 v[j.val]
  · rw [gaussian_scalar_decode_shift, gaussian_scalar_decode_add]
    norm_num only [pow_one]
    ring
  · simp only [gaussian_scalar_decode_real, Int.cast_zero, zero_div, Complex.ofReal_zero]

/-- Both the DC half-weight and the retained unit weights are contractions. -/
theorem gaussian_half_reference_error (k : ℕ) (f g : Fin (2 ^ k) → ℂ)
    (E : ℝ) (hE : 0 ≤ E) (h : ∀ j, ‖f j - g j‖ ≤ E) (j : Fin (2 ^ k)) :
    ‖gaussianHalfReference k f j - gaussianHalfReference k g j‖ ≤ E := by
  simp only [gaussianHalfReference]
  split_ifs with hzero hkeep
  · rw [← mul_sub, norm_mul, norm_inv]
    norm_num only [Complex.norm_ofNat]
    calc
      _ ≤ (1 / 2 : ℝ) * E := mul_le_mul_of_nonneg_left (h j) (by positivity)
      _ ≤ E := by linarith
  · exact h j
  · simpa using hE

/-- A normalised exact FFT does not amplify the input sup norm. -/
theorem gaussian_normalised_fft_norm (k : ℕ) (f : Fin (2 ^ k) → ℂ) (B : ℝ)
    (hf : ∀ j, ‖f j‖ ≤ B) (j : Fin (2 ^ k)) :
    ‖(radixTwoNormalisedFourier k f).1 j‖ ≤ B := by
  change ‖(2 ^ k : ℂ)⁻¹ * (radixTwoFourier k f).1 j‖ ≤ B
  rw [norm_mul, norm_inv, norm_pow]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * B) :=
      mul_le_mul_of_nonneg_left (gaussian_fft_reference_norm k f B hf j) (by positivity)
    _ = B := by field_simp

/-- Half-spectrum weights preserve a nonnegative coefficient norm bound. -/
theorem gaussian_half_reference_norm (k : ℕ) (f : Fin (2 ^ k) → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ j, ‖f j‖ ≤ B) (j : Fin (2 ^ k)) :
    ‖gaussianHalfReference k f j‖ ≤ B := by
  have h := gaussian_half_reference_error k f (fun _ => 0) B hB
    (by simpa only [sub_zero] using hf) j
  simpa only [gaussianHalfReference, mul_zero, ite_self, sub_zero] using h

/-- The original floored log supplies the magnitude budget for all FFT stages. -/
theorem gaussian_floor_log_reference_bound (d k s : ℕ) (p : Fin (d + 1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (j : Fin (2 ^ k)) : ‖generalFloorLogReference k s p j‖ ≤ ((s + 1 : ℕ) : ℝ) := by
  rw [generalFloorLogReference, Complex.norm_real, Real.norm_eq_abs, Nat.cast_add, Nat.cast_one]
  apply gaussian_floor_log_bound s _ (hP _ ?_)
  rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- Finer dyadic precision never increases an absolute local roundoff budget. -/
theorem gaussian_round_budget_mono (a b : ℕ) (hab : a ≤ b) :
    2 / (2 : ℝ) ^ b ≤ 2 / (2 : ℝ) ^ a := by
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hab)

/-- G55: all three executed integer transforms and the exact projection
approximate the existing half-spectrum execution on the original floored log. -/
theorem general_floor_integer_half_error
    (d k s u : ℕ) (firstTable logTable halfTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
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
        (sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j‖ ≤ 1 / (2 : ℝ) ^ u := by
  dsimp only
  let r := gaussianFFTPrecision k (s + 1) u
  let b := gaussianFFTPrecision k (s + 1) r
  let c := b + k + 1
  let second := generalFloorIntegerLogFFT d k s r firstTable logTable x
  let L := generalFloorLogReference k s p
  let coeff := (radixTwoNormalisedFourier k L).1
  let bins := gaussianHalfBins k second.values
  let f := gaussianHalfReference k coeff
  let D : ℝ := 2 / (2 : ℝ) ^ r
  intro hx htFirst htLog htHalf j
  have hcb : r ≤ c := by dsimp [c, b, gaussianFFTPrecision]; omega
  have hc : 1 ≤ c := by dsimp [c]; omega
  have hlocal : 2 / (2 : ℝ) ^ c ≤ D := gaussian_round_budget_mono r c hcb
  have hprev : 1 / (2 : ℝ) ^ (r + k) ≤ D := by
    calc
      _ ≤ 1 / (2 : ℝ) ^ r := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (by positivity)
  have he (i : Fin (2 ^ k)) : ‖gaussianScalarDecode c bins[i.val] - f i‖ ≤ D := by
    rw [show c = (b + k) + 1 from rfl, gaussian_half_bins_exact]
    exact (gaussian_half_reference_error k (fun l => gaussianScalarDecode (b + k) second.values[l.val])
      coeff (1 / (2 : ℝ) ^ (r + k)) (by positivity)
      (general_floor_integer_log_fft_error d k s r firstTable logTable x p hfit hP hx htFirst htLog) i).trans hprev
  have hf : ∀ i, ‖f i‖ ≤ ((s + 1 : ℕ) : ℝ) :=
    gaussian_half_reference_norm k coeff (s + 1 : ℕ) (by positivity)
      (gaussian_normalised_fft_norm k L (s + 1 : ℕ) (gaussian_floor_log_reference_bound d k s p hP))
  have h := gaussian_dyadic_positive_fft_error c k halfTable (fun i => bins[i.val]) f
    (s + 1 : ℕ) D hc (by positivity) (by dsimp [D]; positivity) hf he htHalf j
  apply h.trans
  calc
    _ ≤ (3 : ℝ) ^ k * (D + (k : ℝ) * (((s + 1 : ℕ) : ℝ) + 1) * D) := by
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact add_le_add (le_refl D) (mul_le_mul_of_nonneg_left hlocal
        (by positivity : 0 ≤ (k : ℝ) * (((s + 1 : ℕ) : ℝ) + 1)))
    _ ≤ _ := gaussian_fft_precision_budget k (s + 1) u



/-- The finite rational loop has exactly the usual complex Taylor terms. -/
theorem gaussian_exp_series_value (z : GaussianRat) (n : ℕ) :
    gaussianRatComplex (gaussianExpSeriesRun z n).1 = gaussianRatComplex z ^ n / (n.factorial : ℂ) ∧
    gaussianRatComplex (gaussianExpSeriesRun z n).2 =
      ∑ i ∈ Finset.range n, gaussianRatComplex z ^ i / (i.factorial : ℂ) := by
  induction n with
  | zero => simp [gaussianExpSeriesRun]
  | succ n ih =>
    simp only [gaussianExpSeriesRun, complex_gmul, complex_gadd, ih.1, ih.2]
    constructor
    · simp only [gaussianRatComplex, Rat.cast_zero, zero_mul, add_zero,
        Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp
    · rw [Finset.sum_range_succ]

/-- The complex interpretation of rational dyadic coordinates agrees with
the same integer decoder; it is not an additional real-number input. -/
theorem gaussian_rat_dyadic_decode (a : ℕ) (x : GaussianDyadicScalar) :
    gaussianRatComplex ((x.1 : ℚ) / 2 ^ a, (x.2 : ℚ) / 2 ^ a) = gaussianScalarDecode a x := by
  apply Complex.ext <;>
    simp only [gaussianRatComplex, gaussianScalarDecode, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero] <;>
    push_cast <;> rfl

/-- Range reduction needs only the advertised input magnitude bound. -/
theorem gaussian_exp_scale_bound (B : ℕ) : 2 * B ≤ 2 ^ gaussianExpScale B := by
  unfold gaussianExpScale
  rw [pow_succ]
  have h := Nat.lt_size_self (B + 1)
  omega

/-- On the half-unit ball the exact complex exp is bounded by two. -/
theorem gaussian_exp_half_norm (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : ‖Complex.exp z‖ ≤ 2 := by
  calc
    _ ≤ Real.exp ‖z‖ := Complex.norm_exp_le_exp_norm z
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hz
    _ ≤ 2 := by
      have h := Real.exp_bound_div_one_sub_of_interval
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      norm_num at h
      exact h

/-- The executed Taylor sum has a geometric error on the reduced ball. -/
theorem gaussian_exp_series_error (z : GaussianRat) (n : ℕ)
    (hz : ‖gaussianRatComplex z‖ ≤ 1 / 2) :
    ‖gaussianRatComplex (gaussianExpSeriesRun z n).2 - Complex.exp (gaussianRatComplex z)‖ ≤
      2 / (2 : ℝ) ^ n := by
  rw [(gaussian_exp_series_value z n).2, norm_sub_rev]
  have he : Real.exp ‖gaussianRatComplex z‖ ≤ 2 := by
    apply (Real.exp_le_exp.mpr hz).trans
    have h := Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    norm_num at h
    exact h
  calc
    _ ≤ ‖gaussianRatComplex z‖ ^ n * Real.exp ‖gaussianRatComplex z‖ :=
      Complex.norm_exp_sub_sum_le_norm_mul_exp _ n
    _ ≤ (1 / 2 : ℝ) ^ n * 2 :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n) he (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [div_pow, one_pow]; ring

/-- Conservative power sensitivity used for the actual repeated-squaring
output. It bounds a power, without charging the implementation as n multiplies. -/
theorem gaussian_complex_power_error (z w : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hz : ‖z‖ ≤ 3) (hw : ‖w‖ ≤ 3) (he : ‖z - w‖ ≤ E) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * (3 : ℝ) ^ n * E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    rw [show z ^ n * z - w ^ n * w = (z ^ n - w ^ n) * z + w ^ n * (z - w) by ring]
    have hn : ‖w ^ n‖ ≤ (3 : ℝ) ^ n := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hw n
    calc
      _ ≤ ‖(z ^ n - w ^ n) * z‖ + ‖w ^ n * (z - w)‖ := norm_add_le _ _
      _ ≤ ((n : ℝ) * (3 : ℝ) ^ n * E) * 3 + (3 : ℝ) ^ n * E := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul ih hz (norm_nonneg _) (by positivity))
          (mul_le_mul hn he (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        nlinarith [show (0 : ℝ) ≤ 3 ^ n * E by positivity]

/-- Integer arithmetic budgets both Taylor truncation and power sensitivity. -/
theorem gaussian_exp_cutoff_budget (B s : ℕ) :
    ((2 ^ gaussianExpScale B : ℕ) : ℝ) * (3 : ℝ) ^ (2 ^ gaussianExpScale B) *
      (2 / (2 : ℝ) ^ gaussianExpTerms B s) ≤ 1 / (2 : ℝ) ^ s := by
  let h := gaussianExpScale B
  let m := 2 ^ h
  have h3 : (3 : ℕ) ^ m ≤ 2 ^ (2 * m) := by
    calc
      _ ≤ ((2 : ℕ) ^ 2) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      _ = _ := by rw [← pow_mul]
  have hn : m * 3 ^ m * 2 * 2 ^ s ≤ 2 ^ gaussianExpTerms B s := by
    calc
      _ ≤ m * 2 ^ (2 * m) * 2 * 2 ^ s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left m h3))
      _ = 2 ^ (s + 2 * m + h + 1) := by dsimp [m]; simp only [pow_add, pow_one]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp [gaussianExpTerms, m, h]; omega)
  have hr : (m : ℝ) * (3 : ℝ) ^ m * 2 * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ gaussianExpTerms B s := by
    exact_mod_cast hn
  calc
    _ = ((m : ℝ) * (3 : ℝ) ^ m * 2) / (2 : ℝ) ^ gaussianExpTerms B s := by ring
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by simpa only [one_mul] using hr)

/-- G56: finite rational Taylor evaluation followed by the actual existing
squareLoop computes exp to the requested absolute tolerance. -/
theorem gaussian_exp_approx_error (a B s : ℕ) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode a x‖ ≤ (B : ℝ)) :
    ‖gaussianRatComplex (gaussianExpApprox a x B s) - Complex.exp (gaussianScalarDecode a x)‖ ≤
      1 / (2 : ℝ) ^ s := by
  let h := gaussianExpScale B
  let n := gaussianExpTerms B s
  let z : GaussianRat := ((x.1 : ℚ) / 2 ^ (a + h), (x.2 : ℚ) / 2 ^ (a + h))
  let q := (gaussianExpSeriesRun z n).2
  have hid : gaussianRatComplex z = (2 ^ h : ℂ)⁻¹ * gaussianScalarDecode a x := by
    rw [gaussian_rat_dyadic_decode, gaussian_scalar_decode_shift]
  have hz : ‖gaussianRatComplex z‖ ≤ 1 / 2 := by
    rw [hid, norm_mul, norm_inv, norm_pow]
    norm_num only [Complex.norm_ofNat]
    calc
      _ ≤ ((2 : ℝ) ^ h)⁻¹ * (B : ℝ) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ _ := by
        rw [← div_eq_inv_mul]
        apply (div_le_iff₀ (by positivity)).mpr
        have hscale : 2 * (B : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast gaussian_exp_scale_bound B
        linarith
  have he := gaussian_exp_series_error z n hz
  have hn : 1 ≤ n := by dsimp [n, gaussianExpTerms]; omega
  have hsmall : 2 / (2 : ℝ) ^ n ≤ 1 := gaussian_round_unit_le_one n hn
  have href := gaussian_exp_half_norm (gaussianRatComplex z) hz
  have hq : ‖gaussianRatComplex q‖ ≤ 3 := by
    have hh := norm_le_norm_sub_add (gaussianRatComplex q) (Complex.exp (gaussianRatComplex z))
    linarith
  have hexp : Complex.exp (gaussianRatComplex z) ^ (2 ^ h) = Complex.exp (gaussianScalarDecode a x) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hid]
    push_cast
    field_simp
  change ‖gaussianRatComplex (squareLoop q h).1 - Complex.exp (gaussianScalarDecode a x)‖ ≤ _
  rw [(squareLoop_value_and_counts q h).1, ← hexp]
  exact (gaussian_complex_power_error (gaussianRatComplex q) (Complex.exp (gaussianRatComplex z))
    (2 / (2 : ℝ) ^ n) (by positivity) hq (by linarith) he (2 ^ h)).trans
      (gaussian_exp_cutoff_budget B s)

/-- A sharper two-coordinate roundoff bound leaves room for finite exp
truncation while retaining the same two-ulp complex FFT input budget. -/
theorem gaussian_scalar_round_error_sharp (b : ℕ) (z : ℂ) :
    ‖gaussianScalarDecode b (gaussianScalarRound b z) - z‖ ≤ (3 / 2 : ℝ) / (2 : ℝ) ^ b := by
  let D : ℝ := 1 / (2 : ℝ) ^ b
  let w := gaussianScalarDecode b (gaussianScalarRound b z) - z
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hre : |w.re| ≤ D := by
    dsimp [w, gaussianScalarDecode, gaussianScalarRound]
    rw [abs_sub_comm]
    exact dyadic_real_round_error b z.re
  have him : |w.im| ≤ D := by
    dsimp [w, gaussianScalarDecode, gaussianScalarRound]
    rw [abs_sub_comm]
    exact dyadic_real_round_error b z.im
  have hrs : w.re ^ 2 ≤ D ^ 2 := by nlinarith [abs_le.mp hre]
  have his : w.im ^ 2 ≤ D ^ 2 := by nlinarith [abs_le.mp him]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have ht : ‖w‖ ≤ (3 / 2 : ℝ) * D := by nlinarith [norm_nonneg w, sq_nonneg D]
  convert ht using 1; dsimp [D, w]; ring

/-- Actual pairwise rational rounding has the same meaning as the scalar
rounding specification, proved by integer-division semantics. -/
theorem gaussian_rational_pair_round (b : ℕ) (q : GaussianRat) :
    (gaussianRationalRound b q.1, gaussianRationalRound b q.2) =
      gaussianScalarRound b (gaussianRatComplex q) := by
  apply Prod.ext <;>
    simp only [gaussian_rational_round_eq_floor, gaussianScalarRound, gaussianRatComplex,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]

/-- Retain separate rounding and Taylor budgets for later input transport. -/
theorem gaussian_dyadic_exp_error_split (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode a x‖ ≤ (B : ℝ)) :
    ‖gaussianScalarDecode b (gaussianDyadicExp a x B b) - Complex.exp (gaussianScalarDecode a x)‖ ≤
      (3 / 2 : ℝ) / (2 : ℝ) ^ b + 1 / (2 : ℝ) ^ (b + 2) := by
  let q := gaussianExpApprox a x B (b + 2)
  rw [gaussianDyadicExp, gaussian_rational_pair_round]
  calc
    _ = ‖(gaussianScalarDecode b (gaussianScalarRound b (gaussianRatComplex q)) - gaussianRatComplex q) +
        (gaussianRatComplex q - Complex.exp (gaussianScalarDecode a x))‖ := by congr 1; ring
    _ ≤ ‖gaussianScalarDecode b (gaussianScalarRound b (gaussianRatComplex q)) - gaussianRatComplex q‖ +
        ‖gaussianRatComplex q - Complex.exp (gaussianScalarDecode a x)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (gaussian_scalar_round_error_sharp b _)
      (gaussian_exp_approx_error a B (b + 2) x hx)

/-- G57: the finite complex exp's integer output meets the local FFT budget. -/
theorem gaussian_dyadic_exp_error (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode a x‖ ≤ (B : ℝ)) :
    ‖gaussianScalarDecode b (gaussianDyadicExp a x B b) - Complex.exp (gaussianScalarDecode a x)‖ ≤
      2 / (2 : ℝ) ^ b := by
  apply (gaussian_dyadic_exp_error_split a B b x hx).trans
  calc
    _ = (7 / 4 : ℝ) / (2 : ℝ) ^ b := by rw [pow_add]; norm_num; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (7 / 4 : ℝ) ≤ 2) (by positivity)

/-- Positive-sign exact FFT has the same unnormalised magnitude bound. -/
theorem gaussian_positive_fft_norm (k : ℕ) (f : Fin (2 ^ k) → ℂ) (B : ℝ)
    (hf : ∀ j, ‖f j‖ ≤ B) (j : Fin (2 ^ k)) :
    ‖(radixTwoPositiveFourier k f).1 j‖ ≤ (2 : ℝ) ^ k * B := by
  change ‖star ((radixTwoFourier k (fun i => star (f i))).1 j)‖ ≤ _
  rw [norm_star]
  exact gaussian_fft_reference_norm k (fun i => star (f i)) B
    (by simpa only [norm_star] using hf) j

/-- The old half-projection benchmark has a fully input-derived norm bound. -/
theorem gaussian_floor_half_reference_bound (d k s : ℕ) (p : Fin (d + 1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) (j : Fin (2 ^ k)) :
    ‖(sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j‖ ≤
      ((2 ^ k * (s + 1) : ℕ) : ℝ) := by
  have hcoeff := gaussian_normalised_fft_norm k (generalFloorLogReference k s p)
    (s + 1 : ℕ) (gaussian_floor_log_reference_bound d k s p hP)
  have hhalf := gaussian_half_reference_norm k _ (s + 1 : ℕ) (by positivity) hcoeff
  change ‖(radixTwoPositiveFourier k (gaussianHalfReference k
    (radixTwoNormalisedFourier k (generalFloorLogReference k s p)).1)).1 j‖ ≤ _
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    gaussian_positive_fft_norm k (gaussianHalfReference k
      (radixTwoNormalisedFourier k (generalFloorLogReference k s p)).1) (s + 1 : ℕ) hhalf j

/-- A conservative integer bound for exp magnitude; not an optimal scaling claim. -/
theorem gaussian_exp_norm_nat_bound (H : ℕ) (z : ℂ) (hz : ‖z‖ ≤ (H : ℝ)) :
    ‖Complex.exp z‖ ≤ ((2 ^ (2 * H) : ℕ) : ℝ) := by
  calc
    _ ≤ Real.exp ‖z‖ := Complex.norm_exp_le_exp_norm z
    _ ≤ Real.exp (H : ℝ) := Real.exp_le_exp.mpr hz
    _ = (Real.exp 1) ^ H := by simpa only [mul_one] using Real.exp_nat_mul 1 H
    _ ≤ (3 : ℝ) ^ H := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le H
    _ ≤ ((2 : ℝ) ^ 2) ^ H := pow_le_pow_left₀ (by norm_num) (by norm_num) H
    _ = _ := by rw [← pow_mul]; push_cast; rfl

/-- Finite exp plus third-stage uncertainty uses only a local input error.
The complete G58 consumer derives that error from the original coefficients. -/
theorem gaussian_exp_of_approximate_input (a H b : ℕ) (x : GaussianDyadicScalar) (z : ℂ)
    (hz : ‖z‖ ≤ (H : ℝ))
    (he : ‖gaussianScalarDecode a x - z‖ ≤ 1 / (2 : ℝ) ^ (b + 2 * H + 4)) :
    ‖gaussianScalarDecode b (gaussianDyadicExp a x (H + 1) b) - Complex.exp z‖ ≤ 2 / (2 : ℝ) ^ b := by
  let E : ℝ := 1 / (2 : ℝ) ^ (b + 2 * H + 4)
  have hE1 : E ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hx : ‖gaussianScalarDecode a x‖ ≤ ((H + 1 : ℕ) : ℝ) := by
    have h := norm_le_norm_sub_add (gaussianScalarDecode a x) z
    push_cast
    linarith
  have hnorm := gaussian_exp_norm_nat_bound H z hz
  have hexp : ‖Complex.exp (gaussianScalarDecode a x) - Complex.exp z‖ ≤
      (1 / 4 : ℝ) / (2 : ℝ) ^ b := by
    rw [show Complex.exp (gaussianScalarDecode a x) - Complex.exp z =
      Complex.exp z * (Complex.exp (gaussianScalarDecode a x - z) - 1) by
        rw [mul_sub, ← Complex.exp_add, mul_one]; congr 1; ring]
    rw [norm_mul]
    calc
      _ ≤ ((2 ^ (2 * H) : ℕ) : ℝ) * (2 * E) :=
        mul_le_mul hnorm ((Complex.norm_exp_sub_one_le (he.trans hE1)).trans
          (mul_le_mul_of_nonneg_left he (by norm_num))) (norm_nonneg _) (by positivity)
      _ = (1 / 8 : ℝ) / (2 : ℝ) ^ b := by
        dsimp [E]
        push_cast
        rw [pow_add, pow_add]
        norm_num
        field_simp
        norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4) (by positivity)
  calc
    _ = ‖(gaussianScalarDecode b (gaussianDyadicExp a x (H + 1) b) - Complex.exp (gaussianScalarDecode a x)) +
        (Complex.exp (gaussianScalarDecode a x) - Complex.exp z)‖ := by congr 1; ring
    _ ≤ ‖gaussianScalarDecode b (gaussianDyadicExp a x (H + 1) b) - Complex.exp (gaussianScalarDecode a x)‖ +
        ‖Complex.exp (gaussianScalarDecode a x) - Complex.exp z‖ := norm_add_le _ _
    _ ≤ ((3 / 2 : ℝ) / (2 : ℝ) ^ b + 1 / (2 : ℝ) ^ (b + 2)) + (1 / 4 : ℝ) / (2 : ℝ) ^ b :=
      add_le_add (gaussian_dyadic_exp_error_split a (H + 1) b x hx) hexp
    _ = _ := by rw [pow_add]; norm_num; ring

/-- G58: actual finite exp samples are accurate for the original input's
existing half-spectrum benchmark, not merely for approximate third-stage data. -/
theorem general_floor_integer_exp_samples_error
    (d k s b : ℕ) (firstTable logTable halfTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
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
        Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j)‖ ≤ 2 / (2 : ℝ) ^ b := by
  dsimp only
  let H := 2 ^ k * (s + 1)
  let u := b + 2 * H + 4
  let r := gaussianFFTPrecision k (s + 1) u
  let q := gaussianFFTPrecision k (s + 1) r
  let c := q + k + 1
  intro hx htFirst htLog htHalf j
  have he := general_floor_integer_half_error d k s u firstTable logTable halfTable x p
    hfit hP hx htFirst htLog htHalf j
  have h := gaussian_exp_of_approximate_input c H b
    (generalFloorIntegerHalfRun d k s u firstTable logTable halfTable x).values[j.val]
    ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j)
    (gaussian_floor_half_reference_bound d k s p hP j) he
  simpa only [generalFloorIntegerExpSamples, Vector.getElem_map] using h

/-- G59: the complete executed four-FFT/log/exp chain has a certified
coefficient error against the unscaled exact discrete producer. The analytic
scale bridge and final original-input whole-circle residual are separate. -/
theorem general_floor_integer_fourier_error
    (d k s v : ℕ) (firstTable logTable halfTable lastTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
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
          ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 l))).1 j‖ ≤ 1 / (2 : ℝ) ^ (v + k) := by
  dsimp only
  let H := 2 ^ k * (s + 1)
  let b := gaussianFFTPrecision k (2 ^ (2 * H)) v
  let samples := generalFloorIntegerExpSamples d k s b firstTable logTable halfTable x
  let f : Fin (2 ^ k) → ℂ := fun l => Complex.exp
    ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 l)
  intro hx htFirst htLog htHalf htLast j
  have he : ∀ l, ‖gaussianScalarDecode b samples[l.val] - f l‖ ≤ 2 / (2 : ℝ) ^ b :=
    general_floor_integer_exp_samples_error d k s b firstTable logTable halfTable x p
      hfit hP hx htFirst htLog htHalf
  have hf : ∀ l, ‖f l‖ ≤ ((2 ^ (2 * H) : ℕ) : ℝ) := fun l =>
    gaussian_exp_norm_nat_bound H _ (gaussian_floor_half_reference_bound d k s p hP l)
  exact (gaussian_dyadic_fft_precision k (2 ^ (2 * H)) v lastTable
    (fun l => samples[l.val]) f hf he htLast j).2.2

/-- Exact normalised Fourier transform of a constant, including k=0. -/
theorem gaussian_normalised_fft_constant (k : ℕ) (c : ℂ) (j : Fin (2 ^ k)) :
    (radixTwoNormalisedFourier k (fun _ => c)).1 j = if j.val = 0 then c else 0 := by
  let N := 2 ^ k
  let ω := Complex.exp ((2 * Real.pi / (N : ℝ) : ℝ) * Complex.I)
  have hN : 0 < N := by dsimp [N]; positivity
  have hω : IsPrimitiveRoot ω N := by
    convert Complex.isPrimitiveRoot_exp N hN.ne' using 1
    dsimp [ω]
    congr 1; push_cast; ring
  have h := canonicalComplement_polynomial_dft_exact (C c) N hN
    (by simpa using hN) ω hω j.val j.isLt
  change (2 ^ k : ℂ)⁻¹ * (radixTwoFourier k (fun _ => c)).1 j = _
  rw [radixTwoFourier_root_semantics]
  simpa only [Polynomial.eval_C, Polynomial.coeff_C, N, ω, Nat.cast_pow, Nat.cast_ofNat] using h

/-- Linearity is proved for the existing actual Fourier program. -/
theorem gaussian_normalised_fft_add (k : ℕ) (f g : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)) :
    (radixTwoNormalisedFourier k (fun l => f l + g l)).1 j =
      (radixTwoNormalisedFourier k f).1 j + (radixTwoNormalisedFourier k g).1 j := by
  simp only [radixTwoNormalisedFourier, radixTwoFourier_semantics, add_mul,
    Finset.sum_add_distrib, mul_add]

theorem gaussian_normalised_fft_mul (k : ℕ) (c : ℂ) (f : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)) :
    (radixTwoNormalisedFourier k (fun l => c * f l)).1 j =
      c * (radixTwoNormalisedFourier k f).1 j := by
  simp only [radixTwoNormalisedFourier, radixTwoFourier_semantics, mul_assoc, ← Finset.mul_sum]
  ring

theorem gaussian_positive_fft_add (k : ℕ) (f g : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ k)) :
    (radixTwoPositiveFourier k (fun l => f l + g l)).1 j =
      (radixTwoPositiveFourier k f).1 j + (radixTwoPositiveFourier k g).1 j := by
  simp only [radixTwoPositiveFourier_root_semantics, add_mul, Finset.sum_add_distrib]

/-- A DC-only coefficient contributes the same constant at every sample. -/
theorem gaussian_positive_fft_dc (k : ℕ) (c : ℂ) (j : Fin (2 ^ k)) :
    (radixTwoPositiveFourier k (fun l => if l.val = 0 then c else 0)).1 j = c := by
  rw [radixTwoPositiveFourier_root_semantics]
  have hzero (l : Fin (2 ^ k)) : l.val = 0 ↔ l = 0 := by simp
  simp only [hzero, ite_mul, zero_mul]
  simp

/-- A constant log shift passes through the actual half projection with
exactly half weight. Nyquist and the one-point grid keep their old semantics. -/
theorem gaussian_half_projection_add_constant (k : ℕ) (f : Fin (2 ^ k) → ℂ)
    (c : ℂ) (j : Fin (2 ^ k)) :
    (sampleHalfProjectionRun k (fun l => f l + c)).1 j =
      (sampleHalfProjectionRun k f).1 j + c / 2 := by
  let g := gaussianHalfReference k (radixTwoNormalisedFourier k f).1
  have hbins : gaussianHalfReference k (radixTwoNormalisedFourier k (fun l => f l + c)).1 =
      fun l => g l + if l.val = 0 then c / 2 else 0 := by
    funext l
    simp only [gaussianHalfReference, gaussian_normalised_fft_add, gaussian_normalised_fft_constant, g]
    split_ifs <;> ring
  change (radixTwoPositiveFourier k (gaussianHalfReference k
    (radixTwoNormalisedFourier k (fun l => f l + c)).1)).1 j =
      (radixTwoPositiveFourier k g).1 j + c / 2
  rw [hbins, gaussian_positive_fft_add, gaussian_positive_fft_dc]

/-- The old restored square-root scale cancels the constant half-log shift. -/
theorem gaussian_exp_scale_cancel (M : ℝ) (hM : 0 < M) (z : ℂ) :
    (Real.sqrt M : ℂ) * Complex.exp (z + (-(Real.log M : ℂ)) / 2) = Complex.exp z := by
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have he : (Real.sqrt M : ℂ) = Complex.exp ((Real.log M : ℂ) / 2) := by
    rw [show (Real.log M : ℂ) / 2 = ((Real.log M / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp, ← Real.log_sqrt hM.le, Real.exp_log hs]
  rw [he, ← Complex.exp_add]
  congr 1
  ring

/-- G60: unscaled and M-normalised discrete producers have identical
restored coefficients. The execution may therefore omit M and sqrt M. -/
theorem general_floor_unscaled_coefficients (d k s : ℕ) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (j : Fin (2 ^ k)) :
    (radixTwoNormalisedFourier k (fun l => Complex.exp
      ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 l))).1 j =
        (generalFloorRun p (1 / (2 : ℝ) ^ s) k).coefficients j := by
  let η : ℝ := 1 / (2 : ℝ) ^ s
  let M := generalFloorScale p
  let L := generalFloorLogReference k s p
  let A : Fin (2 ^ k) → ℂ := fun l =>
    ((Real.log ((generalFloorRun p η k).profileSamples l).re : ℝ) : ℂ)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have hlogs : A = fun l => L l + (-(Real.log M : ℂ)) := by
    funext l
    let z := (Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ l.val
    have hz : ‖z‖ = 1 := by dsimp [z]; rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hF : 0 < 1 + η - ‖(generalFloorInput p).eval z‖ ^ 2 := by
      have hp := hP z hz
      have hη : 0 < η := by dsimp [η]; positivity
      nlinarith [norm_nonneg ((generalFloorInput p).eval z)]
    change ((Real.log ((1 + η - Complex.normSq ((generalFloorRun p 0 k).inputSamples l)) / M) : ℝ) : ℂ) = _
    rw [general_floor_input_samples d k p hfit l, Complex.normSq_eq_norm_sq,
      Real.log_div hF.ne' hM.ne']
    push_cast
    rfl
  have hsamples : (fun l => (Real.sqrt M : ℂ) * Complex.exp ((sampleHalfProjectionRun k A).1 l)) =
      fun l => Complex.exp ((sampleHalfProjectionRun k L).1 l) := by
    funext l
    rw [hlogs, gaussian_half_projection_add_constant, gaussian_exp_scale_cancel M hM]
  change (radixTwoNormalisedFourier k (fun l => Complex.exp ((sampleHalfProjectionRun k L).1 l))).1 j =
    (Real.sqrt M : ℂ) * (radixTwoNormalisedFourier k
      (fun l => Complex.exp ((sampleHalfProjectionRun k A).1 l))).1 j
  rw [← gaussian_normalised_fft_mul, hsamples]

/-- Coefficient assembly retains the actual fourth-FFT entries. -/
theorem general_floor_output_coeff (d k : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ)
    (i : Fin (d + 1)) :
    (generalFloorOutput p η k).coeff i.val =
      (generalFloorRun p η k).coefficients (Fin.ofNat (2 ^ k) i.val) := by
  simp only [generalFloorOutput, Polynomial.C_mul_X_pow_eq_monomial]
  change (laurentCoefficientPolynomial (fun l : Fin (d + 1) =>
    (generalFloorRun p η k).coefficients (Fin.ofNat (2 ^ k) l.val))).coeff i.val = _
  rw [laurentCoefficientPolynomial_coeff, dif_pos i.isLt]

/-- G61: finite output assembly gives the old scaled polynomial's coefficient
and whole-circle value error, not only its grid-node error. -/
theorem general_floor_integer_output_error
    (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (hdata : GaussianFourierDataAccurate d k s v t1 t2 t3 t4 x p) :
    let a := generalFloorIntegerOutput d k s v t1 t2 t3 t4 x
    let Q := generalFloorOutput p (1 / (2 : ℝ) ^ s) k
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∑ i : Fin (d + 1), ‖Q.coeff i.val - gaussianDyadicDecode a i‖) ≤
      (d + 1 : ℕ) / (2 : ℝ) ^ (v + k) ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖Q.eval z - (generalFloorInput (gaussianDyadicDecode a)).eval z‖ ≤
        (d + 1 : ℕ) / (2 : ℝ) ^ (v + k)) := by
  dsimp only
  let a := generalFloorIntegerOutput d k s v t1 t2 t3 t4 x
  let Q := generalFloorOutput p (1 / (2 : ℝ) ^ s) k
  obtain ⟨hx, ht1, ht2, ht3, ht4⟩ := hdata
  have he (i : Fin (d + 1)) : ‖Q.coeff i.val - gaussianDyadicDecode a i‖ ≤
      1 / (2 : ℝ) ^ (v + k) := by
    have h := general_floor_integer_fourier_error d k s v t1 t2 t3 t4 x p
      hfit hP hx ht1 ht2 ht3 ht4 (Fin.ofNat (2 ^ k) i.val)
    rw [general_floor_unscaled_coefficients d k s p hfit hP] at h
    rw [show Q.coeff i.val = (generalFloorRun p (1 / (2 : ℝ) ^ s) k).coefficients
      (Fin.ofNat (2 ^ k) i.val) from general_floor_output_coeff d k p _ i, norm_sub_rev]
    exact h
  have hsum : (∑ i : Fin (d + 1), ‖Q.coeff i.val - gaussianDyadicDecode a i‖) ≤
      (d + 1 : ℕ) / (2 : ℝ) ^ (v + k) := by
    calc
      _ ≤ ∑ _i : Fin (d + 1), 1 / (2 : ℝ) ^ (v + k) := Finset.sum_le_sum (fun i _ => he i)
      _ = _ := by simp [div_eq_mul_inv]
  have hQ : Q.natDegree ≤ d := (general_floor_run_cost d k p _).2.2.2.2
  refine ⟨laurentCoefficientPolynomial_degree _, hsum, ?_⟩
  intro z hz
  have h := (general_input_circle_error d (fun i => Q.coeff i.val) (gaussianDyadicDecode a) z hz).trans hsum
  rwa [general_floor_input_of_coefficients d Q hQ] at h

/-- A natural output-accuracy target reserves the required coefficient-l1
budget, uniformly over every grid size. No real precision selector is used. -/
theorem gaussian_integer_output_budget (d k s : ℕ) :
    (d + 1 : ℕ) / (2 : ℝ) ^ (s + (d + 1).size + 2 + k) ≤
      (16 / (2 : ℝ) ^ s) / 64 := by
  have hD : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 1).size := by
    exact_mod_cast (Nat.lt_size_self (d + 1)).le
  have hK : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hDK : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 1).size * (2 : ℝ) ^ k :=
    hD.trans (le_mul_of_one_le_right (by positivity) hK)
  calc
    _ ≤ ((2 : ℝ) ^ (d + 1).size * (2 : ℝ) ^ k) /
        (2 : ℝ) ^ (s + (d + 1).size + 2 + k) := div_le_div_of_nonneg_right hDK (by positivity)
    _ = _ := by rw [pow_add, pow_add, pow_add]; norm_num; field_simp; ring

/-- G62: the actually computed finite integer output satisfies the original
whole-circle residual and same Bool Gram bound. The sufficient grid is
existential, as in G41; local table generation and total bit costs are separate. -/
theorem general_floor_integer_circle_residual
    (d s : ℕ) (p : Fin (d + 1) → ℂ) (hd : 0 < d) (hs : 5 ≤ s)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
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
              16 / (2 : ℝ) ^ s) := by
  have hpow : (32 : ℝ) ≤ 2 ^ s := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hsmall : 8 / (2 : ℝ) ^ s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hfinal : 16 / (2 : ℝ) ^ s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨k, hk, hfit, hN, hQ, hres⟩ := general_zero_margin_floor_fft_degree_bound d p
    (8 / (2 : ℝ) ^ s) hd (by positivity) hsmall hP
  have hfloor : (8 / (2 : ℝ) ^ s) / 8 = 1 / (2 : ℝ) ^ s := by ring
  rw [hfloor] at hQ hres
  refine ⟨k, hk, hfit, hN, ?_⟩
  intro t1 t2 t3 t4 x hdata
  dsimp only
  have hout := general_floor_integer_output_error d k s (s + (d + 1).size + 2)
    t1 t2 t3 t4 x p (by omega) hP hdata
  refine ⟨hout.1, ?_⟩
  apply general_output_rounding_residual d (generalFloorInput p)
    (generalFloorOutput p (1 / (2 : ℝ) ^ s) k) _ (16 / (2 : ℝ) ^ s)
    (by positivity) hfinal hQ
  · intro z hz
    simpa only [show (16 / (2 : ℝ) ^ s) / 2 = 8 / (2 : ℝ) ^ s by ring] using (hres z hz).1
  · exact hout.2.1.trans (gaussian_integer_output_budget d k s)

/-- Compatible finite input/table data exist at every program precision.
These mathematical roundings witness nonvacuity; this is not an executable
twiddle generator or an oracle for acquiring unknown true input coefficients. -/
theorem gaussian_fourier_compatible_data_exists (d k s v : ℕ) (p : Fin (d + 1) → ℂ) :
    ∃ (t1 t2 t3 t4 : GaussianTwiddleTable k) (x : Fin (d + 1) → GaussianDyadicScalar),
      GaussianFourierDataAccurate d k s v t1 t2 t3 t4 x p := by
  let H := 2 ^ k * (s + 1)
  let b := gaussianFFTPrecision k (2 ^ (2 * H)) v
  let u := b + 2 * H + 4
  let r := gaussianFFTPrecision k (s + 1) u
  let q := gaussianFFTPrecision k (s + 1) r
  let a := gaussianFFTPrecision k 1 (s + q + 6)
  let c := q + k + 1
  refine ⟨gaussianRoundedTwiddles a k, gaussianRoundedTwiddles q k,
    gaussianRoundedTwiddles c k, gaussianRoundedTwiddles b k,
    fun i => gaussianScalarRound a (p i), ?_⟩
  exact ⟨fun i => gaussian_scalar_round_error a (p i), gaussian_rounded_twiddles_error a k,
    gaussian_rounded_twiddles_error q k, gaussian_rounded_twiddles_error c k,
    gaussian_rounded_twiddles_error b k⟩

/-- Every stored consecutive power is the power of the same generated root. -/
theorem gaussian_twiddle_powers_value (z : GaussianRat) (n j : ℕ) (hj : j < n + 1) :
    gaussianRatComplex (gaussianTwiddlePowers z n)[j] = gaussianRatComplex z ^ j := by
  induction n generalizing j with
  | zero =>
    have h : j = 0 := by omega
    subst j
    simp [gaussianTwiddlePowers]
  | succ n ih =>
    by_cases h : j < n + 1
    · simpa only [gaussianTwiddlePowers, Vector.getElem_push_lt h] using ih j h
    · have hlast : j = n + 1 := by omega
      subst j
      rw [gaussianTwiddlePowers, Vector.getElem_push_eq, complex_gmul, ih n (by omega), pow_succ]

/-- The numerical dyadic phase uses exactly the negative FFT sign. -/
theorem gaussian_generated_root_error (b level : ℕ) :
    let root := numericalDyadicPhase (level + 1) true (b + level + 2)
    let w := Complex.exp ((-2 * Real.pi / (2 ^ (level + 1) : ℕ) : ℝ) * Complex.I)
    ‖gaussianRatComplex root‖ = 1 ∧
      ‖gaussianRatComplex root - w‖ ≤ 1 / (2 : ℝ) ^ (b + level + 2) := by
  have h := numerical_dyadic_phase_exact_unitarity_and_error (level + 1) (b + level + 2) true
  have hid : (dyadicPhaseAngle (level + 1) true : ℂ) =
      ((-2 * Real.pi / (2 ^ (level + 1) : ℕ) : ℝ) : ℂ) := by
    unfold dyadicPhaseAngle
    norm_num only
    push_cast
    ring
  simpa only [hid, inv_pow, one_div] using h

/-- Reusing a rational unit root bounds every generated power before rounding. -/
theorem gaussian_generated_power_error (b level : ℕ) (j : Fin (2 ^ level)) :
    let root := numericalDyadicPhase (level + 1) true (b + level + 2)
    let q := (gaussianTwiddlePowers root (2 ^ level))[j.val]
    ‖gaussianRatComplex q‖ = 1 ∧
      ‖gaussianRatComplex q - gaussianExactTwiddle level j‖ ≤ (1 / 4 : ℝ) / (2 : ℝ) ^ b := by
  dsimp only
  rw [gaussian_twiddle_powers_value]
  have h := gaussian_generated_root_error b level
  let w := Complex.exp ((-2 * Real.pi / (2 ^ (level + 1) : ℕ) : ℝ) * Complex.I)
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨by rw [norm_pow, h.1, one_pow], ?_⟩
  apply (finite_phase_power_difference _ w h.1 hw j.val).trans
  calc
    _ ≤ (j.val : ℝ) * (1 / (2 : ℝ) ^ (b + level + 2)) :=
      mul_le_mul_of_nonneg_left h.2 (by positivity)
    _ ≤ (2 : ℝ) ^ level * (1 / (2 : ℝ) ^ (b + level + 2)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (by positivity)
    _ = _ := by rw [pow_add, pow_add]; norm_num; field_simp

/-- Legal table indices never use the total lookup's default value. -/
theorem gaussian_computed_twiddles_get (b k : ℕ) (level : Fin k) (j : Fin (2 ^ level.val)) :
    gaussianComputedTwiddles b k level j = (gaussianComputedTwiddleLevel b level.val)[j.val] := by
  simp [gaussianComputedTwiddles]

/-- G64: generated finite twiddles satisfy the FFT budget and have bounded
integer numerators. No supplied transcendental or output-error certificate. -/
theorem gaussian_computed_twiddles_error (b k : ℕ) (level : Fin k) (j : Fin (2 ^ level.val)) :
    ‖gaussianScalarDecode b (gaussianComputedTwiddles b k level j) -
      gaussianExactTwiddle level.val j‖ ≤ 2 / (2 : ℝ) ^ b ∧
    (gaussianComputedTwiddles b k level j).1.natAbs ≤ 2 ^ b ∧
    (gaussianComputedTwiddles b k level j).2.natAbs ≤ 2 ^ b := by
  let root := numericalDyadicPhase (level.val + 1) true (b + level.val + 2)
  let q := (gaussianTwiddlePowers root (2 ^ level.val))[j.val]
  have hq := gaussian_generated_power_error b level.val j
  have hget : gaussianComputedTwiddles b k level j =
      gaussianScalarRound b (gaussianRatComplex q) := by
    rw [gaussian_computed_twiddles_get]
    simp only [gaussianComputedTwiddleLevel, Vector.getElem_ofFn]
    exact gaussian_rational_pair_round b q
  rw [hget]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ ‖gaussianScalarDecode b (gaussianScalarRound b (gaussianRatComplex q)) - gaussianRatComplex q‖ +
          ‖gaussianRatComplex q - gaussianExactTwiddle level.val j‖ := by
            simpa only [dist_eq_norm] using dist_triangle
              (gaussianScalarDecode b (gaussianScalarRound b (gaussianRatComplex q)))
              (gaussianRatComplex q) (gaussianExactTwiddle level.val j)
      _ ≤ (3 / 2 : ℝ) / (2 : ℝ) ^ b + (1 / 4 : ℝ) / (2 : ℝ) ^ b :=
        add_le_add (gaussian_scalar_round_error_sharp b _) hq.2
      _ ≤ _ := by
        have hpos : 0 < (2 : ℝ) ^ b := by positivity
        apply (le_div_iff₀ hpos).mpr
        field_simp
        norm_num
  · apply dyadic_round_numerator_bound b _
    exact (Complex.abs_re_le_norm _).trans hq.1.le
  · apply dyadic_round_numerator_bound b _
    exact (Complex.abs_im_le_norm _).trans hq.1.le

/-- Analysis-only threshold of the existing annulus proof. The executable
grid does not evaluate this expression or inspect the unknown true input. -/
def gaussianAnalyticThreshold (d : ℕ) (M ε : ℝ) : ℕ :=
  let α := ε / (8 * M)
  let τ := ε / (128 * M * (d + 1 : ℕ))
  let r := Real.exp (Real.sqrt α / (2 * (d : ℝ)))
  let C := Real.log (2 / α) + Real.pi / 2
  Nat.ceil (2 / Real.log r * Real.log (max 2 (4 * C / ((r - 1) * τ))))

/-- The annulus argument works on any grid above the threshold. This is
proved from the analytic kernel, not by assuming that residuals monotonically
improve under oversampling (which would require a separate argument). -/
theorem gaussian_analytic_grid_residual (d k : ℕ) (p : Fin (d + 1) → ℂ) (ε : ℝ)
    (hd : 0 < d) (hε : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (hk : 1 ≤ k) (hfit : 2 * d < 2 ^ k)
    (hthreshold : gaussianAnalyticThreshold d (generalFloorScale p) ε ≤ 2 ^ k) :
    (generalFloorOutput p (ε / 8) k).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual (generalFloorInput p) (generalFloorOutput p (ε / 8) k) z ≤ ε) := by
  let M := generalFloorScale p
  let η := ε / 8
  let α := ε / (8 * M)
  let τ := ε / (128 * M * (d + 1 : ℕ))
  let r := Real.exp (Real.sqrt α / (2 * (d : ℝ)))
  let C := Real.log (2 / α) + Real.pi / 2
  let Δ := 2 * (d + 1 : ℕ) * τ
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  have hdp : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  have hdp1 : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast (show 1 ≤ d + 1 by omega)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by dsimp [η]; linarith
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp [α]
    apply (div_le_one (by positivity : (0 : ℝ) < 8 * M)).mpr
    linarith
  have hgap : α ≤ η / M := by dsimp [α, η]; exact le_of_eq (by ring)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτhalf : τ ≤ 1 / 2 := by
    dsimp [τ]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 128 * M * (d + 1 : ℕ))).mpr
    have hh : 2 ≤ M * (d + 1 : ℕ) := by
      simpa using mul_le_mul hM2 hdp1 (by norm_num : (0 : ℝ) ≤ 1) hM.le
    nlinarith
  have hΔeq : Δ = ε / (64 * M) := by dsimp [Δ, τ]; field_simp; ring
  have hΔ1 : Δ ≤ 1 := by
    rw [hΔeq]
    apply (div_le_one (by positivity : (0 : ℝ) < 64 * M)).mpr
    linarith
  have hMΔ : M * Δ = ε / 64 := by rw [hΔeq]; field_simp
  have hfinal : M * Δ * (2 + Δ) + η ≤ ε := by
    rw [hMΔ]
    have hh := mul_le_mul_of_nonneg_left (show 2 + Δ ≤ 3 by linarith)
      (show (0 : ℝ) ≤ ε / 64 by positivity)
    dsimp [η]
    linarith
  have hrad := profile_sqrt_radius_choice d α hd hα hα1
  have hr : 1 < r := hrad.1
  have hbudget : Real.cosh ((d : ℝ) * Real.log r) - 1 ≤ α / 2 := by linarith [hrad.2.2.1]
  have heven : 2 * (2 ^ k / 2) = 2 ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]; omega
  let A := max 2 (4 * C / ((r - 1) * τ))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hceiling : Nat.ceil (2 / Real.log r * Real.log A) ≤ 2 * (2 ^ k / 2) := by
    rw [heven]
    exact hthreshold
  have hpower := canonicalComplement_threshold_power r A (2 ^ k / 2) hr hA hceiling
  have hlarge : 4 * C / ((r - 1) * τ) ≤ r ^ (2 ^ k / 2) := (le_max_right _ _).trans hpower
  have hcross := (div_le_iff₀ (mul_pos (sub_pos.mpr hr) hτ)).mp hlarge
  have hkernel : 4 * C / ((r - 1) * r ^ (2 ^ k / 2)) ≤ τ := by
    apply (div_le_iff₀ (mul_pos (sub_pos.mpr hr) (pow_pos (by linarith : 0 < r) _))).mpr
    nlinarith only [hcross]
  have hactual := general_floor_residual_bound d k p η α r τ hP hη hη1 hα hα1
    hgap hr hrad.2.1 hbudget hk hfit hτ.le hτhalf hkernel
  exact ⟨hactual.1, fun z hz => ((hactual.2 z hz).1).trans hfinal⟩

/-- The explicit sample count is polynomial in degree and inverse tolerance.
This counts grid points, not arithmetic bit operations or peak memory. -/
theorem gaussian_uniform_grid_size (d s : ℕ) :
    1 ≤ gaussianUniformGrid d s ∧ 2 * d < 2 ^ gaussianUniformGrid d s ∧
      2 ^ gaussianUniformGrid d s ≤ 1073741824 * (d + 1) ^ 6 * 2 ^ (2 * s) := by
  have hm : 0 < (d + 1).size := Nat.size_pos.mpr (by omega)
  have hlo : 2 ^ ((d + 1).size - 1) ≤ d + 1 := Nat.lt_size.mp (by omega)
  have hdup : 2 ^ (d + 1).size ≤ 2 * (d + 1) := by
    calc
      _ = 2 ^ ((d + 1).size - 1 + 1) := by congr 1; omega
      _ = 2 ^ ((d + 1).size - 1) * 2 := pow_succ _ _
      _ ≤ _ := by omega
  have hsmall : 2 * d < 2 ^ ((d + 1).size + 1) := by
    rw [pow_succ]
    have h := Nat.lt_size_self (d + 1)
    omega
  refine ⟨by unfold gaussianUniformGrid; omega, hsmall.trans_le ?_, ?_⟩
  · exact pow_le_pow_right₀ (by norm_num) (by unfold gaussianUniformGrid; omega)
  · calc
      _ = 2 ^ 24 * (2 ^ (d + 1).size) ^ 6 * 2 ^ (2 * s) := by
        simp only [gaussianUniformGrid, pow_add]
        rw [show 6 * (d + 1).size = (d + 1).size * 6 by omega, pow_mul]
      _ ≤ 2 ^ 24 * (2 * (d + 1)) ^ 6 * 2 ^ (2 * s) := by gcongr
      _ = _ := by ring

/-- The old sufficient-sampling majorant is below the new uniform grid.
The real quantities occur only in this proof, never in the selector. -/
theorem gaussian_sampling_majorant_le_grid (d s : ℕ) (p : Fin (d + 1) → ℂ) (hs : 5 ≤ s)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    let ε := 8 / (2 : ℝ) ^ s
    65536 * (d : ℝ) * Real.sqrt (generalFloorScale p) / Real.sqrt ε *
      (1 + Real.log (((d + 1 : ℕ) : ℝ) * generalFloorScale p / ε)) ≤
        ((2 ^ gaussianUniformGrid d s : ℕ) : ℝ) := by
  let D : ℝ := (d + 1 : ℕ)
  let T : ℝ := (2 : ℝ) ^ s
  let ε : ℝ := 8 / T
  let M := generalFloorScale p
  have hD1 : 1 ≤ D := by dsimp [D]; exact_mod_cast (show 1 ≤ d + 1 by omega)
  have hD : 0 < D := by linarith
  have hdD : (d : ℝ) ≤ D := by dsimp [D]; push_cast; linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hT32 : 32 ≤ T := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := (div_le_one hT).mpr (by linarith)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have hscale := general_floor_scale_degree_bound d p hP
  have hroot : ε ≤ Real.sqrt ε := by nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
  have hlowroot : 1 / T ≤ Real.sqrt ε :=
    (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 8) hT.le).trans hroot
  have hinv : 1 / Real.sqrt ε ≤ T := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hε)).mpr
    have hh := (div_le_iff₀ hT).mp hlowroot
    nlinarith only [hh]
  have hie : 1 / ε ≤ T := by
    dsimp [ε]
    field_simp
    linarith
  have hratio : D * M / ε ≤ 6 * D ^ 3 * T := by
    calc
      _ = D * M * (1 / ε) := by ring
      _ ≤ D * (6 * D ^ 2) * T := by
        gcongr
        exact hscale.1
      _ = _ := by ring
  have hL : 1 + Real.log (D * M / ε) ≤ 6 * D ^ 3 * T := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < D * M / ε by positivity)
    linarith
  have hL0 : 0 ≤ 1 + Real.log (D * M / ε) := by
    have hm2 : 2 ≤ M := general_floor_scale_two_le p
    have hr : 1 ≤ D * M / ε := (le_div_iff₀ hε).mpr (by nlinarith)
    linarith [Real.log_nonneg hr]
  have hfac : 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε ≤ 65536 * D * (3 * D) * T := by
    rw [div_eq_mul_one_div]
    gcongr
    exact hscale.2
  have hD56 : D ^ 5 ≤ D ^ 6 := by
    calc
      _ ≤ D ^ 5 * D := le_mul_of_one_le_right (by positivity) hD1
      _ = _ := by ring
  have hDpow : D ≤ (2 : ℝ) ^ (d + 1).size := by
    dsimp only [D]
    exact_mod_cast (Nat.lt_size_self (d + 1)).le
  calc
    _ ≤ (65536 * D * (3 * D) * T) * (6 * D ^ 3 * T) :=
      mul_le_mul hfac hL hL0 (by positivity)
    _ = 1179648 * D ^ 5 * T ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ 24 * D ^ 6 * T ^ 2 := by gcongr; norm_num
    _ ≤ (2 : ℝ) ^ 24 * ((2 : ℝ) ^ (d + 1).size) ^ 6 * T ^ 2 := by gcongr
    _ = (2 : ℝ) ^ (24 + (d + 1).size * 6 + s * 2) := by
      dsimp [T]
      rw [pow_add, pow_add, pow_mul, pow_mul]
    _ = _ := by
      push_cast
      congr 1
      unfold gaussianUniformGrid
      omega

/-- G63: the explicitly computed grid works uniformly for every bounded
true input. The existential sampling theorem is used only inside the proof
to dominate its analytic threshold, not as an executed grid selector. -/
theorem gaussian_uniform_grid_sufficient (d s : ℕ) (hd : 0 < d) (hs : 5 ≤ s) :
    let k := gaussianUniformGrid d s
    1 ≤ k ∧ 2 * d < 2 ^ k ∧
    2 ^ k ≤ 1073741824 * (d + 1) ^ 6 * 2 ^ (2 * s) ∧
    ∀ p : Fin (d + 1) → ℂ,
      (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
      (generalFloorOutput p (1 / (2 : ℝ) ^ s) k).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p) (generalFloorOutput p (1 / (2 : ℝ) ^ s) k) z ≤
          8 / (2 : ℝ) ^ s) := by
  let k := gaussianUniformGrid d s
  have hsize := gaussian_uniform_grid_size d s
  refine ⟨hsize.1, hsize.2.1, hsize.2.2, ?_⟩
  intro p hP
  have hpow : (32 : ℝ) ≤ 2 ^ s := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hε : 0 < 8 / (2 : ℝ) ^ s := by positivity
  have hε1 : 8 / (2 : ℝ) ^ s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨k0, _hk0, _hfit0, hceil, hN⟩ := general_floor_dyadic_sampling d (generalFloorScale p)
    (8 / (2 : ℝ) ^ s) hd (general_floor_scale_two_le p) hε hε1
  have hcoverR : ((2 ^ k0 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) :=
    hN.trans (gaussian_sampling_majorant_le_grid d s p hs hP)
  have hcover : 2 ^ k0 ≤ 2 ^ k := by exact_mod_cast hcoverR
  have hthreshold : gaussianAnalyticThreshold d (generalFloorScale p) (8 / (2 : ℝ) ^ s) ≤ 2 ^ k :=
    hceil.trans hcover
  have h := gaussian_analytic_grid_residual d k p (8 / (2 : ℝ) ^ s) hd hε hε1 hP
    hsize.1 hsize.2.1 hthreshold
  simpa only [show (8 / (2 : ℝ) ^ s) / 8 = 1 / (2 : ℝ) ^ s by ring] using h

/-- Generated tables discharge all four local promises at their own working
precisions; only finite input coefficient accuracy remains with the caller. -/
theorem gaussian_generated_data_accurate (d k s v : ℕ)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ)
    (hx : ∀ i, ‖gaussianScalarDecode (gaussianFourierPrecisions k s v).first (x i) - p i‖ ≤
      2 / (2 : ℝ) ^ (gaussianFourierPrecisions k s v).first) :
    let P := gaussianFourierPrecisions k s v
    GaussianFourierDataAccurate d k s v (gaussianComputedTwiddles P.first k)
      (gaussianComputedTwiddles P.log k) (gaussianComputedTwiddles P.half k)
      (gaussianComputedTwiddles P.last k) x p := by
  exact ⟨hx, fun l j => (gaussian_computed_twiddles_error _ k l j).1,
    fun l j => (gaussian_computed_twiddles_error _ k l j).1,
    fun l j => (gaussian_computed_twiddles_error _ k l j).1,
    fun l j => (gaussian_computed_twiddles_error _ k l j).1⟩

/-- G65: a wholly finite-input driver chooses its own grid and generates
its own four tables, then returns the actual integer output. The same run
works for every bounded true input compatible with its finite coefficients. -/
theorem general_floor_generated_circle_residual (d s : ℕ) (hd : 0 < d) (hs : 5 ≤ s)
    (x : Fin (d + 1) → GaussianDyadicScalar) :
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
            16 / (2 : ℝ) ^ s) := by
  let k := gaussianUniformGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianFourierPrecisions k s v
  refine ⟨laurentCoefficientPolynomial_degree _, ?_⟩
  intro p hP hx
  have hgrid := gaussian_uniform_grid_sufficient d s hd hs
  have hQ := hgrid.2.2.2 p hP
  have hdata := gaussian_generated_data_accurate d k s v x p hx
  have hout := general_floor_integer_output_error d k s v
    (gaussianComputedTwiddles P.first k) (gaussianComputedTwiddles P.log k)
    (gaussianComputedTwiddles P.half k) (gaussianComputedTwiddles P.last k) x p
    (by have hfit := hgrid.2.1; change 2 * d < 2 ^ k at hfit; omega) hP hdata
  have hpow : (32 : ℝ) ≤ 2 ^ s := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hε1 : 16 / (2 : ℝ) ^ s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  apply general_output_rounding_residual d (generalFloorInput p)
    (generalFloorOutput p (1 / (2 : ℝ) ^ s) k) _ (16 / (2 : ℝ) ^ s) (by positivity) hε1 hQ.1
  · intro z hz
    simpa only [show (16 / (2 : ℝ) ^ s) / 2 = 8 / (2 : ℝ) ^ s by ring] using hQ.2 z hz
  · exact hout.2.1.trans (gaussian_integer_output_budget d k s)

/-- G66: the driver obtains its working coefficients from the given finite
data by actual arithmetic; changing precision does not read a true-input oracle. -/
theorem gaussian_reencode_error (d b : ℕ) (input : GaussianDyadicInput d) (i : Fin (d + 1)) :
    ‖gaussianScalarDecode b (gaussianReencode input b i) - gaussianDyadicDecode input i‖ ≤
      2 / (2 : ℝ) ^ b := by
  have h := gaussian_rational_pair_round b
    ((input.realNumerator i : ℚ) / 2 ^ input.precision,
      (input.imagNumerator i : ℚ) / 2 ^ input.precision)
  rw [gaussian_rat_dyadic_decode input.precision (input.realNumerator i, input.imagNumerator i)] at h
  change gaussianReencode input b i = gaussianScalarRound b (gaussianDyadicDecode input i) at h
  rw [h]
  exact gaussian_scalar_round_error b _

/-- G67: finite dyadic input and a natural accuracy target determine every
parameter and the actual output. No precomputed tables, grid or input-error
certificate is an argument to this finite-data interface. -/
theorem general_floor_finite_input_residual (d t : ℕ) (input : GaussianDyadicInput d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let a := generalFloorFiniteOutput d t input
    (generalFloorInput (gaussianDyadicDecode a)).natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion (generalFloorInput (gaussianDyadicDecode input))
        (generalFloorInput (gaussianDyadicDecode a)) z)ᴴ *
        circleCompletion (generalFloorInput (gaussianDyadicDecode input))
          (generalFloorInput (gaussianDyadicDecode a)) z - 1‖ ≤ 1 / (2 : ℝ) ^ t) := by
  have h := general_floor_generated_circle_residual d (t + 5) hd (by omega)
    (gaussianReencode input (gaussianGeneratedInputPrecision d (t + 5)))
  have herr := h.2 (gaussianDyadicDecode input) hP (gaussian_reencode_error d _ input)
  have hbudget : 16 / (2 : ℝ) ^ (t + 5) ≤ 1 / (2 : ℝ) ^ t := by
    calc
      _ = (1 / 2 : ℝ) / (2 : ℝ) ^ t := by rw [pow_add]; norm_num; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) (by positivity)
  exact ⟨h.1, fun z hz => ⟨((herr z hz).1).trans hbudget, ((herr z hz).2).trans hbudget⟩⟩

/-- A whole-circle residual at most one bounds every output coefficient
and hence its actual stored integer numerators. No rounding specification
or unknown exact coefficient array is needed for this return-value bound. -/
theorem gaussian_output_numerators_of_residual (d : ℕ) (a : GaussianDyadicInput d) (P : Polynomial ℂ)
    (hres : ∀ z : ℂ, ‖z‖ = 1 → circleResidual P (generalFloorInput (gaussianDyadicDecode a)) z ≤ 1)
    (i : Fin (d + 1)) :
    (a.realNumerator i).natAbs ≤ 2 ^ (a.precision + 1) ∧
    (a.imagNumerator i).natAbs ≤ 2 ^ (a.precision + 1) ∧
    (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
    (a.imagNumerator i).natAbs.size ≤ a.precision + 2 := by
  have hnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode a)).eval z‖ ≤ 2 := by
    intro z hz
    have hh := (abs_le.mp (hres z hz)).2
    change ‖P.eval z‖ ^ 2 + ‖(generalFloorInput (gaussianDyadicDecode a)).eval z‖ ^ 2 - 1 ≤ 1 at hh
    nlinarith [sq_nonneg ‖P.eval z‖, norm_nonneg ((generalFloorInput (gaussianDyadicDecode a)).eval z)]
  have hc := general_floor_input_coefficient_bound_of_bound d (gaussianDyadicDecode a) 2 (by norm_num) hnorm i
  have hn := gaussian_scalar_numerator_bound a.precision 2 (a.realNumerator i, a.imagNumerator i)
    (by simpa only [gaussianScalarDecode, gaussianDyadicDecode, Nat.cast_ofNat] using hc)
  have hstrict : 2 ^ a.precision * 2 < 2 ^ (a.precision + 2) := by
    rw [pow_add]
    norm_num
  exact ⟨by simpa only [pow_succ] using hn.1, by simpa only [pow_succ] using hn.2,
    Nat.size_le.mpr (hn.1.trans_lt hstrict), Nat.size_le.mpr (hn.2.trans_lt hstrict)⟩

/-- G68: returned numerator bounds of the same finite-data execution.
This does not claim bounds on every intermediate rational or memory peak. -/
theorem general_floor_finite_output_bits (d t : ℕ) (input : GaussianDyadicInput d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let a := generalFloorFiniteOutput d t input
    ∀ i : Fin (d + 1),
      (a.realNumerator i).natAbs ≤ 2 ^ (a.precision + 1) ∧
      (a.imagNumerator i).natAbs ≤ 2 ^ (a.precision + 1) ∧
      (a.realNumerator i).natAbs.size ≤ a.precision + 2 ∧
      (a.imagNumerator i).natAbs.size ≤ a.precision + 2 := by
  have h := general_floor_finite_input_residual d t input hd hP
  apply gaussian_output_numerators_of_residual d _ (generalFloorInput (gaussianDyadicDecode input))
  intro z hz
  exact ((h.2 z hz).1).trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))

private theorem gaussian_size_power_le_twice (n : ℕ) (hn : 0 < n) : 2 ^ n.size ≤ 2 * n := by
  have hm := Nat.size_pos.mpr hn
  have hlo : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  calc
    _ = 2 ^ (n.size - 1 + 1) := by congr 1; omega
    _ = 2 ^ (n.size - 1) * 2 := pow_succ _ _
    _ ≤ _ := by omega

/-- Explicit size of the sharper grid, with no real precision computation. -/
theorem gaussian_sqrt_grid_size (d s : ℕ) :
    1 ≤ gaussianSqrtGrid d s ∧ 2 * d < 2 ^ gaussianSqrtGrid d s ∧
    2 ^ gaussianSqrtGrid d s ≤
      2097152 * (d + 1) ^ 2 * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) := by
  let C := 3 * (d + 1).size + s + 4
  have hd := gaussian_size_power_le_twice (d + 1) (by omega)
  have hC := gaussian_size_power_le_twice C (by dsimp [C]; omega)
  have hsmall : 2 * d < 2 ^ ((d + 1).size + 1) := by
    rw [pow_succ]
    have h := Nat.lt_size_self (d + 1)
    omega
  refine ⟨by unfold gaussianSqrtGrid; omega, hsmall.trans_le ?_, ?_⟩
  · exact pow_le_pow_right₀ (by norm_num) (by unfold gaussianSqrtGrid; omega)
  · calc
      _ = 2 ^ 18 * (2 ^ (d + 1).size) ^ 2 * 2 ^ ((s + 1) / 2) * 2 ^ C.size := by
        simp only [gaussianSqrtGrid, pow_add]
        rw [show 2 * (d + 1).size = (d + 1).size * 2 by omega, pow_mul]
      _ ≤ 2 ^ 18 * (2 * (d + 1)) ^ 2 * 2 ^ ((s + 1) / 2) * (2 * C) := by gcongr
      _ = _ := by dsimp [C]; ring

/-- Dyadic half-exponent bounds the inverse square root without executing
sqrt. The real square root occurs only in the analytic comparison proof. -/
theorem gaussian_dyadic_inverse_sqrt (s : ℕ) :
    1 / Real.sqrt (8 / (2 : ℝ) ^ s) ≤ (2 : ℝ) ^ ((s + 1) / 2) := by
  let R : ℝ := (2 : ℝ) ^ ((s + 1) / 2)
  have hT : (0 : ℝ) < 2 ^ s := by positivity
  have hε : (0 : ℝ) < 8 / (2 : ℝ) ^ s := by positivity
  have hp : (2 : ℝ) ^ s ≤ R ^ 2 := by
    dsimp [R]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : 1 ≤ (R * Real.sqrt (8 / (2 : ℝ) ^ s)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hε.le, ← mul_div_assoc]
    apply (le_div_iff₀ hT).mpr
    nlinarith [sq_nonneg R]
  have hprod : 1 ≤ R * Real.sqrt (8 / (2 : ℝ) ^ s) := by
    have hn : 0 ≤ R * Real.sqrt (8 / (2 : ℝ) ^ s) := by dsimp [R]; positivity
    nlinarith
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hε)).mpr hprod

/-- A sharper majorant uses logarithmic magnitude and a dyadic half exponent,
instead of bounding logarithms by their arguments. -/
theorem gaussian_sampling_majorant_le_sqrt_grid (d s : ℕ) (p : Fin (d + 1) → ℂ) (hs : 5 ≤ s)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) :
    let ε := 8 / (2 : ℝ) ^ s
    65536 * (d : ℝ) * Real.sqrt (generalFloorScale p) / Real.sqrt ε *
      (1 + Real.log (((d + 1 : ℕ) : ℝ) * generalFloorScale p / ε)) ≤
        ((2 ^ gaussianSqrtGrid d s : ℕ) : ℝ) := by
  let m := (d + 1).size
  let C := 3 * m + s + 4
  let D : ℝ := (d + 1 : ℕ)
  let T : ℝ := (2 : ℝ) ^ s
  let R : ℝ := (2 : ℝ) ^ ((s + 1) / 2)
  let ε : ℝ := 8 / T
  let M := generalFloorScale p
  have hD1 : 1 ≤ D := by dsimp [D]; exact_mod_cast (show 1 ≤ d + 1 by omega)
  have hD : 0 < D := by linarith
  have hdD : (d : ℝ) ≤ D := by dsimp [D]; push_cast; linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hT32 : 32 ≤ T := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := (div_le_one hT).mpr (by linarith)
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  have hscale := general_floor_scale_degree_bound d p hP
  have hDpow : D ≤ (2 : ℝ) ^ m := by dsimp [D, m]; exact_mod_cast (Nat.lt_size_self (d + 1)).le
  have hCpow : (C : ℝ) ≤ (2 : ℝ) ^ C.size := by exact_mod_cast (Nat.lt_size_self C).le
  have hinv : 1 / Real.sqrt ε ≤ R := gaussian_dyadic_inverse_sqrt s
  have hratio : D * M / ε ≤ (2 : ℝ) ^ (m * 3 + s + 3) := by
    calc
      _ = D * M * T / 8 := by dsimp [ε]; field_simp
      _ ≤ D * M * T := div_le_self (by positivity) (by norm_num)
      _ ≤ D * (6 * D ^ 2) * T := by gcongr; exact hscale.1
      _ = 6 * D ^ 3 * T := by ring
      _ ≤ 8 * ((2 : ℝ) ^ m) ^ 3 * T := by gcongr; norm_num
      _ = _ := by dsimp [T]; rw [pow_add, pow_add, pow_mul]; norm_num; ring
  have hL : 1 + Real.log (D * M / ε) ≤ (C : ℝ) := by
    have hh := Real.log_le_log (show 0 < D * M / ε by positivity) hratio
    rw [Real.log_pow] at hh
    have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ (m * 3 + s + 3 : ℕ) by positivity)
    dsimp [C]
    push_cast at hh hm ⊢
    linarith
  have hL0 : 0 ≤ 1 + Real.log (D * M / ε) := by
    have hr : 1 ≤ D * M / ε := (le_div_iff₀ hε).mpr (by nlinarith)
    linarith [Real.log_nonneg hr]
  have hfac : 65536 * (d : ℝ) * Real.sqrt M / Real.sqrt ε ≤ 65536 * D * (3 * D) * R := by
    rw [div_eq_mul_one_div]
    gcongr
    exact hscale.2
  calc
    _ ≤ (65536 * D * (3 * D) * R) * (C : ℝ) := mul_le_mul hfac hL hL0 (by positivity)
    _ = 196608 * D ^ 2 * R * (C : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ 18 * ((2 : ℝ) ^ m) ^ 2 * R * (2 : ℝ) ^ C.size := by gcongr; norm_num
    _ = (2 : ℝ) ^ (18 + m * 2 + (s + 1) / 2 + C.size) := by
      dsimp [R]
      rw [pow_add, pow_add, pow_add, pow_mul]
    _ = _ := by
      push_cast
      congr 1
      dsimp [gaussianSqrtGrid, C, m]
      omega

/-- G69: the sharper computed grid has the square-root tolerance sample
bound and satisfies the analytic threshold for every bounded true input. -/
theorem gaussian_sqrt_grid_sufficient (d s : ℕ) (hd : 0 < d) (hs : 5 ≤ s) :
    let k := gaussianSqrtGrid d s
    1 ≤ k ∧ 2 * d < 2 ^ k ∧
    2 ^ k ≤ 2097152 * (d + 1) ^ 2 * (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) ∧
    ∀ p : Fin (d + 1) → ℂ,
      (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
      (generalFloorOutput p (1 / (2 : ℝ) ^ s) k).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (generalFloorInput p) (generalFloorOutput p (1 / (2 : ℝ) ^ s) k) z ≤
          8 / (2 : ℝ) ^ s) := by
  let k := gaussianSqrtGrid d s
  have hsize := gaussian_sqrt_grid_size d s
  refine ⟨hsize.1, hsize.2.1, hsize.2.2, ?_⟩
  intro p hP
  have hpow : (32 : ℝ) ≤ 2 ^ s := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs
  have hε : 0 < 8 / (2 : ℝ) ^ s := by positivity
  have hε1 : 8 / (2 : ℝ) ^ s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨k0, _hk0, _hfit0, hceil, hN⟩ := general_floor_dyadic_sampling d (generalFloorScale p)
    (8 / (2 : ℝ) ^ s) hd (general_floor_scale_two_le p) hε hε1
  have hcoverR : ((2 ^ k0 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) :=
    hN.trans (gaussian_sampling_majorant_le_sqrt_grid d s p hs hP)
  have hcover : 2 ^ k0 ≤ 2 ^ k := by exact_mod_cast hcoverR
  have hthreshold : gaussianAnalyticThreshold d (generalFloorScale p) (8 / (2 : ℝ) ^ s) ≤ 2 ^ k :=
    hceil.trans hcover
  have h := gaussian_analytic_grid_residual d k p (8 / (2 : ℝ) ^ s) hd hε hε1 hP
    hsize.1 hsize.2.1 hthreshold
  simpa only [show (8 / (2 : ℝ) ^ s) / 8 = 1 / (2 : ℝ) ^ s by ring] using h

/-- G70: the sharper grid is generated from d,t, all four tables are generated,
and the finite input is re-encoded internally. This is whole-circle correctness
of the concrete finite-data algorithm, not a total bit-complexity theorem. -/
theorem general_floor_sqrt_grid_finite_residual (d t : ℕ) (input : GaussianDyadicInput d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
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
      (a.imagNumerator i).natAbs.size ≤ a.precision + 2) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianFourierPrecisions k s v
  let x := gaussianReencode input P.first
  let a := generalFloorSqrtGridOutput d t input
  have hgrid := gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)
  have hQ := hgrid.2.2.2 (gaussianDyadicDecode input) hP
  have hdata := gaussian_generated_data_accurate d k s v x (gaussianDyadicDecode input)
    (gaussian_reencode_error d _ input)
  have hout := general_floor_integer_output_error d k s v
    (gaussianComputedTwiddles P.first k) (gaussianComputedTwiddles P.log k)
    (gaussianComputedTwiddles P.half k) (gaussianComputedTwiddles P.last k) x (gaussianDyadicDecode input)
    (by have hfit := hgrid.2.1; change 2 * d < 2 ^ k at hfit; omega) hP hdata
  have hpow : (32 : ℝ) ≤ 2 ^ s := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 5 ≤ s by dsimp [s]; omega)
  have hε1 : 16 / (2 : ℝ) ^ s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have herr := general_output_rounding_residual d (generalFloorInput (gaussianDyadicDecode input))
    (generalFloorOutput (gaussianDyadicDecode input) (1 / (2 : ℝ) ^ s) k) (gaussianDyadicDecode a)
    (16 / (2 : ℝ) ^ s) (by positivity) hε1 hQ.1
    (by intro z hz; simpa only [show (16 / (2 : ℝ) ^ s) / 2 = 8 / (2 : ℝ) ^ s by ring] using hQ.2 z hz)
    (hout.2.1.trans (gaussian_integer_output_budget d k s))
  have hbudget : 16 / (2 : ℝ) ^ s ≤ 1 / (2 : ℝ) ^ t := by
    calc
      _ = (1 / 2 : ℝ) / (2 : ℝ) ^ t := by dsimp [s]; rw [pow_add]; norm_num; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) (by positivity)
  refine ⟨hout.1, fun z hz => ⟨((herr z hz).1).trans hbudget, ((herr z hz).2).trans hbudget⟩, ?_⟩
  intro i
  have hn := gaussian_output_numerators_of_residual d a (generalFloorInput (gaussianDyadicDecode input))
    (fun z hz => ((herr z hz).1).trans hε1.le) i
  exact hn.2.2

/-- Binary length can be evaluated without materialising the power. -/
theorem gaussian_size_pow_add_one (n : ℕ) (hn : 1 ≤ n) : (2 ^ n + 1).size = n + 1 := by
  have htwo : 2 ≤ (2 : ℕ) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hn
  apply Nat.le_antisymm
  · apply Nat.size_le.mpr
    rw [pow_succ]
    omega
  · exact Nat.lt_size.mpr (by omega)

/-- G71: compact parameter arithmetic equals all four old working precisions. -/
theorem gaussian_compact_precisions_eq (k s v : ℕ) :
    gaussianCompactPrecisions k s v = gaussianFourierPrecisions k s v := by
  have hH : 0 < 2 ^ k * (s + 1) := by positivity
  have hb : gaussianFFTPrecision k (2 ^ (2 * (2 ^ k * (s + 1)))) v =
      2 * k + v + (k + 1).size + (2 * (2 ^ k * (s + 1)) + 1) + 2 := by
    unfold gaussianFFTPrecision
    rw [gaussian_size_pow_add_one _ (by omega)]
  dsimp only [gaussianCompactPrecisions, gaussianFourierPrecisions]
  rw [hb]

/-- G72: omitting the huge intermediate precision integer preserves every
returned coefficient and the common denominator exactly. -/
theorem general_floor_compact_output_eq (d t : ℕ) (input : GaussianDyadicInput d) :
    generalFloorCompactOutput d t input = generalFloorSqrtGridOutput d t input := by
  dsimp only [generalFloorCompactOutput]
  rw [gaussian_compact_precisions_eq]
  rfl

/-- G73: compact parameter generation, finite input conversion, generated
four tables and the actual numerical kernel have the same whole-circle result. -/
theorem general_floor_compact_finite_residual (d t : ℕ) (input : GaussianDyadicInput d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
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
      (a.imagNumerator i).natAbs.size ≤ a.precision + 2) := by
  rw [general_floor_compact_output_eq]
  exact general_floor_sqrt_grid_finite_residual d t input hd hP

/-- Sharing the denominator changes neither any coefficient nor its counters. -/
theorem gaussian_shared_fft_eq (b k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) :
    gaussianSharedFFT ((2 : ℤ) ^ b) k t x = gaussianDyadicFFT b k t x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [gaussianSharedFFT, gaussianDyadicFFT, ih, gaussianScalarMulShared, gaussianScalarMul]

/-- G74: both FFT signs preserve the complete old returned data. -/
theorem gaussian_shared_fft_both_eq (b k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) :
    gaussianSharedFFT ((2 : ℤ) ^ b) k t x = gaussianDyadicFFT b k t x ∧
    gaussianSharedPositiveFFT ((2 : ℤ) ^ b) k t x = gaussianDyadicPositiveFFT b k t x := by
  refine ⟨gaussian_shared_fft_eq b k t x, ?_⟩
  simp only [gaussianSharedPositiveFFT, gaussianDyadicPositiveFFT, gaussian_shared_fft_eq]

private theorem gaussian_scalar_bound_mono (x : GaussianDyadicScalar) {L U : ℕ}
    (h : GaussianScalarBound x L) (hLU : L ≤ U) : GaussianScalarBound x U :=
  ⟨h.1.trans hLU, h.2.trans hLU⟩

/-- Downward division respects integral symmetric bounds even for a negative
numerator; truncation-toward-zero semantics are not assumed. -/
theorem gaussian_integer_div_bound (D U : ℕ) (hD : 0 < D) (n : ℤ)
    (hn : n.natAbs ≤ D * U) : (n / (D : ℤ)).natAbs ≤ U := by
  have hd : (0 : ℤ) < D := by exact_mod_cast hD
  have hn' : |n| ≤ (D : ℤ) * (U : ℤ) := by
    have h := Int.ofNat_le.mpr hn
    simpa only [Int.natCast_natAbs, Nat.cast_mul] using h
  have hlo : -(U : ℤ) ≤ n / (D : ℤ) :=
    Int.le_ediv_of_mul_le hd (by nlinarith [abs_le.mp hn'])
  have hhi : n / (D : ℤ) ≤ (U : ℤ) :=
    Int.ediv_le_of_le_mul hd (by nlinarith [abs_le.mp hn'])
  have h := abs_le.mpr ⟨hlo, hhi⟩
  have hh : ((n / (D : ℤ)).natAbs : ℤ) ≤ (U : ℤ) := by
    simpa only [Int.natCast_natAbs] using h
  exact_mod_cast hh

/-- A bounded twiddle multiplies an integer pair without an extra unit in
the coarse magnitude bound: both output components have magnitude≤2U. -/
theorem gaussian_shared_mul_bound (D U : ℕ) (hD : 0 < D)
    (x y : GaussianDyadicScalar) (hx : GaussianScalarBound x D) (hy : GaussianScalarBound y U) :
    GaussianScalarBound (gaussianScalarMulShared (D : ℤ) x y) (2 * U) := by
  have hprod (a c : ℤ) (ha : a.natAbs ≤ D) (hc : c.natAbs ≤ U) :
      (a * c).natAbs ≤ D * U := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hc
  have hreal : (x.1 * y.1 - x.2 * y.2).natAbs ≤ D * (2 * U) := by
    have h := Int.natAbs_sub_le (x.1 * y.1) (x.2 * y.2)
    have h1 := hprod _ _ hx.1 hy.1
    have h2 := hprod _ _ hx.2 hy.2
    nlinarith
  have himag : (x.1 * y.2 + x.2 * y.1).natAbs ≤ D * (2 * U) := by
    have h := Int.natAbs_add_le (x.1 * y.2) (x.2 * y.1)
    have h1 := hprod _ _ hx.1 hy.2
    have h2 := hprod _ _ hx.2 hy.1
    nlinarith
  exact ⟨gaussian_integer_div_bound D (2 * U) hD _ hreal,
    gaussian_integer_div_bound D (2 * U) hD _ himag⟩

private theorem gaussian_scalar_add_bound (x y : GaussianDyadicScalar) (U V : ℕ)
    (hx : GaussianScalarBound x U) (hy : GaussianScalarBound y V) :
    GaussianScalarBound (gaussianScalarAdd x y) (U + V) ∧
    GaussianScalarBound (gaussianScalarSub x y) (U + V) := by
  exact ⟨⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add hx.1 hy.1),
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx.2 hy.2)⟩,
    ⟨(Int.natAbs_sub_le _ _).trans (Nat.add_le_add hx.1 hy.1),
      (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hx.2 hy.2)⟩⟩

/-- Raw products and pre-division numerators are included in the same bound. -/
theorem gaussian_shared_mul_work_bound (D U : ℕ) (hD : 1 ≤ D) (hU : 1 ≤ U)
    (x y : GaussianDyadicScalar) (hx : GaussianScalarBound x D) (hy : GaussianScalarBound y U) :
    ∀ n ∈ gaussianMulWork (D : ℤ) x y, n.natAbs ≤ 4 * D * U := by
  have hmul := gaussian_shared_mul_bound D U (by omega) x y hx hy
  have hDU : D ≤ D * U := Nat.le_mul_of_pos_right _ (by omega)
  have hUD : U ≤ D * U := Nat.le_mul_of_pos_left _ (by omega)
  have h11 : (x.1 * y.1).natAbs ≤ D * U := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx.1 hy.1
  have h22 : (x.2 * y.2).natAbs ≤ D * U := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx.2 hy.2
  have h12 : (x.1 * y.2).natAbs ≤ D * U := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx.1 hy.2
  have h21 : (x.2 * y.1).natAbs ≤ D * U := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx.2 hy.1
  have hr := Int.natAbs_sub_le (x.1 * y.1) (x.2 * y.2)
  have hi := Int.natAbs_add_le (x.1 * y.2) (x.2 * y.1)
  intro n hn
  simp only [gaussianMulWork, List.mem_cons, List.not_mem_nil, or_false] at hn
  obtain ⟨hxr, hxi⟩ := hx
  obtain ⟨hyr, hyi⟩ := hy
  obtain ⟨hmr, hmi⟩ := hmul
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num only [Int.natAbs_natCast] <;> nlinarith

/-- Widening an audit bound does not change the actual recursive execution. -/
theorem gaussian_fft_integer_bound_mono (D : ℤ) (k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) (L U : ℕ) (hLU : L ≤ U)
    (h : GaussianFFTIntegerBounded D k t x L) : GaussianFFTIntegerBounded D k t x U := by
  induction k with
  | zero => exact ⟨h.1.trans hLU, fun j => gaussian_scalar_bound_mono _ (h.2 j) hLU⟩
  | succ k ih =>
    exact ⟨ih _ _ h.1, ih _ _ h.2.1, fun j n hn => (h.2.2.1 j n hn).trans hLU,
      fun j => gaussian_scalar_bound_mono _ (h.2.2.2 j) hLU⟩

/-- G75: all recursive integer data, including multiplication before division,
are bounded from the original finite input and bounded twiddle numerators. -/
theorem gaussian_shared_fft_integer_bounds (b k L : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) (hL : 1 ≤ L)
    (hx : ∀ j, GaussianScalarBound (x j) L)
    (ht : ∀ (l : Fin k) (j : Fin (2 ^ l.val)), GaussianScalarBound (t l j) (2 ^ b)) :
    (∀ j : Fin (2 ^ k), GaussianScalarBound (gaussianSharedFFT ((2 : ℤ) ^ b) k t x).values[j.val]
      (3 ^ k * L)) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ b) k t x (4 * 2 ^ b * 3 ^ k * L) := by
  have hD : 1 ≤ (2 : ℕ) ^ b := one_le_pow₀ (by norm_num)
  induction k with
  | zero =>
    have hcap : L ≤ 4 * 2 ^ b * L := by nlinarith
    have hden : 2 ^ b ≤ 4 * 2 ^ b * L := by nlinarith
    constructor
    · intro j; simpa only [gaussianSharedFFT, Vector.getElem_ofFn, pow_zero, one_mul] using hx j
    · refine ⟨?_, ?_⟩
      · simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl,
          pow_zero, mul_one] using hden
      · intro j
        simpa only [pow_zero, mul_one] using gaussian_scalar_bound_mono _ (hx j) hcap
  | succ k ih =>
    let lower : GaussianTwiddleTable k := fun l => t l.castSucc
    let ev : Fin (2 ^ k) → GaussianDyadicScalar :=
      fun j => x ⟨2 * j.val, by rw [pow_succ]; have := j.isLt; omega⟩
    let od : Fin (2 ^ k) → GaussianDyadicScalar :=
      fun j => x ⟨2 * j.val + 1, by rw [pow_succ]; have := j.isLt; omega⟩
    let e := gaussianSharedFFT ((2 : ℤ) ^ b) k lower ev
    let o := gaussianSharedFFT ((2 : ℤ) ^ b) k lower od
    have he := ih lower ev (fun j => hx _) (fun l j => ht l.castSucc j)
    have ho := ih lower od (fun j => hx _) (fun l j => ht l.castSucc j)
    have hU : 1 ≤ 3 ^ k * L := by
      simpa only [one_mul] using Nat.mul_le_mul (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 3) : 1 ≤ 3 ^ k) hL
    have hnext (j : Fin (2 ^ (k + 1))) :
        GaussianScalarBound (gaussianSharedFFT ((2 : ℤ) ^ b) (k + 1) t x).values[j.val]
          (3 ^ (k + 1) * L) := by
      let j' : Fin (2 ^ k) := ⟨j.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
      let v := gaussianScalarMulShared ((2 : ℤ) ^ b) (t (Fin.last k) j') o.values[j'.val]
      have hv : GaussianScalarBound v (2 * (3 ^ k * L)) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          gaussian_shared_mul_bound (2 ^ b) (3 ^ k * L) (by positivity)
            (t (Fin.last k) j') o.values[j'.val] (ht (Fin.last k) j') (ho.1 j')
      have hadd := gaussian_scalar_add_bound e.values[j'.val] v _ _ (he.1 j') hv
      have hvalue : (gaussianSharedFFT ((2 : ℤ) ^ b) (k + 1) t x).values[j.val] =
          if j.val < 2 ^ k then gaussianScalarAdd e.values[j'.val] v
            else gaussianScalarSub e.values[j'.val] v := by
        simp only [gaussianSharedFFT, Vector.getElem_ofFn]
        rfl
      rw [hvalue]
      split_ifs
      · convert hadd.1 using 1; rw [pow_succ]; ring
      · convert hadd.2 using 1; rw [pow_succ]; ring
    have hcap : 4 * 2 ^ b * 3 ^ k * L ≤ 4 * 2 ^ b * 3 ^ (k + 1) * L := by
      exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left (4 * 2 ^ b)
        (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 3) (by omega)))
    have houtput : 3 ^ (k + 1) * L ≤ 4 * 2 ^ b * 3 ^ (k + 1) * L := by
      simpa only [Nat.mul_assoc] using Nat.le_mul_of_pos_left (3 ^ (k + 1) * L)
        (by positivity : 0 < 4 * (2 : ℕ) ^ b)
    refine ⟨hnext, ?_⟩
    refine ⟨gaussian_fft_integer_bound_mono _ k lower ev _ _ hcap he.2,
      gaussian_fft_integer_bound_mono _ k lower od _ _ hcap ho.2, ?_, ?_⟩
    · intro j n hn
      have hh := gaussian_shared_mul_work_bound (2 ^ b) (3 ^ k * L) hD hU
        (t (Fin.last k) j) o.values[j.val] (ht (Fin.last k) j) (ho.1 j)
      have hwork : n.natAbs ≤ 4 * 2 ^ b * (3 ^ k * L) := by
        apply hh
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hn
      exact hwork.trans (by simpa only [Nat.mul_assoc] using hcap)
    · intro j
      exact gaussian_scalar_bound_mono _ (hnext j) houtput

/-- G76: a linear-in-precision-and-depth magnitude bit bound for every
arithmetic integer visited inside the FFT, not only the return values. -/
theorem gaussian_shared_fft_integer_bits (b k L : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) (hL : 1 ≤ L)
    (hx : ∀ j, GaussianScalarBound (x j) L)
    (ht : ∀ (l : Fin k) (j : Fin (2 ^ l.val)), GaussianScalarBound (t l j) (2 ^ b)) :
    GaussianFFTIntegerBounded ((2 : ℤ) ^ b) k t x (2 ^ (b + 2 * k + L.size + 2) - 1) := by
  have h3 : (3 : ℕ) ^ k ≤ 2 ^ (2 * k) := by
    calc
      _ ≤ ((2 : ℕ) ^ 2) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = _ := (pow_mul _ _ _).symm
  have hlt : 4 * 2 ^ b * 3 ^ k * L < 2 ^ (b + 2 * k + L.size + 2) := by
    calc
      _ ≤ 4 * 2 ^ b * 2 ^ (2 * k) * L := by gcongr
      _ < 4 * 2 ^ b * 2 ^ (2 * k) * 2 ^ L.size :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self L) (by positivity)
      _ = _ := by simp only [pow_add]; norm_num; ring
  exact gaussian_fft_integer_bound_mono _ k t x _ _ (by omega)
    (gaussian_shared_fft_integer_bounds b k L t x hL hx ht).2

/-- The optional array lookup is in range and gives the old generated entry. -/
theorem gaussian_array_twiddles_eq (b k : ℕ) :
    gaussianArrayTwiddles b k = gaussianComputedTwiddles b k := by
  funext l j
  rw [gaussian_computed_twiddles_get]
  simp [gaussianArrayTwiddles, gaussianTwiddleArrays]

/-- G77: table values are unchanged and the stored pair count is exactly N-1.
This is retained table payload, not the peak allocation during generation. -/
theorem gaussian_array_twiddles_storage (b k : ℕ) :
    gaussianArrayTwiddles b k = gaussianComputedTwiddles b k ∧
    (∑ l : Fin k, ((gaussianTwiddleArrays b k)[l.val]).size) = 2 ^ k - 1 := by
  refine ⟨gaussian_array_twiddles_eq b k, ?_⟩
  simp only [gaussianTwiddleArrays, Vector.getElem_ofFn, Vector.size_toArray]
  have h : (∑ l : Fin k, 2 ^ l.val) + 1 = (2 : ℕ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, pow_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  omega

theorem gaussian_shared_positive_fft_eq (b k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) :
    gaussianSharedPositiveFFT ((2 : ℤ) ^ b) k t x = gaussianDyadicPositiveFFT b k t x :=
  (gaussian_shared_fft_both_eq b k t x).2

/-- G78: the explicitly sequenced four-transform execution has exactly the
old retained integer output, including its common denominator. -/
theorem general_floor_shared_pipeline_eq (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) :
    (generalFloorSharedPipeline d k s v t1 t2 t3 t4 x).output =
      generalFloorIntegerOutput d k s v t1 t2 t3 t4 x := by
  dsimp only [generalFloorSharedPipeline]
  simp only [gaussian_compact_precisions_eq, gaussian_shared_positive_fft_eq, gaussian_shared_fft_eq]
  rfl

/-- Counts of the shared-denominator recursion, valid for any integer D.
No bound on coefficient or twiddle data is needed for the operation ledger. -/
theorem gaussian_shared_fft_counts (D : ℤ) (k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) :
    2 * (gaussianSharedFFT D k t x).products = k * 2 ^ k ∧
    (gaussianSharedFFT D k t x).additions = k * 2 ^ k := by
  induction k with
  | zero => simp [gaussianSharedFFT]
  | succ k ih =>
    have he := ih (fun l => t l.castSucc)
      (fun j => x ⟨2 * j.val, by rw [pow_succ]; have := j.isLt; omega⟩)
    have ho := ih (fun l => t l.castSucc)
      (fun j => x ⟨2 * j.val + 1, by rw [pow_succ]; have := j.isLt; omega⟩)
    change 2 * (_ + _ + 2 ^ k) = (k + 1) * 2 ^ (k + 1) ∧
      _ + _ + 2 ^ (k + 1) = (k + 1) * 2 ^ (k + 1)
    constructor <;> nlinarith [he.1, he.2, ho.1, ho.2, pow_succ 2 k]

/-- Conversion of actual complex-operation counters to scalar integer counts. -/
theorem gaussian_shared_fft_arithmetic (D : ℤ) (k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) :
    let c := gaussianFFTArithmetic k (gaussianSharedFFT D k t x)
    c.multiplications = 2 * k * 2 ^ k ∧ c.additions = 3 * k * 2 ^ k ∧ c.divisions = k * 2 ^ k := by
  have h := gaussian_shared_fft_counts D k t x
  dsimp only [gaussianFFTArithmetic]
  exact ⟨by nlinarith [h.1], by nlinarith [h.1, h.2], h.1⟩

theorem gaussian_shared_positive_arithmetic (D : ℤ) (k : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar) :
    let c := gaussianFFTArithmetic k (gaussianSharedPositiveFFT D k t x)
    c.multiplications = 2 * k * 2 ^ k ∧ c.additions = 3 * k * 2 ^ k ∧ c.divisions = k * 2 ^ k :=
  gaussian_shared_fft_arithmetic D k t (fun j => gaussianScalarConj (x j))

/-- G79: the same four FFTs contribute 8kN integer multiplications, 12kN
integer add/subs and 4kN divisions. Other pipeline work is explicitly excluded. -/
theorem general_floor_shared_fft_arithmetic (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) :
    let c := (generalFloorSharedPipeline d k s v t1 t2 t3 t4 x).fftArithmetic
    c.multiplications = 8 * k * 2 ^ k ∧ c.additions = 12 * k * 2 ^ k ∧
    c.divisions = 4 * k * 2 ^ k := by
  have hm := fun D t x => (gaussian_shared_fft_arithmetic D k t x).1
  have ha := fun D t x => (gaussian_shared_fft_arithmetic D k t x).2.1
  have hd := fun D t x => (gaussian_shared_fft_arithmetic D k t x).2.2
  have hpm := fun D t x => (gaussian_shared_positive_arithmetic D k t x).1
  have hpa := fun D t x => (gaussian_shared_positive_arithmetic D k t x).2.1
  have hpd := fun D t x => (gaussian_shared_positive_arithmetic D k t x).2.2
  simp only [generalFloorSharedPipeline, gaussianAddArithmetic, hm, ha, hd, hpm, hpa, hpd]
  constructor
  · ring
  · constructor <;> ring

/-- Array lookup and denominator sharing preserve the entire compact output. -/
theorem general_floor_shared_output_eq (d t : ℕ) (input : GaussianDyadicInput d) :
    generalFloorSharedOutput d t input = generalFloorCompactOutput d t input := by
  dsimp only [generalFloorSharedOutput]
  rw [general_floor_shared_pipeline_eq]
  simp only [gaussian_array_twiddles_eq, gaussian_compact_precisions_eq]
  rw [general_floor_compact_output_eq]
  rfl

/-- G80: data-preserving execution improvements inherit the original finite
input's complete circle/Gram/return-bit contract. -/
theorem general_floor_shared_finite_residual (d t : ℕ) (input : GaussianDyadicInput d) :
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
        (a.imagNumerator i).natAbs.size ≤ a.precision + 2)) := by
  rw [general_floor_shared_output_eq]
  exact ⟨rfl, general_floor_compact_finite_residual d t input⟩

/-- Exact integer division semantics of re-encoding; no true input is read. -/
theorem gaussian_reencode_eq_round (d b : ℕ) (input : GaussianDyadicInput d) (i : Fin (d + 1)) :
    gaussianReencode input b i = gaussianScalarRound b (gaussianDyadicDecode input i) := by
  have h := gaussian_rational_pair_round b
    ((input.realNumerator i : ℚ) / 2 ^ input.precision,
      (input.imagNumerator i : ℚ) / 2 ^ input.precision)
  rw [gaussian_rat_dyadic_decode input.precision (input.realNumerator i, input.imagNumerator i)] at h
  exact h

/-- Internally re-encoded coefficients of a valid finite input have bounded
integer numerators at their new denominator, independent of source precision. -/
theorem gaussian_reencode_numerator_bound (d b : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1)
    (i : Fin (d + 1)) : GaussianScalarBound (gaussianReencode input b i) (2 ^ b) := by
  rw [gaussian_reencode_eq_round]
  have hi := general_floor_input_coefficient_bound d (gaussianDyadicDecode input) hP i
  exact ⟨dyadic_round_numerator_bound b _ ((Complex.abs_re_le_norm _).trans hi),
    dyadic_round_numerator_bound b _ ((Complex.abs_im_le_norm _).trans hi)⟩

theorem gaussian_scalar_bound_conj (x : GaussianDyadicScalar) (L : ℕ)
    (h : GaussianScalarBound x L) : GaussianScalarBound (gaussianScalarConj x) L := by
  simpa only [GaussianScalarBound, gaussianScalarConj, Int.natAbs_neg] using h

/-- G81: original finite QSP input discharges the first FFT's full recursive
integer-bit bound. Generated tables and internal re-encoding supply the local
size facts, including saturated input and arbitrary source precision. -/
theorem gaussian_generated_first_fft_bits (d k b : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let x := gaussianReencode input b
    let f : Fin (2 ^ k) → GaussianDyadicScalar := fun j => gaussianScalarConj
      (if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
    GaussianFFTIntegerBounded ((2 : ℤ) ^ b) k (gaussianArrayTwiddles b k) f
      (2 ^ (2 * b + 2 * k + 3) - 1) := by
  dsimp only
  let f : Fin (2 ^ k) → GaussianDyadicScalar := fun j => gaussianScalarConj
    (if h : j.val < d + 1 then gaussianReencode input b ⟨j.val, h⟩ else (0, 0))
  have hx (j : Fin (2 ^ k)) : GaussianScalarBound (f j) (2 ^ b) := by
    apply gaussian_scalar_bound_conj
    split_ifs with hj
    · exact gaussian_reencode_numerator_bound d b input hP ⟨j.val, hj⟩
    · simp [GaussianScalarBound]
  have ht (l : Fin k) (j : Fin (2 ^ l.val)) :
      GaussianScalarBound (gaussianArrayTwiddles b k l j) (2 ^ b) := by
    rw [gaussian_array_twiddles_eq]
    exact (gaussian_computed_twiddles_error b k l j).2
  have h := gaussian_shared_fft_integer_bits b k (2 ^ b) (gaussianArrayTwiddles b k) f
    (one_le_pow₀ (by norm_num)) hx ht
  simpa only [Nat.size_pow, show b + 2 * k + (b + 1) + 2 = 2 * b + 2 * k + 3 by omega] using h

/-- A bound by 2^W-1 is exactly a magnitude-bit bound, including zero. -/
theorem gaussian_integer_bits_iff (n : ℤ) (W : ℕ) :
    n.natAbs.size ≤ W ↔ n.natAbs ≤ 2 ^ W - 1 := by
  rw [Nat.size_le]
  have hp : 0 < (2 : ℕ) ^ W := by positivity
  omega

/-- Convert a decoded norm bound into a bound on every recursive FFT data
integer. The full pipeline below derives the norm bounds from its raw input. -/
theorem gaussian_fft_bits_from_norm (b k h W : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (2 ^ k) → GaussianDyadicScalar)
    (hx : ∀ j, ‖gaussianScalarDecode b (x j)‖ ≤ (2 : ℝ) ^ h)
    (ht : ∀ (l : Fin k) (j : Fin (2 ^ l.val)), GaussianScalarBound (t l j) (2 ^ b))
    (hW : 2 * b + h + 2 * k + 3 ≤ W) :
    GaussianFFTIntegerBounded ((2 : ℤ) ^ b) k t x (2 ^ W - 1) := by
  have hraw (j : Fin (2 ^ k)) : GaussianScalarBound (x j) (2 ^ (b + h)) := by
    have hh := gaussian_scalar_numerator_bound b (2 ^ h) (x j)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hx j)
    simpa only [pow_add, GaussianScalarBound] using hh
  have hh := gaussian_shared_fft_integer_bits b k (2 ^ (b + h)) t x
    (one_le_pow₀ (by norm_num)) hraw ht
  apply gaussian_fft_integer_bound_mono _ k t x _ _ ?_ hh
  apply Nat.sub_le_sub_right _ 1
  apply pow_le_pow_right₀ (by norm_num)
  rw [Nat.size_pow]
  omega

/-- Each generated array entry has at most b+1 magnitude bits per component. -/
theorem gaussian_array_twiddle_component_bits (b k : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)) :
    (gaussianArrayTwiddles b k l j).1.natAbs.size ≤ b + 1 ∧
    (gaussianArrayTwiddles b k l j).2.natAbs.size ≤ b + 1 := by
  rw [gaussian_array_twiddles_eq]
  have h := (gaussian_computed_twiddles_error b k l j).2
  exact ⟨by simpa only [Nat.size_pow] using Nat.size_le_size h.1,
    by simpa only [Nat.size_pow] using Nat.size_le_size h.2⟩

/-- G83: the signed integer payload of the retained table is O(Nb).
This deliberately does not count temporary rational-generation memory. -/
theorem gaussian_twiddle_payload_bound (b k : ℕ) :
    gaussianTwiddlePayloadBits b k ≤ (2 ^ k - 1) * (2 * b + 4) := by
  unfold gaussianTwiddlePayloadBits
  calc
    _ ≤ ∑ l : Fin k, ∑ _j : Fin (2 ^ l.val), (2 * b + 4) := by
      apply Finset.sum_le_sum
      intro l _
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨hr, hi⟩ := gaussian_array_twiddle_component_bits b k l j
      omega
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.sum_mul]
      have h := (gaussian_array_twiddles_storage b k).2
      simp only [gaussianTwiddleArrays, Vector.getElem_ofFn, Vector.size_toArray] at h
      norm_cast
      rw [h]

/-- G82: every arithmetic data integer in all four FFTs fits the displayed
public-parameter word budget. Norms of log, half-spectrum and exp inputs are
derived from their executed accuracy theorems, never supplied by the caller. -/
theorem gaussian_generated_four_fft_bits (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    GaussianFourFFTIntegerBounded d k s v (gaussianArrayTwiddles P.first k)
      (gaussianArrayTwiddles P.log k) (gaussianArrayTwiddles P.half k)
      (gaussianArrayTwiddles P.last k) (gaussianReencode input P.first)
      (2 ^ gaussianSharedWorkBits k s v - 1) := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  let H := 2 ^ k * (s + 1)
  let r := gaussianFFTPrecision k (s + 1) (P.last + 2 * H + 4)
  let W := gaussianSharedWorkBits k s v
  let p := gaussianDyadicDecode input
  let x := gaussianReencode input P.first
  let t1 := gaussianArrayTwiddles P.first k
  let t2 := gaussianArrayTwiddles P.log k
  let t3 := gaussianArrayTwiddles P.half k
  let t4 := gaussianArrayTwiddles P.last k
  let f : Fin (2 ^ k) → GaussianDyadicScalar :=
    fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0)
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k t1 f
  let logs := first.values.map (fun z => gaussianDyadicLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let second := gaussianSharedFFT ((2 : ℤ) ^ P.log) k t2 (fun j => logs[j.val])
  let bins := gaussianHalfBins k second.values
  let third := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.half) k t3 (fun j => bins[j.val])
  let samples := third.values.map (fun z => gaussianDyadicExp P.half z (H + 1) P.last)
  have ht (b : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)) :
      GaussianScalarBound (gaussianArrayTwiddles b k l j) (2 ^ b) := by
    rw [gaussian_array_twiddles_eq]
    exact (gaussian_computed_twiddles_error b k l j).2
  have hte (b : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)) :
      ‖gaussianScalarDecode b (gaussianArrayTwiddles b k l j) - gaussianExactTwiddle l.val j‖ ≤
        2 / (2 : ℝ) ^ b := by
    rw [gaussian_array_twiddles_eq]
    exact (gaussian_computed_twiddles_error b k l j).1
  have hx := gaussian_reencode_error d P.first input
  have hlogs : logs = generalFloorIntegerLogSamples d k s P.log t1 x := by
    dsimp only [logs, first]
    rw [gaussian_shared_positive_fft_eq]
    rfl
  have hsecond : second = generalFloorIntegerLogFFT d k s r t1 t2 x := by
    dsimp only [second]
    rw [gaussian_shared_fft_eq, hlogs]
    rfl
  have hsamples : samples = generalFloorIntegerExpSamples d k s P.last t1 t2 t3 x := by
    dsimp only [samples, third, bins, second, logs, first]
    simp only [gaussian_shared_positive_fft_eq, gaussian_shared_fft_eq]
    rfl
  have hlognorm (j : Fin (2 ^ k)) : ‖gaussianScalarDecode P.log logs[j.val]‖ ≤ (s : ℝ) + 3 := by
    have he := (general_floor_integer_log_samples_error d k s P.log t1 x p hfit hP hx (hte P.first) j).2
    rw [← hlogs] at he
    have href := gaussian_floor_log_reference_bound d k s p hP j
    have herr : 2 / (2 : ℝ) ^ P.log ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have hh := norm_le_norm_sub_add (gaussianScalarDecode P.log logs[j.val]) (generalFloorLogReference k s p j)
    push_cast at href
    linarith
  have hcoeffnorm (j : Fin (2 ^ k)) :
      ‖gaussianScalarDecode (P.log + k) second.values[j.val]‖ ≤ (s : ℝ) + 2 := by
    have he := general_floor_integer_log_fft_error d k s r t1 t2 x p hfit hP hx (hte P.first) (hte P.log) j
    rw [← hsecond] at he
    change ‖gaussianScalarDecode (P.log + k) second.values[j.val] -
      (radixTwoNormalisedFourier k (generalFloorLogReference k s p)).1 j‖ ≤ 1 / (2 : ℝ) ^ (r + k) at he
    have href := gaussian_normalised_fft_norm k (generalFloorLogReference k s p) (s + 1 : ℕ)
      (gaussian_floor_log_reference_bound d k s p hP) j
    have herr : 1 / (2 : ℝ) ^ (r + k) ≤ 1 :=
      (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    have hh := norm_le_norm_sub_add (gaussianScalarDecode (P.log + k) second.values[j.val])
      ((radixTwoNormalisedFourier k (generalFloorLogReference k s p)).1 j)
    push_cast at href
    linarith
  have hbinsnorm (j : Fin (2 ^ k)) : ‖gaussianScalarDecode P.half bins[j.val]‖ ≤ (s : ℝ) + 2 := by
    change ‖gaussianScalarDecode ((P.log + k) + 1) (gaussianHalfBins k second.values)[j.val]‖ ≤ _
    rw [gaussian_half_bins_exact]
    exact gaussian_half_reference_norm k _ ((s : ℝ) + 2) (by positivity) hcoeffnorm j
  have hexpnorm (j : Fin (2 ^ k)) :
      ‖gaussianScalarDecode P.last samples[j.val]‖ ≤ (2 : ℝ) ^ (2 * H + 2) := by
    have he := general_floor_integer_exp_samples_error d k s P.last t1 t2 t3 x p hfit hP
      hx (hte P.first) (hte P.log) (hte P.half) j
    rw [← hsamples] at he
    have href := gaussian_exp_norm_nat_bound H _ (gaussian_floor_half_reference_bound d k s p hP j)
    have herr : 2 / (2 : ℝ) ^ P.last ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have hh := norm_le_norm_sub_add (gaussianScalarDecode P.last samples[j.val])
      (Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j))
    have hp : (1 : ℝ) ≤ 2 ^ (2 * H) := one_le_pow₀ (by norm_num)
    push_cast at href
    rw [pow_add]
    norm_num only [pow_two]
    nlinarith
  have hsmall : (s : ℝ) + 3 ≤ (2 : ℝ) ^ (s + 3).size := by
    exact_mod_cast (Nat.lt_size_self (s + 3)).le
  have hW1 : 2 * P.first + 2 * k + 3 ≤ W := by
    change 2 * P.first + 2 * k + 3 ≤
      2 * (P.first + P.log + P.half + P.last) + 2 * k + (s + 3).size + 2 * H + 5
    omega
  have hW2 : 2 * P.log + (s + 3).size + 2 * k + 3 ≤ W := by
    change 2 * P.log + (s + 3).size + 2 * k + 3 ≤
      2 * (P.first + P.log + P.half + P.last) + 2 * k + (s + 3).size + 2 * H + 5
    omega
  have hW3 : 2 * P.half + (s + 3).size + 2 * k + 3 ≤ W := by
    change 2 * P.half + (s + 3).size + 2 * k + 3 ≤
      2 * (P.first + P.log + P.half + P.last) + 2 * k + (s + 3).size + 2 * H + 5
    omega
  have hW4 : 2 * P.last + (2 * H + 2) + 2 * k + 3 ≤ W := by
    change 2 * P.last + (2 * H + 2) + 2 * k + 3 ≤
      2 * (P.first + P.log + P.half + P.last) + 2 * k + (s + 3).size + 2 * H + 5
    omega
  change GaussianFFTIntegerBounded ((2 : ℤ) ^ P.first) k t1 (fun j => gaussianScalarConj (f j)) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.log) k t2 (fun j => logs[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.half) k t3 (fun j => gaussianScalarConj bins[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.last) k t4 (fun j => samples[j.val]) (2 ^ W - 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply gaussian_fft_integer_bound_mono _ k t1 (fun j => gaussianScalarConj (f j)) _ _ ?_
      (gaussian_generated_first_fft_bits d k P.first input hP)
    exact Nat.sub_le_sub_right (pow_le_pow_right₀ (by norm_num) hW1) 1
  · exact gaussian_fft_bits_from_norm P.log k (s + 3).size W t2 (fun j => logs[j.val])
      (fun j => (hlognorm j).trans hsmall) (ht P.log) hW2
  · apply gaussian_fft_bits_from_norm P.half k (s + 3).size W t3 _ ?_ (ht P.half) hW3
    intro j
    rw [gaussian_scalar_decode_conj, norm_star]
    exact (hbinsnorm j).trans (by linarith)
  · exact gaussian_fft_bits_from_norm P.last k (2 * H + 2) W t4 _ hexpnorm (ht P.last) hW4

/-- G84: the audit word budget is affine in grid length times log range,
precision target and binary sizes. It does not build a 2^precision integer. -/
theorem gaussian_shared_work_bits_formula (k s v : ℕ) :
    gaussianSharedWorkBits k s v =
      30 * 2 ^ k * (s + 1) + 48 * k + 8 * v + 2 * s + 22 * (k + 1).size +
        12 * (s + 2).size + (s + 3).size + 99 := by
  simp only [gaussianSharedWorkBits, gaussianCompactPrecisions, gaussianFFTPrecision,
    Nat.add_assoc, show (1 + 1 : ℕ).size = 2 by decide]
  ring

/-- G85: every displayed integer in the exact defect computation fits the
specified bits, including the pre-subtraction scaled squared norm. -/
theorem gaussian_defect_integer_bits (b k s : ℕ) (x : GaussianDyadicScalar)
    (hx : GaussianScalarBound x (2 ^ (b + 2 * k))) :
    ∀ n ∈ gaussianDefectWork b s x, n.natAbs.size ≤ 2 * b + s + 4 * k + 3 := by
  let Z := (2 : ℕ) ^ (2 * b + s + 4 * k)
  have hp (i : ℕ) (hi : i ≤ 2 * b + s + 4 * k) : (2 : ℕ) ^ i ≤ Z :=
    pow_le_pow_right₀ (by norm_num) hi
  have hxZ := hp (b + 2 * k) (by omega)
  have hsZ := hp s (by omega)
  have hbZ := hp (2 * b) (by omega)
  have hbsZ := hp (2 * b + s) (by omega)
  have hsqZ := hp (2 * b + 4 * k) (by omega)
  have hsquare (a : ℤ) (ha : a.natAbs ≤ 2 ^ (b + 2 * k)) :
      (a * a).natAbs ≤ (2 : ℕ) ^ (2 * b + 4 * k) := by
    rw [Int.natAbs_mul]
    calc
      _ ≤ 2 ^ (b + 2 * k) * 2 ^ (b + 2 * k) := Nat.mul_le_mul ha ha
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hr := hsquare x.1 hx.1
  have hi := hsquare x.2 hx.2
  have hsum : (x.1 * x.1 + x.2 * x.2).natAbs ≤ 2 * 2 ^ (2 * b + 4 * k) := by
    have h := Int.natAbs_add_le (x.1 * x.1) (x.2 * x.2)
    omega
  have hscaled : ((2 : ℤ) ^ s * (x.1 * x.1 + x.2 * x.2)).natAbs ≤ 2 * Z := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    norm_num only [Int.natAbs_natCast]
    calc
      _ ≤ 2 ^ s * (2 * 2 ^ (2 * b + 4 * k)) := Nat.mul_le_mul_left _ hsum
      _ = _ := by dsimp only [Z]; simp only [pow_add]; ring
  have hdc : ((2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b)).natAbs ≤ 2 * Z := by
    have h := Int.natAbs_add_le ((2 : ℤ) ^ (2 * b + s)) ((2 : ℤ) ^ (2 * b))
    norm_num only [Int.natAbs_pow, Int.natAbs_natCast] at h
    omega
  have hdef : (gaussianIntegerDefect b s x).natAbs ≤ 4 * Z := by
    have h := Int.natAbs_sub_le ((2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b))
      ((2 : ℤ) ^ s * (x.1 * x.1 + x.2 * x.2))
    change (gaussianIntegerDefect b s x).natAbs ≤ _ at h
    omega
  have hstrict : 4 * Z < 2 ^ (2 * b + s + 4 * k + 3) := by
    dsimp only [Z]
    rw [pow_add (2 : ℕ) (2 * b + s + 4 * k) 3]
    norm_num
    have hpos : 0 < (2 : ℕ) ^ (2 * b + s + 4 * k) := by positivity
    omega
  intro n hn
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt ?_ hstrict
  simp only [gaussianDefectWork, List.mem_cons, List.not_mem_nil, or_false] at hn
  obtain ⟨hxr, hxi⟩ := hx
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num only [Int.natAbs_pow, Int.natAbs_natCast] <;> omega

/-- Generated positive FFT data have a raw bound sufficient for the exact
defect calculation. This is independent of a sample-accuracy certificate. -/
theorem gaussian_generated_first_values_bound (d k b : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let x := gaussianReencode input b
    let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ b) k (gaussianArrayTwiddles b k)
      (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
    ∀ j : Fin (2 ^ k), GaussianScalarBound first.values[j.val] (2 ^ (b + 2 * k)) := by
  dsimp only
  let f : Fin (2 ^ k) → GaussianDyadicScalar :=
    fun j => if h : j.val < d + 1 then gaussianReencode input b ⟨j.val, h⟩ else (0, 0)
  have hx (j : Fin (2 ^ k)) : GaussianScalarBound (gaussianScalarConj (f j)) (2 ^ b) := by
    apply gaussian_scalar_bound_conj
    dsimp only [f]
    split_ifs with hj
    · exact gaussian_reencode_numerator_bound d b input hP ⟨j.val, hj⟩
    · simp [GaussianScalarBound]
  have ht (l : Fin k) (j : Fin (2 ^ l.val)) : GaussianScalarBound (gaussianArrayTwiddles b k l j) (2 ^ b) := by
    rw [gaussian_array_twiddles_eq]
    exact (gaussian_computed_twiddles_error b k l j).2
  have h := (gaussian_shared_fft_integer_bounds b k (2 ^ b) (gaussianArrayTwiddles b k)
    (fun j => gaussianScalarConj (f j)) (one_le_pow₀ (by norm_num)) hx ht).1
  have hscale : 3 ^ k * 2 ^ b ≤ 2 ^ (b + 2 * k) := by
    calc
      _ ≤ ((2 : ℕ) ^ 2) ^ k * 2 ^ b := by gcongr; norm_num
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  intro j
  change GaussianScalarBound (gaussianSharedPositiveFFT ((2 : ℤ) ^ b) k (gaussianArrayTwiddles b k) f).values[j.val] _
  simp only [gaussianSharedPositiveFFT, Vector.getElem_map]
  exact gaussian_scalar_bound_conj _ _ (gaussian_scalar_bound_mono _ (h j) hscale)

/-- G86: first-FFT validity bounds all subsequent defect integer intermediates. -/
theorem gaussian_generated_defect_bits (d k s b : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let x := gaussianReencode input b
    let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ b) k (gaussianArrayTwiddles b k)
      (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
    ∀ j : Fin (2 ^ k), ∀ n ∈ gaussianDefectWork b s first.values[j.val],
      n.natAbs.size ≤ 2 * b + s + 4 * k + 3 := by
  dsimp only
  intro j
  exact gaussian_defect_integer_bits b k s _ (gaussian_generated_first_values_bound d k b input hP j)

/-- G87: exact common-denominator semantics and core arithmetic counts. -/
theorem gaussian_log_integer_run_correct (A D n : ℕ) (hD : 0 < D) :
    let r := gaussianLogIntegerRun A D n
    r.power = A ^ n ∧ r.factorial = n.factorial ∧
    r.denominator = D ^ n * n.factorial ∧
    (r.numerator : ℚ) / (r.denominator : ℚ) = (gaussianLogSeriesRun ((A : ℚ) / D) n).2 ∧
    r.multiplications = 6 * n ∧ r.additions = n := by
  dsimp only
  induction n with
  | zero => simp [gaussianLogIntegerRun, gaussianLogSeriesRun]
  | succ n ih =>
    obtain ⟨hp, hf, hd, hs, hm, ha⟩ := ih
    have hDq : (D : ℚ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℚ) ≠ 0 := by positivity
    have hnq : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [gaussianLogIntegerRun, hp, pow_succ]
    · simp only [gaussianLogIntegerRun, hf, Nat.factorial_succ]
    · simp only [gaussianLogIntegerRun, hd, pow_succ, Nat.factorial_succ]
      ring
    · change (((n + 1) * D * (gaussianLogIntegerRun A D n).numerator +
          (gaussianLogIntegerRun A D n).factorial * ((gaussianLogIntegerRun A D n).power * A) : ℕ) : ℚ) /
          (((n + 1) * D * (gaussianLogIntegerRun A D n).denominator : ℕ) : ℚ) =
        (gaussianLogSeriesRun ((A : ℚ) / D) n).2 +
          (gaussianLogSeriesRun ((A : ℚ) / D) n).1 * ((A : ℚ) / D) / (n + 1 : ℕ)
      rw [← hs, (gaussian_log_series_value ((A : ℚ) / D) n).1, hp, hf, hd]
      push_cast
      rw [div_pow]
      field_simp
    · simp only [gaussianLogIntegerRun, hm]
      omega
    · simp only [gaussianLogIntegerRun, ha]

/-- The explicit positive denominator represents the old finite log. -/
theorem gaussian_integer_log_fraction_correct (e v s : ℕ) :
    let r := gaussianIntegerLogFraction e v s
    0 < r.denominator ∧ (r.numerator : ℚ) / (r.denominator : ℚ) = gaussianLogApprox e v s := by
  let m := v.size
  let D := 2 ^ m
  let n := gaussianLogTerms e v s
  let a := gaussianLogIntegerRun (D - v) D n
  let c := gaussianLogIntegerRun 1 2 n
  have hD : 0 < D := by dsimp [D]; positivity
  have hvD : v ≤ D := (Nat.lt_size_self v).le
  have ha := gaussian_log_integer_run_correct (D - v) D n hD
  have hc := gaussian_log_integer_run_correct 1 2 n (by norm_num)
  have had : 0 < a.denominator := by
    change 0 < (gaussianLogIntegerRun (D-v) D n).denominator
    rw [ha.2.2.1]; positivity
  have hcd : 0 < c.denominator := by
    change 0 < (gaussianLogIntegerRun 1 2 n).denominator
    rw [hc.2.2.1]; positivity
  have hadq : (a.denominator : ℚ) ≠ 0 := by positivity
  have hcdq : (c.denominator : ℚ) ≠ 0 := by positivity
  have harg : ((D - v : ℕ) : ℚ) / (D : ℚ) = 1 - (v : ℚ) / 2 ^ m := by
    rw [Nat.cast_sub hvD]
    dsimp [D]
    push_cast
    field_simp
  change 0 < a.denominator * c.denominator ∧ _
  refine ⟨Nat.mul_pos had hcd, ?_⟩
  have has : (a.numerator : ℚ) / (a.denominator : ℚ) =
      (gaussianLogSeriesRun (1 - (v : ℚ) / 2 ^ m) n).2 := by
    simpa only [harg] using ha.2.2.2.1
  have hcs : (c.numerator : ℚ) / (c.denominator : ℚ) =
      (gaussianLogSeriesRun (1 / 2) n).2 := by simpa using hc.2.2.2.1
  change ((-((a.numerator : ℤ) * c.denominator) + ((m : ℤ) - e) * c.numerator * a.denominator : ℤ) : ℚ) /
      ((a.denominator * c.denominator : ℕ) : ℚ) =
      -(gaussianLogSeriesRun (1 - (v : ℚ) / 2 ^ m) n).2 +
        ((m : ℚ) - e) * (gaussianLogSeriesRun (1 / 2) n).2
  rw [← has, ← hcs]
  push_cast
  field_simp

/-- Integer division of an unreduced fraction needs no rational normalization. -/
theorem gaussian_unreduced_round_eq (N : ℤ) (D b : ℕ) :
    ((2 : ℤ) ^ b * N) / (D : ℤ) = gaussianRationalRound b ((N : ℚ) / D) := by
  rw [gaussian_rational_round_eq_floor]
  have h := (Int.floor_div_natCast ((((2 : ℤ) ^ b * N : ℤ) : ℝ)) D).symm
  simp only [Int.floor_intCast] at h
  rw [h]
  congr 1
  push_cast
  ring

/-- G88: all log output integers are preserved, not merely their error. -/
theorem gaussian_integer_dyadic_log_eq (e v b : ℕ) :
    gaussianIntegerDyadicLog e v b = gaussianDyadicLog e v b := by
  have h := (gaussian_integer_log_fraction_correct e v (b + 2)).2
  dsimp only [gaussianIntegerDyadicLog, gaussianDyadicLog]
  rw [gaussian_unreduced_round_eq, h]

/-- G89: the integer-only log keeps the old positive-domain error guarantee. -/
theorem gaussian_integer_dyadic_log_error (e v b : ℕ) (hv : 0 < v) :
    ‖gaussianScalarDecode b (gaussianIntegerDyadicLog e v b) -
      ((Real.log ((v : ℝ) / (2 : ℝ) ^ e) : ℝ) : ℂ)‖ ≤ 2 / (2 : ℝ) ^ b := by
  rw [gaussian_integer_dyadic_log_eq]
  exact gaussian_dyadic_log_error e v b hv

/-- The new Taylor term is at most the next common denominator. -/
theorem gaussian_log_integer_term_le (A D n : ℕ) (hD : 0 < D) (hA : A ≤ D) :
    let r := gaussianLogIntegerRun A D n
    r.factorial * (r.power * A) ≤ (n + 1) * D * r.denominator := by
  have h := gaussian_log_integer_run_correct A D n hD
  dsimp only
  rw [h.1, h.2.1, h.2.2.1]
  calc
    _ ≤ n.factorial * (D ^ n * D) := by gcongr
    _ = D * (D ^ n * n.factorial) := by ring
    _ ≤ (n + 1) * D * (D ^ n * n.factorial) := by
      simpa only [Nat.mul_assoc] using Nat.le_mul_of_pos_left (D * (D ^ n * n.factorial)) (by omega : 0 < n + 1)

/-- On 0≤A/D≤1 the unreduced Taylor numerator is at most n times its
common denominator. This controls growth without assuming reduction by gcd. -/
theorem gaussian_log_integer_numerator_le (A D n : ℕ) (hD : 0 < D) (hA : A ≤ D) :
    (gaussianLogIntegerRun A D n).numerator ≤ n * (gaussianLogIntegerRun A D n).denominator := by
  induction n with
  | zero => simp [gaussianLogIntegerRun]
  | succ n ih =>
    have ht := gaussian_log_integer_term_le A D n hD hA
    have hs := Nat.mul_le_mul_left ((n + 1) * D) ih
    change (n + 1) * D * (gaussianLogIntegerRun A D n).numerator +
      (gaussianLogIntegerRun A D n).factorial * ((gaussianLogIntegerRun A D n).power * A) ≤
      (n + 1) * ((n + 1) * D * (gaussianLogIntegerRun A D n).denominator)
    nlinarith only [ht, hs]

/-- Common-denominator growth is monotone in the truncation length. -/
theorem gaussian_log_integer_cap_mono (D j n : ℕ) (hD : 0 < D) (hjn : j ≤ n) :
    (j + 2) * D ^ (j + 1) * (j + 1).factorial ≤
      (n + 2) * D ^ (n + 1) * (n + 1).factorial := by
  gcongr

/-- All raw natural operands at the selected step have this unreduced bound. -/
theorem gaussian_log_integer_work_le (A D j : ℕ) (hD : 0 < D) (hA : A ≤ D) :
    ∀ z ∈ gaussianLogIntegerWork A D j,
      z ≤ (j + 2) * D ^ (j + 1) * (j + 1).factorial := by
  cases j with
  | zero =>
    intro z hz
    simp only [gaussianLogIntegerWork, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num <;> omega
  | succ n =>
    let r := gaussianLogIntegerRun A D n
    let U := (n + 1) * D * r.denominator
    have h := gaussian_log_integer_run_correct A D n hD
    have hden : r.denominator = D ^ n * n.factorial := h.2.2.1
    have hr1 : 1 ≤ r.denominator := by
      have hp : 0 < r.denominator := by rw [hden]; positivity
      omega
    have hpowD : 1 ≤ D ^ n := one_le_pow₀ (by omega)
    have hrf : r.factorial ≤ r.denominator := by
      change (gaussianLogIntegerRun A D n).factorial ≤ _
      rw [h.2.1, hden]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hrp : r.power ≤ r.denominator := by
      change (gaussianLogIntegerRun A D n).power ≤ _
      rw [h.1, hden]
      calc
        _ ≤ D ^ n := Nat.pow_le_pow_left hA n
        _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.factorial_pos n)
    have hnum : r.numerator ≤ n * r.denominator := gaussian_log_integer_numerator_le A D n hD hA
    have hU : r.denominator ≤ U := by
      exact Nat.le_mul_of_pos_left _ (by positivity : 0 < (n + 1) * D)
    have hscale : (n + 1) * D ≤ U := Nat.le_mul_of_pos_right _ (by omega)
    have hnewp : r.power * A ≤ U := by
      calc
        _ ≤ r.denominator * D := Nat.mul_le_mul hrp hA
        _ = D * r.denominator := Nat.mul_comm _ _
        _ ≤ (n + 1) * (D * r.denominator) := Nat.le_mul_of_pos_left _ (by omega)
        _ = U := by dsimp only [U]; ring
    have hnewf : (n + 1) * r.factorial ≤ U := by
      calc
        _ ≤ (n + 1) * r.denominator := Nat.mul_le_mul_left _ hrf
        _ ≤ D * ((n + 1) * r.denominator) := Nat.le_mul_of_pos_left _ hD
        _ = U := by dsimp only [U]; ring
    have ht : r.factorial * (r.power * A) ≤ U := gaussian_log_integer_term_le A D n hD hA
    have hs : (n + 1) * D * r.numerator ≤ n * U := by
      have hh := Nat.mul_le_mul_left ((n + 1) * D) hnum
      dsimp only [U]
      nlinarith only [hh]
    have hUeq : U = D ^ (n + 1) * (n + 1).factorial := by
      dsimp only [U]
      rw [hden, pow_succ, Nat.factorial_succ]
      ring
    have hcap : (n + 2) * U ≤ (n + 1 + 2) * D ^ (n + 1 + 1) * (n + 1 + 1).factorial := by
      rw [hUeq]
      simpa only [Nat.mul_assoc] using gaussian_log_integer_cap_mono D n (n + 1) hD (by omega)
    have hUcap : U ≤ (n + 2) * U := Nat.le_mul_of_pos_left _ (by omega)
    have hncap : n * U ≤ (n + 2) * U := Nat.mul_le_mul_right _ (by omega)
    have hdcap : D ≤ (n + 2) * U :=
      ((Nat.le_mul_of_pos_left D (by omega : 0 < n + 1)).trans hscale).trans hUcap
    have hicap : n + 1 ≤ (n + 2) * U :=
      ((Nat.le_mul_of_pos_right (n + 1) hD).trans hscale).trans hUcap
    have hnewnum : (n + 1) * D * r.numerator + r.factorial * (r.power * A) ≤ (n + 2) * U := by
      calc
        _ ≤ n * U + U := Nat.add_le_add hs ht
        _ = (n + 1) * U := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    intro z hz
    apply le_trans ?_ hcap
    simp only [gaussianLogIntegerWork, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hA.trans hdcap
    · exact hdcap
    · exact hicap
    · exact (hrp.trans hU).trans hUcap
    · exact (hrf.trans hU).trans hUcap
    · exact hU.trans hUcap
    · exact (hnum.trans (Nat.mul_le_mul_left n hU)).trans hncap
    · exact hnewp.trans hUcap
    · exact hnewf.trans hUcap
    · exact hscale.trans hUcap
    · exact hUcap
    · exact ht.trans hUcap
    · exact hs.trans hncap
    · exact hnewnum

/-- Factorial common denominators have polynomial binary length. -/
theorem gaussian_log_integer_cap_bits (D n : ℕ) :
    (n + 2) * D ^ (n + 1) * (n + 1).factorial < 2 ^ gaussianLogLoopBits D n := by
  let a := D.size
  let c := (n + 2).size
  have hd : D ≤ 2 ^ a := (Nat.lt_size_self D).le
  have hc : n + 1 ≤ 2 ^ c := by
    dsimp only [c]
    have h := Nat.lt_size_self (n + 2)
    omega
  have hf : (n + 1).factorial ≤ (2 ^ c) ^ (n + 1) :=
    (Nat.factorial_le_pow (n + 1)).trans (Nat.pow_le_pow_left hc (n + 1))
  calc
    _ ≤ (n + 2) * (2 ^ a) ^ (n + 1) * (2 ^ c) ^ (n + 1) := by gcongr
    _ < (2 ^ c) * (2 ^ a) ^ (n + 1) * (2 ^ c) ^ (n + 1) := by
      gcongr
      exact Nat.lt_size_self (n + 2)
    _ = 2 ^ ((n + 1) * a + (n + 2) * c) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      dsimp only [gaussianLogLoopBits, a, c]
      nlinarith

/-- G90: all Taylor work integers at every visited step satisfy the budget. -/
theorem gaussian_log_integer_work_bits (A D n : ℕ) (hD : 0 < D) (hA : A ≤ D) :
    ∀ j : ℕ, j ≤ n → ∀ z ∈ gaussianLogIntegerWork A D j,
      z.size ≤ gaussianLogLoopBits D n := by
  intro j hj z hz
  apply Nat.size_le.mpr
  exact ((gaussian_log_integer_work_le A D j hD hA z hz).trans
    (gaussian_log_integer_cap_mono D j n hD hj)).trans_lt (gaussian_log_integer_cap_bits D n)

/-- The retained data fields have the same word budget as all step operands. -/
theorem gaussian_log_integer_state_bits (A D n : ℕ) (hD : 0 < D) (hA : A ≤ D) :
    let r := gaussianLogIntegerRun A D n
    r.power < 2 ^ gaussianLogLoopBits D n ∧ r.factorial < 2 ^ gaussianLogLoopBits D n ∧
    r.denominator < 2 ^ gaussianLogLoopBits D n ∧ r.numerator < 2 ^ gaussianLogLoopBits D n := by
  have h := gaussian_log_integer_work_bits A D n hD hA n (le_refl n)
  cases n with
  | zero => norm_num [gaussianLogIntegerRun, gaussianLogLoopBits]
  | succ n =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Nat.size_le.mp <;> apply h <;>
      simp [gaussianLogIntegerWork, gaussianLogIntegerRun]

/-- Signed integer products have the sum of the operand magnitude bits. -/
theorem gaussian_integer_mul_bits (x y : ℤ) (a b : ℕ)
    (hx : x.natAbs.size ≤ a) (hy : y.natAbs.size ≤ b) : (x * y).natAbs.size ≤ a + b := by
  apply Nat.size_le.mpr
  rw [Int.natAbs_mul, pow_add]
  exact (Nat.mul_le_mul_right y.natAbs (Nat.size_le.mp hx).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp hy) (by positivity))

/-- One carry bit suffices for an integer sum, independent of operand signs. -/
theorem gaussian_integer_add_bits (x y : ℤ) (a b : ℕ)
    (hx : x.natAbs.size ≤ a) (hy : y.natAbs.size ≤ b) :
    (x + y).natAbs.size ≤ max a b + 1 := by
  have hx' : x.natAbs < 2 ^ max a b :=
    (Nat.size_le.mp hx).trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  have hy' : y.natAbs < 2 ^ max a b :=
    (Nat.size_le.mp hy).trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  apply Nat.size_le.mpr
  have h := Int.natAbs_add_le x y
  rw [pow_succ]
  omega

/-- Downward division by a positive natural cannot increase magnitude bits. -/
theorem gaussian_integer_div_bits (x : ℤ) (D a : ℕ) (hD : 0 < D)
    (hx : x.natAbs.size ≤ a) : (x / (D : ℤ)).natAbs.size ≤ a := by
  have h := gaussian_integer_div_bound D x.natAbs hD x (Nat.le_mul_of_pos_left _ hD)
  exact (Nat.size_le_size h).trans hx

/-- G91: two integer loops and the complete signed combination share a
polynomial word bound, including the final numerator before division. -/
theorem gaussian_integer_log_work_bits (e v b : ℕ) :
    let n := gaussianLogTerms e v (b + 2)
    let W := gaussianIntegerLogBits e v b
    (∀ j : ℕ, j ≤ n → ∀ z ∈ gaussianLogIntegerWork (2 ^ v.size - v) (2 ^ v.size) j, z.size ≤ W) ∧
    (∀ j : ℕ, j ≤ n → ∀ z ∈ gaussianLogIntegerWork 1 2 j, z.size ≤ W) ∧
    (∀ z ∈ gaussianIntegerLogWork e v b, z.natAbs.size ≤ W) := by
  let m := v.size
  let n := gaussianLogTerms e v (b + 2)
  let A := gaussianLogLoopBits (2 ^ m) n
  let C := gaussianLogLoopBits 2 n
  let h := (m + e + 1).size
  let W := gaussianIntegerLogBits e v b
  let a := gaussianLogIntegerRun (2 ^ m - v) (2 ^ m) n
  let c := gaussianLogIntegerRun 1 2 n
  let w := (m : ℤ) - e
  have hW : W = A + C + b + h + m + 4 := by
    dsimp only [W, gaussianIntegerLogBits, A, C, gaussianLogLoopBits, m, n, h]
    rw [Nat.size_pow]
    norm_num only [show (2 : ℕ).size = 2 by decide]
    ring
  have ha := gaussian_log_integer_state_bits (2 ^ m - v) (2 ^ m) n (by positivity) (Nat.sub_le _ _)
  have hc := gaussian_log_integer_state_bits 1 2 n (by norm_num) (by norm_num)
  have han : (a.numerator : ℤ).natAbs.size ≤ A := by
    simpa only [Int.natAbs_natCast] using Nat.size_le.mpr ha.2.2.2
  have had : (a.denominator : ℤ).natAbs.size ≤ A := by
    simpa only [Int.natAbs_natCast] using Nat.size_le.mpr ha.2.2.1
  have hcn : (c.numerator : ℤ).natAbs.size ≤ C := by
    simpa only [Int.natAbs_natCast] using Nat.size_le.mpr hc.2.2.2
  have hcd : (c.denominator : ℤ).natAbs.size ≤ C := by
    simpa only [Int.natAbs_natCast] using Nat.size_le.mpr hc.2.2.1
  have hwm : (m : ℤ).natAbs.size ≤ h := by
    simpa only [Int.natAbs_natCast] using Nat.size_le_size (show m ≤ m + e + 1 by omega)
  have hwe : (e : ℤ).natAbs.size ≤ h := by
    simpa only [Int.natAbs_natCast] using Nat.size_le_size (show e ≤ m + e + 1 by omega)
  have hw : w.natAbs.size ≤ h := by
    have hh := Int.natAbs_sub_le (m : ℤ) (e : ℤ)
    simp only [Int.natAbs_natCast] at hh
    exact Nat.size_le_size (hh.trans (show m + e ≤ m + e + 1 by omega))
  have hac := gaussian_integer_mul_bits (a.numerator : ℤ) c.denominator A C han hcd
  have hwc := gaussian_integer_mul_bits w c.numerator h C hw hcn
  have hwca := gaussian_integer_mul_bits (w * c.numerator) a.denominator (h + C) A hwc had
  have hneg : (-((a.numerator : ℤ) * c.denominator)).natAbs.size ≤ A + C := by
    simpa only [Int.natAbs_neg] using hac
  have hnum := gaussian_integer_add_bits (-((a.numerator : ℤ) * c.denominator))
    (w * c.numerator * a.denominator) (A + C) (h + C + A) hneg hwca
  have hden := gaussian_integer_mul_bits (a.denominator : ℤ) c.denominator A C had hcd
  have hshift : ((2 : ℤ) ^ b).natAbs.size ≤ b + 1 := by
    norm_num only [Int.natAbs_pow, Int.natAbs_natCast, Nat.size_pow]
    exact le_rfl
  have hscaled := gaussian_integer_mul_bits ((2 : ℤ) ^ b)
    (-((a.numerator : ℤ) * c.denominator) + w * c.numerator * a.denominator)
    (b + 1) (max (A + C) (h + C + A) + 1) hshift hnum
  have hpos : 0 < a.denominator * c.denominator := (gaussian_integer_log_fraction_correct e v (b + 2)).1
  have hquot := gaussian_integer_div_bits
    ((2 : ℤ) ^ b * (-((a.numerator : ℤ) * c.denominator) + w * c.numerator * a.denominator))
    (a.denominator * c.denominator) _ hpos hscaled
  refine ⟨?_, ?_, ?_⟩
  · intro j hj z hz
    exact (gaussian_log_integer_work_bits _ _ n (by positivity) (Nat.sub_le _ _) j hj z hz).trans (show A ≤ W by omega)
  · intro j hj z hz
    exact (gaussian_log_integer_work_bits 1 2 n (by norm_num) (by norm_num) j hj z hz).trans (show C ≤ W by omega)
  · intro z hz
    simp only [gaussianIntegerLogWork, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hwm.trans (by omega)
    · exact hwe.trans (by omega)
    · simp only [Int.natAbs_natCast]; change m ≤ W; omega
    · exact hw.trans (by omega)
    · exact han.trans (by omega)
    · exact had.trans (by omega)
    · exact hcn.trans (by omega)
    · exact hcd.trans (by omega)
    · exact hac.trans (by omega)
    · exact hwc.trans (by omega)
    · exact hwca.trans (by omega)
    · exact hneg.trans (by omega)
    · exact hnum.trans (by omega)
    · exact hden.trans (by omega)
    · exact hshift.trans (by omega)
    · exact hscaled.trans (by omega)
    · simpa only [Nat.cast_mul] using hquot.trans (show b + 1 + (max (A + C) (h + C + A) + 1) ≤ W by omega)

/-- Counters are attached without changing the final log integer. -/
theorem gaussian_counted_integer_log_value (e v b : ℕ) :
    (gaussianCountedIntegerLog e v b).value = gaussianDyadicLog e v b := by
  calc
    _ = gaussianIntegerDyadicLog e v b := by
      simp only [gaussianCountedIntegerLog, gaussianIntegerDyadicLog, gaussianIntegerLogFraction, Nat.cast_mul]
    _ = _ := gaussian_integer_dyadic_log_eq e v b

/-- G92: the two executed integer loops supply the actual core log ledger. -/
theorem gaussian_counted_integer_log_correct (e v b : ℕ) :
    let r := gaussianCountedIntegerLog e v b
    r.value = gaussianDyadicLog e v b ∧ r.terms = gaussianLogTerms e v (b + 2) ∧
    r.arithmetic.multiplications = 12 * r.terms + 5 ∧
    r.arithmetic.additions = 2 * r.terms + 2 ∧ r.arithmetic.divisions = 1 := by
  have ha := gaussian_log_integer_run_correct (2 ^ v.size - v) (2 ^ v.size)
    (gaussianLogTerms e v (b + 2)) (by positivity)
  have hc := gaussian_log_integer_run_correct 1 2 (gaussianLogTerms e v (b + 2)) (by norm_num)
  refine ⟨gaussian_counted_integer_log_value e v b, rfl, ?_, ?_, rfl⟩
  · dsimp only [gaussianCountedIntegerLog]
    rw [ha.2.2.2.2.1, hc.2.2.2.2.1]
    omega
  · dsimp only [gaussianCountedIntegerLog]
    rw [ha.2.2.2.2.2, hc.2.2.2.2.2]
    omega

/-- G93: substituting the integer log preserves full output and FFT counts. -/
theorem general_floor_log_integer_pipeline_eq (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) :
    (generalFloorLogIntegerPipeline d k s v t1 t2 t3 t4 x).output =
      (generalFloorSharedPipeline d k s v t1 t2 t3 t4 x).output ∧
    (generalFloorLogIntegerPipeline d k s v t1 t2 t3 t4 x).fftArithmetic =
      (generalFloorSharedPipeline d k s v t1 t2 t3 t4 x).fftArithmetic := by
  simp only [generalFloorLogIntegerPipeline, generalFloorSharedPipeline,
    Vector.getElem_map, gaussian_counted_integer_log_value, and_self]

/-- Both finite drivers return exactly the same coefficient data. -/
theorem general_floor_log_integer_output_eq (d t : ℕ) (input : GaussianDyadicInput d) :
    generalFloorLogIntegerOutput d t input = generalFloorSharedOutput d t input := by
  dsimp only [generalFloorLogIntegerOutput, generalFloorSharedOutput]
  exact (general_floor_log_integer_pipeline_eq _ _ _ _ _ _ _ _ _).1

/-- G94: whole-circle correctness is preserved by the new integer log. -/
theorem general_floor_log_integer_finite_residual (d t : ℕ) (input : GaussianDyadicInput d) :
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
        (a.imagNumerator i).natAbs.size ≤ a.precision + 2)) := by
  rw [general_floor_log_integer_output_eq]
  exact ⟨rfl, (general_floor_shared_finite_residual d t input).2⟩

/-- G95: summing the actual per-sample ledgers gives the core log arithmetic. -/
theorem general_floor_integer_log_arithmetic (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) :
    let r := generalFloorLogIntegerPipeline d k s v t1 t2 t3 t4 x
    r.logArithmetic.multiplications = 12 * r.logTerms + 5 * 2 ^ k ∧
    r.logArithmetic.additions = 2 * r.logTerms + 2 * 2 ^ k ∧
    r.logArithmetic.divisions = 2 ^ k := by
  have hm := fun e v b => (gaussian_counted_integer_log_correct e v b).2.2.1
  have ha := fun e v b => (gaussian_counted_integer_log_correct e v b).2.2.2.1
  have hd := fun e v b => (gaussian_counted_integer_log_correct e v b).2.2.2.2
  simp only [generalFloorLogIntegerPipeline, Vector.getElem_map, hm, ha, hd]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.mul_comm]

/-- Binary input length, rather than input value, controls the log cutoff. -/
theorem gaussian_log_cutoff_le (e u b M : ℕ) (hu : u.size ≤ M) :
    gaussianLogTerms e u (b + 2) ≤ b + 4 + (M + e + 1).size := by
  have hs := Nat.size_le_size (show u.size + e + 1 ≤ M + e + 1 by omega)
  dsimp only [gaussianLogTerms]
  omega

/-- Replacing input length by a public majorant enlarges the word budget. -/
theorem gaussian_integer_log_budget_le (e u b M : ℕ) (hu : u.size ≤ M) :
    let n := b + 4 + (M + e + 1).size
    gaussianIntegerLogBits e u b ≤
      (n + 2) * (M + (n + 2).size + 3) + (n + 2) * ((n + 2).size + 4) +
        b + (M + e + 1).size + M + 4 := by
  let n := b + 4 + (M + e + 1).size
  have hn : gaussianLogTerms e u (b + 2) ≤ n := gaussian_log_cutoff_le e u b M hu
  have hs := Nat.size_le_size (show gaussianLogTerms e u (b + 2) + 2 ≤ n + 2 by omega)
  have he := Nat.size_le_size (show u.size + e + 1 ≤ M + e + 1 by omega)
  dsimp only [gaussianIntegerLogBits]
  gcongr

/-- G96: the executed first FFT supplies all local log length/word premises. -/
theorem gaussian_generated_log_stage_bounds (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    ∀ j : Fin (2 ^ k),
      let u := (gaussianLogStageInputs d k s v input)[j.val]
      u.size ≤ gaussianLogStageInputBits k s v ∧
      gaussianLogTerms (2 * P.first + s) u (P.log + 2) ≤ gaussianLogStageTerms k s v ∧
      gaussianIntegerLogBits (2 * P.first + s) u P.log ≤ gaussianLogStageBits k s v := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k (gaussianArrayTwiddles P.first k)
    (fun j => if h : j.val < d + 1 then gaussianReencode input P.first ⟨j.val, h⟩ else (0, 0))
  intro j
  let w := gaussianIntegerDefect P.first s first.values[j.val]
  have hw : w.natAbs.size ≤ gaussianLogStageInputBits k s v :=
    gaussian_generated_defect_bits d k s P.first input hP j w (by
      change gaussianIntegerDefect P.first s first.values[j.val] ∈ gaussianDefectWork P.first s first.values[j.val]
      simp [gaussianDefectWork])
  have hnat : w.toNat ≤ w.natAbs := by
    have h := Int.toNat_add_toNat_neg_eq_natAbs w
    omega
  have hu : w.toNat.size ≤ gaussianLogStageInputBits k s v :=
    (Nat.size_le_size hnat).trans hw
  have hget : (gaussianLogStageInputs d k s v input)[j.val] = w.toNat := by
    simp only [gaussianLogStageInputs, Vector.getElem_map]
    rfl
  rw [hget]
  refine ⟨hu, ?_, ?_⟩
  · simpa only [gaussianLogStageTerms, Nat.add_assoc] using
      gaussian_log_cutoff_le (2 * P.first + s) w.toNat P.log (gaussianLogStageInputBits k s v) hu
  · simpa only [gaussianLogStageBits, gaussianLogStageTerms, Nat.add_assoc] using
      gaussian_integer_log_budget_le (2 * P.first + s) w.toNat P.log (gaussianLogStageInputBits k s v) hu

/-- G97: the same raw finite input bounds all loop and final-combination data. -/
theorem gaussian_generated_log_stage_work_bits (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    ∀ j : Fin (2 ^ k),
      let u := (gaussianLogStageInputs d k s v input)[j.val]
      let n := gaussianLogTerms (2 * P.first + s) u (P.log + 2)
      let W := gaussianLogStageBits k s v
      (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork (2 ^ u.size - u) (2 ^ u.size) i, z.size ≤ W) ∧
      (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork 1 2 i, z.size ≤ W) ∧
      (∀ z ∈ gaussianIntegerLogWork (2 * P.first + s) u P.log, z.natAbs.size ≤ W) := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  intro j
  have hb := (gaussian_generated_log_stage_bounds d k s v input hP j).2.2
  obtain ⟨h1, h2, h3⟩ := gaussian_integer_log_work_bits (2 * P.first + s)
    (gaussianLogStageInputs d k s v input)[j.val] P.log
  exact ⟨fun i hi z hz => (h1 i hi z hz).trans hb,
    fun i hi z hz => (h2 i hi z hz).trans hb, fun z hz => (h3 z hz).trans hb⟩

/-- G98: all actual sample cutoffs and integer-log arithmetic counts are
bounded before execution using only public parameters and input validity. -/
theorem gaussian_generated_log_stage_arithmetic (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    let r := generalFloorLogIntegerPipeline d k s v (gaussianArrayTwiddles P.first k)
      (gaussianArrayTwiddles P.log k) (gaussianArrayTwiddles P.half k)
      (gaussianArrayTwiddles P.last k) (gaussianReencode input P.first)
    r.logTerms ≤ 2 ^ k * gaussianLogStageTerms k s v ∧
    r.logArithmetic.multiplications ≤ 2 ^ k * (12 * gaussianLogStageTerms k s v + 5) ∧
    r.logArithmetic.additions ≤ 2 ^ k * (2 * gaussianLogStageTerms k s v + 2) ∧
    r.logArithmetic.divisions = 2 ^ k := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  let r := generalFloorLogIntegerPipeline d k s v (gaussianArrayTwiddles P.first k)
    (gaussianArrayTwiddles P.log k) (gaussianArrayTwiddles P.half k)
    (gaussianArrayTwiddles P.last k) (gaussianReencode input P.first)
  have hterms : r.logTerms = ∑ j : Fin (2 ^ k),
      gaussianLogTerms (2 * P.first + s) (gaussianLogStageInputs d k s v input)[j.val] (P.log + 2) := by
    simp only [r, P, generalFloorLogIntegerPipeline, gaussianLogStageInputs, Vector.getElem_map, gaussianCountedIntegerLog]
  have hsum : r.logTerms ≤ 2 ^ k * gaussianLogStageTerms k s v := by
    rw [hterms]
    calc
      _ ≤ ∑ _j : Fin (2 ^ k), gaussianLogStageTerms k s v :=
        Finset.sum_le_sum (fun j _ => (gaussian_generated_log_stage_bounds d k s v input hP j).2.1)
      _ = _ := by simp
  have hc := general_floor_integer_log_arithmetic d k s v (gaussianArrayTwiddles P.first k)
    (gaussianArrayTwiddles P.log k) (gaussianArrayTwiddles P.half k)
    (gaussianArrayTwiddles P.last k) (gaussianReencode input P.first)
  refine ⟨hsum, ?_, ?_, hc.2.2⟩
  · rw [hc.1]
    calc
      _ ≤ 12 * (2 ^ k * gaussianLogStageTerms k s v) + 5 * 2 ^ k := by gcongr
      _ = _ := by ring
  · rw [hc.2.1]
    calc
      _ ≤ 2 * (2 ^ k * gaussianLogStageTerms k s v) + 2 * 2 ^ k := by gcongr
      _ = _ := by ring

/-- Common-denominator multiplication agrees with rational pair multiplication. -/
theorem gaussian_fraction_mul (x y : GaussianDyadicScalar) (D E : ℕ) :
    gaussianFractionValue (gaussianIntegerMul x y) (D * E) =
      gmul (gaussianFractionValue x D) (gaussianFractionValue y E) := by
  apply Prod.ext <;>
    simp only [gaussianFractionValue, gaussianIntegerMul, gmul, Int.cast_sub,
      Int.cast_add, Int.cast_mul, Nat.cast_mul] <;> ring

/-- The common scalar cancels without executing rational normalization. -/
theorem gaussian_fraction_scale (x : GaussianDyadicScalar) (c D : ℕ) (hc : 0 < c) :
    gaussianFractionValue (gaussianIntegerScale c x) (c * D) = gaussianFractionValue x D := by
  have hcq : (c : ℚ) ≠ 0 := by positivity
  apply Prod.ext <;> simp only [gaussianFractionValue, gaussianIntegerScale,
    Int.cast_mul, Int.cast_natCast, Nat.cast_mul] <;> field_simp

/-- Addition of common-denominator integer numerators is exact. -/
theorem gaussian_fraction_add (x y : GaussianDyadicScalar) (D : ℕ) :
    gaussianFractionValue (gaussianScalarAdd x y) D =
      gadd (gaussianFractionValue x D) (gaussianFractionValue y D) := by
  apply Prod.ext <;> simp only [gaussianFractionValue, gaussianScalarAdd, Int.cast_add, gadd] <;> ring

/-- G99: exact rational semantics and core counts of the integer Taylor loop. -/
theorem gaussian_exp_integer_run_correct (x : GaussianDyadicScalar) (D n : ℕ) (hD : 0 < D) :
    let r := gaussianExpIntegerRun x D n
    r.denominator = D ^ n * n.factorial ∧
    gaussianFractionValue r.power r.denominator = (gaussianExpSeriesRun (gaussianFractionValue x D) n).1 ∧
    gaussianFractionValue r.numerator r.denominator = (gaussianExpSeriesRun (gaussianFractionValue x D) n).2 ∧
    r.multiplications = 8 * n ∧ r.additions = 4 * n := by
  dsimp only
  induction n with
  | zero => simp [gaussianExpIntegerRun, gaussianExpSeriesRun, gaussianFractionValue, gone, gzero]
  | succ n ih =>
    obtain ⟨hd, hp, hs, hm, ha⟩ := ih
    let r := gaussianExpIntegerRun x D n
    have hrD : 0 < r.denominator := by change 0 < (gaussianExpIntegerRun x D n).denominator; rw [hd]; positivity
    have hterm : gaussianFractionValue (gaussianIntegerMul r.power x) ((n + 1) * D * r.denominator) =
        gmul (gmul (gaussianFractionValue r.power r.denominator) (gaussianFractionValue x D))
          ((1 : ℚ) / (n + 1 : ℕ), 0) := by
      apply Prod.ext <;> simp only [gaussianFractionValue, gaussianIntegerMul, gmul,
        Int.cast_sub, Int.cast_add, Int.cast_mul, Nat.cast_mul] <;> ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [gaussianExpIntegerRun, hd, pow_succ, Nat.factorial_succ]; ring
    · change gaussianFractionValue (gaussianIntegerMul r.power x) ((n + 1) * D * r.denominator) = _
      rw [hterm]
      simp only [r, hp, gaussianExpSeriesRun]
    · change gaussianFractionValue (gaussianIntegerScale ((n + 1) * D)
        (gaussianScalarAdd r.numerator r.power)) (((n + 1) * D) * r.denominator) = _
      rw [gaussian_fraction_scale _ _ _ (by positivity), gaussian_fraction_add]
      simp only [r, hs, hp, gaussianExpSeriesRun]
    · simp only [gaussianExpIntegerRun, hm]; omega
    · simp only [gaussianExpIntegerRun, ha]; omega

/-- The shared-denominator square is exactly the old rational square. -/
theorem gaussian_fraction_square (x : GaussianDyadicScalar) (D : ℕ) :
    gaussianFractionValue (gaussianIntegerMul x x) (D * D) =
      squareGaussianRat (gaussianFractionValue x D) := by
  rw [gaussian_fraction_mul]
  apply Prod.ext
  · rfl
  · simp only [gmul, squareGaussianRat]; ring

/-- G100: exact unreduced squaring semantics and integer operation counts. -/
theorem gaussian_integer_square_run_correct (x : GaussianIntegerFraction) (h : ℕ)
    (_hx : 0 < x.denominator) :
    let r := gaussianIntegerSquareRun x h
    r.value.denominator = x.denominator ^ (2 ^ h) ∧
    gaussianFractionValue r.value.numerator r.value.denominator =
      (squareLoop (gaussianFractionValue x.numerator x.denominator) h).1 ∧
    r.multiplications = 5 * h ∧ r.additions = 2 * h := by
  dsimp only
  induction h with
  | zero => simp [gaussianIntegerSquareRun, squareLoop]
  | succ h ih =>
    obtain ⟨hd, hv, hm, ha⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (gaussianIntegerSquareRun x h).value.denominator *
        (gaussianIntegerSquareRun x h).value.denominator = _
      rw [hd, pow_succ 2 h, pow_mul, pow_two]
    · simp only [gaussianIntegerSquareRun, gaussian_fraction_square, hv, squareLoop]
    · simp only [gaussianIntegerSquareRun, hm]; omega
    · simp only [gaussianIntegerSquareRun, ha]; omega

/-- The complete integer range-reduced exp represents the old rational value. -/
theorem gaussian_integer_exp_fraction_correct (a : ℕ) (x : GaussianDyadicScalar) (B s : ℕ) :
    let r := gaussianIntegerExpFraction a x B s
    0 < r.denominator ∧ gaussianFractionValue r.numerator r.denominator = gaussianExpApprox a x B s := by
  let h := gaussianExpScale B
  let n := gaussianExpTerms B s
  let r := gaussianExpIntegerRun x (2 ^ (a + h)) n
  have hc := gaussian_exp_integer_run_correct x (2 ^ (a + h)) n (by positivity)
  have hd : 0 < r.denominator := by change 0 < (gaussianExpIntegerRun x (2 ^ (a + h)) n).denominator; rw [hc.1]; positivity
  have hs := gaussian_integer_square_run_correct ⟨r.numerator, r.denominator⟩ h hd
  refine ⟨?_, ?_⟩
  · change 0 < (gaussianIntegerSquareRun ⟨r.numerator, r.denominator⟩ h).value.denominator
    rw [hs.1]; positivity
  · change gaussianFractionValue (gaussianIntegerSquareRun ⟨r.numerator, r.denominator⟩ h).value.numerator
        (gaussianIntegerSquareRun ⟨r.numerator, r.denominator⟩ h).value.denominator = _
    rw [hs.2.1]
    change (squareLoop (gaussianFractionValue r.numerator r.denominator) h).1 = _
    rw [hc.2.2.1]
    simp only [gaussianExpApprox, gaussianFractionValue, Nat.cast_pow, Nat.cast_ofNat, h, n]

/-- G101: integer-only exp preserves both final rounded coordinates exactly. -/
theorem gaussian_integer_dyadic_exp_eq (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    gaussianIntegerDyadicExp a x B b = gaussianDyadicExp a x B b := by
  have h := (gaussian_integer_exp_fraction_correct a x B (b + 2)).2
  dsimp only [gaussianIntegerDyadicExp, gaussianDyadicExp]
  rw [gaussian_unreduced_round_eq, gaussian_unreduced_round_eq]
  change (gaussianRationalRound b (gaussianFractionValue _ _).1,
    gaussianRationalRound b (gaussianFractionValue _ _).2) = _
  rw [h]

/-- G102: no additional error is introduced by the fraction-free exp backend. -/
theorem gaussian_integer_dyadic_exp_error (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode a x‖ ≤ (B : ℝ)) :
    ‖gaussianScalarDecode b (gaussianIntegerDyadicExp a x B b) -
      Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b := by
  rw [gaussian_integer_dyadic_exp_eq]
  exact gaussian_dyadic_exp_error a B b x hx

/-- G103: the counted result is the same exp with a same-run core ledger. -/
theorem gaussian_counted_integer_exp_correct (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    let r := gaussianCountedIntegerExp a x B b
    r.value = gaussianDyadicExp a x B b ∧ r.terms = gaussianExpTerms B (b + 2) ∧
    r.squarings = gaussianExpScale B ∧
    r.arithmetic.multiplications = 8 * r.terms + 5 * r.squarings + 2 ∧
    r.arithmetic.additions = 4 * r.terms + 2 * r.squarings ∧ r.arithmetic.divisions = 2 := by
  have hc := gaussian_exp_integer_run_correct x (2 ^ (a + gaussianExpScale B))
    (gaussianExpTerms B (b + 2)) (by positivity)
  have hd : 0 < (gaussianExpIntegerRun x (2 ^ (a + gaussianExpScale B))
      (gaussianExpTerms B (b + 2))).denominator := by rw [hc.1]; positivity
  let r := gaussianExpIntegerRun x (2 ^ (a + gaussianExpScale B)) (gaussianExpTerms B (b + 2))
  have hs := gaussian_integer_square_run_correct ⟨r.numerator, r.denominator⟩ (gaussianExpScale B) hd
  refine ⟨gaussian_integer_dyadic_exp_eq a x B b, rfl, rfl, ?_, ?_, rfl⟩
  · dsimp only [gaussianCountedIntegerExp]
    rw [hc.2.2.2.1, hs.2.2.1]
  · dsimp only [gaussianCountedIntegerExp]
    rw [hc.2.2.2.2, hs.2.2.2]

private theorem gaussian_scalar_bits_mono (x : GaussianDyadicScalar) (L U : ℕ)
    (h : GaussianScalarBits x L) (hLU : L ≤ U) : GaussianScalarBits x U :=
  ⟨h.1.trans hLU, h.2.trans hLU⟩

private theorem gaussian_nat_mul_bits (x y a b : ℕ) (hx : x.size ≤ a) (hy : y.size ≤ b) :
    (x * y).size ≤ a + b := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) a b
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [← Int.natCast_mul, Int.natAbs_natCast] using h

/-- Exact complex integer multiplication uses at most one carry bit. -/
theorem gaussian_integer_pair_mul_bits (x y : GaussianDyadicScalar) (a b : ℕ)
    (hx : GaussianScalarBits x a) (hy : GaussianScalarBits y b) :
    GaussianScalarBits (gaussianIntegerMul x y) (a + b + 1) := by
  have h11 := gaussian_integer_mul_bits x.1 y.1 a b hx.1 hy.1
  have h22 := gaussian_integer_mul_bits x.2 y.2 a b hx.2 hy.2
  have h12 := gaussian_integer_mul_bits x.1 y.2 a b hx.1 hy.2
  have h21 := gaussian_integer_mul_bits x.2 y.1 a b hx.2 hy.1
  constructor
  · have hh := gaussian_integer_add_bits (x.1 * y.1) (-(x.2 * y.2)) (a + b) (a + b)
      h11 (by simpa only [Int.natAbs_neg] using h22)
    simpa only [gaussianIntegerMul, max_self, ← sub_eq_add_neg] using hh
  · simpa only [gaussianIntegerMul, max_self] using gaussian_integer_add_bits (x.1 * y.2) (x.2 * y.1)
      (a + b) (a + b) h12 h21

private theorem gaussian_integer_pair_add_bits (x y : GaussianDyadicScalar) (U : ℕ)
    (hx : GaussianScalarBits x U) (hy : GaussianScalarBits y U) :
    GaussianScalarBits (gaussianScalarAdd x y) (U + 1) := by
  exact ⟨by simpa only [gaussianScalarAdd, max_self] using gaussian_integer_add_bits x.1 y.1 U U hx.1 hy.1,
    by simpa only [gaussianScalarAdd, max_self] using gaussian_integer_add_bits x.2 y.2 U U hx.2 hy.2⟩

private theorem gaussian_integer_pair_scale_bits (x : GaussianDyadicScalar) (D U V : ℕ)
    (hx : GaussianScalarBits x U) (hD : D.size ≤ V) :
    GaussianScalarBits (gaussianIntegerScale D x) (V + U) := by
  have hd : (D : ℤ).natAbs.size ≤ V := by simpa only [Int.natAbs_natCast] using hD
  exact ⟨gaussian_integer_mul_bits (D : ℤ) x.1 V U hd hx.1,
    gaussian_integer_mul_bits (D : ℤ) x.2 V U hd hx.2⟩

private theorem gaussian_exp_state_bits_mono (r : GaussianExpIntegerState) (L U : ℕ)
    (h : GaussianExpStateBits r L) (hLU : L ≤ U) : GaussianExpStateBits r U :=
  ⟨gaussian_scalar_bits_mono _ L U h.1 hLU,
    gaussian_scalar_bits_mono _ L U h.2.1 hLU, h.2.2.trans hLU⟩

/-- One integer Taylor step bounds the new state and every raw operation. -/
theorem gaussian_exp_integer_step_bits (x : GaussianDyadicScalar) (D j X Y I U : ℕ)
    (hx : GaussianScalarBits x X) (hD : D.size ≤ Y) (hi : (j + 1).size ≤ I)
    (hr : GaussianExpStateBits (gaussianExpIntegerRun x D j) U) :
    GaussianExpStateBits (gaussianExpIntegerRun x D (j + 1)) (U + X + Y + I + 2) ∧
    (∀ z ∈ gaussianExpIntegerWork x D j, z.natAbs.size ≤ U + X + Y + I + 2) := by
  let r := gaussianExpIntegerRun x D j
  change GaussianExpStateBits r U at hr
  let scale := (j + 1) * D
  have hp := gaussian_integer_pair_mul_bits r.power x U X hr.1 hx
  have hsum := gaussian_integer_pair_add_bits r.numerator r.power U hr.2.1 hr.1
  have hc : scale.size ≤ I + Y := gaussian_nat_mul_bits (j + 1) D I Y hi hD
  have hn := gaussian_integer_pair_scale_bits (gaussianScalarAdd r.numerator r.power) scale (U + 1) (I + Y) hsum hc
  have hd := gaussian_nat_mul_bits scale r.denominator (I + Y) U hc hr.2.2
  have h11 := gaussian_integer_mul_bits r.power.1 x.1 U X hr.1.1 hx.1
  have h22 := gaussian_integer_mul_bits r.power.2 x.2 U X hr.1.2 hx.2
  have h12 := gaussian_integer_mul_bits r.power.1 x.2 U X hr.1.1 hx.2
  have h21 := gaussian_integer_mul_bits r.power.2 x.1 U X hr.1.2 hx.1
  constructor
  · change GaussianScalarBits (gaussianIntegerMul r.power x) _ ∧
      GaussianScalarBits (gaussianIntegerScale scale (gaussianScalarAdd r.numerator r.power)) _ ∧ _
    exact ⟨gaussian_scalar_bits_mono _ _ _ hp (by omega),
      gaussian_scalar_bits_mono _ _ _ hn (by omega), hd.trans (by omega)⟩
  · intro z hz
    have hx1 := hx.1; have hx2 := hx.2
    have hp1 := hp.1; have hp2 := hp.2
    have hs1 := hsum.1; have hs2 := hsum.2
    have hn1 := hn.1; have hn2 := hn.2
    have hr1 := hr.1.1; have hr2 := hr.1.2
    have hr3 := hr.2.1.1; have hr4 := hr.2.1.2; have hr5 := hr.2.2
    change z ∈ [x.1, x.2, D, (j + 1 : ℕ), r.power.1, r.power.2, r.numerator.1, r.numerator.2, r.denominator,
      r.power.1 * x.1, r.power.2 * x.2, r.power.1 * x.2, r.power.2 * x.1,
      (gaussianIntegerMul r.power x).1, (gaussianIntegerMul r.power x).2,
      (gaussianScalarAdd r.numerator r.power).1, (gaussianScalarAdd r.numerator r.power).2,
      scale, (scale * r.denominator : ℕ),
      (gaussianIntegerScale scale (gaussianScalarAdd r.numerator r.power)).1,
      (gaussianIntegerScale scale (gaussianScalarAdd r.numerator r.power)).2] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Int.natAbs_natCast] <;> omega

/-- G104: all retained states and steps of the integer Taylor loop have a
polynomial bit bound, without a magnitude promise on the complex input. -/
theorem gaussian_exp_integer_work_bits (x : GaussianDyadicScalar) (D n : ℕ) :
    (∀ j : ℕ, j ≤ n → GaussianExpStateBits (gaussianExpIntegerRun x D j) (gaussianExpLoopBits x D n)) ∧
    (∀ j : ℕ, j < n → ∀ z ∈ gaussianExpIntegerWork x D j, z.natAbs.size ≤ gaussianExpLoopBits x D n) := by
  let m := x.1.natAbs.size + x.2.natAbs.size
  let C := m + D.size + (n + 1).size + 2
  have hx : GaussianScalarBits x m := by
    constructor
    · dsimp only [m]; omega
    · dsimp only [m]; omega
  have hC : 1 ≤ C := by dsimp [C]; omega
  have hstate : ∀ j : ℕ, j ≤ n → GaussianExpStateBits (gaussianExpIntegerRun x D j) ((j + 1) * C) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [gaussianExpIntegerRun, GaussianExpStateBits, GaussianScalarBits, Nat.zero_add, one_mul,
        Int.natAbs_one, Int.natAbs_zero, Nat.size_one, Nat.size_zero] using
        (show (1 ≤ C ∧ 0 ≤ C) ∧ (0 ≤ C ∧ 0 ≤ C) ∧ 1 ≤ C from ⟨⟨hC, by omega⟩, ⟨by omega, by omega⟩, hC⟩)
    | succ j ih =>
      intro hj
      have h := (gaussian_exp_integer_step_bits x D j m D.size (n + 1).size ((j + 1) * C)
        hx (le_refl _) (Nat.size_le_size (by omega)) (ih (by omega))).1
      have he : (j + 1) * C + m + D.size + (n + 1).size + 2 = (j + 1 + 1) * C := by dsimp [C]; ring
      rwa [he] at h
  constructor
  · intro j hj
    exact gaussian_exp_state_bits_mono _ _ _ (hstate j hj) (Nat.mul_le_mul_right C (by omega))
  · intro j hj z hz
    have h := (gaussian_exp_integer_step_bits x D j m D.size (n + 1).size ((j + 1) * C)
      hx (le_refl _) (Nat.size_le_size (by omega)) (hstate j (by omega))).2 z hz
    have he : (j + 1) * C + m + D.size + (n + 1).size + 2 = (j + 2) * C := by dsimp [C]; ring
    rw [he] at h
    exact h.trans (Nat.mul_le_mul_right C (by omega))

private theorem gaussian_fraction_bits_mono (x : GaussianIntegerFraction) (L U : ℕ)
    (h : GaussianFractionBits x L) (hLU : L ≤ U) : GaussianFractionBits x U :=
  ⟨gaussian_scalar_bits_mono _ _ _ h.1 hLU, h.2.trans hLU⟩

/-- One exact squaring doubles component bits and adds at most one carry. -/
theorem gaussian_integer_square_step_bits (x : GaussianIntegerFraction) (j U : ℕ)
    (hr : GaussianFractionBits (gaussianIntegerSquareRun x j).value U) :
    GaussianFractionBits (gaussianIntegerSquareRun x (j + 1)).value (2 * U + 1) ∧
    (∀ z ∈ gaussianIntegerSquareWork x j, z.natAbs.size ≤ 2 * U + 1) := by
  let r := (gaussianIntegerSquareRun x j).value
  change GaussianFractionBits r U at hr
  have hm := gaussian_integer_pair_mul_bits r.numerator r.numerator U U hr.1 hr.1
  have hd := gaussian_nat_mul_bits r.denominator r.denominator U U hr.2 hr.2
  have h11 := gaussian_integer_mul_bits r.numerator.1 r.numerator.1 U U hr.1.1 hr.1.1
  have h22 := gaussian_integer_mul_bits r.numerator.2 r.numerator.2 U U hr.1.2 hr.1.2
  have h12 := gaussian_integer_mul_bits r.numerator.1 r.numerator.2 U U hr.1.1 hr.1.2
  have h21 := gaussian_integer_mul_bits r.numerator.2 r.numerator.1 U U hr.1.2 hr.1.1
  constructor
  · exact ⟨gaussian_scalar_bits_mono _ _ _ hm (by omega), hd.trans (by omega)⟩
  · intro z hz
    have h1 := hr.1.1; have h2 := hr.1.2; have h3 := hr.2
    have hm1 := hm.1; have hm2 := hm.2
    change z ∈ [r.numerator.1, r.numerator.2, r.denominator,
      r.numerator.1 * r.numerator.1, r.numerator.2 * r.numerator.2,
      r.numerator.1 * r.numerator.2, r.numerator.2 * r.numerator.1,
      (gaussianIntegerMul r.numerator r.numerator).1, (gaussianIntegerMul r.numerator r.numerator).2,
      (r.denominator * r.denominator : ℕ)] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Int.natAbs_natCast] <;> omega

/-- G105: every retained fraction and raw square fits the full restoration
budget; the exponential dependence is in the number of squarings only. -/
theorem gaussian_integer_square_work_bits (x : GaussianIntegerFraction) (L h : ℕ)
    (hx : GaussianFractionBits x L) :
    (∀ j : ℕ, j ≤ h → GaussianFractionBits (gaussianIntegerSquareRun x j).value (2 ^ h * (L + 1))) ∧
    (∀ j : ℕ, j < h → ∀ z ∈ gaussianIntegerSquareWork x j, z.natAbs.size ≤ 2 ^ h * (L + 1)) := by
  have hstate : ∀ j : ℕ, GaussianFractionBits (gaussianIntegerSquareRun x j).value (2 ^ j * (L + 1) - 1) := by
    intro j
    induction j with
    | zero => simpa only [gaussianIntegerSquareRun, pow_zero, one_mul, Nat.add_sub_cancel] using hx
    | succ j ih =>
      have hh := (gaussian_integer_square_step_bits x j _ ih).1
      apply gaussian_fraction_bits_mono _ _ _ hh
      have hp : 0 < (2 : ℕ) ^ j * (L + 1) := by positivity
      have he : 2 ^ (j + 1) * (L + 1) = 2 * (2 ^ j * (L + 1)) := by rw [pow_succ]; ring
      rw [he]
      omega
  constructor
  · intro j hj
    apply gaussian_fraction_bits_mono _ _ _ (hstate j)
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right (L + 1) (pow_le_pow_right₀ (by norm_num) hj))
  · intro j hj z hz
    have hh := (gaussian_integer_square_step_bits x j _ (hstate j)).2 z hz
    apply hh.trans
    have he : 2 ^ (j + 1) * (L + 1) = 2 * (2 ^ j * (L + 1)) := by rw [pow_succ]; ring
    have hp : 0 < (2 : ℕ) ^ j * (L + 1) := by positivity
    calc
      _ ≤ 2 ^ (j + 1) * (L + 1) := by rw [he]; omega
      _ ≤ _ := Nat.mul_le_mul_right (L + 1) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- G106: the complete integer exp, including both loops and the final
scaled numerators before division, has the declared word budget. -/
theorem gaussian_integer_exp_work_bits (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    let h := gaussianExpScale B
    let n := gaussianExpTerms B (b + 2)
    let D := 2 ^ (a + h)
    let r := gaussianExpIntegerRun x D n
    let W := gaussianIntegerExpBits a x B b
    (∀ j : ℕ, j < n → ∀ z ∈ gaussianExpIntegerWork x D j, z.natAbs.size ≤ W) ∧
    (∀ j : ℕ, j < h → ∀ z ∈ gaussianIntegerSquareWork ⟨r.numerator, r.denominator⟩ j, z.natAbs.size ≤ W) ∧
    (∀ z ∈ gaussianIntegerExpWork a x B b, z.natAbs.size ≤ W) := by
  dsimp only
  let h := gaussianExpScale B
  let n := gaussianExpTerms B (b + 2)
  let D := 2 ^ (a + h)
  let r := gaussianExpIntegerRun x D n
  let T := gaussianExpLoopBits x D n
  let Q := 2 ^ h * (T + 1)
  let W := gaussianIntegerExpBits a x B b
  have hW : W = Q + b + 2 := by
    simp only [W, gaussianIntegerExpBits, Q, T, gaussianExpLoopBits, D, Nat.size_pow, h, n]
  have hTQ : T ≤ Q := by
    have hp : 1 ≤ (2 : ℕ) ^ h := one_le_pow₀ (by norm_num)
    exact (Nat.le_succ T).trans (Nat.le_mul_of_pos_left (T + 1) (by omega))
  have hQW : Q ≤ W := by rw [hW]; omega
  have hTW : T ≤ W := hTQ.trans hQW
  have ht := gaussian_exp_integer_work_bits x D n
  have hseed : GaussianFractionBits ⟨r.numerator, r.denominator⟩ T :=
    ⟨(ht.1 n (le_refl n)).2.1, (ht.1 n (le_refl n)).2.2⟩
  have hs := gaussian_integer_square_work_bits ⟨r.numerator, r.denominator⟩ T h hseed
  let q := gaussianIntegerExpFraction a x B (b + 2)
  have hq : GaussianFractionBits q Q := hs.1 h (le_refl h)
  have hDq : 0 < q.denominator := (gaussian_integer_exp_fraction_correct a x B (b + 2)).1
  have hscale : ((2 : ℤ) ^ b).natAbs.size ≤ b + 1 := by
    norm_num only [Int.natAbs_pow, Int.natAbs_natCast, Nat.size_pow]
    exact le_refl _
  have hp1 := gaussian_integer_mul_bits ((2 : ℤ) ^ b) q.numerator.1 (b + 1) Q hscale hq.1.1
  have hp2 := gaussian_integer_mul_bits ((2 : ℤ) ^ b) q.numerator.2 (b + 1) Q hscale hq.1.2
  have hv1 := gaussian_integer_div_bits (((2 : ℤ) ^ b) * q.numerator.1) q.denominator ((b + 1) + Q) hDq hp1
  have hv2 := gaussian_integer_div_bits (((2 : ℤ) ^ b) * q.numerator.2) q.denominator ((b + 1) + Q) hDq hp2
  refine ⟨fun j hj z hz => (ht.2 j hj z hz).trans hTW,
    fun j hj z hz => (hs.2 j hj z hz).trans hQW, ?_⟩
  intro z hz
  have h1 := hq.1.1; have h2 := hq.1.2; have h3 := hq.2
  change z ∈ [q.numerator.1, q.numerator.2, (q.denominator : ℤ), (2 : ℤ) ^ b,
    (2 : ℤ) ^ b * q.numerator.1, (2 : ℤ) ^ b * q.numerator.2,
    ((2 : ℤ) ^ b * q.numerator.1) / q.denominator,
    ((2 : ℤ) ^ b * q.numerator.2) / q.denominator] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num only [Int.natAbs_natCast] <;> omega

/-- Projection lemma for substituting the counted exp without unfolding loops. -/
theorem gaussian_counted_integer_exp_value (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    (gaussianCountedIntegerExp a x B b).value = gaussianDyadicExp a x B b :=
  (gaussian_counted_integer_exp_correct a x B b).1

/-- G107: integer exp substitution preserves output and both earlier ledgers. -/
theorem general_floor_integer_kernels_pipeline_eq (d k s v : ℕ)
    (t1 t2 t3 t4 : GaussianTwiddleTable k) (x : Fin (d + 1) → GaussianDyadicScalar) :
    let r := generalFloorIntegerKernelsPipeline d k s v t1 t2 t3 t4 x
    let q := generalFloorLogIntegerPipeline d k s v t1 t2 t3 t4 x
    r.output = q.output ∧ r.fftArithmetic = q.fftArithmetic ∧
      r.logArithmetic = q.logArithmetic ∧ r.logTerms = q.logTerms := by
  simp only [generalFloorIntegerKernelsPipeline, generalFloorLogIntegerPipeline,
    Vector.getElem_map, gaussian_counted_integer_exp_value, and_self]

/-- The complete raw finite-input output is unchanged by both integer kernels. -/
theorem general_floor_integer_kernels_output_eq (d t : ℕ) (input : GaussianDyadicInput d) :
    generalFloorIntegerKernelsOutput d t input = generalFloorLogIntegerOutput d t input := by
  dsimp only [generalFloorIntegerKernelsOutput, generalFloorLogIntegerOutput]
  exact (general_floor_integer_kernels_pipeline_eq _ _ _ _ _ _ _ _ _).1

/-- G108: whole-circle residual, Gram defect and output bits for the same
finite input, now evaluated using integer FFT/log/exp kernels. -/
theorem general_floor_integer_kernels_finite_residual (d t : ℕ) (input : GaussianDyadicInput d) :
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
        (a.imagNumerator i).natAbs.size ≤ a.precision + 2)) := by
  rw [general_floor_integer_kernels_output_eq]
  exact ⟨rfl, (general_floor_log_integer_finite_residual d t input).2⟩

/-- G109: exact same-run core exp counts for the entire sample vector. -/
theorem general_floor_integer_exp_arithmetic (d k s v : ℕ)
    (t1 t2 t3 t4 : GaussianTwiddleTable k) (x : Fin (d + 1) → GaussianDyadicScalar) :
    let P := gaussianCompactPrecisions k s v
    let B := 2 ^ k * (s + 1) + 1
    let n := gaussianExpTerms B (P.last + 2)
    let h := gaussianExpScale B
    let r := generalFloorIntegerKernelsPipeline d k s v t1 t2 t3 t4 x
    r.expTerms = 2 ^ k * n ∧ r.expSquarings = 2 ^ k * h ∧
    r.expArithmetic.multiplications = 2 ^ k * (8 * n + 5 * h + 2) ∧
    r.expArithmetic.additions = 2 ^ k * (4 * n + 2 * h) ∧ r.expArithmetic.divisions = 2 * 2 ^ k := by
  have hm (a : ℕ) (z : GaussianDyadicScalar) (B b : ℕ) :
      (gaussianCountedIntegerExp a z B b).arithmetic.multiplications =
        8 * gaussianExpTerms B (b + 2) + 5 * gaussianExpScale B + 2 :=
    (gaussian_counted_integer_exp_correct a z B b).2.2.2.1
  have ha (a : ℕ) (z : GaussianDyadicScalar) (B b : ℕ) :
      (gaussianCountedIntegerExp a z B b).arithmetic.additions =
        4 * gaussianExpTerms B (b + 2) + 2 * gaussianExpScale B :=
    (gaussian_counted_integer_exp_correct a z B b).2.2.2.2.1
  have hd (a : ℕ) (z : GaussianDyadicScalar) (B b : ℕ) :
      (gaussianCountedIntegerExp a z B b).arithmetic.divisions = 2 := rfl
  have hn (a : ℕ) (z : GaussianDyadicScalar) (B b : ℕ) :
      (gaussianCountedIntegerExp a z B b).terms = gaussianExpTerms B (b + 2) := rfl
  have hh (a : ℕ) (z : GaussianDyadicScalar) (B b : ℕ) :
      (gaussianCountedIntegerExp a z B b).squarings = gaussianExpScale B := rfl
  simp only [generalFloorIntegerKernelsPipeline, Vector.getElem_map, hm, ha, hd, hn, hh,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    Nat.mul_comm (2 ^ k) 2, and_self]

/-- G110: dyadic restoration and finite cutoff have explicit polynomial bounds. -/
theorem gaussian_exp_parameter_bounds (B b : ℕ) :
    2 ^ gaussianExpScale B ≤ 4 * (B + 1) ∧
    gaussianExpTerms B (b + 2) ≤ b + 8 * (B + 1) + (B + 1).size + 6 := by
  have hc := gaussian_size_power_le_twice (B + 1) (by omega)
  have hp : 2 ^ gaussianExpScale B ≤ 4 * (B + 1) := by
    rw [gaussianExpScale, pow_succ]
    omega
  refine ⟨hp, ?_⟩
  unfold gaussianExpTerms
  rw [gaussianExpScale]
  change 2 ^ ((B + 1).size + 1) ≤ 4 * (B + 1) at hp
  omega

/-- Audit inputs coincide with the third FFT in the original numerical chain. -/
theorem gaussian_exp_stage_inputs_eq (d k s v : ℕ) (input : GaussianDyadicInput d) :
    let P := gaussianCompactPrecisions k s v
    gaussianExpStageInputs d k s v input =
      (generalFloorIntegerHalfRun d k s (P.last + 2 * (2 ^ k * (s + 1)) + 4)
        (gaussianArrayTwiddles P.first k) (gaussianArrayTwiddles P.log k)
        (gaussianArrayTwiddles P.half k) (gaussianReencode input P.first)).values := by
  simp only [gaussianExpStageInputs, gaussian_shared_positive_fft_eq, gaussian_shared_fft_eq,
    generalFloorIntegerHalfRun, generalFloorIntegerLogFFT, generalFloorIntegerLogSamples,
    generalFloorIntegerSamples, Vector.getElem_map, gaussian_counted_integer_log_value]
  rfl

/-- G111: original-input accuracy bounds the actual exp inputs and the full
integer exp work budget; the caller supplies no intermediate certificate. -/
theorem gaussian_generated_exp_stage_bounds (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
    let P := gaussianCompactPrecisions k s v
    ∀ j : Fin (2 ^ k),
      let x := (gaussianExpStageInputs d k s v input)[j.val]
      GaussianScalarBits x (gaussianExpStageInputBits k s v) ∧
      gaussianIntegerExpBits P.half x (2 ^ k * (s + 1) + 1) P.last ≤ gaussianExpStageBits k s v := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  let H := 2 ^ k * (s + 1)
  let u := P.last + 2 * H + 4
  let p := gaussianDyadicDecode input
  let x := gaussianReencode input P.first
  let t1 := gaussianArrayTwiddles P.first k
  let t2 := gaussianArrayTwiddles P.log k
  let t3 := gaussianArrayTwiddles P.half k
  have hte (b : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)) :
      ‖gaussianScalarDecode b (gaussianArrayTwiddles b k l j) - gaussianExactTwiddle l.val j‖ ≤ 2 / (2 : ℝ) ^ b := by
    rw [gaussian_array_twiddles_eq]
    exact (gaussian_computed_twiddles_error b k l j).1
  intro j
  let z := (gaussianExpStageInputs d k s v input)[j.val]
  have he := general_floor_integer_half_error d k s u t1 t2 t3 x p hfit hP
    (gaussian_reencode_error d P.first input) (hte P.first) (hte P.log) (hte P.half) j
  have hzEq : z = (generalFloorIntegerHalfRun d k s u t1 t2 t3 x).values[j.val] := by
    change (gaussianExpStageInputs d k s v input)[j.val] = _
    rw [gaussian_exp_stage_inputs_eq]
  have href := gaussian_floor_half_reference_bound d k s p hP j
  have hE : 1 / (2 : ℝ) ^ u ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hz : ‖gaussianScalarDecode P.half z‖ ≤ ((H + 1 : ℕ) : ℝ) := by
    change ‖gaussianScalarDecode P.half (generalFloorIntegerHalfRun d k s u t1 t2 t3 x).values[j.val] -
      (sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j‖ ≤ 1 / (2 : ℝ) ^ u at he
    rw [← hzEq] at he
    have hn := norm_le_norm_sub_add (gaussianScalarDecode P.half z)
      ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j)
    change ‖(sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j‖ ≤ (H : ℝ) at href
    push_cast
    linarith
  have hc := gaussian_scalar_numerator_bound P.half (H + 1) z hz
  have hs := gaussian_nat_mul_bits (2 ^ P.half) (H + 1) (P.half + 1) (H + 1).size
    (by rw [Nat.size_pow]) (le_refl _)
  have hbits : GaussianScalarBits z (gaussianExpStageInputBits k s v) := by
    constructor
    · exact (Nat.size_le_size hc.1).trans (hs.trans (by change P.half + 1 + (H + 1).size ≤ P.half + (H + 1).size + 1; omega))
    · exact (Nat.size_le_size hc.2).trans (hs.trans (by change P.half + 1 + (H + 1).size ≤ P.half + (H + 1).size + 1; omega))
  refine ⟨hbits, ?_⟩
  have hsum : z.1.natAbs.size + z.2.natAbs.size ≤ 2 * gaussianExpStageInputBits k s v := by
    have h1 := hbits.1; have h2 := hbits.2; omega
  dsimp only [gaussianIntegerExpBits, gaussianExpStageBits]
  gcongr

/-- G112: every exp step and final division in the actual pipeline is
bounded using public parameters and the original finite-input validity. -/
theorem gaussian_generated_exp_stage_work_bits (d k s v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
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
      (∀ z ∈ gaussianIntegerExpWork P.half x B P.last, z.natAbs.size ≤ W) := by
  dsimp only
  let P := gaussianCompactPrecisions k s v
  intro j
  have hb := (gaussian_generated_exp_stage_bounds d k s v input hfit hP j).2
  obtain ⟨h1, h2, h3⟩ := gaussian_integer_exp_work_bits P.half
    (gaussianExpStageInputs d k s v input)[j.val] (2 ^ k * (s + 1) + 1) P.last
  exact ⟨fun i hi z hz => (h1 i hi z hz).trans hb,
    fun i hi z hz => (h2 i hi z hz).trans hb, fun z hz => (h3 z hz).trans hb⟩

/-- Precision-difference arithmetic equals the original common-scale quotient. -/
theorem gaussian_shift_scalar_eq (e b : ℕ) (n : ℤ) :
    gaussianShiftScalar e b n = ((2 : ℤ) ^ b * n) / (2 : ℤ) ^ e := by
  unfold gaussianShiftScalar
  split_ifs with h
  · have he : (2 : ℤ) ^ b = (2 : ℤ) ^ e * (2 : ℤ) ^ (b - e) := by
      rw [← pow_add]; congr 1; omega
    rw [he, show ((2 : ℤ) ^ e * (2 : ℤ) ^ (b - e)) * n =
      (2 : ℤ) ^ e * (n * (2 : ℤ) ^ (b - e)) by ring,
      Int.mul_ediv_cancel_left _ (by positivity)]
  · have he : (2 : ℤ) ^ e = (2 : ℤ) ^ b * (2 : ℤ) ^ (e - b) := by
      rw [← pow_add]; congr 1; omega
    rw [he, Int.mul_ediv_mul_of_pos _ _ (by positivity)]

private theorem gaussian_shift_scalar_round_eq (e b : ℕ) (n : ℤ) :
    gaussianShiftScalar e b n = gaussianRationalRound b ((n : ℚ) / (2 : ℚ) ^ e) := by
  rw [gaussian_shift_scalar_eq]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using gaussian_unreduced_round_eq n (2 ^ e) b

/-- G113: integer coefficient conversion has precisely the old finite result. -/
theorem gaussian_shift_reencode_eq (d b : ℕ) (input : GaussianDyadicInput d) :
    gaussianShiftReencode input b = gaussianReencode input b := by
  funext i
  exact Prod.ext (gaussian_shift_scalar_round_eq input.precision b (input.realNumerator i))
    (gaussian_shift_scalar_round_eq input.precision b (input.imagNumerator i))

/-- G114: only increasing precision can increase numerator magnitude bits. -/
theorem gaussian_shift_scalar_bits (e b : ℕ) (n : ℤ) :
    (gaussianShiftScalar e b n).natAbs.size ≤ n.natAbs.size + (b - e) := by
  unfold gaussianShiftScalar
  split_ifs with h
  · apply Nat.size_le.mpr
    rw [Int.natAbs_mul, Int.natAbs_pow]
    norm_num only [Int.natAbs_natCast]
    rw [pow_add (2 : ℕ) n.natAbs.size (b - e)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self n.natAbs) (by positivity)
  · have hb : b - e = 0 := by omega
    rw [hb, Nat.add_zero]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      gaussian_integer_div_bits n (2 ^ (e - b)) n.natAbs.size (by positivity) (le_refl _)

/-- The complete output is preserved by integer-only source conversion. -/
theorem general_floor_shift_integer_output_eq (d t : ℕ) (input : GaussianDyadicInput d) :
    generalFloorShiftIntegerOutput d t input = generalFloorIntegerKernelsOutput d t input := by
  dsimp only [generalFloorShiftIntegerOutput, generalFloorIntegerKernelsOutput]
  rw [gaussian_shift_reencode_eq]

/-- G115: original full-circle and return-word guarantees for the driver
with integer input conversion, FFT, log and exp. Phase generation is separate. -/
theorem general_floor_shift_integer_finite_residual (d t : ℕ) (input : GaussianDyadicInput d) :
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
        (a.imagNumerator i).natAbs.size ≤ a.precision + 2)) := by
  rw [general_floor_shift_integer_output_eq]
  exact ⟨rfl, (general_floor_integer_kernels_finite_residual d t input).2⟩

/-- G116: all exposed scalar conversion operands and results fit a bound
in source numerator bits and the actual precision difference. -/
theorem gaussian_shift_work_bits (e b : ℕ) (n : ℤ) :
    ∀ z ∈ gaussianShiftWork e b n, z.natAbs.size ≤ n.natAbs.size + (b - e) + (e - b) + 1 := by
  let delta := if e ≤ b then b - e else e - b
  have hd : delta ≤ (b - e) + (e - b) := by dsimp [delta]; split_ifs <;> omega
  have hs : ((2 : ℤ) ^ delta).natAbs.size = delta + 1 := by
    norm_num [Int.natAbs_pow, Nat.size_pow]
  have hv := gaussian_shift_scalar_bits e b n
  intro z hz
  change z ∈ [n, (2 : ℤ) ^ delta, gaussianShiftScalar e b n] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · omega
  · rw [hs]; omega
  · omega

private theorem gaussian_size_le_value (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

/-- G117: the four working precisions and all FFT data word sizes have
linear envelopes in public parameters, before any numerical samples are read. -/
theorem gaussian_kernel_precision_envelope (k s v : ℕ) :
    let P := gaussianCompactPrecisions k s v
    let A := gaussianKernelSize k s v
    P.first ≤ 16 * A ∧ P.log ≤ 16 * A ∧ P.half ≤ 16 * A ∧ P.last ≤ 16 * A ∧
    gaussianSharedWorkBits k s v ≤ 128 * A := by
  have hk := gaussian_size_le_value (k + 1)
  have hs := gaussian_size_le_value (s + 1 + 1)
  have hs2 := gaussian_size_le_value (s + 2)
  have hs3 := gaussian_size_le_value (s + 3)
  have htwo : (1 + 1 : ℕ).size = 2 := by decide
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gaussianCompactPrecisions, gaussianFFTPrecision, gaussianKernelSize]
    rw [htwo]
    omega
  · dsimp only [gaussianCompactPrecisions, gaussianFFTPrecision, gaussianKernelSize]
    omega
  · dsimp only [gaussianCompactPrecisions, gaussianFFTPrecision, gaussianKernelSize]
    omega
  · dsimp only [gaussianCompactPrecisions, gaussianKernelSize]
    omega
  · rw [gaussian_shared_work_bits_formula]
    dsimp only [gaussianKernelSize]
    rw [Nat.mul_assoc 30 (2 ^ k) (s + 1)]
    omega

/-- G118: log/exp Taylor cutoffs and the complete data-word budgets have
explicit polynomial envelopes. This is not an implementation-level time bound. -/
theorem gaussian_kernel_word_envelopes (k s v : ℕ) :
    let P := gaussianCompactPrecisions k s v
    let A := gaussianKernelSize k s v
    gaussianLogStageTerms k s v ≤ 128 * A ∧
    gaussianLogStageBits k s v ≤ 65536 * A ^ 2 ∧
    gaussianExpTerms (2 ^ k * (s + 1) + 1) (P.last + 2) ≤ 32 * A ∧
    gaussianExpStageBits k s v ≤ 16384 * A ^ 3 := by
  let P := gaussianCompactPrecisions k s v
  let A := gaussianKernelSize k s v
  let H := 2 ^ k * (s + 1)
  let M := gaussianLogStageInputBits k s v
  let n := gaussianLogStageTerms k s v
  have hA : 16 ≤ A := by dsimp only [A, gaussianKernelSize]; omega
  have hk : k ≤ A := by dsimp only [A, gaussianKernelSize]; omega
  have hs : s ≤ A := by dsimp only [A, gaussianKernelSize]; omega
  have hH : H + 2 ≤ A := by dsimp only [A, H, gaussianKernelSize]; omega
  have hp := gaussian_kernel_precision_envelope k s v
  have hfirst : P.first ≤ 16 * A := hp.1
  have hlog : P.log ≤ 16 * A := hp.2.1
  have hhalf : P.half ≤ 16 * A := hp.2.2.1
  have hlast : P.last ≤ 16 * A := hp.2.2.2.1
  have hM : M ≤ 40 * A := by
    change 2 * P.first + s + 4 * k + 3 ≤ 40 * A
    omega
  have hindex : (M + 2 * P.first + s + 1).size ≤ 74 * A := by
    exact (gaussian_size_le_value _).trans (by omega)
  have hn : n ≤ 91 * A := by
    change P.log + 4 + (M + 2 * P.first + s + 1).size ≤ 91 * A
    omega
  have hn2 : n + 2 ≤ 92 * A := by omega
  have hns : (n + 2).size ≤ 92 * A := (gaussian_size_le_value _).trans hn2
  have hterm1 : M + (n + 2).size + 3 ≤ 133 * A := by omega
  have hterm2 : (n + 2).size + 4 ≤ 93 * A := by omega
  have hprod1 := Nat.mul_le_mul hn2 hterm1
  have hprod2 := Nat.mul_le_mul hn2 hterm2
  have hlogW : gaussianLogStageBits k s v ≤ 65536 * A ^ 2 := by
    change (n + 2) * (M + (n + 2).size + 3) + (n + 2) * ((n + 2).size + 4) +
      P.log + (M + 2 * P.first + s + 1).size + M + 4 ≤ _
    nlinarith
  let B := H + 1
  let h := gaussianExpScale B
  let ne := gaussianExpTerms B (P.last + 2)
  let L := gaussianExpStageInputBits k s v
  have hrestore : 2 ^ h ≤ 4 * A :=
    (gaussian_exp_parameter_bounds B P.last).1.trans (Nat.mul_le_mul_left 4 hH)
  have hBsize : (B + 1).size ≤ A :=
    (gaussian_size_le_value _).trans hH
  have hscale : h ≤ 2 * A := by
    change (B + 1).size + 1 ≤ 2 * A
    omega
  have hne : ne ≤ 26 * A := by
    have hh := (gaussian_exp_parameter_bounds B P.last).2
    change ne ≤ P.last + 8 * (B + 1) + (B + 1).size + 6 at hh
    exact hh.trans (by omega)
  have hne1 : ne + 1 ≤ 27 * A := by omega
  have hnesize : (ne + 1).size ≤ 27 * A := (gaussian_size_le_value _).trans hne1
  have hL : L ≤ 18 * A := by
    have hb : (H + 1).size ≤ A := (gaussian_size_le_value _).trans (by omega)
    change P.half + (H + 1).size + 1 ≤ 18 * A
    omega
  have hinner : 2 * L + (P.half + h + 1) + (ne + 1).size + 2 ≤ 82 * A := by omega
  have hproduct : (ne + 1) * (2 * L + (P.half + h + 1) + (ne + 1).size + 2) ≤ 2214 * A ^ 2 := by
    have hh := Nat.mul_le_mul hne1 hinner
    nlinarith only [hh]
  have hmul := Nat.mul_le_mul hrestore (Nat.add_le_add_right hproduct 1)
  have hexpW : gaussianExpStageBits k s v ≤ 16384 * A ^ 3 := by
    change 2 ^ h * ((ne + 1) * (2 * L + (P.half + h + 1) + (ne + 1).size + 2) + 1) + P.last + 2 ≤ _
    have hcube : A ^ 2 ≤ A ^ 3 := by nlinarith
    nlinarith
  exact ⟨hn.trans (by omega), hlogW, hne.trans (by omega), hexpW⟩

/-- G119: shared unreduced integers have exactly the old Cayley semantics. -/
theorem gaussian_integer_cayley_seed_correct (a : ℤ) (D : ℕ) (hD : 0 < D) :
    let r := gaussianIntegerCayleySeed a D
    0 < r.denominator ∧
    gaussianFractionValue r.numerator r.denominator = cayleyRat ((a : ℚ) / D) ∧
    ‖gaussianRatComplex (gaussianFractionValue r.numerator r.denominator)‖ = 1 := by
  have hpos : 0 < D * D + a.natAbs * a.natAbs := by positivity
  have hDq : (D : ℚ) ≠ 0 := by positivity
  have haa : (a.natAbs : ℚ) ^ 2 = (a : ℚ) ^ 2 := by
    have hi : ((a.natAbs * a.natAbs : ℕ) : ℤ) = a * a := by
      simpa only [Nat.cast_mul, Int.natCast_natAbs, pow_two] using (sq_abs a)
    have hh := congrArg (fun z : ℤ => (z : ℚ)) hi
    simpa only [Int.cast_natCast, Nat.cast_mul, Int.cast_mul, pow_two] using hh
  have he : gaussianFractionValue (gaussianIntegerCayleySeed a D).numerator
      (gaussianIntegerCayleySeed a D).denominator = cayleyRat ((a : ℚ) / D) := by
    apply Prod.ext <;>
      simp only [gaussianIntegerCayleySeed, gaussianFractionValue, cayleyRat] <;>
      push_cast <;> simp only [← pow_two, sq_abs] <;> field_simp <;>
      norm_num only [haa, sq_abs] <;> ring
  exact ⟨hpos, he, by rw [he]; exact (rational_cayley_unit_phase_and_angle _).1⟩

/-- G120: the seed audit includes raw products, not only the returned pair. -/
theorem gaussian_integer_cayley_seed_bits (a : ℤ) (D : ℕ) :
    GaussianFractionBits (gaussianIntegerCayleySeed a D) (gaussianCayleySeedBits a D) ∧
    (∀ z ∈ gaussianCayleySeedWork a D, z.natAbs.size ≤ gaussianCayleySeedBits a D) := by
  let U := a.natAbs.size + D.size
  let aa := a.natAbs * a.natAbs
  let dd := D * D
  have ha : a.natAbs.size ≤ U := by dsimp [U]; omega
  have hd : D.size ≤ U := by dsimp [U]; omega
  have haa : aa.size ≤ U + U := gaussian_nat_mul_bits _ _ U U ha ha
  have hdd : dd.size ≤ U + U := gaussian_nat_mul_bits _ _ U U hd hd
  have hdI : (D : ℤ).natAbs.size ≤ U := by simpa only [Int.natAbs_natCast] using hd
  have haaI : (aa : ℤ).natAbs.size ≤ U + U := by simpa only [Int.natAbs_natCast] using haa
  have hddI : (dd : ℤ).natAbs.size ≤ U + U := by simpa only [Int.natAbs_natCast] using hdd
  have had := gaussian_integer_mul_bits a (D : ℤ) U U ha hdI
  have htwo : (2 : ℤ).natAbs.size ≤ 2 := by decide
  have him := gaussian_integer_mul_bits 2 (a * (D : ℤ)) 2 (U + U) htwo had
  have hre : ((dd : ℤ) - (aa : ℤ)).natAbs.size ≤ U + U + 1 := by
    simpa only [max_self, ← sub_eq_add_neg] using
      gaussian_integer_add_bits (dd : ℤ) (-(aa : ℤ)) (U + U) (U + U) hddI
        (by simpa only [Int.natAbs_neg] using haaI)
  have hden : (dd + aa).size ≤ U + U + 1 := by
    simpa only [max_self, ← Int.natCast_add, Int.natAbs_natCast] using
      gaussian_integer_add_bits (dd : ℤ) (aa : ℤ) (U + U) (U + U) hddI haaI
  have htwoN : (2 : ℕ).size = 2 := by decide
  have hW : gaussianCayleySeedBits a D = 2 * U + 3 := rfl
  rw [hW]
  constructor
  · exact ⟨⟨hre.trans (by omega), him.trans (by omega)⟩, hden.trans (by omega)⟩
  · intro z hz
    change z ∈ [a, (D : ℤ), (a.natAbs : ℤ), 2, (aa : ℤ), (dd : ℤ), a * (D : ℤ),
      2 * (a * (D : ℤ)), (dd : ℤ) - (aa : ℤ), ((dd + aa : ℕ) : ℤ)] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Int.natAbs_natCast, htwoN] <;> omega

/-- G121: the integer seed is a genuine consumer of the old counted phase;
its exact-square return-word bound is not a fast phase-generation theorem. -/
theorem gaussian_integer_cayley_phase_correct (a : ℤ) (D k : ℕ) (hD : 0 < D) :
    let r := gaussianIntegerCayleyPhase a D k
    gaussianFractionValue r.value.numerator r.value.denominator =
      (countedCayleyPhase ((a : ℚ) / D) k).1 ∧
    ‖gaussianRatComplex (gaussianFractionValue r.value.numerator r.value.denominator)‖ = 1 ∧
    GaussianFractionBits r.value
      (2 ^ k * (2 * (a.natAbs.size + D.size + k + 2) + 4)) := by
  let seed := gaussianIntegerCayleySeed a (D * 2 ^ (k + 1))
  have hs := gaussian_integer_cayley_seed_correct a (D * 2 ^ (k + 1)) (by positivity)
  have hsq := gaussian_integer_square_run_correct seed k hs.1
  have harg : (a : ℚ) / ((D * 2 ^ (k + 1) : ℕ) : ℚ) =
      ((a : ℚ) / D) / (2 * (2 : ℚ) ^ k) := by
    push_cast
    rw [pow_succ]
    ring
  have he : gaussianFractionValue (gaussianIntegerCayleyPhase a D k).value.numerator
      (gaussianIntegerCayleyPhase a D k).value.denominator =
      (countedCayleyPhase ((a : ℚ) / D) k).1 := by
    change gaussianFractionValue (gaussianIntegerSquareRun seed k).value.numerator
      (gaussianIntegerSquareRun seed k).value.denominator = _
    rw [hsq.2.1, hs.2.1, harg, countedCayleyPhase, countedCayleyInit_value_and_cost]
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact gaussianRatComplex_countedCayleyPhase_norm _ _
  · let L := 2 * (a.natAbs.size + D.size + k + 2) + 3
    have hscale : (D * 2 ^ (k + 1)).size ≤ D.size + (k + 2) :=
      gaussian_nat_mul_bits D (2 ^ (k + 1)) D.size (k + 2) (le_refl _)
        (by simp only [Nat.size_pow]; omega)
    have hseed : GaussianFractionBits seed L :=
      gaussian_fraction_bits_mono _ _ _ (gaussian_integer_cayley_seed_bits a _).1
        (by dsimp only [gaussianCayleySeedBits, L]; omega)
    exact (gaussian_integer_square_work_bits seed L k hseed).1 k (le_refl k)


/-- G122: the signed recurrence equals the old reciprocal-arctan series. -/
theorem gaussian_atan_integer_correct (D n : ℕ) (hD : 0 < D) :
    let r := gaussianAtanIntegerRun D n
    0 < r.weight ∧ r.denominator = D ^ (2 * n) * r.weight ∧
    r.sign = (-1 : ℤ) ^ n ∧
    (r.numerator : ℚ) / (r.denominator : ℚ) = atanRatSeries (1 / (D : ℚ)) n ∧
    r.multiplications = 7 * n ∧ r.additions = n := by
  dsimp only
  induction n with
  | zero => simp [gaussianAtanIntegerRun, atanRatSeries]
  | succ n ih =>
    obtain ⟨hw, hd, hs, hv, hm, ha⟩ := ih
    have hDq : (D : ℚ) ≠ 0 := by positivity
    have hwq : ((gaussianAtanIntegerRun D n).weight : ℚ) ≠ 0 := by positivity
    have hoq : ((2 * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    refine ⟨by change 0 < (2 * n + 1) * _; positivity, ?_, ?_, ?_, ?_, ?_⟩
    · change D * D * (2 * n + 1) * (gaussianAtanIntegerRun D n).denominator = _
      rw [hd, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      simp only [gaussianAtanIntegerRun]
      ring
    · change -(gaussianAtanIntegerRun D n).sign = _
      rw [hs, pow_succ]; ring
    · change (((D * D * (2 * n + 1) : ℕ) : ℤ) * (gaussianAtanIntegerRun D n).numerator +
          (gaussianAtanIntegerRun D n).sign * (D * (gaussianAtanIntegerRun D n).weight : ℕ) : ℤ) /
          ((D * D * (2 * n + 1) * (gaussianAtanIntegerRun D n).denominator : ℕ) : ℚ) = _
      rw [atanRatSeries, ← hv, hs, hd]
      push_cast
      rw [div_pow, one_pow, pow_succ]
      field_simp
    · change (gaussianAtanIntegerRun D n).multiplications + 7 = _
      rw [hm]; omega
    · change (gaussianAtanIntegerRun D n).additions + 1 = _
      rw [ha]

/-- G123: the explicit integer fraction is the same certified Machin pi. -/
theorem gaussian_integer_pi_correct (k : ℕ) :
    let r := gaussianIntegerPi k
    0 < r.denominator ∧ (r.numerator : ℚ) / r.denominator = piRatApprox k ∧
    0 < (r.numerator : ℚ) / r.denominator ∧ (r.numerator : ℚ) / r.denominator < 4 ∧
    |(r.numerator : ℝ) / r.denominator - Real.pi| ≤ 1 / (2 : ℝ) ^ (k + 2) := by
  let a := gaussianAtanIntegerRun 5 (k + 3)
  let c := gaussianAtanIntegerRun 239 (k + 3)
  have ha := gaussian_atan_integer_correct 5 (k + 3) (by norm_num)
  have hc := gaussian_atan_integer_correct 239 (k + 3) (by norm_num)
  norm_num only [Nat.cast_ofNat] at ha hc
  have had : 0 < a.denominator := by
    change 0 < (gaussianAtanIntegerRun 5 (k+3)).denominator
    rw [ha.2.1]; exact Nat.mul_pos (by positivity) ha.1
  have hcd : 0 < c.denominator := by
    change 0 < (gaussianAtanIntegerRun 239 (k+3)).denominator
    rw [hc.2.1]; exact Nat.mul_pos (by positivity) hc.1
  have hadq : (a.denominator : ℚ) ≠ 0 := by positivity
  have hcdq : (c.denominator : ℚ) ≠ 0 := by positivity
  have he : ((gaussianIntegerPi k).numerator : ℚ) / (gaussianIntegerPi k).denominator = piRatApprox k := by
    change (((16 * a.numerator * c.denominator - 4 * c.numerator * a.denominator : ℤ) : ℚ) /
      ((a.denominator * c.denominator : ℕ) : ℚ)) = _
    rw [piRatApprox, ← ha.2.2.2.1, ← hc.2.2.2.1]
    change _ = 16 * ((a.numerator : ℚ) / a.denominator) - 4 * ((c.numerator : ℚ) / c.denominator)
    push_cast
    field_simp
  have hpi := rational_machin_pi_computed_precision.2 k
  refine ⟨Nat.mul_pos had hcd, he, ?_, ?_, ?_⟩
  · rw [he]; exact hpi.1
  · rw [he]; exact hpi.2.1
  · have hr := congrArg (fun q : ℚ => (q : ℝ)) he
    push_cast at hr
    rw [hr]
    simpa only [one_div, inv_pow] using hpi.2.2


/-- G124: integer Machin and one downward division give a bounded angle. -/
theorem gaussian_integer_phase_angle_error (p level : ℕ) (j : Fin (2 ^ level)) :
    let y := gaussianIntegerPhaseAngle (gaussianIntegerPi p) p level j.val
    |(y : ℝ) / (2 : ℝ) ^ p - (-2 * Real.pi * j.val / (2 ^ (level + 1) : ℕ))| ≤ 2 / (2 : ℝ) ^ p ∧
    |(y : ℝ) / (2 : ℝ) ^ p| ≤ 8 := by
  let r := gaussianIntegerPi p
  let y := gaussianIntegerPhaseAngle r p level j.val
  let q : ℚ := -2 * piRatApprox p * j.val / (2 ^ (level + 1) : ℕ)
  let c : ℝ := 2 * (j.val : ℝ) / (2 ^ (level + 1) : ℕ)
  have hr := gaussian_integer_pi_correct p
  have hy : y = gaussianRationalRound p q := by
    dsimp only [y, gaussianIntegerPhaseAngle]
    rw [gaussian_unreduced_round_eq]
    congr 1
    dsimp only [q]
    rw [← hr.2.1]
    push_cast
    ring
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < (2 ^ (level + 1) : ℕ))).mpr
    exact_mod_cast (show 2 * j.val ≤ 2 ^ (level + 1) by rw [pow_succ]; have := j.isLt; omega)
  have hq : (q : ℝ) = -(piRatApprox p : ℝ) * c := by dsimp [q, c]; push_cast; ring
  have hpi := rational_machin_pi_computed_precision.2 p
  have hpi0 : (0 : ℝ) < (piRatApprox p : ℝ) := by exact_mod_cast hpi.1
  have hpi4 : (piRatApprox p : ℝ) ≤ 4 := by exact_mod_cast hpi.2.1.le
  have hqabs : |(q : ℝ)| ≤ 4 := by
    rw [hq, abs_mul, abs_neg, abs_of_pos hpi0, abs_of_nonneg hc0]
    nlinarith
  have hsmall : 1 / (2 : ℝ) ^ p ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hround : |(y : ℝ) / (2 : ℝ) ^ p - (q : ℝ)| ≤ 1 / (2 : ℝ) ^ p := by
    rw [hy]; exact gaussian_rational_round_error p q
  have hangle : |(q : ℝ) - (-2 * Real.pi * j.val / (2 ^ (level + 1) : ℕ))| ≤ 1 / (2 : ℝ) ^ p := by
    have hid : (q : ℝ) - (-2 * Real.pi * j.val / (2 ^ (level + 1) : ℕ)) =
        -((piRatApprox p : ℝ) - Real.pi) * c := by rw [hq]; dsimp [c]; ring
    rw [hid, abs_mul, abs_neg, abs_of_nonneg hc0]
    calc
      _ ≤ |(piRatApprox p : ℝ) - Real.pi| := mul_le_of_le_one_right (abs_nonneg _) hc1
      _ ≤ 1 / (2 : ℝ) ^ (p + 2) := by simpa only [one_div, inv_pow] using hpi.2.2
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  constructor
  · calc
      _ ≤ |(y : ℝ) / (2 : ℝ) ^ p - (q : ℝ)| +
          |(q : ℝ) - (-2 * Real.pi * j.val / (2 ^ (level + 1) : ℕ))| := abs_sub_le _ _ _
      _ ≤ 1 / (2 : ℝ) ^ p + 1 / (2 : ℝ) ^ p := add_le_add hround hangle
      _ = _ := by ring
  · have hh : |(y : ℝ) / (2 : ℝ) ^ p| ≤ |(y : ℝ) / (2 : ℝ) ^ p - (q : ℝ)| + |(q : ℝ)| :=
      by simpa only [Real.norm_eq_abs] using norm_le_norm_sub_add ((y : ℝ) / (2 : ℝ) ^ p) (q : ℝ)
    linarith

private theorem gaussian_clamp_real_distance (D n : ℤ) (hD : 0 ≤ D) (t : ℝ)
    (ht : |t| ≤ (D : ℝ)) :
    |((max (-D) (min D n) : ℤ) : ℝ) - t| ≤ |(n : ℝ) - t| := by
  obtain ⟨htlo, hthi⟩ := abs_le.mp ht
  by_cases hlo : n ≤ -D
  · rw [min_eq_right (by omega), max_eq_left hlo]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    have hn : (n : ℝ) ≤ -(D : ℝ) := by exact_mod_cast hlo
    linarith [neg_le_abs ((n : ℝ) - t)]
  · by_cases hhi : D ≤ n
    · rw [min_eq_left hhi, max_eq_right (by omega)]
      rw [abs_of_nonneg (by linarith)]
      have hn : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhi
      linarith [le_abs_self ((n : ℝ) - t)]
    · rw [min_eq_right (by omega), max_eq_right (by omega)]

/-- Integer projection into the unit square does not increase unit-target error. -/
theorem gaussian_clamp_pair_error (b : ℕ) (x : GaussianDyadicScalar) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖gaussianScalarDecode b (gaussianClampPair b x) - z‖ ≤ ‖gaussianScalarDecode b x - z‖ ∧
    GaussianScalarBound (gaussianClampPair b x) (2 ^ b) := by
  have hp : (0 : ℝ) < 2 ^ b := by positivity
  have component (n : ℤ) (t : ℝ) (ht : |t| ≤ 1) :
      |(gaussianClampScalar b n : ℝ) / (2 : ℝ) ^ b - t| ≤ |(n : ℝ) / (2 : ℝ) ^ b - t| := by
    have hc := gaussian_clamp_real_distance ((2 : ℤ) ^ b) n (by positivity) ((2 : ℝ) ^ b * t)
      (by
        simp only [abs_mul, abs_of_pos hp, Int.cast_pow, Int.cast_ofNat]
        exact mul_le_of_le_one_right hp.le ht)
    have he (a : ℝ) : a / (2 : ℝ) ^ b - t = (a - (2 : ℝ) ^ b * t) / (2 : ℝ) ^ b := by field_simp
    rw [he, he, abs_div, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hc hp.le
  have hr := component x.1 z.re ((Complex.abs_re_le_norm z).trans hz)
  have hi := component x.2 z.im ((Complex.abs_im_le_norm z).trans hz)
  constructor
  · have hsqre : ((gaussianScalarDecode b (gaussianClampPair b x) - z).re) ^ 2 ≤
        ((gaussianScalarDecode b x - z).re) ^ 2 := by
      exact sq_le_sq.mpr hr
    have hsqim : ((gaussianScalarDecode b (gaussianClampPair b x) - z).im) ^ 2 ≤
        ((gaussianScalarDecode b x - z).im) ^ 2 := by
      exact sq_le_sq.mpr hi
    have ha := Complex.sq_norm (gaussianScalarDecode b (gaussianClampPair b x) - z)
    have hb := Complex.sq_norm (gaussianScalarDecode b x - z)
    rw [Complex.normSq_apply] at ha hb
    nlinarith [norm_nonneg (gaussianScalarDecode b (gaussianClampPair b x) - z),
      norm_nonneg (gaussianScalarDecode b x - z)]
  · have hn (n : ℤ) : (gaussianClampScalar b n).natAbs ≤ 2 ^ b := by
      have hh : |gaussianClampScalar b n| ≤ (2 : ℤ) ^ b := by
        apply abs_le.mpr
        have hposI : (0 : ℤ) ≤ 2 ^ b := by positivity
        exact ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
      have hh' : ((gaussianClampScalar b n).natAbs : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) := by simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using hh
      exact_mod_cast hh'
    exact ⟨hn x.1, hn x.2⟩


/-- The negative FFT twiddle is the exponential of its bounded total angle. -/
theorem gaussian_exact_twiddle_exp (level : ℕ) (j : Fin (2 ^ level)) :
    gaussianExactTwiddle level j =
      Complex.exp (((-2 * Real.pi * j.val / (2 ^ (level + 1) : ℕ) : ℝ) : ℂ) * Complex.I) := by
  rw [gaussianExactTwiddle, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Precision conversion of a pair is exactly the old rounding specification. -/
theorem gaussian_shift_pair_round (p b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianShiftScalar p b x.1, gaussianShiftScalar p b x.2) =
      gaussianScalarRound b (gaussianScalarDecode p x) := by
  rw [gaussian_shift_scalar_round_eq, gaussian_shift_scalar_round_eq]
  have h := gaussian_rational_pair_round b ((x.1 : ℚ) / 2 ^ p, (x.2 : ℚ) / 2 ^ p)
  rw [gaussian_rat_dyadic_decode p x] at h
  exact h

/-- Every direct entry has the FFT error budget and bounded integer numerators. -/
theorem gaussian_direct_twiddle_error (b level : ℕ) (j : Fin (2 ^ level)) :
    ‖gaussianScalarDecode b (gaussianDirectTwiddle (gaussianIntegerPi (b + 4)) b level j.val) -
      gaussianExactTwiddle level j‖ ≤ 2 / (2 : ℝ) ^ b ∧
    GaussianScalarBound (gaussianDirectTwiddle (gaussianIntegerPi (b + 4)) b level j.val) (2 ^ b) := by
  let p := b + 4
  let y := gaussianIntegerPhaseAngle (gaussianIntegerPi p) p level j.val
  let e := gaussianIntegerDyadicExp p (0, y) 8 p
  let v : GaussianDyadicScalar := (gaussianShiftScalar p b e.1, gaussianShiftScalar p b e.2)
  let z := gaussianExactTwiddle level j
  have ha := gaussian_integer_phase_angle_error p level j
  have hy : gaussianScalarDecode p (0, y) = (((y : ℝ) / (2 : ℝ) ^ p : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp only [gaussianScalarDecode, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Int.cast_zero, zero_div, mul_zero,
        mul_one, sub_zero, zero_mul, add_zero, zero_add]
  have hn : ‖gaussianScalarDecode p (0, y)‖ ≤ (8 : ℕ) := by
    rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact ha.2
  have he : ‖gaussianScalarDecode p e - Complex.exp (gaussianScalarDecode p (0, y))‖ ≤ 2 / (2 : ℝ) ^ p :=
    gaussian_integer_dyadic_exp_error p 8 p (0, y) hn
  have hphase : ‖Complex.exp (gaussianScalarDecode p (0, y)) - z‖ ≤ 2 / (2 : ℝ) ^ p := by
    dsimp only [z]
    rw [hy, gaussian_exact_twiddle_exp]
    exact (norm_exp_mul_I_sub_le _ _).trans ha.1
  have hround : ‖gaussianScalarDecode b v - gaussianScalarDecode p e‖ ≤ (3 / 2 : ℝ) / (2 : ℝ) ^ b := by
    rw [show v = gaussianScalarRound b (gaussianScalarDecode p e) from gaussian_shift_pair_round p b e]
    exact gaussian_scalar_round_error_sharp b _
  have hunit : ‖z‖ ≤ 1 := (gaussian_exact_twiddle_norm level j).le
  have hclip := gaussian_clamp_pair_error b v z hunit
  refine ⟨?_, hclip.2⟩
  calc
    _ ≤ ‖gaussianScalarDecode b v - z‖ := hclip.1
    _ ≤ ‖gaussianScalarDecode b v - gaussianScalarDecode p e‖ + ‖gaussianScalarDecode p e - z‖ := by
      simpa only [dist_eq_norm] using dist_triangle (gaussianScalarDecode b v) (gaussianScalarDecode p e) z
    _ ≤ (3 / 2 : ℝ) / (2 : ℝ) ^ b + (2 / (2 : ℝ) ^ p + 2 / (2 : ℝ) ^ p) := by
      apply add_le_add hround
      calc
        _ ≤ ‖gaussianScalarDecode p e - Complex.exp (gaussianScalarDecode p (0, y))‖ +
            ‖Complex.exp (gaussianScalarDecode p (0, y)) - z‖ := by
          simpa only [dist_eq_norm] using dist_triangle (gaussianScalarDecode p e)
            (Complex.exp (gaussianScalarDecode p (0, y))) z
        _ ≤ _ := add_le_add he hphase
    _ = (7 / 4 : ℝ) / (2 : ℝ) ^ b := by dsimp only [p]; rw [pow_add]; norm_num; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (7 / 4 : ℝ) ≤ 2) (by positivity)

/-- G126: the array lookup preserves the proved direct-entry error budget. -/
theorem gaussian_direct_twiddles_error (b k : ℕ) (l : Fin k) (j : Fin (2 ^ l.val)) :
    ‖gaussianScalarDecode b (gaussianDirectTwiddles b k l j) - gaussianExactTwiddle l.val j‖ ≤ 2 / (2 : ℝ) ^ b ∧
    GaussianScalarBound (gaussianDirectTwiddles b k l j) (2 ^ b) := by
  have hget : gaussianDirectTwiddles b k l j = gaussianDirectTwiddle (gaussianIntegerPi (b + 4)) b l.val j.val := by
    simp [gaussianDirectTwiddles]
  rw [hget]
  exact gaussian_direct_twiddle_error b l.val j

/-- The integer numerical kernel retains the old output for any supplied tables. -/
theorem general_floor_integer_kernels_output_bridge (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) :
    (generalFloorIntegerKernelsPipeline d k s v t1 t2 t3 t4 x).output =
      generalFloorIntegerOutput d k s v t1 t2 t3 t4 x := by
  rw [(general_floor_integer_kernels_pipeline_eq d k s v t1 t2 t3 t4 x).1,
    (general_floor_log_integer_pipeline_eq d k s v t1 t2 t3 t4 x).1,
    general_floor_shared_pipeline_eq]

/-- G127: different generated table values are connected by local accuracy,
not by an unjustified output equality with the old Cayley tables. -/
theorem general_floor_direct_phase_residual (d t : ℕ) (input : GaussianDyadicInput d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1) :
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
      (a.imagNumerator i).natAbs.size ≤ a.precision + 2) := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianFourierPrecisions k s v
  let t1 := gaussianDirectTwiddles P.first k
  let t2 := gaussianDirectTwiddles P.log k
  let t3 := gaussianDirectTwiddles P.half k
  let t4 := gaussianDirectTwiddles P.last k
  let x := gaussianShiftReencode input P.first
  let a := generalFloorIntegerOutput d k s v t1 t2 t3 t4 x
  have heout : generalFloorDirectPhaseOutput d t input = a := by
    dsimp only [generalFloorDirectPhaseOutput]
    rw [gaussian_compact_precisions_eq]
    exact general_floor_integer_kernels_output_bridge d k s v t1 t2 t3 t4 x
  rw [heout]
  have hx : ∀ i, ‖gaussianScalarDecode P.first (x i) - gaussianDyadicDecode input i‖ ≤ 2 / (2 : ℝ) ^ P.first := by
    dsimp only [x]
    rw [gaussian_shift_reencode_eq]
    exact gaussian_reencode_error d P.first input
  have hdata : GaussianFourierDataAccurate d k s v t1 t2 t3 t4 x (gaussianDyadicDecode input) :=
    ⟨hx, fun l j => (gaussian_direct_twiddles_error P.first k l j).1,
      fun l j => (gaussian_direct_twiddles_error P.log k l j).1,
      fun l j => (gaussian_direct_twiddles_error P.half k l j).1,
      fun l j => (gaussian_direct_twiddles_error P.last k l j).1⟩
  have hgrid := gaussian_sqrt_grid_sufficient d s hd (by dsimp [s]; omega)
  have hQ := hgrid.2.2.2 (gaussianDyadicDecode input) hP
  have hout := general_floor_integer_output_error d k s v t1 t2 t3 t4 x (gaussianDyadicDecode input)
    (by have hh := hgrid.2.1; change 2 * d < 2 ^ k at hh; omega) hP hdata
  have hpow : (32 : ℝ) ≤ 2 ^ s := by
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 5 ≤ s by dsimp [s]; omega)
  have hε : 16 / (2 : ℝ) ^ s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have herr := general_output_rounding_residual d (generalFloorInput (gaussianDyadicDecode input))
    (generalFloorOutput (gaussianDyadicDecode input) (1 / (2 : ℝ) ^ s) k) (gaussianDyadicDecode a)
    (16 / (2 : ℝ) ^ s) (by positivity) hε hQ.1
    (by intro z hz; simpa only [show (16 / (2 : ℝ) ^ s) / 2 = 8 / (2 : ℝ) ^ s by ring] using hQ.2 z hz)
    (hout.2.1.trans (gaussian_integer_output_budget d k s))
  have hbudget : 16 / (2 : ℝ) ^ s ≤ 1 / (2 : ℝ) ^ t := by
    calc
      _ = (1 / 2 : ℝ) / (2 : ℝ) ^ t := by dsimp only [s]; rw [pow_add]; norm_num; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ 2 ^ t)
  refine ⟨hout.1, fun z hz => ⟨((herr z hz).1).trans hbudget, ((herr z hz).2).trans hbudget⟩, ?_⟩
  intro i
  exact (gaussian_output_numerators_of_residual d a (generalFloorInput (gaussianDyadicDecode input))
    (fun z hz => ((herr z hz).1).trans hε.le) i).2.2


private theorem gaussian_atan_state_bits_mono (r : GaussianAtanIntegerState) (U V : ℕ)
    (h : GaussianAtanStateBits r U) (hUV : U ≤ V) : GaussianAtanStateBits r V :=
  ⟨h.1.trans hUV, h.2.1.trans hUV, h.2.2.1.trans hUV, h.2.2.2⟩

/-- One reciprocal-arctan step adds only input and index word lengths. -/
theorem gaussian_atan_step_bits (D j U : ℕ) (hr : GaussianAtanStateBits (gaussianAtanIntegerRun D j) U) :
    GaussianAtanStateBits (gaussianAtanIntegerRun D (j + 1)) (U + 2 * D.size + (2 * j + 1).size + 4) ∧
    (∀ z ∈ gaussianAtanIntegerWork D j, z.natAbs.size ≤ U + 2 * D.size + (2 * j + 1).size + 4) := by
  let r := gaussianAtanIntegerRun D j
  let odd := 2 * j + 1
  let square := D * D
  let scale := square * odd
  let term := D * r.weight
  change GaussianAtanStateBits r U at hr
  obtain ⟨hw, hd, hn, hs⟩ := hr
  have hsq : square.size ≤ D.size + D.size := gaussian_nat_mul_bits D D _ _ (le_refl _) (le_refl _)
  have hscale : scale.size ≤ D.size + D.size + odd.size := gaussian_nat_mul_bits square odd _ _ hsq (le_refl _)
  have hweight : (odd * r.weight).size ≤ odd.size + U := gaussian_nat_mul_bits odd r.weight _ _ (le_refl _) hw
  have hden : (scale * r.denominator).size ≤ D.size + D.size + odd.size + U :=
    gaussian_nat_mul_bits scale r.denominator _ _ hscale hd
  have hterm : term.size ≤ D.size + U := gaussian_nat_mul_bits D r.weight _ _ (le_refl _) hw
  have hsterm : (r.sign * (term : ℤ)).natAbs.size ≤ 1 + (D.size + U) :=
    gaussian_integer_mul_bits _ _ _ _ hs (by simpa only [Int.natAbs_natCast] using hterm)
  have hscaled : ((scale : ℤ) * r.numerator).natAbs.size ≤ (D.size + D.size + odd.size) + U :=
    gaussian_integer_mul_bits _ _ _ _ (by simpa only [Int.natAbs_natCast] using hscale) hn
  have hnum := gaussian_integer_add_bits ((scale : ℤ) * r.numerator) (r.sign * (term : ℤ))
    (D.size + D.size + odd.size + U) (1 + (D.size + U)) hscaled hsterm
  constructor
  · change (odd * r.weight).size ≤ _ ∧ (scale * r.denominator).size ≤ _ ∧
      ((scale : ℤ) * r.numerator + r.sign * (term : ℤ)).natAbs.size ≤ _ ∧ (-r.sign).natAbs.size ≤ 1
    exact ⟨hweight.trans (by dsimp only [odd]; omega), hden.trans (by dsimp only [odd]; omega),
      hnum.trans (by dsimp only [odd]; omega), by simpa only [Int.natAbs_neg] using hs⟩
  · intro z hz
    change z ∈ [(D : ℤ), (odd : ℤ), (square : ℤ), (scale : ℤ), (r.weight : ℤ), (r.denominator : ℤ),
      r.numerator, r.sign, (term : ℤ), r.sign * term, (scale : ℤ) * r.numerator,
      (scale : ℤ) * r.numerator + r.sign * term, ((odd * r.weight : ℕ) : ℤ),
      ((scale * r.denominator : ℕ) : ℤ)] at hz
    change _ ≤ U + 2 * D.size + odd.size + 4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Int.natAbs_natCast] <;> omega

/-- G128: all fraction-free arctan states and work fit a polynomial budget. -/
theorem gaussian_atan_integer_work_bits (D n : ℕ) :
    (∀ j : ℕ, j ≤ n → GaussianAtanStateBits (gaussianAtanIntegerRun D j) (gaussianAtanBits D n)) ∧
    (∀ j : ℕ, j < n → ∀ z ∈ gaussianAtanIntegerWork D j, z.natAbs.size ≤ gaussianAtanBits D n) := by
  let C := 2 * D.size + (2 * n + 1).size + 4
  have hC : 1 ≤ C := by dsimp only [C]; omega
  have hstate : ∀ j : ℕ, j ≤ n → GaussianAtanStateBits (gaussianAtanIntegerRun D j) ((j + 1) * C) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [GaussianAtanStateBits, gaussianAtanIntegerRun, Int.natAbs_zero, Int.natAbs_one,
        Nat.size_zero, Nat.size_one, Nat.zero_add, one_mul] using
        (show 1 ≤ C ∧ 1 ≤ C ∧ 0 ≤ C ∧ 1 ≤ 1 from ⟨hC, hC, by omega, le_refl _⟩)
    | succ j ih =>
      intro hj
      have h := (gaussian_atan_step_bits D j ((j + 1) * C) (ih (by omega))).1
      have ho := Nat.size_le_size (show 2 * j + 1 ≤ 2 * n + 1 by omega)
      apply gaussian_atan_state_bits_mono _ _ _ h
      dsimp only [C]
      nlinarith
  constructor
  · intro j hj
    exact gaussian_atan_state_bits_mono _ _ _ (hstate j hj) (Nat.mul_le_mul_right C (by omega))
  · intro j hj z hz
    have h := (gaussian_atan_step_bits D j ((j + 1) * C) (hstate j (by omega))).2 z hz
    have ho := Nat.size_le_size (show 2 * j + 1 ≤ 2 * n + 1 by omega)
    have hstep : (j + 1) * C + 2 * D.size + (2 * j + 1).size + 4 ≤ (j + 2) * C := by
      dsimp only [C]; nlinarith
    exact (h.trans hstep).trans (Nat.mul_le_mul_right C (by omega))

/-- G129: integer Machin data fit a quadratic precision envelope, including
its raw products and signed subtraction before any rounding. -/
theorem gaussian_integer_pi_bits (k : ℕ) :
    (gaussianIntegerPi k).numerator.natAbs.size ≤ gaussianPiBits k ∧
    (gaussianIntegerPi k).denominator.size ≤ gaussianPiBits k ∧
    (∀ z ∈ gaussianPiWork k, z.natAbs.size ≤ gaussianPiBits k) ∧
    gaussianPiBits k ≤ 16 * (k + 8) ^ 2 := by
  let a := gaussianAtanIntegerRun 5 (k + 3)
  let c := gaussianAtanIntegerRun 239 (k + 3)
  let A := gaussianAtanBits 5 (k + 3)
  let C := gaussianAtanBits 239 (k + 3)
  have ha := (gaussian_atan_integer_work_bits 5 (k + 3)).1 (k + 3) (le_refl _)
  have hc := (gaussian_atan_integer_work_bits 239 (k + 3)).1 (k + 3) (le_refl _)
  have han : a.numerator.natAbs.size ≤ A := ha.2.2.1
  have hcn : c.numerator.natAbs.size ≤ C := hc.2.2.1
  have had : (a.denominator : ℤ).natAbs.size ≤ A := by simpa only [Int.natAbs_natCast] using ha.2.1
  have hcd : (c.denominator : ℤ).natAbs.size ≤ C := by simpa only [Int.natAbs_natCast] using hc.2.1
  have hm16 := gaussian_integer_mul_bits 16 a.numerator 5 A (by decide) han
  have hm4 := gaussian_integer_mul_bits 4 c.numerator 3 C (by decide) hcn
  have hleft := gaussian_integer_mul_bits (16 * a.numerator) c.denominator (5 + A) C hm16 hcd
  have hright := gaussian_integer_mul_bits (4 * c.numerator) a.denominator (3 + C) A hm4 had
  have hnum : (gaussianIntegerPi k).numerator.natAbs.size ≤ A + C + 8 := by
    have hh := gaussian_integer_add_bits (16 * a.numerator * c.denominator) (-(4 * c.numerator * a.denominator))
      (5 + A + C) (3 + C + A) hleft (by simpa only [Int.natAbs_neg] using hright)
    change (16 * a.numerator * c.denominator - 4 * c.numerator * a.denominator).natAbs.size ≤ _
    rw [sub_eq_add_neg]
    exact hh.trans (by omega)
  have hden : (gaussianIntegerPi k).denominator.size ≤ A + C := gaussian_nat_mul_bits _ _ A C ha.2.1 hc.2.1
  refine ⟨hnum, hden.trans (by change A + C ≤ A + C + 8; omega), ?_, ?_⟩
  · intro z hz
    change z ∈ [a.numerator, a.denominator, c.numerator, c.denominator, 16, 4,
      16 * a.numerator, 16 * a.numerator * c.denominator, 4 * c.numerator,
      4 * c.numerator * a.denominator, (gaussianIntegerPi k).numerator,
      ((gaussianIntegerPi k).denominator : ℤ)] at hz
    change z.natAbs.size ≤ A + C + 8
    have hadN : a.denominator.size ≤ A := ha.2.1
    have hcdN : c.denominator.size ≤ C := hc.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Int.natAbs_natCast, show (16 : ℕ).size = 5 by decide, show (4 : ℕ).size = 3 by decide] <;> omega
  · have hs := gaussian_size_le_value (2 * (k + 3) + 1)
    dsimp only [gaussianPiBits, gaussianAtanBits]
    norm_num only [show (5 : ℕ).size = 3 by decide, show (239 : ℕ).size = 8 by decide]
    have hh := Nat.mul_le_mul_left (k + 3 + 1) hs
    nlinarith


/-- G130: unreduced phase-angle products and quotient fit a public budget. -/
theorem gaussian_phase_angle_work_bits (p level : ℕ) (j : Fin (2 ^ level)) :
    ∀ z ∈ gaussianPhaseAngleWork (gaussianIntegerPi p) p level j.val,
      z.natAbs.size ≤ gaussianPiBits p + p + level + 4 := by
  let r := gaussianIntegerPi p
  let P := gaussianPiBits p
  have hp := gaussian_integer_pi_bits p
  have hrn : r.numerator.natAbs.size ≤ P := hp.1
  have hrd : r.denominator.size ≤ P := hp.2.1
  have hj : j.val.size ≤ level := Nat.size_le.mpr j.isLt
  have hjI : (j.val : ℤ).natAbs.size ≤ level := by simpa only [Int.natAbs_natCast] using hj
  have ht : (-2 : ℤ).natAbs.size ≤ 2 := by decide
  have htwo : (2 : ℕ).size = 2 := by decide
  have hscale : ((2 : ℤ) ^ p).natAbs.size ≤ p + 1 := by norm_num [Int.natAbs_pow, Nat.size_pow]
  have hpow : ((2 : ℤ) ^ (level + 1)).natAbs.size ≤ level + 2 := by norm_num [Int.natAbs_pow, Nat.size_pow]
  have hpowN : (2 ^ (level + 1) : ℕ).size ≤ level + 2 := by rw [Nat.size_pow]
  have hscaleN : (2 ^ p : ℕ).size ≤ p + 1 := by rw [Nat.size_pow]
  have hleft := gaussian_integer_mul_bits (-2) r.numerator 2 P ht hrn
  have hnum := gaussian_integer_mul_bits (-2 * r.numerator) j.val (2 + P) level hleft hjI
  have hscaled := gaussian_integer_mul_bits ((2 : ℤ) ^ p) (-2 * r.numerator * j.val)
    (p + 1) (2 + P + level) hscale hnum
  have hden : (r.denominator * 2 ^ (level + 1)).size ≤ P + (level + 2) :=
    gaussian_nat_mul_bits _ _ _ _ hrd (by rw [Nat.size_pow])
  have hdenpos : 0 < r.denominator * 2 ^ (level + 1) :=
    Nat.mul_pos (gaussian_integer_pi_correct p).1 (by positivity)
  have hq : (gaussianIntegerPhaseAngle r p level j.val).natAbs.size ≤ (p + 1) + (2 + P + level) :=
    gaussian_integer_div_bits _ _ _ hdenpos hscaled
  intro z hz
  change z ∈ [r.numerator, r.denominator, (j.val : ℤ), -2, (2 : ℤ) ^ p, (2 : ℤ) ^ (level + 1),
    -2 * r.numerator, -2 * r.numerator * j.val, ((r.denominator * 2 ^ (level + 1) : ℕ) : ℤ),
    (2 : ℤ) ^ p * (-2 * r.numerator * j.val), gaussianIntegerPhaseAngle r p level j.val] at hz
  change z.natAbs.size ≤ P + p + level + 4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num only [Int.natAbs_natCast] <;> omega

/-- A purely imaginary dyadic pair has its literal scalar angle. -/
theorem gaussian_scalar_decode_imag (p : ℕ) (y : ℤ) :
    gaussianScalarDecode p (0, y) = (((y : ℝ) / (2 : ℝ) ^ p : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;>
    simp only [gaussianScalarDecode, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Int.cast_zero, zero_div, mul_zero,
      mul_one, sub_zero, zero_mul, add_zero, zero_add]

private theorem gaussian_scalar_eight_bits (p : ℕ) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode p x‖ ≤ (8 : ℕ)) : GaussianScalarBits x (p + 4) := by
  have h := gaussian_scalar_numerator_bound p 8 x hx
  have hpow : (2 : ℕ) ^ p * 8 = 2 ^ (p + 3) := by rw [pow_add]; norm_num
  rw [hpow] at h
  exact ⟨by simpa only [Nat.size_pow] using Nat.size_le_size h.1,
    by simpa only [Nat.size_pow] using Nat.size_le_size h.2⟩

/-- G131: a constant-amplitude phase exp needs only a quadratic word budget. -/
theorem gaussian_direct_phase_exp_bits (b level : ℕ) (j : Fin (2 ^ level)) :
    let p := b + 4
    let y := gaussianIntegerPhaseAngle (gaussianIntegerPi p) p level j.val
    y.natAbs.size ≤ p + 4 ∧ gaussianIntegerExpBits p (0, y) 8 p ≤ 512 * (b + 80) ^ 2 := by
  let p := b + 4
  let y := gaussianIntegerPhaseAngle (gaussianIntegerPi p) p level j.val
  have ha := gaussian_integer_phase_angle_error p level j
  have hx : ‖gaussianScalarDecode p (0, y)‖ ≤ (8 : ℕ) := by
    rw [gaussian_scalar_decode_imag, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact ha.2
  have hy : y.natAbs.size ≤ p + 4 := (gaussian_scalar_eight_bits p (0, y) hx).2
  refine ⟨hy, ?_⟩
  have hscale : gaussianExpScale 8 = 5 := by decide
  have hn : gaussianExpTerms 8 (p + 2) = p + 74 := by
    unfold gaussianExpTerms
    rw [hscale]
    norm_num
  change gaussianIntegerExpBits p (0, y) 8 p ≤ _
  dsimp only [gaussianIntegerExpBits]
  rw [hscale, hn]
  norm_num only [Int.natAbs_zero, Nat.size_zero, zero_add, show (2 : ℕ) ^ 5 = 32 by decide]
  have hs := gaussian_size_le_value (p + 74 + 1)
  have hi : y.natAbs.size + (p + 5 + 1) + (p + 74 + 1).size + 2 ≤ 3 * p + 87 := by omega
  have hm := Nat.mul_le_mul_left (p + 74 + 1) hi
  have hb : b + 80 = p + 76 := rfl
  rw [hb]
  nlinarith only [hm]

/-- G132: every generated direct-phase arithmetic data path has the same
quadratic word bound. All intermediate values are derived, never promised. -/
theorem gaussian_direct_phase_work_bits (b level : ℕ) (j : Fin (2 ^ level)) :
    GaussianDirectPhaseWorkBounded b level j.val (gaussianDirectPhaseBits b level) := by
  let p := b + 4
  let y := gaussianIntegerPhaseAngle (gaussianIntegerPi p) p level j.val
  let W := gaussianDirectPhaseBits b level
  have hpi := gaussian_integer_pi_bits p
  have hpiW : gaussianPiBits p ≤ W := by
    apply hpi.2.2.2.trans
    dsimp only [W, gaussianDirectPhaseBits, p]
    have hh := Nat.pow_le_pow_left (show b + 4 + 8 ≤ b + level + 80 by omega) 2
    exact (Nat.mul_le_mul_left 16 hh).trans (Nat.mul_le_mul_right _ (by decide : 16 ≤ 512))
  have hangleW : gaussianPiBits p + p + level + 4 ≤ W := by
    let U := b + level + 80
    have hu : 1 ≤ U := by dsimp only [U]; omega
    have hsq : U ≤ U ^ 2 := by nlinarith only [hu]
    have hpiU : gaussianPiBits p ≤ 16 * U ^ 2 :=
      hpi.2.2.2.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by dsimp only [p, U]; omega) 2))
    have hrest : p + level + 4 ≤ U := by dsimp only [p, U]; omega
    change gaussianPiBits p + p + level + 4 ≤ 512 * U ^ 2
    omega
  have hexpW : gaussianIntegerExpBits p (0, y) 8 p ≤ W := by
    apply (gaussian_direct_phase_exp_bits b level j).2.trans
    dsimp only [W, gaussianDirectPhaseBits]
    exact Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left (by omega) 2)
  have h5 : gaussianAtanBits 5 (p + 3) ≤ W :=
    (show gaussianAtanBits 5 (p + 3) ≤ gaussianPiBits p by unfold gaussianPiBits; omega).trans hpiW
  have h239 : gaussianAtanBits 239 (p + 3) ≤ W :=
    (show gaussianAtanBits 239 (p + 3) ≤ gaussianPiBits p by unfold gaussianPiBits; omega).trans hpiW
  have hxe : ‖gaussianScalarDecode p (0, y)‖ ≤ (8 : ℕ) := by
    rw [gaussian_scalar_decode_imag, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact (gaussian_integer_phase_angle_error p level j).2
  let e := gaussianIntegerDyadicExp p (0, y) 8 p
  have henorm : ‖gaussianScalarDecode p e‖ ≤ (8 : ℕ) := by
    have he := gaussian_integer_dyadic_exp_error p 8 p (0, y) hxe
    have hh := norm_le_norm_sub_add (gaussianScalarDecode p e) (Complex.exp (gaussianScalarDecode p (0, y)))
    rw [gaussian_scalar_decode_imag, Complex.norm_exp_ofReal_mul_I] at hh
    have hbudget : 2 / (2 : ℝ) ^ p ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    change ‖gaussianScalarDecode p e - Complex.exp (gaussianScalarDecode p (0, y))‖ ≤ _ at he
    rw [gaussian_scalar_decode_imag] at he
    norm_num only [Nat.cast_ofNat]
    linarith
  have he := gaussian_scalar_eight_bits p e henorm
  have he1 : e.1.natAbs.size ≤ p + 4 := he.1
  have he2 : e.2.natAbs.size ≤ p + 4 := he.2
  have hshiftW : p + 4 + (b - p) + (p - b) + 1 ≤ W := by
    let U := b + level + 80
    have hu : 1 ≤ U := by dsimp only [U]; omega
    have hsq : U ≤ U ^ 2 := by nlinarith only [hu]
    have hsmall : p + 4 + (b - p) + (p - b) + 1 ≤ U := by dsimp only [p, U]; omega
    change _ ≤ 512 * U ^ 2
    omega
  obtain ⟨ht, hs, hf⟩ := gaussian_integer_exp_work_bits p (0, y) 8 p
  dsimp only [GaussianDirectPhaseWorkBounded]
  exact ⟨fun i hi z hz => ((gaussian_atan_integer_work_bits 5 (p + 3)).2 i hi z hz).trans h5,
    fun i hi z hz => ((gaussian_atan_integer_work_bits 239 (p + 3)).2 i hi z hz).trans h239,
    fun z hz => (hpi.2.2.1 z hz).trans hpiW,
    fun z hz => (gaussian_phase_angle_work_bits p level j z hz).trans hangleW,
    fun i hi z hz => (ht i hi z hz).trans hexpW,
    fun i hi z hz => (hs i hi z hz).trans hexpW,
    fun z hz => (hf z hz).trans hexpW,
    fun z hz => (gaussian_shift_work_bits p b e.1 z hz).trans (by omega),
    fun z hz => (gaussian_shift_work_bits p b e.2 z hz).trans (by omega)⟩


/-- G133: one shared Machin execution supplies its value and core counts. -/
theorem gaussian_counted_pi_correct (k : ℕ) :
    (gaussianCountedPi k).value = gaussianIntegerPi k ∧
    (gaussianCountedPi k).arithmetic.multiplications = 14 * (k + 3) + 5 ∧
    (gaussianCountedPi k).arithmetic.additions = 2 * (k + 3) + 1 ∧
    (gaussianCountedPi k).arithmetic.divisions = 0 := by
  have ha := gaussian_atan_integer_correct 5 (k + 3) (by norm_num)
  have hc := gaussian_atan_integer_correct 239 (k + 3) (by norm_num)
  refine ⟨rfl, ?_, ?_, rfl⟩
  · dsimp only [gaussianCountedPi]
    rw [ha.2.2.2.2.1, hc.2.2.2.2.1]
    omega
  · dsimp only [gaussianCountedPi]
    rw [ha.2.2.2.2.2, hc.2.2.2.2.2]
    omega

/-- G134: angle arithmetic, same exp run and final precision drops. -/
theorem gaussian_counted_phase_entry_correct (r : GaussianLogFraction) (b level j : ℕ) :
    (gaussianCountedPhaseEntry r b level j).value = gaussianDirectTwiddle r b level j ∧
    (gaussianCountedPhaseEntry r b level j).arithmetic.multiplications = 8 * (b + 78) + 31 ∧
    (gaussianCountedPhaseEntry r b level j).arithmetic.additions = 4 * (b + 78) + 10 ∧
    (gaussianCountedPhaseEntry r b level j).arithmetic.divisions = 5 := by
  let p := b + 4
  let y := gaussianIntegerPhaseAngle r p level j
  have he := gaussian_counted_integer_exp_correct p (0, y) 8 p
  have hs : gaussianExpScale 8 = 5 := by decide
  have hn : gaussianExpTerms 8 (p + 2) = b + 78 := by
    dsimp only [gaussianExpTerms]
    rw [hs]
    norm_num
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [gaussianCountedPhaseEntry, gaussianDirectTwiddle]
    rw [gaussian_counted_integer_exp_value, gaussian_integer_dyadic_exp_eq]
  · change (gaussianCountedIntegerExp p (0, y) 8 p).arithmetic.multiplications + 4 = _
    rw [he.2.2.2.1, he.2.1, he.2.2.1, hn, hs]
  · change (gaussianCountedIntegerExp p (0, y) 8 p).arithmetic.additions = _
    rw [he.2.2.2.2.1, he.2.1, he.2.2.1, hn, hs]
  · change (gaussianCountedIntegerExp p (0, y) 8 p).arithmetic.divisions + 3 = _
    rw [he.2.2.2.2.2]

/-- A two-level finite sum has exactly N-1 entries. -/
theorem gaussian_table_sum_const (k a : ℕ) :
    (∑ l : Fin k, ∑ _j : Fin (2 ^ l.val), a) = (2 ^ k - 1) * a := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_mul]
  have h := (gaussian_array_twiddles_storage 0 k).2
  simp only [gaussianTwiddleArrays, Vector.getElem_ofFn, Vector.size_toArray] at h
  norm_cast
  rw [h]

/-- G135: the stored runs, not a separately assumed oracle table, provide
the equal finite data and the exact shared-pi plus per-entry core ledger. -/
theorem gaussian_counted_direct_table_correct (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k ∧
    (gaussianCountedDirectTable b k).arithmetic.multiplications =
      14 * (b + 7) + 5 + (2 ^ k - 1) * (8 * (b + 78) + 31) ∧
    (gaussianCountedDirectTable b k).arithmetic.additions =
      2 * (b + 7) + 1 + (2 ^ k - 1) * (4 * (b + 78) + 10) ∧
    (gaussianCountedDirectTable b k).arithmetic.divisions = 5 * (2 ^ k - 1) := by
  have hv := fun r b l j => (gaussian_counted_phase_entry_correct r b l j).1
  have hm := fun r b l j => (gaussian_counted_phase_entry_correct r b l j).2.1
  have ha := fun r b l j => (gaussian_counted_phase_entry_correct r b l j).2.2.1
  have hd := fun r b l j => (gaussian_counted_phase_entry_correct r b l j).2.2.2
  have hp := gaussian_counted_pi_correct (b + 4)
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext l j
    simp [gaussianCountedDirectTable, gaussianDirectTwiddles, hp.1, hv]
  · simp [gaussianCountedDirectTable, hm, hp.2.1]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      gaussian_table_sum_const k (8 * (b + 78) + 31)
  · simp [gaussianCountedDirectTable, ha, hp.2.2.1]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      gaussian_table_sum_const k (4 * (b + 78) + 10)
  · simp [gaussianCountedDirectTable, hd, hp.2.2.2, Nat.mul_comm]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      gaussian_table_sum_const k 5

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
