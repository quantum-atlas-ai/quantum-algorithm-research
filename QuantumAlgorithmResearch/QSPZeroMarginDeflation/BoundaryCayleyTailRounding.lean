module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailExact
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailSqrt
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false

/-! Signed Euclidean division and the actual two-coefficient dyadic tail.
No root, exact tail, gap, or intermediate error certificate is an input to
this implementation's final certificate. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- Unreduced signed division is the existing rational downward round. -/
theorem boundary_cayley_tail_signed_floor_error (n : ℤ) (D b : ℕ) :
    |((((n*2^(2*b))/(D:ℤ) : ℤ) : ℝ)/(2:ℝ)^b) -
      (n:ℝ)*(2:ℝ)^b/(D:ℝ)| ≤ 1/(2:ℝ)^b := by
  have hi : n*(2:ℤ)^(2*b) = (2:ℤ)^b*(n*(2:ℤ)^b) := by
    rw [two_mul, pow_add]
    ring
  rw [hi, gaussian_unreduced_round_eq]
  have h := gaussian_rational_round_error b (((n*(2:ℤ)^b:ℤ):ℚ)/(D:ℚ))
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h

/-- Both signs are retained; no truncation-towards-zero semantics is used. -/
theorem boundary_cayley_tail_signed_pair_error (v l : ℤ) (D b : ℕ) :
    ‖gaussianScalarDecode b
      (v*(2:ℤ)^(2*b)/(D:ℤ), l*(2:ℤ)^(2*b)/(D:ℤ)) -
      (⟨(v:ℝ)*(2:ℝ)^b/(D:ℝ), (l:ℝ)*(2:ℝ)^b/(D:ℝ)⟩ : ℂ)‖ ≤
        2/(2:ℝ)^b := by
  calc
    _ ≤ |(gaussianScalarDecode b
        (v*(2:ℤ)^(2*b)/(D:ℤ), l*(2:ℤ)^(2*b)/(D:ℤ)) -
        (⟨(v:ℝ)*(2:ℝ)^b/(D:ℝ), (l:ℝ)*(2:ℝ)^b/(D:ℝ)⟩ : ℂ)).re| +
      |(gaussianScalarDecode b
        (v*(2:ℤ)^(2*b)/(D:ℤ), l*(2:ℤ)^(2*b)/(D:ℤ)) -
        (⟨(v:ℝ)*(2:ℝ)^b/(D:ℝ), (l:ℝ)*(2:ℝ)^b/(D:ℝ)⟩ : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1/(2:ℝ)^b + 1/(2:ℝ)^b := by
      exact add_le_add (boundary_cayley_tail_signed_floor_error v D b)
        (boundary_cayley_tail_signed_floor_error l D b)
    _ = _ := by ring

private theorem tail_affine_array_decode (b k : ℕ) (v l : ℤ) :
    boundaryCayleyTailArrayPolynomial ⟨b,#v[((k:ℤ),0),(v,l)]⟩ =
      C (((k:ℝ)/(2:ℝ)^b):ℂ) + C (gaussianScalarDecode b (v,l))*X := by
  apply Polynomial.funext
  intro z
  simp [boundaryCayleyTailArrayPolynomial, generalFloorInput,
    laurentCoefficientPolynomial_eval, gaussianDyadicDecode, gaussianArrayInput,
    Fin.sum_univ_succ, gaussianScalarDecode, Complex.mk_eq_add_mul_I]

/-- The finite affine polynomial is the literal decoding of its returned array. -/
theorem boundary_cayley_tail_array_decode (a : BoundaryCayleyTailPacket) (s : ℕ) :
    let r := boundaryCayleyTailBuild a s
    boundaryCayleyTailArrayPolynomial r.tail =
      C (boundaryCayleyTailAlphaValue r:ℂ) + C (boundaryCayleyTailBetaValue r)*X := by
  simpa only [boundaryCayleyTailBuild, boundaryCayleyTailAlphaValue, boundaryCayleyTailBetaValue,
    boundaryCayleySqrtValue, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_ofNat] using
    tail_affine_array_decode
      (boundaryCayleyTailBuild a s).alphaRoot.precision
      (boundaryCayleyTailBuild a s).alphaRoot.word
      (boundaryCayleyTailBuild a s).betaRealWord
      (boundaryCayleyTailBuild a s).betaImagWord

private theorem tail_inverse_scale_error (D U alpha ahat : ℝ) (beta : ℂ) (h : ℕ)
    (hD : 0 < D) (hU : 0 ≤ U) (ha : 0 < ahat)
    (halow : 1/(8*D) ≤ ahat) (hale : ahat ≤ alpha)
    (haerr : alpha-ahat ≤ U/(2:ℝ)^(h+3)) (hbeta : ‖beta‖ ≤ U) :
    ‖beta-((alpha/ahat:ℝ):ℂ)*beta‖ ≤ D*U^2/(2:ℝ)^h := by
  have hE : 0 < (2:ℝ)^h := by positivity
  have hdiff : 0 ≤ (alpha-ahat)/ahat := div_nonneg (sub_nonneg.mpr hale) ha.le
  have hratio : (alpha-ahat)/ahat ≤ D*U/(2:ℝ)^h := by
    apply (div_le_iff₀ ha).mpr
    calc
      alpha-ahat ≤ U/(2:ℝ)^(h+3) := haerr
      _ = (D*U/(2:ℝ)^h)*(1/(8*D)) := by
        rw [pow_add]
        norm_num
        field_simp [ne_of_gt hD, ne_of_gt hE]
      _ ≤ (D*U/(2:ℝ)^h)*ahat :=
        mul_le_mul_of_nonneg_left halow (by positivity)
  have habs : |1-alpha/ahat| = (alpha-ahat)/ahat := by
    have hi : 1-alpha/ahat = -((alpha-ahat)/ahat) := by field_simp; ring
    rw [hi, abs_neg, abs_of_nonneg hdiff]
  have he : beta-((alpha/ahat:ℝ):ℂ)*beta = ((1-alpha/ahat:ℝ):ℂ)*beta := by
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
  calc
    _ ≤ ((alpha-ahat)/ahat)*U := mul_le_mul_of_nonneg_left hbeta hdiff
    _ ≤ (D*U/(2:ℝ)^h)*U := mul_le_mul_of_nonneg_right hratio hU
    _ = _ := by ring

/-- The actual second sqrt grid is no coarser than the source target. -/
theorem boundary_cayley_tail_target_le_precision (a : BoundaryCayleyTailPacket) (s : ℕ) :
    boundaryCayleyTailTarget a s ≤ (boundaryCayleyTailBuild a s).alphaRoot.precision := by
  dsimp only [boundaryCayleyTailBuild, boundaryCayleySqrtRun]
  omega

private theorem tail_actual_beta_round_error (a : BoundaryCayleyTailPacket) (s : ℕ)
    (hD : 0 < a.denominator) (halpha : 0 < boundaryCayleyTailAlpha a)
    (hword : 0 < (boundaryCayleyTailBuild a s).alphaRoot.word) :
    let r := boundaryCayleyTailBuild a s
    ‖boundaryCayleyTailBetaValue r -
      (((boundaryCayleyTailAlpha a / boundaryCayleyTailAlphaValue r : ℝ) : ℂ) *
        boundaryCayleyTailBeta a)‖ ≤ 2/(2:ℝ)^r.alphaRoot.precision := by
  let r := boundaryCayleyTailBuild a s
  let b := r.alphaRoot.precision
  let D : ℕ := 16*a.denominator^2*r.alphaRoot.word
  let t : ℂ := ⟨(boundaryCayleyTailDiff a:ℝ)*(2:ℝ)^b/(D:ℝ),
    (a.linear:ℝ)*(2:ℝ)^b/(D:ℝ)⟩
  have hDr : 0 < (a.denominator:ℝ) := by exact_mod_cast hD
  have hwr : 0 < (r.alphaRoot.word:ℝ) := by exact_mod_cast hword
  have hre : r.betaRealWord = boundaryCayleyTailDiff a*(2:ℤ)^(2*b)/(D:ℤ) := rfl
  have him : r.betaImagWord = a.linear*(2:ℤ)^(2*b)/(D:ℤ) := rfl
  have ht : t = ((boundaryCayleyTailAlpha a / boundaryCayleyTailAlphaValue r : ℝ):ℂ) *
      boundaryCayleyTailBeta a := by
    apply Complex.ext <;>
      simp only [t, boundaryCayleyTailBeta, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero] <;>
      dsimp only [D, b, boundaryCayleyTailAlphaValue, boundaryCayleySqrtValue] <;>
      push_cast <;>
      field_simp [ne_of_gt hDr, ne_of_gt hwr, ne_of_gt halpha]
  have hf := boundary_cayley_tail_signed_pair_error (boundaryCayleyTailDiff a) a.linear D b
  change ‖gaussianScalarDecode b
    (boundaryCayleyTailDiff a*(2:ℤ)^(2*b)/(D:ℤ), a.linear*(2:ℤ)^(2*b)/(D:ℤ))-t‖ ≤ _ at hf
  rw [ht] at hf
  change ‖gaussianScalarDecode b (r.betaRealWord,r.betaImagWord)-_‖ ≤ _
  rw [hre, him]
  exact hf

private theorem tail_affine_uniform_budget (D U alpha ahat : ℝ) (beta bhat : ℂ)
    (h : ℕ) (hD : 1 ≤ D) (hU : 1 ≤ U) (hale : ahat ≤ alpha)
    (haerr : alpha-ahat ≤ U/(2:ℝ)^(h+3))
    (hbeta : ‖beta-bhat‖ ≤ 3*D*U^2/(2:ℝ)^h) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖((ahat:ℂ)+bhat*z)-((alpha:ℂ)+beta*z)‖ ≤ 4*D*U^2/(2:ℝ)^h := by
  have hE : 0 < (2:ℝ)^h := by positivity
  have hUle : U ≤ D*U^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg U), sq_nonneg (U-1)]
  have hpow : (2:ℝ)^h ≤ (2:ℝ)^(h+3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have haerr' : alpha-ahat ≤ D*U^2/(2:ℝ)^h := by
    calc
      alpha-ahat ≤ U/(2:ℝ)^(h+3) := haerr
      _ ≤ U/(2:ℝ)^h := div_le_div_of_nonneg_left (by linarith) hE hpow
      _ ≤ D*U^2/(2:ℝ)^h := div_le_div_of_nonneg_right hUle hE.le
  have habs : |ahat-alpha| ≤ D*U^2/(2:ℝ)^h := by
    rw [abs_of_nonpos (sub_nonpos.mpr hale)]
    simpa only [neg_sub] using haerr'
  have hrev : ‖bhat-beta‖ ≤ 3*D*U^2/(2:ℝ)^h := by
    rw [norm_sub_rev]
    exact hbeta
  calc
    _ = ‖(((ahat-alpha:ℝ):ℂ)+(bhat-beta)*z)‖ := by
      congr 1
      push_cast
      ring
    _ ≤ ‖((ahat-alpha:ℝ):ℂ)‖+‖(bhat-beta)*z‖ := norm_add_le _ _
    _ = |ahat-alpha|+‖bhat-beta‖*‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |ahat-alpha|+‖bhat-beta‖ :=
      add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg (bhat-beta)) hz)
    _ ≤ D*U^2/(2:ℝ)^h+3*D*U^2/(2:ℝ)^h := add_le_add habs hrev
    _ = _ := by ring

/-- Complete local tail G5: signed floors and the actual affine array, with
all error budgets derived from source validity and the two executed sqrt calls. -/
theorem boundary_cayley_tail_rounding_certificate :
    ∀ (a : BoundaryCayleyTailPacket) (s : ℕ), boundaryCayleyTailValid a →
      let r := boundaryCayleyTailBuild a s
      boundaryCayleyTailArrayPolynomial r.tail =
        C (boundaryCayleyTailAlphaValue r:ℂ)+C (boundaryCayleyTailBetaValue r)*X ∧
      ‖boundaryCayleyTailBeta a-boundaryCayleyTailBetaValue r‖ ≤
        3*(a.denominator:ℝ)*(boundaryCayleyTailSum a:ℝ)^2/
          (2:ℝ)^(boundaryCayleyTailTarget a s) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖(boundaryCayleyTailArrayPolynomial r.tail).eval z-
          (boundaryCayleyStrictTail a).eval z‖ ≤ boundaryCayleyTailError a s) := by
  intro a s hv
  let r := boundaryCayleyTailBuild a s
  let h := boundaryCayleyTailTarget a s
  let D : ℝ := a.denominator
  let U : ℝ := boundaryCayleyTailSum a
  let q : ℂ := ((boundaryCayleyTailAlpha a/boundaryCayleyTailAlphaValue r:ℝ):ℂ)*
    boundaryCayleyTailBeta a
  have hDr : 0 < D := by
    dsimp only [D]
    exact_mod_cast hv.1
  obtain ⟨hD1, hU1, _⟩ := boundary_cayley_tail_real_bounds a hv
  obtain ⟨halpha, _, haupper, hbetalt, _, _⟩ := boundary_cayley_tail_exact_certificate a hv
  obtain ⟨_, _, _, hword, _, hapos, halower, hale, haerr⟩ :=
    boundary_cayley_tail_sqrt_certificate a s hv
  have hbetaU : ‖boundaryCayleyTailBeta a‖ ≤ U := hbetalt.le.trans haupper
  have hInv : ‖boundaryCayleyTailBeta a-q‖ ≤ D*U^2/(2:ℝ)^h :=
    tail_inverse_scale_error D U (boundaryCayleyTailAlpha a) (boundaryCayleyTailAlphaValue r)
      (boundaryCayleyTailBeta a) h hDr (by change 0 ≤ (boundaryCayleyTailSum a:ℝ); linarith only [hU1])
      hapos halower hale haerr hbetaU
  have hE : 0 < (2:ℝ)^h := by positivity
  have hpow : (2:ℝ)^h ≤ (2:ℝ)^r.alphaRoot.precision :=
    pow_le_pow_right₀ (by norm_num) (boundary_cayley_tail_target_le_precision a s)
  have hround : ‖q-boundaryCayleyTailBetaValue r‖ ≤ 2/(2:ℝ)^h := by
    rw [norm_sub_rev]
    calc
      _ ≤ 2/(2:ℝ)^r.alphaRoot.precision := tail_actual_beta_round_error a s hv.1 halpha hword
      _ ≤ 2/(2:ℝ)^h := div_le_div_of_nonneg_left (by norm_num) hE hpow
  have hDU : 1 ≤ D*U^2 := by
    change 1 ≤ D at hD1
    change 1 ≤ U at hU1
    have hUU : 1 ≤ U^2 := by nlinarith only [hU1, sq_nonneg (U-1)]
    exact hD1.trans (le_mul_of_one_le_right (by linarith only [hD1]) hUU)
  have htwo : 2/(2:ℝ)^h ≤ 2*D*U^2/(2:ℝ)^h :=
    div_le_div_of_nonneg_right (by nlinarith only [hDU]) hE.le
  have hcoef : ‖boundaryCayleyTailBeta a-boundaryCayleyTailBetaValue r‖ ≤
      3*D*U^2/(2:ℝ)^h := by
    calc
      _ ≤ ‖boundaryCayleyTailBeta a-q‖+‖q-boundaryCayleyTailBetaValue r‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (boundaryCayleyTailBeta a-q) (q-boundaryCayleyTailBetaValue r)
      _ ≤ D*U^2/(2:ℝ)^h+2/(2:ℝ)^h := add_le_add hInv hround
      _ ≤ D*U^2/(2:ℝ)^h+2*D*U^2/(2:ℝ)^h := add_le_add le_rfl htwo
      _ = _ := by ring
  refine ⟨boundary_cayley_tail_array_decode a s, hcoef, ?_⟩
  intro z hz
  rw [boundary_cayley_tail_array_decode a s]
  have ht := tail_affine_uniform_budget D U (boundaryCayleyTailAlpha a)
    (boundaryCayleyTailAlphaValue r) (boundaryCayleyTailBeta a) (boundaryCayleyTailBetaValue r)
    h hD1 hU1 hale haerr hcoef z hz
  simpa [boundaryCayleyStrictTail, boundaryCayleyTailError] using ht

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
