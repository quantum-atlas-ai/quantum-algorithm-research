module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramFFTAccuracy
public import Qatlib.Concepts.LaurentPolys.CircleComplement
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Original coefficients and zero floor are unchanged. Scale restoration maps
one normalized outer to the canonical complement of the ORIGINAL input. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

private theorem profile_coeff (d k : ℕ) (c : Fin (d + 1) → ℂ) (l : Fin (d + 1)) :
    (hermitianProfileFFTOutput c k).coeff l.val =
      hermitianProfileFFT c k (Fin.ofNat (2 ^ k) l.val) := by
  have hp : hermitianProfileFFTOutput c k = laurentCoefficientPolynomial
      (fun i : Fin (d + 1) => hermitianProfileFFT c k (Fin.ofNat (2 ^ k) i.val)) := by
    simp only [hermitianProfileFFTOutput, laurentCoefficientPolynomial, C_mul_X_pow_eq_monomial]
  rw [hp, laurentCoefficientPolynomial_coeff, dif_pos l.isLt]

private theorem original_coeff (d k : ℕ) (p : Fin (d + 1) → ℂ) (hfit : d + 1 ≤ 2 ^ k)
    (l : Fin (d + 1)) :
    (generalFloorOutput p 0 k).coeff l.val =
      ((Real.sqrt (generalFloorScale p) : ℝ) : ℂ) *
        hermitianProfileFFT (generalFloorProfile p 0) k (Fin.ofNat (2 ^ k) l.val) := by
  rw [general_floor_output_correct d k p 0 hfit, coeff_C_mul, profile_coeff]

/-- R82/G479: actual original output and canonical coefficients, no input rescaling. -/
theorem strict_gram_fft_original_certificate :
    ∀ (d k : ℕ) (p : Fin (d + 1) → ℂ) (δ τ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  1 ≤ k → 2 * d < 2 ^ k → 0 ≤ τ → τ ≤ 1 / 2 →
  strictGramFFTErrorBound d (generalFloorScale p) δ k ≤ τ →
  let M := generalFloorScale p
  let Δ := 2 * (d + 1 : ℕ) * τ
  ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧
    0 < (Q.eval 0).re ∧ (Q.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) ∧
    (generalFloorOutput p 0 k).natDegree ≤ d ∧
    (∀ l : Fin (d + 1), ‖(generalFloorOutput p 0 k).coeff l.val - Q.coeff l.val‖ ≤
      2 * Real.sqrt M * τ) ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (generalFloorInput p) (generalFloorOutput p 0 k) z ≤ M * Δ * (2 + Δ) ∧
      ‖(circleCompletion (generalFloorInput p) (generalFloorOutput p 0 k) z)ᴴ *
        circleCompletion (generalFloorInput p) (generalFloorOutput p 0 k) z - 1‖ ≤ M * Δ * (2 + Δ)) := by
  intro d k p δ τ hd hδ hδ1 hP hk hfit hτ hτhalf hthreshold
  classical
  let M := generalFloorScale p
  let Δ := 2 * (d + 1 : ℕ) * τ
  let c := generalFloorProfile p 0
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hsc : ((Real.sqrt M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hpadding : d + 1 ≤ 2 ^ k := by omega
  obtain ⟨R, hdegree, hRre, hRim, hRclosed, hRcircle, hRexp, hcoeff, _hOutDeg, hactual⟩ :=
    strict_gram_fft_accuracy_certificate d k p δ τ hd hδ hδ1 hP hk hfit hτ hτhalf hthreshold
  let Q : Polynomial ℂ := C ((Real.sqrt M : ℝ) : ℂ) * R
  have hQdegree : Q.natDegree ≤ d := by
    calc
      _ ≤ (C ((Real.sqrt M : ℝ) : ℂ)).natDegree + R.natDegree := natDegree_mul_le
      _ ≤ d := by simpa only [natDegree_C, zero_add] using hdegree
  have hQeval (z : ℂ) : Q.eval z = ((Real.sqrt M : ℝ) : ℂ) * R.eval z := by
    simp only [Q, eval_mul, eval_C]
  have hQre : 0 < (Q.eval 0).re := by
    rw [hQeval]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using mul_pos hs hRre
  have hQim : (Q.eval 0).im = 0 := by
    rw [hQeval]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hRim, mul_zero, zero_mul, add_zero]
  have hQclosed (z : ℂ) (hz : ‖z‖ ≤ 1) : Q.eval z ≠ 0 := by
    rw [hQeval]
    exact mul_ne_zero hsc (hRclosed z hz)
  have hQnorm (z : ℂ) : ‖Q.eval z‖ ^ 2 = M * ‖R.eval z‖ ^ 2 := by
    rw [hQeval, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg M), Real.sq_sqrt hM.le]
  have hQcircle (z : ℂ) (hz : ‖z‖ = 1) :
      ‖(generalFloorInput p).eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1 := by
    have he : (complexLaurentEval c z).re = ‖R.eval z‖ ^ 2 := by
      simpa only [gramCauchyAnnulusProfile, Complex.ofReal_re] using congrArg Complex.re (hRcircle z hz)
    rw [general_floor_profile_circle p 0 z hz, Complex.ofReal_re] at he
    have hh := (div_eq_iff hM.ne').mp he
    rw [hQnorm]
    nlinarith only [hh]
  have hQcoeff (l : Fin (d + 1)) :
      ‖(generalFloorOutput p 0 k).coeff l.val - Q.coeff l.val‖ ≤ 2 * Real.sqrt M * τ := by
    rw [original_coeff d k p hpadding l]
    change ‖((Real.sqrt M : ℝ) : ℂ) * hermitianProfileFFT c k (Fin.ofNat (2 ^ k) l.val) -
      (C ((Real.sqrt M : ℝ) : ℂ) * R).coeff l.val‖ ≤ _
    rw [coeff_C_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg M)]
    calc
      _ ≤ Real.sqrt M * (2 * τ) := mul_le_mul_of_nonneg_left (hcoeff l) (Real.sqrt_nonneg M)
      _ = _ := by ring
  have hout := general_floor_output_correct d k p 0 hpadding
  have hqnorm (z : ℂ) : ‖(generalFloorOutput p 0 k).eval z‖ ^ 2 =
      M * ‖(hermitianProfileFFTOutput c k).eval z‖ ^ 2 := by
    rw [hout, eval_mul, eval_C, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hM.le]
  refine ⟨Q, hQdegree, hQre, hQim, hQclosed, hQcircle,
    (general_floor_run_cost d k p 0).2.2.2.2, hQcoeff, ?_⟩
  intro z hz
  have hprofile : M * (complexLaurentEval c z).re = 1 - ‖(generalFloorInput p).eval z‖ ^ 2 := by
    rw [general_floor_profile_circle p 0 z hz, Complex.ofReal_re]
    simpa only [add_zero] using (mul_div_cancel₀ (1 + 0 - ‖(generalFloorInput p).eval z‖ ^ 2) hM.ne')
  have he := (hactual z hz).2
  change |‖(hermitianProfileFFTOutput c k).eval z‖ ^ 2 - (complexLaurentEval c z).re| ≤ Δ * (2 + Δ) at he
  have hid : circleResidual (generalFloorInput p) (generalFloorOutput p 0 k) z =
      |M * (‖(hermitianProfileFFTOutput c k).eval z‖ ^ 2 - (complexLaurentEval c z).re)| := by
    unfold circleResidual
    rw [hqnorm]
    congr 1
    nlinarith only [hprofile]
  have hb : circleResidual (generalFloorInput p) (generalFloorOutput p 0 k) z ≤ M * Δ * (2 + Δ) := by
    rw [hid, abs_mul, abs_of_nonneg hM.le]
    exact (mul_le_mul_of_nonneg_left he hM.le).trans_eq (by ring)
  exact ⟨hb, (circleCompletion_unitarity_defect_eq_residual _ _ _).trans_le hb⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
