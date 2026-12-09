import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramUniformGridModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramDyadicGridEndpoint
import Qatlib.Concepts.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! A single normalized half-log fixes the same exact complement for every
selected grid. No target factor is silently reselected with the accuracy. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

theorem strict_gram_uniform_grid_size : ∀ d u t : ℕ,
  let k := strictGramUniformGrid d u t
  1 ≤ k ∧ 2 * d < 2 ^ k ∧
  2 ^ k ≤ 1048576 * (d + 1) * (4 * (d + 1).size + u + t + 7) * 2 ^ ((u + 2) / 2) := by
  intro d u t
  have h := strict_gram_dyadic_grid_size d u (t+(d+1).size+2)
  have he : 3*(d+1).size+u+(t+(d+1).size+2)+5 = 4*(d+1).size+u+t+7 := by omega
  simpa only [strictGramUniformGrid, he] using h

private theorem same_half_log_polynomial (d : ℕ) (p : Fin (d+1) → ℂ) (R S : Polynomial ℂ)
    (hR : ∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (hermitianLogSeries (generalFloorProfile p 0) z) = R.eval z)
    (hS : ∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (hermitianLogSeries (generalFloorProfile p 0) z) = S.eval z) : S = R := by
  apply sub_eq_zero.mp
  apply polynomial_eq_zero_of_circle_norm_zero
  intro z hz
  have he : S.eval z = R.eval z := (hS z hz.le).symm.trans (hR z hz.le)
  simp only [eval_sub, he, sub_self, norm_zero]

/-- G485: Q is fixed before the accuracy exponent is introduced. -/
theorem strict_gram_uniform_grid_common_factor : ∀ (d u : ℕ) (p : Fin (d + 1) → ℂ), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - 1 / (2 : ℝ) ^ u) →
  ∃ Q : Polynomial ℂ, Q.natDegree ≤ d ∧
    0 < (Q.eval 0).re ∧ (Q.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1) ∧
    (∀ t : ℕ, (strictGramUniformOutput p u t).natDegree ≤ d ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(strictGramUniformOutput p u t).eval z - Q.eval z‖ ≤ 1 / (2 : ℝ) ^ (t + 2))) := by
  intro d u p hd hP
  let δ := 1 / (2 : ℝ)^(u+1)
  let δ0 := 1 / (2 : ℝ)^u
  let M := generalFloorScale p
  let c := generalFloorProfile p 0
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ0 : 0 < δ0 := by dsimp only [δ0]; positivity
  have hδle : δ ≤ δ0 := by
    apply one_div_le_one_div_of_le (by positivity : 0 < (2 : ℝ)^u)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ u)
  have hδ1 : δ ≤ 1 :=
    (div_le_one (by positivity : 0 < (2 : ℝ)^(u+1))).mpr (one_le_pow₀ (by norm_num))
  have hP1 : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 := by
    intro z hz
    exact (hP z hz).trans (sub_le_self 1 hδ0.le)
  have hstrict : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1-δ := by
    intro z hz
    exact (hP z hz).trans (sub_le_sub_left hδle 1)
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hsc : ((Real.sqrt M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  obtain ⟨R,hdegree,hRre,hRim,hRclosed,hRcircle,hRexp,_hdecay⟩ :=
    strict_gram_outer_certificate d p δ hd hδ hδ1 hstrict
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
  refine ⟨Q,hQdegree,hQre,hQim,hQclosed,hQcircle,?_⟩
  intro t
  let n := t+(d+1).size+2
  let ε := 1 / (2 : ℝ)^n
  let k := strictGramUniformGrid d u t
  let τ := ε/(2*M)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 :=
    (div_le_one (by positivity : 0 < (2 : ℝ)^n)).mpr (one_le_pow₀ (by norm_num))
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτhalf : τ ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*M)).mpr
    nlinarith only [hε1,hM2]
  have hg := strict_gram_uniform_grid_size d u t
  have hb : strictGramFFTErrorBound d M δ k ≤ τ :=
    (strict_gram_dyadic_grid_budget d u n p hd hP1).2
  obtain ⟨S,_hSd,_hSre,_hSim,_hSclosed,_hScircle,hSexp,_hcoeff,_hOut,hactual⟩ :=
    strict_gram_fft_accuracy_certificate d k p δ τ hd hδ hδ1 hstrict hg.1 hg.2.1 hτ.le hτhalf hb
  have hSR : S=R := same_half_log_polynomial d p R S hRexp hSexp
  rw [hSR] at hactual
  have hfit : d+1 ≤ 2^k := by
    have h : 2*d < 2^k := hg.2.1
    omega
  have hsqrt : Real.sqrt M ≤ M := by
    have hh := Real.sqrt_le_sqrt (show M ≤ M^2 by nlinarith only [hM2])
    simpa only [Real.sqrt_sq hM.le] using hh
  have hscale : 2*Real.sqrt M*τ ≤ ε := by
    calc
      _ ≤ 2*M*τ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hτ.le
      _ = ε := by dsimp only [τ]; field_simp
  have hDpow : ((d+1 : ℕ) : ℝ) ≤ (2 : ℝ)^(d+1).size := by
    exact_mod_cast (Nat.lt_size_self (d+1)).le
  have hagg : ((d+1 : ℕ) : ℝ)*ε ≤ 1/(2 : ℝ)^(t+2) := by
    calc
      _ ≤ (2 : ℝ)^(d+1).size * ε := mul_le_mul_of_nonneg_right hDpow hε.le
      _ = _ := by
        dsimp only [ε,n]
        rw [show t+(d+1).size+2=t+2+(d+1).size by omega,pow_add]
        field_simp
  refine ⟨(general_floor_run_cost d k p 0).2.2.2.2,?_⟩
  intro z hz
  change ‖(generalFloorOutput p 0 k).eval z - Q.eval z‖ ≤ _
  rw [general_floor_output_correct d k p 0 hfit, eval_mul, eval_C, hQeval, ← mul_sub,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  calc
    _ ≤ Real.sqrt M * (2 * (d+1 : ℕ) * τ) :=
      mul_le_mul_of_nonneg_left (hactual z hz).1 hs.le
    _ = ((d+1 : ℕ) : ℝ) * (2*Real.sqrt M*τ) := by ring
    _ ≤ ((d+1 : ℕ) : ℝ) * ε := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ ≤ _ := hagg

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
