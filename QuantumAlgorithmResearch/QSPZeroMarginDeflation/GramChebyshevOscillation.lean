module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramChebyshevAnnulusBound
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! The derivative form of the same Chebyshev extremal theorem yields the
sharp BASEPOINT-relative oscillation without a general Bernstein framework. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

private theorem cheb_increment (d : ℕ) (Q : Polynomial ℝ) (hQd : Q.degree ≤ d)
    (hQ : ∀ x ∈ Set.Icc (-1:ℝ) 1, |Q.eval x| ≤ 1) (x : ℝ) (hx : 1≤x) :
    Q.eval x-Q.eval 1 ≤ (Chebyshev.T ℝ (d:ℤ)).eval x-1 := by
  let T := Chebyshev.T ℝ (d:ℤ)
  let S := T-Q
  have hd : Differentiable ℝ (fun t => S.eval t) := fun t => (S.hasDerivAt t).differentiableAt
  have hm : MonotoneOn (fun t => S.eval t) (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) S.continuous.continuousOn hd.differentiableOn
    intro t ht
    have ht1 : 1≤t := interior_subset ht
    have hh := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k:=1) ht1 hQd hQ
    simp only [Function.iterate_one] at hh
    rw [(S.hasDerivAt t).deriv]
    change 0≤(T-Q).derivative.eval t
    rw [derivative_sub,eval_sub]
    exact sub_nonneg.mpr hh
  have h := hm (show (1:ℝ)∈Set.Ici (1:ℝ) from by simp) hx hx
  change (T-Q).eval 1 ≤ (T-Q).eval x at h
  rw [eval_sub,eval_sub,Chebyshev.T_eval_one] at h
  linarith

private theorem cheb_oscillation (d : ℕ) (Q : Polynomial ℝ) (hQd : Q.degree ≤ d)
    (hQ : ∀ x ∈ Set.Icc (-1:ℝ) 1, |Q.eval x| ≤ 1) (x : ℝ) (hx : 1≤x) :
    |Q.eval x-Q.eval 1| ≤ (Chebyshev.T ℝ (d:ℤ)).eval x-1 := by
  have hp := cheb_increment d Q hQd hQ x hx
  have hn := cheb_increment d (-Q) (by simpa only [degree_neg] using hQd)
    (fun y hy => by simpa only [eval_neg,abs_neg] using hQ y hy) x hx
  simp only [eval_neg] at hn
  exact abs_le.mpr ⟨by linarith,hp⟩

private theorem centered_degree (d : ℕ) (q : Polynomial ℝ) (hq : q.degree ≤ d) :
    (C 2*q-C 1).degree ≤ (d:WithBot ℕ) := by
  apply (degree_sub_le _ _).trans
  apply max_le
  · apply (degree_mul_le _ _).trans
    simpa only [zero_add] using add_le_add (degree_C_le (a:=(2:ℝ))) hq
  · exact degree_C_le.trans (by exact_mod_cast (Nat.zero_le d))

private theorem actual_gram_laurent (d : ℕ) (p : Fin (d+1) → ℂ) (ζ : ℂ) (hζ : ζ ≠ 0) :
    complexLaurentEval (fun i : Fin (d+1) => genTrace (gramOuter p) (i.val:ℤ)) ζ =
      gramCauchyLaurent (generalFloorInput p) ζ := by
  have h := gram_cauchy_annulus_profile_eq_actual d p 0 ζ hζ
  unfold gramCauchyAnnulusProfile generalFloorProfile at h
  rw [complex_laurent_div_real,complex_laurent_sub,complex_laurent_dc] at h
  simp only [Complex.ofReal_zero,add_zero] at h
  have hM : (generalFloorScale p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (general_floor_scale_two_le p)))
  have he := congrArg (fun v : ℂ => v*(generalFloorScale p:ℂ)) h
  rw [div_mul_cancel₀ _ hM,div_mul_cancel₀ _ hM] at he
  linear_combination -he

private theorem actual_gram_circle (P : Polynomial ℂ) (z : ℂ) (hz : ‖z‖=1) :
    (gramCauchyLaurent P z).re = ‖P.eval z‖^2 := by
  have hi : (star z)⁻¹ = z := by
    have h : z⁻¹ = star z := Complex.inv_eq_conj hz
    rw [← h,inv_inv]
  unfold gramCauchyLaurent
  rw [hi,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- G529: every real radial displacement, measured against the original circle point. -/
theorem gram_chebyshev_radial_oscillation (d : ℕ) (p : Fin (d+1) → ℂ)
    (hP : ∀ w : ℂ, ‖w‖=1 → ‖(generalFloorInput p).eval w‖ ≤ 1)
    (z : ℂ) (t : ℝ) (hz : ‖z‖=1) :
    |(gramCauchyLaurent (generalFloorInput p) ((Real.exp t:ℂ)*z)).re -
      ‖(generalFloorInput p).eval z‖^2| ≤ Real.sinh ((d:ℝ)*t/2)^2 := by
  let c := fun i : Fin (d+1) => genTrace (gramOuter p) (i.val:ℤ)
  have hc : ∀ w : ℂ, ‖w‖=1 → 0 ≤ (complexLaurentEval c w).re ∧ (complexLaurentEval c w).re ≤ 1 := by
    intro w hw
    rw [actual_gram_laurent d p w (norm_ne_zero_iff.mp (by rw [hw]; norm_num)),actual_gram_circle _ w hw]
    have h := hP w hw
    exact ⟨sq_nonneg _,by nlinarith [norm_nonneg ((generalFloorInput p).eval w)]⟩
  let q := gramChebyshevPolynomial c z
  let Q : Polynomial ℝ := C 2*q-C 1
  have hd : Q.degree ≤ d := centered_degree d q (gram_chebyshev_degree d c z)
  have hQ : ∀ x ∈ Set.Icc (-1:ℝ) 1, |Q.eval x| ≤ 1 := by
    intro x hx
    let θ := Real.arccos x
    have hθ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
    have hp := hc (Complex.exp ((θ:ℂ)*Complex.I)*z)
      (by rw [norm_mul,Complex.norm_exp_ofReal_mul_I,hz,one_mul])
    have hn := hc (Complex.exp ((-θ:ℂ)*Complex.I)*z)
      (by rw [← Complex.ofReal_neg,norm_mul,Complex.norm_exp_ofReal_mul_I,hz,one_mul])
    have he := gram_chebyshev_cos d c z hz θ
    rw [hθ] at he
    change |(C 2*q-C 1).eval x| ≤ 1
    rw [eval_sub,eval_mul,eval_C,eval_C]
    change |2*(gramChebyshevPolynomial c z).eval x-1| ≤ 1
    rw [he]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h := cheb_oscillation d Q hd hQ (Real.cosh t) (Real.one_le_cosh t)
  change |(C 2*q-C 1).eval (Real.cosh t)-(C 2*q-C 1).eval 1| ≤ _ at h
  simp only [eval_sub,eval_mul,eval_C,Chebyshev.T_real_cosh,Int.cast_natCast] at h
  have he : 2*q.eval (Real.cosh t)-1-(2*q.eval 1-1) = 2*(q.eval (Real.cosh t)-q.eval 1) := by ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have hzero : q.eval 1 = ‖(generalFloorInput p).eval z‖^2 := by
    have hh := gram_chebyshev_cosh d c z hz 0
    rw [Real.cosh_zero,Real.exp_zero,Complex.ofReal_one,one_mul,
      actual_gram_laurent d p z (norm_ne_zero_iff.mp (by rw [hz]; norm_num)),actual_gram_circle _ z hz] at hh
    exact hh
  have hn : (Real.exp t:ℂ)*z ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (norm_ne_zero_iff.mp (by rw [hz]; norm_num))
  have hrad : q.eval (Real.cosh t) = (gramCauchyLaurent (generalFloorInput p) ((Real.exp t:ℂ)*z)).re := by
    rw [gram_chebyshev_cosh d c z hz,actual_gram_laurent d p _ hn]
  rw [hzero,hrad] at h
  have hs : Real.cosh ((d:ℝ)*t)-1 = 2*Real.sinh ((d:ℝ)*t/2)^2 := by
    have heq : (d:ℝ)*t = 2*((d:ℝ)*t/2) := by ring
    rw [heq,Real.cosh_two_mul,Real.cosh_sq]
    ring
  rw [hs] at h
  linarith

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
