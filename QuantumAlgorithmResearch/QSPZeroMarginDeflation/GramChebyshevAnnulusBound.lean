module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramChebyshevAnnulusRepresentation
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! Chebyshev extrapolation removes the coefficient-mass factor from the
radial real-part estimate of the actual original Gram function. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

private theorem centered_degree (d : ℕ) (q : Polynomial ℝ) (hq : q.degree ≤ d) :
    (C 2*q-C 1).degree ≤ (d:WithBot ℕ) := by
  apply (degree_sub_le _ _).trans
  apply max_le
  · apply (degree_mul_le _ _).trans
    simpa only [zero_add] using add_le_add (degree_C_le (a:=(2:ℝ))) hq
  · exact degree_C_le.trans (by exact_mod_cast (Nat.zero_le d))

theorem gram_chebyshev_laurent_bound (d : ℕ) (c : Fin (d+1) → ℂ)
    (hc : ∀ w : ℂ, ‖w‖=1 → 0 ≤ (complexLaurentEval c w).re ∧ (complexLaurentEval c w).re ≤ 1)
    (z : ℂ) (hz : ‖z‖=1) (t : ℝ) :
    (complexLaurentEval c ((Real.exp t:ℂ)*z)).re ≤ (1+Real.cosh ((d:ℝ)*t))/2 := by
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
  have he := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k:=0) (Real.one_le_cosh t) hd hQ
  simp only [Function.iterate_zero,id_eq,Chebyshev.T_real_cosh,Int.cast_natCast] at he
  change (C 2*q-C 1).eval (Real.cosh t) ≤ Real.cosh ((d:ℝ)*t) at he
  rw [eval_sub,eval_mul,eval_C,eval_C] at he
  change 2*(gramChebyshevPolynomial c z).eval (Real.cosh t)-1 ≤ _ at he
  rw [gram_chebyshev_cosh d c z hz] at he
  linarith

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

/-- G521: global radial control of the original Gram, without a local-radius hypothesis. -/
theorem gram_chebyshev_actual_bound (d : ℕ) (p : Fin (d+1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (ζ : ℂ) (hζ : ζ ≠ 0) :
    (gramCauchyLaurent (generalFloorInput p) ζ).re ≤
      (1+Real.cosh ((d:ℝ)*Real.log ‖ζ‖))/2 := by
  let c := fun i : Fin (d+1) => genTrace (gramOuter p) (i.val:ℤ)
  have hc : ∀ w : ℂ, ‖w‖=1 → 0 ≤ (complexLaurentEval c w).re ∧ (complexLaurentEval c w).re ≤ 1 := by
    intro w hw
    rw [actual_gram_laurent d p w (norm_ne_zero_iff.mp (by rw [hw]; norm_num)),actual_gram_circle _ w hw]
    have h := hP w hw
    exact ⟨sq_nonneg _,by nlinarith [norm_nonneg ((generalFloorInput p).eval w)]⟩
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  let z : ℂ := ζ/(‖ζ‖:ℂ)
  have hz : ‖z‖=1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg ζ)]
    exact div_self hn.ne'
  have he : (Real.exp (Real.log ‖ζ‖):ℂ)*z = ζ := by
    rw [Real.exp_log hn]
    exact mul_div_cancel₀ ζ (Complex.ofReal_ne_zero.mpr hn.ne')
  have h := gram_chebyshev_laurent_bound d c hc z hz (Real.log ‖ζ‖)
  rw [he,actual_gram_laurent d p ζ hζ] at h
  exact h

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
