module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramStrictChebyshevBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! The original scaled saturated input reaches both exact zero-floor boundary
zeros, certifying maximal uniform positive-real half-width. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gram_strict_cheb_family_promise (d : ℕ) (δ : ℝ) (hδ1 : δ<1) :
    ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gramStrictChebyshevFamily d δ)).eval z‖ ≤ 1-δ := by
  intro z hz
  unfold gramStrictChebyshevFamily
  rw [gram_strict_cheb_scale_eval,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  exact (mul_le_mul_of_nonneg_left ((gram_sharp_family_certificate d).2.2.1 z hz)
    (by linarith)).trans_eq (mul_one _)

private theorem scaled_profile_zero (d : ℕ) (B E : ℝ) (hE : B^2*(1+E)=1)
    (ζ : ℂ) (hζ : ζ ≠ 0) (hz : gramCauchyAnnulusProfile (gramSharpCoefficients d) E ζ = 0) :
    gramCauchyAnnulusProfile (fun i => (B:ℂ)*gramSharpCoefficients d i) 0 ζ = 0 := by
  have hraw : gramCauchyLaurent (generalFloorInput (gramSharpCoefficients d)) ζ = 1+(E:ℂ) := by
    rw [gram_cauchy_annulus_profile_eq_actual d (gramSharpCoefficients d) E ζ hζ,
      (gram_sharp_family_certificate d).1] at hz
    have hh : 1+(E:ℂ)-gramCauchyLaurent (generalFloorInput (gramSharpCoefficients d)) ζ = 0 := by
      simpa only [div_eq_zero_iff,show ((3:ℝ):ℂ) ≠ 0 by norm_num,or_false] using hz
    linear_combination -hh
  have hm : ((B^2:ℝ):ℂ)*(1+(E:ℂ))=1 := by exact_mod_cast hE
  rw [gram_cauchy_annulus_profile_eq_actual d _ 0 ζ hζ,gram_strict_cheb_scale_gram,hraw,hm]
  simp

theorem gram_strict_cheb_zeros (d : ℕ) (δ : ℝ) (hd : 0<d) (hδ : 0<δ) (hδ1 : δ<1) :
    let r := Real.exp (gramStrictChebyshevWidth d δ)
    1<r ∧ gramCauchyAnnulusProfile (gramStrictChebyshevFamily d δ) 0 (r:ℂ) = 0 ∧
      gramCauchyAnnulusProfile (gramStrictChebyshevFamily d δ) 0 ((r:ℂ)⁻¹) = 0 := by
  let B := 1-δ
  let E := (B⁻¹)^2-1
  have hp := gram_strict_cheb_parameters d δ hδ hδ1
  have hw : gramStrictChebyshevWidth d δ = gramChebyshevWidth d E := hp.2.2.2.1
  have hz := gram_chebyshev_boundary_zeros d E hd hp.2.2.1
  dsimp only
  rw [hw]
  have hr : (Real.exp (gramChebyshevWidth d E):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  refine ⟨hz.1,?_,?_⟩
  · exact scaled_profile_zero d B E hp.2.2.2.2 _ hr hz.2.2.1
  · exact scaled_profile_zero d B E hp.2.2.2.2 _ (inv_ne_zero hr) hz.2.2.2

theorem gram_strict_cheb_maximal (d : ℕ) (δ ρ : ℝ) (hd : 0<d) (hδ : 0<δ) (hδ1 : δ<1) :
    ((∀ q : Fin (d+1) → ℂ,
      (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput q).eval z‖ ≤ 1-δ) →
      ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| < ρ →
        0<(gramCauchyAnnulusProfile q 0 ζ).re) ↔ ρ ≤ gramStrictChebyshevWidth d δ) := by
  constructor
  · intro hall
    by_contra hρ
    have hlt : gramStrictChebyshevWidth d δ < ρ := lt_of_not_ge hρ
    let r := Real.exp (gramStrictChebyshevWidth d δ)
    have hz := gram_strict_cheb_zeros d δ hd hδ hδ1
    have hr : 0<r := Real.exp_pos _
    have hw : 0<gramStrictChebyshevWidth d δ := Real.one_lt_exp_iff.mp hz.1
    have hlog : |Real.log ‖(r:ℂ)‖| < ρ := by
      rw [Complex.norm_real,Real.norm_of_nonneg hr.le,Real.log_exp,abs_of_pos hw]
      exact hlt
    have hc := hall (gramStrictChebyshevFamily d δ) (gram_strict_cheb_family_promise d δ hδ1)
      (r:ℂ) (Complex.ofReal_ne_zero.mpr hr.ne') hlog
    rw [hz.2.1,Complex.zero_re] at hc
    exact (lt_irrefl 0) hc
  · intro hρ q hq ζ hζ ht
    exact gram_strict_cheb_positive d q δ hd hδ hδ1 hq ζ ⟨hζ,ht.trans_le hρ⟩

/-- G527: actual input, actual two-sided zeros, and exact uniform maximality. -/
theorem gram_strict_cheb_optimal_certificate (d : ℕ) (δ : ℝ) (hd : 0<d) (hδ : 0<δ) (hδ1 : δ<1) :
    let p := gramStrictChebyshevFamily d δ
    let r := Real.exp (gramStrictChebyshevWidth d δ)
    (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-δ) ∧
    1<r ∧ gramCauchyAnnulusProfile p 0 (r:ℂ) = 0 ∧
    gramCauchyAnnulusProfile p 0 ((r:ℂ)⁻¹) = 0 ∧
    (∀ ρ : ℝ, ((∀ q : Fin (d+1) → ℂ,
      (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput q).eval z‖ ≤ 1-δ) →
      ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| < ρ →
        0<(gramCauchyAnnulusProfile q 0 ζ).re) ↔ ρ ≤ gramStrictChebyshevWidth d δ)) := by
  have hz := gram_strict_cheb_zeros d δ hd hδ hδ1
  exact ⟨gram_strict_cheb_family_promise d δ hδ1,hz.1,hz.2.1,hz.2.2,
    fun ρ => gram_strict_cheb_maximal d δ ρ hd hδ hδ1⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
