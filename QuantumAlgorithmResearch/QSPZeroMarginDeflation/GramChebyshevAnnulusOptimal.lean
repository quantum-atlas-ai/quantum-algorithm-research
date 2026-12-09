module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramChebyshevAnnulusPositive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! The original finite saturated family reaches the exact boundary for every
positive floor. Larger uniform positive-real open annuli are impossible. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem boundary_power_sum (d : ℕ) (η : ℝ) (hd : 0<d) (hη : 0<η) :
    let r := Real.exp (gramChebyshevWidth d η)
    r^d+(r⁻¹)^d = 2+4*η := by
  dsimp only
  rw [← Real.exp_neg,← Real.exp_nat_mul,← Real.exp_nat_mul,
    show (d:ℝ)*(-gramChebyshevWidth d η) = -((d:ℝ)*gramChebyshevWidth d η) by ring]
  have h := gram_chebyshev_cosh_width d η hd hη.le
  rw [Real.cosh_eq] at h
  linarith

/-- G524: both exact boundary zeros belong to the original finite profile. -/
theorem gram_chebyshev_boundary_zeros (d : ℕ) (η : ℝ) (hd : 0<d) (hη : 0<η) :
    let r := Real.exp (gramChebyshevWidth d η)
    1<r ∧ Real.log r = gramChebyshevWidth d η ∧
    gramCauchyAnnulusProfile (gramSharpCoefficients d) η (r:ℂ) = 0 ∧
    gramCauchyAnnulusProfile (gramSharpCoefficients d) η ((r:ℂ)⁻¹) = 0 := by
  let r := Real.exp (gramChebyshevWidth d η)
  have hw := gram_chebyshev_width_pos d η hd hη
  have hr : 1<r := Real.one_lt_exp_iff.mpr hw
  have hr0 : 0<r := by linarith
  have hrc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hs : (r:ℂ)^d+((r:ℂ)⁻¹)^d = (2:ℂ)+4*(η:ℂ) := by
    rw [← Complex.ofReal_inv,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add]
    exact_mod_cast boundary_power_sum d η hd hη
  have hm : (r:ℂ)^d*((r:ℂ)⁻¹)^d = 1 := by
    rw [← mul_pow,mul_inv_cancel₀ hrc,one_pow]
  have hp : (1+(r:ℂ)^d)*(1+((r:ℂ)⁻¹)^d)/4 = 1+(η:ℂ) := by
    linear_combination hs/4+hm/4
  refine ⟨hr,Real.log_exp _,?_,?_⟩
  · rw [gram_sharp_profile_formula d η (r:ℂ) hrc,hp,sub_self,zero_div]
  · rw [gram_sharp_profile_formula d η ((r:ℂ)⁻¹) (inv_ne_zero hrc),inv_inv,
      mul_comm (1+((r:ℂ)⁻¹)^d) (1+(r:ℂ)^d),hp,sub_self,zero_div]

/-- G525: exact maximality concerns the specified uniform positive-real property,
not sampling lower bounds for arbitrary algorithms. -/
theorem gram_chebyshev_maximal_open (d : ℕ) (η ρ : ℝ) (hd : 0<d) (hη : 0<η) :
    ((∀ p : Fin (d+1) → ℂ,
      (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
      ∀ ζ : ℂ, ζ ≠ 0 → |Real.log ‖ζ‖| < ρ →
        0<(gramCauchyAnnulusProfile p η ζ).re) ↔ ρ ≤ gramChebyshevWidth d η) := by
  constructor
  · intro hall
    by_contra hρ
    have hlt : gramChebyshevWidth d η < ρ := lt_of_not_ge hρ
    let r := Real.exp (gramChebyshevWidth d η)
    have hz := gram_chebyshev_boundary_zeros d η hd hη
    have hr : 0<r := Real.exp_pos _
    have hrc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hlog : |Real.log ‖(r:ℂ)‖| < ρ := by
      rw [Complex.norm_real,Real.norm_of_nonneg hr.le,Real.log_exp,
        abs_of_pos (gram_chebyshev_width_pos d η hd hη)]
      exact hlt
    have hc := hall (gramSharpCoefficients d) (gram_sharp_family_certificate d).2.2.1 (r:ℂ) hrc hlog
    rw [hz.2.2.1,Complex.zero_re] at hc
    exact (lt_irrefl 0) hc
  · intro hρ p hP ζ hζ ht
    exact gram_chebyshev_open_positive d p η hd hη hP ζ ⟨hζ,ht.trans_le hρ⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
