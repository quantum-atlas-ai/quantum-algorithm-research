module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramChebyshevAnnulusModel
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! Same finite Laurent function in angular-even and radial coordinates. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

theorem gram_chebyshev_degree (d : ℕ) (c : Fin (d+1) → ℂ) (z : ℂ) :
    (gramChebyshevPolynomial c z).degree ≤ d := by
  unfold gramChebyshevPolynomial
  apply (degree_sum_le _ _).trans
  apply Finset.sup_le
  intro i _
  split_ifs
  · exact degree_C_le.trans (by exact_mod_cast (Nat.zero_le d))
  · apply (degree_mul_le _ _).trans
    have hc : (C (2*(c i*z^i.val).re)).degree ≤ 0 := degree_C_le
    rw [Chebyshev.degree_T]
    have hn : (i.val:WithBot ℕ) ≤ d := by exact_mod_cast (show i.val ≤ d by omega)
    simpa only [Int.natAbs_natCast,zero_add] using add_le_add hc hn

private theorem phase_power (θ : ℝ) (n : ℕ) :
    (Complex.exp ((θ:ℂ)*Complex.I))^n = Complex.exp (((n:ℝ)*θ:ℝ)*Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem phase_re (a : ℂ) (θ : ℝ) :
    (a*Complex.exp ((θ:ℂ)*Complex.I)).re = a.re*Real.cos θ-a.im*Real.sin θ := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
    sub_zero,zero_add,add_zero]

private theorem phase_average (a : ℂ) (θ : ℝ) :
    (a*Complex.exp ((θ:ℂ)*Complex.I)).re +
      (a*Complex.exp ((-θ:ℂ)*Complex.I)).re = 2*a.re*Real.cos θ := by
  rw [← Complex.ofReal_neg,phase_re,phase_re,Real.cos_neg,Real.sin_neg]
  ring

private theorem pair_circle (a w : ℂ) (hw : ‖w‖=1) (n : ℕ) :
    (a*w^n+star a*(w⁻¹)^n).re = 2*(a*w^n).re := by
  have hi : w⁻¹ = star w := Complex.inv_eq_conj hw
  rw [hi,← star_pow,← star_mul,Complex.add_re]
  simp only [Complex.star_def,Complex.conj_re]
  ring

private theorem pair_angle_average (a z : ℂ) (hz : ‖z‖=1) (θ : ℝ) (n : ℕ) :
    (a*(Complex.exp ((θ:ℂ)*Complex.I)*z)^n+
      star a*((Complex.exp ((θ:ℂ)*Complex.I)*z)⁻¹)^n).re +
    (a*(Complex.exp ((-θ:ℂ)*Complex.I)*z)^n+
      star a*((Complex.exp ((-θ:ℂ)*Complex.I)*z)⁻¹)^n).re =
      4*(a*z^n).re*Real.cos ((n:ℝ)*θ) := by
  rw [← Complex.ofReal_neg]
  rw [pair_circle a _ (by rw [norm_mul,Complex.norm_exp_ofReal_mul_I,hz,one_mul]),
    pair_circle a _ (by rw [norm_mul,Complex.norm_exp_ofReal_mul_I,hz,one_mul]),
    mul_pow,mul_pow,phase_power,phase_power]
  have hp (w : ℂ) : a*(w*z^n) = (a*z^n)*w := by ring
  rw [hp,hp,show (n:ℝ)*(-θ) = -((n:ℝ)*θ) by ring]
  have h := phase_average (a*z^n) ((n:ℝ)*θ)
  rw [← Complex.ofReal_neg] at h
  linarith

theorem gram_chebyshev_cos (d : ℕ) (c : Fin (d+1) → ℂ) (z : ℂ) (hz : ‖z‖=1) (θ : ℝ) :
    (gramChebyshevPolynomial c z).eval (Real.cos θ) =
    ((complexLaurentEval c (Complex.exp ((θ:ℂ)*Complex.I)*z)).re +
      (complexLaurentEval c (Complex.exp ((-θ:ℂ)*Complex.I)*z)).re)/2 := by
  classical
  rw [gramChebyshevPolynomial,eval_finsetSum,complex_laurent_pair_eval,
    complex_laurent_pair_eval,Complex.re_sum,Complex.re_sum,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val=0
  · simp only [hi,if_true,eval_C]
    ring
  · simp only [hi,if_false,eval_mul,eval_C,Chebyshev.T_real_cos,
      zpow_natCast,zpow_neg,← inv_pow,Int.cast_natCast]
    have h := pair_angle_average (c i) z hz θ i.val
    linarith

private theorem cheb_pair_radial_re (a : ℂ) (t : ℝ) (u : ℂ)
    (hu : ‖u‖ = 1) (k : ℕ) :
    (a * ((t : ℂ) * u) ^ k + star a * (((t : ℂ) * u)⁻¹) ^ k).re =
      (t ^ k + (t⁻¹) ^ k) * (a * u ^ k).re := by
  have huinv : u⁻¹ = star u := by simpa only [Complex.star_def] using Complex.inv_eq_conj hu
  have hi : ((t : ℂ) * u)⁻¹ = ((t⁻¹ : ℝ) : ℂ) * u⁻¹ := by
    rw [mul_inv, ← Complex.ofReal_inv]
  have hp : a * ((t : ℂ) * u) ^ k = (t ^ k : ℂ) * (a * u ^ k) := by
    rw [mul_pow, ← Complex.ofReal_pow]
    ring
  have hn : star a * (((t : ℂ) * u)⁻¹) ^ k =
      ((t⁻¹) ^ k : ℂ) * star (a * u ^ k) := by
    rw [hi, mul_pow, ← Complex.ofReal_pow, huinv, star_mul, star_pow]
    ring
  rw [hp, hn]
  simp only [← Complex.ofReal_pow]
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  simp only [Complex.star_def, Complex.conj_re]
  ring

theorem gram_chebyshev_cosh (d : ℕ) (c : Fin (d+1) → ℂ) (z : ℂ) (hz : ‖z‖=1) (t : ℝ) :
    (gramChebyshevPolynomial c z).eval (Real.cosh t) =
      (complexLaurentEval c ((Real.exp t:ℂ)*z)).re := by
  classical
  rw [gramChebyshevPolynomial,eval_finsetSum,complex_laurent_pair_eval,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val=0
  · simp only [hi,if_true,eval_C]
  · simp only [hi,if_false,eval_mul,eval_C,Chebyshev.T_real_cosh,
      zpow_natCast,zpow_neg,← inv_pow,Int.cast_natCast]
    rw [cheb_pair_radial_re _ _ z hz,← Real.exp_nat_mul,← Real.exp_neg,← Real.exp_nat_mul]
    rw [show (i.val:ℝ)*(-t) = -((i.val:ℝ)*t) by ring,Real.cosh_eq]
    ring

/-- G520: both identities belong to the same original finite Laurent data. -/
theorem gram_chebyshev_representation (d : ℕ) (c : Fin (d+1) → ℂ) (z : ℂ) (hz : ‖z‖=1) :
    (gramChebyshevPolynomial c z).degree ≤ d ∧
    (∀ θ : ℝ, (gramChebyshevPolynomial c z).eval (Real.cos θ) =
      ((complexLaurentEval c (Complex.exp ((θ:ℂ)*Complex.I)*z)).re +
        (complexLaurentEval c (Complex.exp ((-θ:ℂ)*Complex.I)*z)).re)/2) ∧
    (∀ t : ℝ, (gramChebyshevPolynomial c z).eval (Real.cosh t) =
      (complexLaurentEval c ((Real.exp t:ℂ)*z)).re) :=
  ⟨gram_chebyshev_degree d c z,gram_chebyshev_cos d c z hz,gram_chebyshev_cosh d c z hz⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
