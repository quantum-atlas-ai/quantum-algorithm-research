module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralLaurentAlgebra
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileLogAnalytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.AnnulusFourierDecay
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! The real radial cancellation holds for Hermitian pairs with arbitrary
complex coefficients. Absolute mass replaces nonnegative real mass.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The two reciprocal radial powers form an even hyperbolic cosine. -/
private theorem reciprocal_power_pair_cosh (t : ℝ) (ht : 0 < t) (k : ℕ) :
    t ^ k + (t⁻¹) ^ k = 2 * Real.cosh ((k : ℝ) * Real.log t) := by
  have he := Real.cosh_log (pow_pos ht k)
  rw [Real.log_pow, ← inv_pow] at he
  linarith

/-- A reciprocal annulus controls both signs of the logarithmic radius. -/
private theorem reciprocal_power_pair_bounds {m : ℕ} (r t : ℝ)
    (hr : 1 ≤ r) (ht : 0 < t) (htl : r⁻¹ ≤ t) (htu : t ≤ r)
    (k : ℕ) (hk : k ≤ m) :
    2 ≤ t ^ k + (t⁻¹) ^ k ∧
      t ^ k + (t⁻¹) ^ k ≤ 2 * Real.cosh ((m : ℝ) * Real.log r) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlr : 0 ≤ Real.log r := Real.log_nonneg hr
  have hll : -Real.log r ≤ Real.log t := by
    simpa only [Real.log_inv] using Real.log_le_log (inv_pos.mpr hr0) htl
  have hlu : Real.log t ≤ Real.log r := Real.log_le_log ht htu
  have hlog : |Real.log t| ≤ Real.log r := abs_le.mpr ⟨hll, hlu⟩
  have harg : |(k : ℝ) * Real.log t| ≤ |(m : ℝ) * Real.log r| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hlr)]
    calc
      (k : ℝ) * |Real.log t| ≤ (k : ℝ) * Real.log r :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
      _ ≤ (m : ℝ) * Real.log r :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hlr
  have hcosh := Real.cosh_le_cosh.mpr harg
  rw [reciprocal_power_pair_cosh t ht k]
  constructor
  · linarith [Real.one_le_cosh ((k : ℝ) * Real.log t)]
  · linarith

private theorem hermitian_pair_radial_re (a : ℂ) (t : ℝ) (u : ℂ)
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

/-- G35 radial part: real cancellation and norm control for any Hermitian data.
No nonnegative-coefficient or real-coefficient premise is imposed. -/
theorem hermitian_profile_second_order_annulus
    (m : ℕ) (a : Fin (m + 1) → ℂ) (κ r : ℝ) (hr : 1 < r)
    (hcircle : ∀ u : ℂ, ‖u‖ = 1 → κ ≤ (complexLaurentEval a u).re) :
    let M := hermitianProfileMass a
    ∀ z : ℂ, r⁻¹ ≤ ‖z‖ → ‖z‖ ≤ r →
      |(complexLaurentEval a z).re - (complexLaurentEval a (z / (‖z‖ : ℂ))).re| ≤
        M * (Real.cosh ((m : ℝ) * Real.log r) - 1) ∧
      κ - M * (Real.cosh ((m : ℝ) * Real.log r) - 1) ≤ (complexLaurentEval a z).re ∧
      ‖complexLaurentEval a z‖ ≤ M * Real.cosh ((m : ℝ) * Real.log r) := by
  classical
  dsimp only
  intro z hzl hzh
  let M := hermitianProfileMass a
  let C := Real.cosh ((m : ℝ) * Real.log r)
  let D := C - 1
  let t := ‖z‖
  let u := z / (‖z‖ : ℂ)
  let f (i : Fin (m + 1)) (w : ℂ) : ℂ :=
    if i.val = 0 then a i else a i * w ^ (i.val : ℤ) + star (a i) * w ^ (-(i.val : ℤ))
  let mass (i : Fin (m + 1)) : ℝ := if i.val = 0 then ‖a i‖ else 2 * ‖a i‖
  change |(complexLaurentEval a z).re - (complexLaurentEval a u).re| ≤ M * D ∧
    κ - M * D ≤ (complexLaurentEval a z).re ∧ ‖complexLaurentEval a z‖ ≤ M * C
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have ht : 0 < t := lt_of_lt_of_le (inv_pos.mpr hr0) hzl
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self ht.ne'
  have hzu : z = (t : ℂ) * u := by
    dsimp only [u, t]
    exact (mul_div_cancel₀ z htC).symm
  have hC : 1 ≤ C := Real.one_le_cosh _
  have hD : 0 ≤ D := sub_nonneg.mpr hC
  have hpair (k : ℕ) (hk : k ≤ m) :
      2 ≤ t ^ k + (t⁻¹) ^ k ∧ t ^ k + (t⁻¹) ^ k ≤ 2 * C :=
    reciprocal_power_pair_bounds r t hr.le ht hzl hzh k hk
  have hnormpower (k : ℕ) : ‖u ^ k‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hzre (i : Fin (m + 1)) :
      (a i * z ^ (i.val : ℤ) + star (a i) * z ^ (-(i.val : ℤ))).re =
        (t ^ i.val + (t⁻¹) ^ i.val) * (a i * u ^ i.val).re := by
    simp only [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    rw [hzu]
    exact hermitian_pair_radial_re (a i) t u hu i.val
  have hure (i : Fin (m + 1)) :
      (a i * u ^ (i.val : ℤ) + star (a i) * u ^ (-(i.val : ℤ))).re =
        2 * (a i * u ^ i.val).re := by
    have hh := hermitian_pair_radial_re (a i) 1 u hu i.val
    simpa only [Complex.ofReal_one, one_mul, one_pow, inv_one, one_add_one_eq_two,
      _root_.zpow_neg, zpow_natCast, ← inv_pow] using hh
  have habs (i : Fin (m + 1)) : |(a i * u ^ i.val).re| ≤ ‖a i‖ := by
    simpa only [norm_mul, hnormpower, mul_one] using Complex.abs_re_le_norm (a i * u ^ i.val)
  have hterm (i : Fin (m + 1)) : |(f i z).re - (f i u).re| ≤ mass i * D := by
    by_cases hi : i.val = 0
    · simp only [f, mass, hi, if_true, sub_self, abs_zero]
      exact mul_nonneg (norm_nonneg _) hD
    · simp only [f, mass, hi, if_false, hzre, hure]
      have hik : i.val ≤ m := by have := i.isLt; omega
      have hp := hpair i.val hik
      have hpositive : 0 ≤ t ^ i.val + (t⁻¹) ^ i.val - 2 := by linarith [hp.1]
      have hupper : t ^ i.val + (t⁻¹) ^ i.val - 2 ≤ 2 * D := by
        dsimp only [D]; linarith [hp.2]
      calc
        _ = |(t ^ i.val + (t⁻¹) ^ i.val - 2) * (a i * u ^ i.val).re| := by congr 1; ring
        _ = (t ^ i.val + (t⁻¹) ^ i.val - 2) * |(a i * u ^ i.val).re| := by
          rw [abs_mul, abs_of_nonneg hpositive]
        _ ≤ (2 * D) * ‖a i‖ := mul_le_mul hupper (habs i) (abs_nonneg _) (by positivity)
        _ = (2 * ‖a i‖) * D := by ring
  have hnormterm (i : Fin (m + 1)) : ‖f i z‖ ≤ mass i * C := by
    by_cases hi : i.val = 0
    · simp only [f, mass, hi, if_true]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hC (norm_nonneg (a i))
    · simp only [f, mass, hi, if_false]
      have hik : i.val ≤ m := by have := i.isLt; omega
      have hp := (hpair i.val hik).2
      have hznorm : ‖z ^ (i.val : ℤ)‖ = t ^ i.val := by simp [t]
      have hzinorm : ‖z ^ (-(i.val : ℤ))‖ = (t⁻¹) ^ i.val := by
        simp [zpow_neg, inv_pow, t]
      calc
        _ ≤ ‖a i * z ^ (i.val : ℤ)‖ + ‖star (a i) * z ^ (-(i.val : ℤ))‖ := norm_add_le _ _
        _ = ‖a i‖ * (t ^ i.val + (t⁻¹) ^ i.val) := by rw [norm_mul, norm_mul, norm_star, hznorm, hzinorm]; ring
        _ ≤ ‖a i‖ * (2 * C) := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
        _ = (2 * ‖a i‖) * C := by ring
  have heval (w : ℂ) : complexLaurentEval a w = ∑ i, f i w := complex_laurent_pair_eval a w
  have hmass : (∑ i, mass i) = M := rfl
  have hdiff : |(complexLaurentEval a z).re - (complexLaurentEval a u).re| ≤ M * D := by
    rw [heval z, heval u, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hterm i)).trans_eq
      (by rw [← Finset.sum_mul, hmass]))
  refine ⟨hdiff, ?_, ?_⟩
  · have hc := hcircle u hu
    have hd := (neg_le_of_abs_le hdiff)
    linarith
  · rw [heval z]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hnormterm i)).trans_eq
      (by rw [← Finset.sum_mul, hmass]))

/-- Finite complex Laurent profiles are analytic away from zero. -/
theorem complex_laurent_analyticAt {m : ℕ} (a : Fin (m + 1) → ℂ) {z : ℂ}
    (hz : z ≠ 0) : AnalyticAt ℂ (complexLaurentEval a) z := by
  classical
  unfold complexLaurentEval
  apply Finset.analyticAt_fun_sum
  intro j _
  exact analyticAt_const.mul ((analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) z).zpow hz)

/-- The derived even annulus controls the principal logarithm of the actual
complex profile, with absolute mass at most one. -/
theorem hermitian_profile_log_analytic
    (m : ℕ) (a : Fin (m + 1) → ℂ) (α r : ℝ)
    (hα : 0 < α) (hα1 : α ≤ 1) (hr : 1 < r)
    (hmass : hermitianProfileMass a ≤ 1)
    (hcircle : ∀ z : ℂ, ‖z‖ = 1 → α ≤ (complexLaurentEval a z).re)
    (hbudget : Real.cosh ((m : ℝ) * Real.log r) - 1 ≤ α / 2) :
    let S : Set ℂ := {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
    AnalyticOnNhd ℂ (fun z => Complex.log (complexLaurentEval a z)) S ∧
      (∀ z ∈ S, ‖Complex.log (complexLaurentEval a z)‖ ≤ Real.log (2 / α) + Real.pi / 2) := by
  dsimp only
  let S : Set ℂ := {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
  have ha : 0 < α / 2 := by linarith
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hC : 1 ≤ Real.cosh ((m : ℝ) * Real.log r) := Real.one_le_cosh _
  have hD : 0 ≤ Real.cosh ((m : ℝ) * Real.log r) - 1 := by linarith
  have hmassError : hermitianProfileMass a * (Real.cosh ((m : ℝ) * Real.log r) - 1) ≤ α / 2 :=
    (mul_le_mul_of_nonneg_right hmass hD).trans (by simpa only [one_mul] using hbudget)
  have hrad := hermitian_profile_second_order_annulus m a α r hr hcircle
  have hf : AnalyticOnNhd ℂ (complexLaurentEval a) S := by
    intro z hz
    exact complex_laurent_analyticAt a
      (norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr hr0) hz.1))
  have hre : ∀ z ∈ S, α / 2 ≤ (complexLaurentEval a z).re := by
    intro z hz
    have hb := (hrad z hz.1 hz.2).2.1
    linarith
  have hnorm : ∀ z ∈ S, ‖complexLaurentEval a z‖ ≤ (α / 2)⁻¹ := by
    intro z hz
    have hb := (hrad z hz.1 hz.2).2.2
    have hupper := mul_le_mul_of_nonneg_right hmass (by linarith : 0 ≤ Real.cosh ((m : ℝ) * Real.log r))
    have hthree : ‖complexLaurentEval a z‖ ≤ (3 : ℝ) / 2 := by nlinarith
    have hinv : (3 : ℝ) / 2 ≤ 2 / α := by
      apply (le_div_iff₀ hα).mpr
      nlinarith
    simpa only [inv_div] using hthree.trans hinv
  simpa only [inv_div] using principal_log_analyticOnNhd_of_re_and_norm
    (complexLaurentEval a) S (α / 2) ha hf hre hnorm

/-- Both frequency signs and actual reconstruction follow from the same
Hermitian even annulus; no tail is supplied by the caller. -/
theorem hermitian_profile_fourier_decay
    (m : ℕ) (a : Fin (m + 1) → ℂ) (α r : ℝ)
    (hα : 0 < α) (hα1 : α ≤ 1) (hr : 1 < r)
    (hmass : hermitianProfileMass a ≤ 1)
    (hcircle : ∀ z : ℂ, ‖z‖ = 1 → α ≤ (complexLaurentEval a z).re)
    (hbudget : Real.cosh ((m : ℝ) * Real.log r) - 1 ≤ α / 2) :
    let f : ℂ → ℂ := fun z => Complex.log (complexLaurentEval a z)
    let a : ℤ → ℂ := fourierCoeff (T := 2 * Real.pi)
      (fun θ : AddCircle (2 * Real.pi) => f (θ.toCircle : ℂ))
    (∀ k : ℤ, ‖a k‖ ≤ (Real.log (2 / α) + Real.pi / 2) / r ^ k.natAbs) ∧
    Summable (fun k : ℤ => ‖a k‖) ∧
    (∀ θ : AddCircle (2 * Real.pi),
      HasSum (fun k : ℤ => a k * fourier k θ) (f (θ.toCircle : ℂ))) := by
  have htwo : 1 ≤ 2 / α := (le_div_iff₀ hα).mpr (by linarith)
  have hB : 0 ≤ Real.log (2 / α) + Real.pi / 2 :=
    add_nonneg (Real.log_nonneg htwo) (div_nonneg Real.pi_pos.le (by norm_num))
  have hlog := hermitian_profile_log_analytic m a α r hα hα1 hr hmass hcircle hbudget
  exact Qatlib.Concepts.LaurentPolys.ProfileFftBound.AnnulusFourierDecay.annulus_fourier_decay (fun z => Complex.log (complexLaurentEval a z)) r
    (Real.log (2 / α) + Real.pi / 2) hr hB hlog.1 hlog.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
