module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyAnnulusModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyEvenTail
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralProfileAnnulus
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileLogAnalytic
public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.AnnulusFourierDecay
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false

/-! Original finite-correlation floor on a degree-only reciprocal annulus.
The strong actual Gram tail supplies positivity; the Gram norm bound supplies
a separate reciprocal norm budget. All logarithms and Fourier coefficients
belong to that same old finite profile. No new FFT or grid is executed. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators ComplexOrder
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem input_degree {d : ℕ} (p : Fin (d + 1) → ℂ) :
    (generalFloorInput p).natDegree ≤ d := by
  simpa only [generalFloorInput, Nat.add_sub_cancel] using laurentCoefficientPolynomial_degree p

private theorem literal_map_star_eval {n : ℕ} (p : Fin n → ℂ) (ζ : ℂ) :
    ((laurentCoefficientPolynomial p).map (starRingEnd ℂ)).eval ζ =
      ∑ i : Fin n, star (p i) * ζ ^ i.val := by
  simp only [laurentCoefficientPolynomial, Polynomial.map_sum, Polynomial.map_monomial,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial, starRingEnd_apply]

private theorem literal_outer_product {n : ℕ} (p : Fin n → ℂ) (ζ : ℂ) (hζ : ζ ≠ 0) :
    matrixLaurent (gramOuter p) ζ = (laurentCoefficientPolynomial p).eval ζ *
      ((laurentCoefficientPolynomial p).map (starRingEnd ℂ)).eval ζ⁻¹ := by
  rw [matrixLaurent_eq_quadratic _ hζ, laurentCoefficientPolynomial_eval, literal_map_star_eval]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [gramOuter, Matrix.of_apply, _root_.zpow_neg, zpow_natCast, ← inv_pow]
  ring

/-- R68/G401: the actual Laurent/Gram bridge requires a nonzero argument. -/
theorem gram_cauchy_annulus_profile_eq_actual :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ) (ζ : ℂ), ζ ≠ 0 →
      gramCauchyAnnulusProfile p η ζ =
        ((1 + (η : ℂ)) - gramCauchyLaurent (generalFloorInput p) ζ) / (generalFloorScale p : ℂ) := by
  intro d p η ζ hζ
  unfold gramCauchyAnnulusProfile generalFloorProfile
  rw [complex_laurent_div_real, complex_laurent_sub, complex_laurent_dc,
    complexLaurentEval_genTrace _ (gramOuter_posSemidef p).isHermitian, literal_outer_product p ζ hζ]
  rw [gram_cauchy_conjugate_coeff_eval]
  have hi : star ζ⁻¹ = (star ζ)⁻¹ := by
    change (starRingEnd ℂ) ζ⁻¹ = ((starRingEnd ℂ) ζ)⁻¹
    exact map_inv₀ (starRingEnd ℂ) ζ
  rw [hi]
  rfl

/-- R68/G402: the actual strong even tail pays the original floor budget. -/
theorem gram_cauchy_annulus_radial_budget :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ) (z : ℂ) (t : ℝ),
      0 < d → 0 < η → η ≤ 1 →
      (∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1) → ‖z‖ = 1 →
      |t| ≤ gramCauchyAnnulusWidth d η →
      |(gramCauchyCoordinate (generalFloorInput p) z (t : ℂ)).re -
        (gramCauchyCoordinate (generalFloorInput p) z 0).re| ≤ η / 2 ∧
      η / 2 ≤ ((1 + (η : ℂ)) - gramCauchyCoordinate (generalFloorInput p) z (t : ℂ)).re := by
  intro d p η z t hd hη hη1 hP hz ht
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let x := (d : ℝ) * |t|
  have hx0 : 0 ≤ x := mul_nonneg hdR.le (abs_nonneg t)
  have hx4 : 4 * x ≤ Real.sqrt η := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * (d : ℝ))).mp ht
    dsimp only [x]
    nlinarith
  have hs := Real.sqrt_le_one.mpr hη1
  have hss := Real.sq_sqrt hη.le
  have hsmall : x < 1 := by linarith
  have hxsq : 16 * x ^ 2 ≤ η := by nlinarith [Real.sqrt_nonneg η]
  have hden : 0 < 1 - x ^ 2 := by nlinarith
  have hratio : Real.exp 1 * x ^ 2 / (1 - x ^ 2) ≤ η / 2 := by
    apply (div_le_iff₀ hden).mpr
    have he := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (sq_nonneg x)
    have hm := mul_le_mul_of_nonneg_right hη1 (sq_nonneg x)
    nlinarith
  have hb := gram_cauchy_real_even_tail_certificate (generalFloorInput p) d z t
    hd (input_degree p) hP hz hsmall
  have hbias : |(gramCauchyCoordinate (generalFloorInput p) z (t : ℂ)).re -
      (gramCauchyCoordinate (generalFloorInput p) z 0).re| ≤ η / 2 := hb.trans hratio
  have hn0 : ‖gramCauchyCoordinate (generalFloorInput p) z 0‖ ≤ 1 := by
    have he0 := gram_cauchy_real_pair (generalFloorInput p) z hz (0 : ℝ)
    simp only [Complex.ofReal_zero, Complex.exp_zero, neg_zero, mul_one] at he0
    rw [he0, norm_mul, norm_star]
    have hh := hP z hz
    nlinarith [norm_nonneg ((generalFloorInput p).eval z)]
  have hr0 := (Complex.re_le_norm (gramCauchyCoordinate (generalFloorInput p) z 0)).trans hn0
  have hu := le_abs_self ((gramCauchyCoordinate (generalFloorInput p) z (t : ℂ)).re -
    (gramCauchyCoordinate (generalFloorInput p) z 0).re)
  refine ⟨hbias, ?_⟩
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  linarith

/-- R68/G403: explicit contour/alias radius relations, without a mass parameter. -/
theorem gram_cauchy_annulus_radius_certificate :
    ∀ (d : ℕ) (η : ℝ), 0 < d → 0 < η → η ≤ 1 →
      1 < gramCauchyAnnulusRadius d η ∧ gramCauchyAnnulusRadius d η ≤ 2 ∧
      Real.log (gramCauchyAnnulusRadius d η) = gramCauchyAnnulusWidth d η ∧
      (gramCauchyAnnulusRadius d η - 1)⁻¹ ≤ 4 * (d : ℝ) / Real.sqrt η := by
  intro d η hd hη hη1
  let ρ := gramCauchyAnnulusWidth d η
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hρ : 0 < ρ := div_pos (Real.sqrt_pos.mpr hη) (by positivity)
  have hρquarter : ρ ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (d : ℝ))).mpr
    have hs := Real.sqrt_le_one.mpr hη1
    nlinarith
  have hr : 1 < gramCauchyAnnulusRadius d η := by
    simpa only [gramCauchyAnnulusRadius, Real.exp_zero] using Real.exp_lt_exp.mpr hρ
  have hr2 : gramCauchyAnnulusRadius d η ≤ 2 := by
    apply (Real.exp_bound_div_one_sub_of_interval hρ.le (by linarith)).trans
    apply (div_le_iff₀ (by linarith : 0 < 1 - ρ)).mpr
    linarith
  have hlower : ρ ≤ gramCauchyAnnulusRadius d η - 1 := by
    have hh := Real.add_one_le_exp ρ
    change ρ ≤ Real.exp ρ - 1
    linarith
  have hi := one_div_le_one_div_of_le hρ hlower
  refine ⟨hr, hr2, Real.log_exp _, ?_⟩
  simpa only [one_div, ρ, gramCauchyAnnulusWidth, inv_div] using hi

/-- R68/G404: closed-annulus positivity and norm control for the same actual profile. -/
theorem gram_cauchy_annulus_profile_bounds :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ),
      0 < d → 0 < η → η ≤ 1 →
      (∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1) →
      ∀ ζ ∈ gramCauchyAnnulusDomain d η,
        η / (2 * generalFloorScale p) ≤ (gramCauchyAnnulusProfile p η ζ).re ∧
        ‖gramCauchyAnnulusProfile p η ζ‖ ≤ (η / (2 * generalFloorScale p))⁻¹ := by
  intro d p η hd hη hη1 hP ζ hζ
  let M := generalFloorScale p
  let ρ := gramCauchyAnnulusWidth d η
  let r := gramCauchyAnnulusRadius d η
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM0 : 0 < M := by linarith
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr := (gram_cauchy_annulus_radius_certificate d η hd hη hη1).1
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hn : 0 < ‖ζ‖ := lt_of_lt_of_le (inv_pos.mpr hr0) hζ.1
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp hn
  let z : ℂ := ζ / (‖ζ‖ : ℂ)
  let t : ℝ := Real.log ‖ζ‖
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ζ)]
    exact div_self hn.ne'
  have htl : -ρ ≤ t := (Real.le_log_iff_exp_le hn).mpr
    (by simpa only [gramCauchyAnnulusRadius, Real.exp_neg] using hζ.1)
  have htu : t ≤ ρ := (Real.log_le_iff_le_exp hn).mpr hζ.2
  have ht : |t| ≤ ρ := abs_le.mpr ⟨htl, htu⟩
  have he : z * Complex.exp (t : ℂ) = ζ := by
    rw [← Complex.ofReal_exp]
    dsimp only [z, t]
    rw [Real.exp_log hn]
    exact div_mul_cancel₀ ζ (Complex.ofReal_ne_zero.mpr hn.ne')
  have hraw := (gram_cauchy_annulus_radial_budget d p η z t hd hη hη1 hP hz ht).2
  rw [gram_cauchy_eq_actual, he] at hraw
  change η / 2 ≤ ((1 + (η : ℂ)) - gramCauchyLaurent (generalFloorInput p) ζ).re at hraw
  have hH := gram_cauchy_annulus_norm_bound (generalFloorInput p) d r
    (input_degree p) hr.le hP ζ hζ.1 hζ.2
  have heBound : r ^ d ≤ Real.exp 1 := by
    change (Real.exp ρ) ^ d ≤ Real.exp 1
    rw [← Real.exp_nat_mul]
    have heq : (d : ℝ) * ρ = Real.sqrt η / 4 := by dsimp only [ρ, gramCauchyAnnulusWidth]; field_simp
    rw [heq]
    have hs := Real.sqrt_le_one.mpr hη1
    exact Real.exp_le_exp.mpr (by linarith)
  have hH3 : ‖gramCauchyLaurent (generalFloorInput p) ζ‖ ≤ 3 :=
    (hH.trans heBound).trans Real.exp_one_lt_three.le
  have hrawNorm : ‖(1 + (η : ℂ)) - gramCauchyLaurent (generalFloorInput p) ζ‖ ≤ 5 := by
    have hh := norm_sub_le (1 + (η : ℂ)) (gramCauchyLaurent (generalFloorInput p) ζ)
    have hc : ‖(1 + (η : ℂ))‖ = 1 + η := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [hc] at hh
    linarith
  rw [gram_cauchy_annulus_profile_eq_actual d p η ζ hζ0]
  constructor
  · have hre : (((1 + (η : ℂ)) - gramCauchyLaurent (generalFloorInput p) ζ) / (M : ℂ)).re =
        ((1 + (η : ℂ)) - gramCauchyLaurent (generalFloorInput p) ζ).re * M⁻¹ := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre]
    calc
      η / (2 * M) = (η / 2) * M⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hraw (inv_nonneg.mpr hM0.le)
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM0.le, inv_div]
    apply (div_le_div_of_nonneg_right hrawNorm hM0.le).trans
    apply (div_le_div_iff₀ hM0 hη).mpr
    nlinarith

/-- R68/G405: actual principal-log analyticity and the original log envelope. -/
theorem gram_cauchy_annulus_log_certificate :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ),
      0 < d → 0 < η → η ≤ 1 →
      (∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1) →
      AnalyticOnNhd ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p η ζ)) (gramCauchyAnnulusDomain d η) ∧
      (∀ ζ ∈ gramCauchyAnnulusDomain d η,
        ‖Complex.log (gramCauchyAnnulusProfile p η ζ)‖ ≤ gramCauchyAnnulusLogBound p η) := by
  intro d p η hd hη hη1 hP
  have hM : 0 < generalFloorScale p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have ha : 0 < η / (2 * generalFloorScale p) := div_pos hη (by positivity)
  have hr := (gram_cauchy_annulus_radius_certificate d η hd hη hη1).1
  have hr0 : 0 < gramCauchyAnnulusRadius d η := lt_trans zero_lt_one hr
  have hf : AnalyticOnNhd ℂ (gramCauchyAnnulusProfile p η) (gramCauchyAnnulusDomain d η) := by
    intro ζ hζ
    exact complex_laurent_analyticAt (generalFloorProfile p η)
      (norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr hr0) hζ.1))
  have hb := gram_cauchy_annulus_profile_bounds d p η hd hη hη1 hP
  have hh := principal_log_analyticOnNhd_of_re_and_norm (gramCauchyAnnulusProfile p η)
    (gramCauchyAnnulusDomain d η) (η / (2 * generalFloorScale p)) ha hf
    (fun ζ hζ => (hb ζ hζ).1) (fun ζ hζ => (hb ζ hζ).2)
  have he : (η / (2 * generalFloorScale p))⁻¹ = 2 / (η / generalFloorScale p) := by field_simp
  simpa only [gramCauchyAnnulusLogBound, he] using hh

/-- R68/G406: actual two-sided coefficients, absolute summability and same-function reconstruction. -/
theorem gram_cauchy_annulus_fourier_certificate :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (η : ℝ),
      0 < d → 0 < η → η ≤ 1 →
      (∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1) →
      (∀ n : ℤ, ‖gramCauchyAnnulusFourier p η n‖ ≤
        gramCauchyAnnulusLogBound p η / gramCauchyAnnulusRadius d η ^ n.natAbs) ∧
      Summable (fun n : ℤ => ‖gramCauchyAnnulusFourier p η n‖) ∧
      (∀ θ : AddCircle (2 * Real.pi),
        HasSum (fun n : ℤ => gramCauchyAnnulusFourier p η n * fourier n θ)
          (Complex.log (gramCauchyAnnulusProfile p η (θ.toCircle : ℂ)))) := by
  intro d p η hd hη hη1 hP
  have hα := general_floor_profile_bounds p η hη hη1 hP
  have htwo : 1 ≤ 2 / (η / generalFloorScale p) := (le_div_iff₀ hα.1).mpr (by linarith [hα.2.1])
  have hB : 0 ≤ gramCauchyAnnulusLogBound p η :=
    add_nonneg (Real.log_nonneg htwo) (div_nonneg Real.pi_pos.le (by norm_num))
  have hr := (gram_cauchy_annulus_radius_certificate d η hd hη hη1).1
  have hlog := gram_cauchy_annulus_log_certificate d p η hd hη hη1 hP
  exact Qatlib.Concepts.LaurentPolys.ProfileFftBound.AnnulusFourierDecay.annulus_fourier_decay (fun ζ => Complex.log (gramCauchyAnnulusProfile p η ζ))
    (gramCauchyAnnulusRadius d η) (gramCauchyAnnulusLogBound p η) hr hB hlog.1 hlog.2

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
