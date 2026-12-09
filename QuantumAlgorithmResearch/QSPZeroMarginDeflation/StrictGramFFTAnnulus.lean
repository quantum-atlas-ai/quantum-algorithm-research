module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramFFTModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyAnnulus
public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.AnnulusFourierDecay
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! The original eta=0 profile uses the promised strict margin only in bounds. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem input_degree {d : ℕ} (p : Fin (d + 1) → ℂ) :
    (generalFloorInput p).natDegree ≤ d := by
  simpa only [generalFloorInput, Nat.add_sub_cancel] using laurentCoefficientPolynomial_degree p

private theorem strict_radial (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ) (z : ℂ) (t : ℝ)
    (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : ∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1 - δ)
    (hz : ‖z‖ = 1) (ht : |t| ≤ gramCauchyAnnulusWidth d δ) :
    δ / 2 ≤ (1 - gramCauchyCoordinate (generalFloorInput p) z (t : ℂ)).re := by
  have hunit : ∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1 := by
    intro u hu
    exact (hP u hu).trans (by linarith)
  have hb := (gram_cauchy_annulus_radial_budget d p δ z t hd hδ hδ1 hunit hz ht).1
  have hn0 : ‖gramCauchyCoordinate (generalFloorInput p) z 0‖ ≤ (1 - δ) ^ 2 := by
    have he := gram_cauchy_real_pair (generalFloorInput p) z hz (0 : ℝ)
    simp only [Complex.ofReal_zero, Complex.exp_zero, neg_zero, mul_one] at he
    rw [he, norm_mul, norm_star]
    have h := hP z hz
    nlinarith only [h, norm_nonneg ((generalFloorInput p).eval z), hδ1]
  have hr0 := (Complex.re_le_norm (gramCauchyCoordinate (generalFloorInput p) z 0)).trans hn0
  have hu := le_abs_self ((gramCauchyCoordinate (generalFloorInput p) z (t : ℂ)).re -
    (gramCauchyCoordinate (generalFloorInput p) z 0).re)
  have hs := mul_le_mul_of_nonneg_left hδ1 hδ.le
  simp only [Complex.sub_re, Complex.one_re]
  nlinarith only [hb, hr0, hu, hs]

theorem strict_gram_circle_bounds (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) :
    0 < δ / generalFloorScale p ∧ δ / generalFloorScale p ≤ 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      δ / generalFloorScale p ≤ (complexLaurentEval (generalFloorProfile p 0) z).re ∧
      (complexLaurentEval (generalFloorProfile p 0) z).re ≤ 1) := by
  have hM2 := general_floor_scale_two_le p
  have hM : 0 < generalFloorScale p := by linarith
  refine ⟨div_pos hδ hM, (div_le_one hM).mpr (by linarith), ?_⟩
  intro z hz
  rw [general_floor_profile_circle p 0 z hz, Complex.ofReal_re]
  have hn := hP z hz
  have hn0 := norm_nonneg ((generalFloorInput p).eval z)
  have hs : ‖(generalFloorInput p).eval z‖ ^ 2 ≤ (1 - δ) ^ 2 := by nlinarith
  have hδsq := mul_le_mul_of_nonneg_left hδ1 hδ.le
  constructor
  · apply (div_le_div_iff_of_pos_right hM).mpr
    nlinarith only [hs, hδsq]
  · apply (div_le_one hM).mpr
    nlinarith only [sq_nonneg ‖(generalFloorInput p).eval z‖, hM2]


/-- R82/G475: full closed-annulus bounds for the original zero-floor profile. -/
theorem strict_gram_profile_bounds :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  ∀ ζ ∈ gramCauchyAnnulusDomain d δ,
    δ / (2 * generalFloorScale p) ≤ (gramCauchyAnnulusProfile p 0 ζ).re ∧
    ‖gramCauchyAnnulusProfile p 0 ζ‖ ≤ (δ / (2 * generalFloorScale p))⁻¹ := by
  intro d p δ hd hδ hδ1 hP ζ hζ
  let M := generalFloorScale p
  let ρ := gramCauchyAnnulusWidth d δ
  let r := gramCauchyAnnulusRadius d δ
  have hunit : ∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1 := by
    intro u hu
    exact (hP u hu).trans (by linarith)
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM0 : 0 < M := by linarith
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr := (gram_cauchy_annulus_radius_certificate d δ hd hδ hδ1).1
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
  have hraw := strict_radial d p δ z t hd hδ hδ1 hP hz ht
  rw [gram_cauchy_eq_actual, he] at hraw
  change δ / 2 ≤ ((1 : ℂ) - gramCauchyLaurent (generalFloorInput p) ζ).re at hraw
  have hH := gram_cauchy_annulus_norm_bound (generalFloorInput p) d r
    (input_degree p) hr.le hunit ζ hζ.1 hζ.2
  have heBound : r ^ d ≤ Real.exp 1 := by
    change (Real.exp ρ) ^ d ≤ Real.exp 1
    rw [← Real.exp_nat_mul]
    have heq : (d : ℝ) * ρ = Real.sqrt δ / 4 := by dsimp only [ρ, gramCauchyAnnulusWidth]; field_simp
    rw [heq]
    have hs := Real.sqrt_le_one.mpr hδ1
    exact Real.exp_le_exp.mpr (by linarith)
  have hH3 : ‖gramCauchyLaurent (generalFloorInput p) ζ‖ ≤ 3 :=
    (hH.trans heBound).trans Real.exp_one_lt_three.le
  have hrawNorm : ‖(1 : ℂ) - gramCauchyLaurent (generalFloorInput p) ζ‖ ≤ 4 := by
    have hh := norm_sub_le (1 : ℂ) (gramCauchyLaurent (generalFloorInput p) ζ)
    rw [norm_one] at hh
    linarith
  rw [gram_cauchy_annulus_profile_eq_actual d p 0 ζ hζ0]
  simp only [Complex.ofReal_zero, add_zero]
  constructor
  · have hre : (((1 : ℂ) - gramCauchyLaurent (generalFloorInput p) ζ) / (M : ℂ)).re =
        ((1 : ℂ) - gramCauchyLaurent (generalFloorInput p) ζ).re * M⁻¹ := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre]
    calc
      δ / (2 * M) = (δ / 2) * M⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hraw (inv_nonneg.mpr hM0.le)
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM0.le, inv_div]
    apply (div_le_div_of_nonneg_right hrawNorm hM0.le).trans
    apply (div_le_div_iff₀ hM0 hδ).mpr
    nlinarith


private theorem strict_log (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ)
    (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : ∀ u : ℂ, ‖u‖ = 1 → ‖(generalFloorInput p).eval u‖ ≤ 1 - δ) :
    AnalyticOnNhd ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p 0 ζ)) (gramCauchyAnnulusDomain d δ) ∧
    (∀ ζ ∈ gramCauchyAnnulusDomain d δ,
      ‖Complex.log (gramCauchyAnnulusProfile p 0 ζ)‖ ≤ strictGramFFTLogBound p δ) := by
  have hM : 0 < generalFloorScale p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have ha : 0 < δ / (2 * generalFloorScale p) := div_pos hδ (by positivity)
  have hr := (gram_cauchy_annulus_radius_certificate d δ hd hδ hδ1).1
  have hr0 : 0 < gramCauchyAnnulusRadius d δ := lt_trans zero_lt_one hr
  have hf : AnalyticOnNhd ℂ (gramCauchyAnnulusProfile p 0) (gramCauchyAnnulusDomain d δ) := by
    intro ζ hζ
    exact complex_laurent_analyticAt (generalFloorProfile p 0)
      (norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr hr0) hζ.1))
  have hb := strict_gram_profile_bounds d p δ hd hδ hδ1 hP
  have hh := principal_log_analyticOnNhd_of_re_and_norm (gramCauchyAnnulusProfile p 0)
    (gramCauchyAnnulusDomain d δ) (δ / (2 * generalFloorScale p)) ha hf
    (fun ζ hζ => (hb ζ hζ).1) (fun ζ hζ => (hb ζ hζ).2)
  have he : (δ / (2 * generalFloorScale p))⁻¹ = 2 / (δ / generalFloorScale p) := by field_simp
  simpa only [strictGramFFTLogBound, gramCauchyAnnulusLogBound, he] using hh


/-- R82/G476: actual zero-floor logarithm and same-function reconstruction. -/
theorem strict_gram_log_fourier_certificate :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  AnalyticOnNhd ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p 0 ζ))
    (gramCauchyAnnulusDomain d δ) ∧
  (∀ ζ ∈ gramCauchyAnnulusDomain d δ,
    ‖Complex.log (gramCauchyAnnulusProfile p 0 ζ)‖ ≤ strictGramFFTLogBound p δ) ∧
  (∀ n : ℤ, ‖strictGramFFTFourier p n‖ ≤
    strictGramFFTLogBound p δ / gramCauchyAnnulusRadius d δ ^ n.natAbs) ∧
  Summable (fun n : ℤ => ‖strictGramFFTFourier p n‖) ∧
  (∀ θ : AddCircle (2 * Real.pi),
    HasSum (fun n : ℤ => strictGramFFTFourier p n * fourier n θ)
      (Complex.log (gramCauchyAnnulusProfile p 0 (θ.toCircle : ℂ)))) := by
  intro d p δ hd hδ hδ1 hP
  have hα := strict_gram_circle_bounds d p δ hδ hδ1 hP
  have htwo : 1 ≤ 2 / (δ / generalFloorScale p) := (le_div_iff₀ hα.1).mpr (by linarith [hα.2.1])
  have hB : 0 ≤ strictGramFFTLogBound p δ :=
    add_nonneg (Real.log_nonneg htwo) (div_nonneg Real.pi_pos.le (by norm_num))
  have hr := (gram_cauchy_annulus_radius_certificate d δ hd hδ hδ1).1
  have hlog := strict_log d p δ hd hδ hδ1 hP
  have hf := Qatlib.Concepts.LaurentPolys.ProfileFftBound.AnnulusFourierDecay.annulus_fourier_decay (fun ζ => Complex.log (gramCauchyAnnulusProfile p 0 ζ))
    (gramCauchyAnnulusRadius d δ) (strictGramFFTLogBound p δ) hr hB hlog.1 hlog.2
  exact ⟨hlog.1, hlog.2, hf.1, hf.2.1, hf.2.2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
