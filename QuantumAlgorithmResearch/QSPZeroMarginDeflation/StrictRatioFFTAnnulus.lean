module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTFactor
public import Mathlib.Analysis.Analytic.Polynomial
public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.AnnulusFourierDecay
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Same actual reflected-factor ratio on the original sqrt-margin annulus. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators ComplexOrder
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem poly_radius_bound (P : Polynomial ℂ) (d : ℕ) (r : ℝ)
    (hp : P.natDegree ≤ d) (hr : 1 ≤ r)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) (ζ : ℂ) (hζ : ‖ζ‖ ≤ r) :
    ‖P.eval ζ‖ ≤ r ^ d := by
  by_cases hz : ‖ζ‖ ≤ 1
  · exact (canonicalComplement_polynomial_disk_bound P 1 hP ζ hz).trans (one_le_pow₀ hr)
  · exact (canonicalComplement_polynomial_exterior_bound P d 1 hp hP ζ (le_of_not_ge hz)).trans
      (by simpa only [mul_one] using pow_le_pow_left₀ (norm_nonneg ζ) hζ d)

private theorem degree_radius_cube (d : ℕ) (δ : ℝ) (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    gramCauchyAnnulusRadius d δ ^ d ≤ 3 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [gramCauchyAnnulusRadius, ← Real.exp_nat_mul]
  have he : (d : ℝ) * gramCauchyAnnulusWidth d δ = Real.sqrt δ / 4 := by
    unfold gramCauchyAnnulusWidth
    field_simp
  rw [he]
  exact (Real.exp_le_exp.mpr (by linarith [Real.sqrt_le_one.mpr hδ1])).trans Real.exp_one_lt_three.le

private theorem actual_ratio_bound (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ) (R : Polynomial ℂ)
    (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ)
    (hR : R.natDegree ≤ d)
    (hc : ∀ z : ℂ, ‖z‖ = 1 → gramCauchyAnnulusProfile p 0 z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ))
    (hspec : strictRatioOuterSpec p R) :
    let g := fun ζ : ℂ => (generalFloorInput p).eval ζ /
      (((Real.sqrt (generalFloorScale p) : ℝ) : ℂ) * (R.map (starRingEnd ℂ)).eval ζ⁻¹)
    AnalyticOnNhd ℂ g (gramCauchyAnnulusDomain d δ) ∧
      (∀ ζ ∈ gramCauchyAnnulusDomain d δ, ‖g ζ‖ ≤ 32 * generalFloorScale p / δ) := by
  dsimp only
  let M := generalFloorScale p
  let r := gramCauchyAnnulusRadius d δ
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hs1 : 1 ≤ Real.sqrt M := by
    have hh := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ M)
    simpa only [Real.sqrt_one] using hh
  have hr : 1 < r := (gram_cauchy_annulus_radius_certificate d δ hd hδ hδ1).1
  have hrd : r ^ d ≤ 3 := degree_radius_cube d δ hd hδ hδ1
  have hPunit : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 := by
    intro z hz
    exact (hP z hz).trans (by linarith)
  have hRunit : ∀ z : ℂ, ‖z‖ = 1 → ‖R.eval z‖ ≤ 1 := by
    intro z hz
    have hn : ‖gramCauchyAnnulusProfile p 0 z‖ ≤ 1 :=
      (hermitian_profile_circle_norm (generalFloorProfile p 0) z hz).trans
        (general_floor_profile_mass p 0 (by norm_num) (by norm_num))
    rw [hc z hz, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hn
    nlinarith [norm_nonneg (R.eval z)]
  have hpd : (generalFloorInput p).natDegree ≤ d := by
    simpa only [generalFloorInput, Nat.add_sub_cancel] using laurentCoefficientPolynomial_degree p
  have hp (ζ : ℂ) (hζ : ζ ∈ gramCauchyAnnulusDomain d δ) : ‖(generalFloorInput p).eval ζ‖ ≤ 3 :=
    (poly_radius_bound (generalFloorInput p) d r hpd hr.le hPunit ζ hζ.2).trans hrd
  have hrr (ζ : ℂ) (hζ : ζ ∈ gramCauchyAnnulusDomain d δ) : ‖R.eval ζ‖ ≤ 3 :=
    (poly_radius_bound R d r hR hr.le hRunit ζ hζ.2).trans hrd
  have hm (ζ : ℂ) (hζ : ζ ∈ gramCauchyAnnulusDomain d δ) :
      δ ≤ 6 * M * ‖(R.map (starRingEnd ℂ)).eval ζ⁻¹‖ := by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by linarith : 0 < r)) hζ.1)
    have he := (strict_ratio_factor_certificate d p δ R hd hδ hδ1 hP hspec).1 ζ hζ0
    have hlo := (strict_gram_profile_bounds d p δ hd hδ hδ1 hP ζ hζ).1
    have hn := (Complex.re_le_norm (gramCauchyAnnulusProfile p 0 ζ))
    rw [he, norm_mul] at hn
    rw [he] at hlo
    have hb := mul_le_mul_of_nonneg_right (hrr ζ hζ) (norm_nonneg ((R.map (starRingEnd ℂ)).eval ζ⁻¹))
    have hh := (div_le_iff₀ (by positivity : 0 < 2 * M)).mp (hlo.trans (hn.trans hb))
    nlinarith only [hh]
  have hnonzero (ζ : ℂ) (hζ : ζ ∈ gramCauchyAnnulusDomain d δ) :
      (R.map (starRingEnd ℂ)).eval ζ⁻¹ ≠ 0 := by
    intro he
    have hh := hm ζ hζ
    rw [he, norm_zero] at hh
    nlinarith
  constructor
  · intro ζ hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by linarith : 0 < r)) hζ.1)
    have h1 : AnalyticAt ℂ (fun w : ℂ => (generalFloorInput p).eval w) ζ := by
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, id_eq] using
        (analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) ζ).aeval_polynomial (generalFloorInput p)
    have h2 : AnalyticAt ℂ (fun w : ℂ => (R.map (starRingEnd ℂ)).eval w⁻¹) ζ := by
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, Pi.inv_apply, id_eq] using
        ((analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) ζ).inv hζ0).aeval_polynomial (R.map (starRingEnd ℂ))
    exact h1.div (analyticAt_const.mul h2) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (hnonzero ζ hζ))
  · intro ζ hζ
    have hz : 0 < ‖(R.map (starRingEnd ℂ)).eval ζ⁻¹‖ := norm_pos_iff.mpr (hnonzero ζ hζ)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg M)]
    apply (div_le_iff₀ (mul_pos hs hz)).mpr
    have hc0 : 0 ≤ 32 * M / δ := by positivity
    have hlow : 3 ≤ (32 * M / δ) * ‖(R.map (starRingEnd ℂ)).eval ζ⁻¹‖ := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hδ).mpr
      have hh := hm ζ hζ
      nlinarith only [hh, hδ.le]
    calc
      _ ≤ 3 := hp ζ hζ
      _ ≤ _ := hlow
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hs1, hz.le]) hc0
/-- R85/G488: analytic/norm/actual Fourier data are all the same ratio. -/
theorem strict_ratio_annulus_certificate :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ) (R : Polynomial ℂ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  strictRatioOuterSpec p R →
  AnalyticOnNhd ℂ (strictRatioFFTFunction p R) (gramCauchyAnnulusDomain d δ) ∧
  (∀ ζ ∈ gramCauchyAnnulusDomain d δ,
    ‖strictRatioFFTFunction p R ζ‖ ≤ strictRatioFFTNormBound p δ) ∧
  (∀ n : ℤ, ‖strictRatioFFTFourier p R n‖ ≤
    strictRatioFFTNormBound p δ / gramCauchyAnnulusRadius d δ ^ n.natAbs) ∧
  Summable (fun n : ℤ => ‖strictRatioFFTFourier p R n‖) ∧
  (∀ θ : AddCircle (2 * Real.pi),
    HasSum (fun n : ℤ => strictRatioFFTFourier p R n * fourier n θ)
      (strictRatioFFTFunction p R (θ.toCircle : ℂ))) := by
  intro d p δ R hd hδ hδ1 hP hspec
  have hb := actual_ratio_bound d p δ R hd hδ hδ1 hP hspec.1 hspec.2.2.2.2.1 hspec
  change AnalyticOnNhd ℂ (strictRatioFFTFunction p R) (gramCauchyAnnulusDomain d δ) ∧
    (∀ ζ ∈ gramCauchyAnnulusDomain d δ, ‖strictRatioFFTFunction p R ζ‖ ≤ strictRatioFFTNormBound p δ) at hb
  have hr := (gram_cauchy_annulus_radius_certificate d δ hd hδ hδ1).1
  have hM : 0 < generalFloorScale p := lt_of_lt_of_le
    (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have hC : 0 ≤ strictRatioFFTNormBound p δ := by unfold strictRatioFFTNormBound; positivity
  have hf := Qatlib.Concepts.LaurentPolys.ProfileFftBound.AnnulusFourierDecay.annulus_fourier_decay (strictRatioFFTFunction p R)
    (gramCauchyAnnulusRadius d δ) (strictRatioFFTNormBound p δ) hr hC hb.1 hb.2
  exact ⟨hb.1, hb.2, hf.1, hf.2.1, hf.2.2⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
