module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyModel
public import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT

/-! Original-input Gram annulus, entire coordinate, exact Hermitian mirror
and actual Cauchy coefficients/reconstruction. No radius/log/FFT algorithm
or complexity improvement is certified by this module. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gram_cauchy_annulus_norm_bound (P : Polynomial ℂ) (d : ℕ) (r : ℝ)
    (hp : P.natDegree ≤ d) (hr : 1 ≤ r)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1)
    (z : ℂ) (hzl : r⁻¹ ≤ ‖z‖) (hzu : ‖z‖ ≤ r) :
    ‖P.eval z * star (P.eval ((star z)⁻¹))‖ ≤ r ^ d := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (inv_pos.mpr hr0) hzl
  have hi : ‖(star z)⁻¹‖ = ‖z‖⁻¹ := by simp
  have hir : ‖(star z)⁻¹‖ ≤ r := by
    rw [hi]
    have hh := one_div_le_one_div_of_le (inv_pos.mpr hr0) hzl
    simpa only [one_div, inv_inv] using hh
  rw [norm_mul, norm_star]
  by_cases hz1 : 1 ≤ ‖z‖
  · have hleft : ‖P.eval z‖ ≤ r ^ d :=
      (canonicalComplement_polynomial_exterior_bound P d 1 hp hP z hz1).trans
        (by simpa only [mul_one] using pow_le_pow_left₀ (norm_nonneg z) hzu d)
    have hright : ‖P.eval ((star z)⁻¹)‖ ≤ 1 :=
      canonicalComplement_polynomial_disk_bound P 1 hP ((star z)⁻¹)
        (by rw [hi]; exact inv_le_one_of_one_le₀ hz1)
    calc
      _ ≤ r ^ d * 1 := mul_le_mul hleft hright (norm_nonneg _) (by positivity)
      _ = r ^ d := mul_one _
  · have hleft : ‖P.eval z‖ ≤ 1 :=
      canonicalComplement_polynomial_disk_bound P 1 hP z (le_of_not_ge hz1)
    have hinv1 : 1 ≤ ‖(star z)⁻¹‖ := by
      rw [hi]
      exact (one_le_inv₀ hz0).mpr (le_of_not_ge hz1)
    have hright : ‖P.eval ((star z)⁻¹)‖ ≤ r ^ d :=
      (canonicalComplement_polynomial_exterior_bound P d 1 hp hP ((star z)⁻¹) hinv1).trans
        (by simpa only [mul_one] using pow_le_pow_left₀ (norm_nonneg _) hir d)
    calc
      _ ≤ 1 * r ^ d := mul_le_mul hleft hright (norm_nonneg _) (by norm_num)
      _ = r ^ d := one_mul _

-- Same Laurent product has exact reciprocal Hermitian symmetry, including zero.
theorem gram_cauchy_reciprocal_star (P : Polynomial ℂ) (z : ℂ) :
    P.eval ((star z)⁻¹) * star (P.eval ((star ((star z)⁻¹))⁻¹)) =
      star (P.eval z * star (P.eval ((star z)⁻¹))) := by
  have hi : (star ((star z)⁻¹))⁻¹ = z := by
    change ((starRingEnd ℂ) ((starRingEnd ℂ z)⁻¹))⁻¹ = z
    simp only [map_inv₀, starRingEnd_apply, star_star, inv_inv]
  rw [hi]
  simp only [star_mul, star_star]

theorem gram_cauchy_conjugate_coeff_eval (P : Polynomial ℂ) (u : ℂ) :
    (P.map (starRingEnd ℂ)).eval u = star (P.eval (star u)) := by
  simpa only [starRingEnd_apply, star_star] using
    Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (star u)

/-- The actual Gram product, not a supplied analytic surrogate. -/
theorem gram_cauchy_eq_actual (P : Polynomial ℂ) (z w : ℂ) :
    gramCauchyCoordinate P z w = P.eval (z * Complex.exp w) *
      star (P.eval ((star (z * Complex.exp w))⁻¹)) := by
  dsimp only [gramCauchyCoordinate]
  rw [gram_cauchy_conjugate_coeff_eval]
  congr 2
  apply congrArg (fun v : ℂ => P.eval v)
  change (starRingEnd ℂ) (z⁻¹ * Complex.exp (-w)) =
    ((starRingEnd ℂ) (z * Complex.exp w))⁻¹
  simp [map_mul, map_inv₀, Complex.exp_neg, mul_comm]

/-- Entire in the logarithmic coordinate; no root or gap assumption. -/
theorem gram_cauchy_entire (P : Polynomial ℂ) (z : ℂ) :
    AnalyticOnNhd ℂ (gramCauchyCoordinate P z) Set.univ := by
  have hf : Differentiable ℂ (gramCauchyCoordinate P z) := by
    unfold gramCauchyCoordinate
    fun_prop
  exact hf.differentiableOn.analyticOnNhd isOpen_univ
/-- On a unit phase the real logarithmic coordinate gives the exact radial pair. -/
theorem gram_cauchy_real_pair (P : Polynomial ℂ) (z : ℂ) (hz : ‖z‖ = 1) (t : ℝ) :
    gramCauchyCoordinate P z (t : ℂ) = P.eval (z * Complex.exp (t : ℂ)) *
      star (P.eval (z * Complex.exp (-(t : ℂ)))) := by
  rw [gram_cauchy_eq_actual]
  have hzInv : z⁻¹ = star z := by
    simpa only [Complex.star_def] using Complex.inv_eq_conj hz
  have he : star (Complex.exp (t : ℂ)) = Complex.exp (t : ℂ) := by
    rw [← Complex.ofReal_exp]
    change (starRingEnd ℂ) (Real.exp t : ℂ) = (Real.exp t : ℂ)
    exact Complex.conj_ofReal (Real.exp t)
  have ha : (star (z * Complex.exp (t : ℂ)))⁻¹ = z * Complex.exp (-(t : ℂ)) := by
    rw [star_mul, he, ← hzInv, Complex.exp_neg]
    simp
  rw [ha]

/-- Actual ± real-coordinate mirror, not a symmetry hypothesis on a surrogate. -/
theorem gram_cauchy_real_mirror (P : Polynomial ℂ) (z : ℂ) (hz : ‖z‖ = 1) (t : ℝ) :
    gramCauchyCoordinate P z (-(t : ℂ)) = star (gramCauchyCoordinate P z (t : ℂ)) := by
  have hminus := gram_cauchy_real_pair P z hz (-t)
  simp only [Complex.ofReal_neg, neg_neg] at hminus
  rw [hminus, gram_cauchy_real_pair P z hz t]
  simp only [star_mul, star_star]
/-- Only the real radial bias is even; no full-complex second-order claim. -/
theorem gram_cauchy_real_part_even (P : Polynomial ℂ) (z : ℂ) (hz : ‖z‖ = 1) (t : ℝ) :
    (gramCauchyCoordinate P z (-(t : ℂ))).re = (gramCauchyCoordinate P z (t : ℂ)).re := by
  rw [gram_cauchy_real_mirror P z hz t]
  rfl

theorem gram_cauchy_imaginary_part_odd (P : Polynomial ℂ) (z : ℂ) (hz : ‖z‖ = 1) (t : ℝ) :
    (gramCauchyCoordinate P z (-(t : ℂ))).im = -(gramCauchyCoordinate P z (t : ℂ)).im := by
  rw [gram_cauchy_real_mirror P z hz t]
  rfl

theorem gram_cauchy_disk_norm_bound (P : Polynomial ℂ) (d : ℕ) (z w : ℂ) (R : ℝ)
    (hp : P.natDegree ≤ d) (hP : ∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖ ≤ 1)
    (hz : ‖z‖ = 1) (hR : 0 ≤ R) (hw : ‖w‖ ≤ R) :
    ‖gramCauchyCoordinate P z w‖ ≤ (Real.exp R) ^ d := by
  have hre : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans hw
  have hn : ‖z * Complex.exp w‖ = Real.exp w.re := by
    rw [norm_mul, hz, Complex.norm_exp, one_mul]
  have hr : 1 ≤ Real.exp R := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hR
  have hlow : (Real.exp R)⁻¹ ≤ ‖z * Complex.exp w‖ := by
    rw [hn, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (abs_le.mp hre).1
  have hupp : ‖z * Complex.exp w‖ ≤ Real.exp R := by
    rw [hn]
    exact Real.exp_le_exp.mpr (abs_le.mp hre).2
  rw [gram_cauchy_eq_actual]
  exact gram_cauchy_annulus_norm_bound P d
    (Real.exp R) hp hr hP _ hlow hupp

/-- The radius 1/d complex disk has the fixed e bound, independent of coefficient mass. -/
theorem gram_cauchy_degree_disk_bound (P : Polynomial ℂ) (d : ℕ) (z w : ℂ)
    (hd : 0 < d) (hp : P.natDegree ≤ d)
    (hP : ∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖ ≤ 1) (hz : ‖z‖ = 1)
    (hw : ‖w‖ ≤ 1 / (d : ℝ)) : ‖gramCauchyCoordinate P z w‖ ≤ Real.exp 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := gram_cauchy_disk_norm_bound P d z w (1 / (d : ℝ)) hp hP hz (by positivity) hw
  have he : (Real.exp (1 / (d : ℝ))) ^ d = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  simpa only [he] using h
/-- Scalar coefficients of this actual entire function have the degree-only Cauchy bound. -/
theorem gram_cauchy_coefficient_bound (P : Polynomial ℂ) (d : ℕ) (z : ℂ) (n : ℕ)
    (hd : 0 < d) (hp : P.natDegree ≤ d)
    (hP : ∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖ ≤ 1) (hz : ‖z‖ = 1) :
    ‖cauchyPowerSeries (gramCauchyCoordinate P z) 0 (1 / (d : ℝ)) n (fun _ => (1 : ℂ))‖ ≤
      Real.exp 1 * (d : ℝ) ^ n := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [cauchyPowerSeries_apply]
  have hbound : ∀ u ∈ Metric.sphere (0 : ℂ) (1 / (d : ℝ)),
      ‖((1 : ℂ) / (u - 0)) ^ n • (u - 0)⁻¹ • gramCauchyCoordinate P z u‖ ≤
        (d : ℝ) ^ n * ((d : ℝ) * Real.exp 1) := by
    intro u hu
    have hnormu : ‖u‖ = 1 / (d : ℝ) := by simpa only [Metric.mem_sphere, dist_zero_right] using hu
    have hF := gram_cauchy_degree_disk_bound P d z u hd hp hP hz hnormu.le
    simp only [sub_zero, one_div, norm_smul, norm_pow, norm_inv, hnormu, inv_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF hdR.le) (pow_nonneg hdR.le n)
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (by positivity : 0 ≤ 1 / (d : ℝ)) hbound
  apply h.trans
  field_simp
  ring_nf
  exact le_rfl
/-- These Cauchy coefficients actually represent the same entire Gram function. -/
theorem gram_cauchy_actual_series (P : Polynomial ℂ) (d : ℕ) (z : ℂ) (hd : 0 < d) :
    HasFPowerSeriesOnBall (gramCauchyCoordinate P z)
      (cauchyPowerSeries (gramCauchyCoordinate P z) 0 (1 / (d : ℝ))) 0 ⊤ := by
  let R : NNReal := ⟨1 / (d : ℝ), by positivity⟩
  have hf : Differentiable ℂ (gramCauchyCoordinate P z) := by
    unfold gramCauchyCoordinate
    fun_prop
  exact hf.hasFPowerSeriesOnBall 0 (R := R) (by change 0 < (1 / (d : ℝ)); positivity)

/-- Scalar terms of the actual entire Cauchy series reconstruct its original function everywhere. -/
theorem gram_cauchy_hasSum (P : Polynomial ℂ) (d : ℕ) (z w : ℂ) (hd : 0 < d) :
    HasSum (fun n : ℕ => w ^ n * gramCauchyCoefficient P d z n) (gramCauchyCoordinate P z w) := by
  let p := gramCauchySeries P d z
  have hterm (n : ℕ) : p n (fun _ => w) = w ^ n * gramCauchyCoefficient P d z n := by
    dsimp only [p, gramCauchyCoefficient, gramCauchySeries]
    simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
      Fin.prod_const, one_pow, smul_eq_mul, one_mul]
  have hseries := gram_cauchy_actual_series P d z hd
  have hh := hseries.hasSum (y := w) (by simp)
  change HasSum (fun n : ℕ => p n (fun _ => w)) (gramCauchyCoordinate P z (0 + w)) at hh
  simpa only [hterm, zero_add] using hh

/-- R65/G387: complete original-input certificate. -/
theorem gram_cauchy_annulus_certificate :
  (∀ (P : Polynomial ℂ) (d : ℕ) (r : ℝ),
    P.natDegree ≤ d → 1 ≤ r →
    (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) →
    ∀ ζ : ℂ, r⁻¹ ≤ ‖ζ‖ → ‖ζ‖ ≤ r → ‖gramCauchyLaurent P ζ‖ ≤ r ^ d) ∧
  (∀ (P : Polynomial ℂ) (ζ : ℂ),
    gramCauchyLaurent P ((star ζ)⁻¹) = star (gramCauchyLaurent P ζ)) := by
  constructor
  · intro P d r hp hr hP ζ hζl hζu
    exact gram_cauchy_annulus_norm_bound P d r hp hr hP ζ hζl hζu
  · intro P ζ
    exact gram_cauchy_reciprocal_star P ζ


/-- R65/G388: complete original-input certificate. -/
theorem gram_cauchy_coordinate_certificate :
  ∀ (P : Polynomial ℂ) (z : ℂ),
  (∀ w : ℂ, gramCauchyCoordinate P z w = gramCauchyLaurent P (z * Complex.exp w)) ∧
  AnalyticOnNhd ℂ (gramCauchyCoordinate P z) Set.univ := by
  intro P z
  exact ⟨fun w => gram_cauchy_eq_actual P z w, gram_cauchy_entire P z⟩


/-- R65/G389: complete original-input certificate. -/
theorem gram_cauchy_real_mirror_certificate :
  ∀ (P : Polynomial ℂ) (z : ℂ), ‖z‖ = 1 → ∀ t : ℝ,
  gramCauchyCoordinate P z (t : ℂ) =
    P.eval (z * Complex.exp (t : ℂ)) * star (P.eval (z * Complex.exp (-(t : ℂ)))) ∧
  gramCauchyCoordinate P z (-(t : ℂ)) = star (gramCauchyCoordinate P z (t : ℂ)) ∧
  (gramCauchyCoordinate P z (-(t : ℂ))).re = (gramCauchyCoordinate P z (t : ℂ)).re ∧
  (gramCauchyCoordinate P z (-(t : ℂ))).im = -(gramCauchyCoordinate P z (t : ℂ)).im := by
  intro P z hz t
  exact ⟨gram_cauchy_real_pair P z hz t, gram_cauchy_real_mirror P z hz t,
    gram_cauchy_real_part_even P z hz t, gram_cauchy_imaginary_part_odd P z hz t⟩


/-- R65/G390: complete original-input certificate. -/
theorem gram_cauchy_degree_disk_certificate :
  ∀ (P : Polynomial ℂ) (d : ℕ) (z : ℂ),
  0 < d → P.natDegree ≤ d →
  (∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖ ≤ 1) → ‖z‖ = 1 →
  (∀ (R : ℝ) (w : ℂ), 0 ≤ R → ‖w‖ ≤ R →
    ‖gramCauchyCoordinate P z w‖ ≤ (Real.exp R) ^ d) ∧
  (∀ w : ℂ, ‖w‖ ≤ 1 / (d : ℝ) → ‖gramCauchyCoordinate P z w‖ ≤ Real.exp 1) := by
  intro P d z hd hp hP hz
  exact ⟨fun R w hR hw => gram_cauchy_disk_norm_bound P d z w R hp hP hz hR hw,
    fun w hw => gram_cauchy_degree_disk_bound P d z w hd hp hP hz hw⟩


/-- R65/G391: complete original-input certificate. -/
theorem gram_cauchy_coefficients_certificate :
  ∀ (P : Polynomial ℂ) (d : ℕ) (z : ℂ),
  0 < d → P.natDegree ≤ d →
  (∀ u : ℂ, ‖u‖ = 1 → ‖P.eval u‖ ≤ 1) → ‖z‖ = 1 →
  (∀ n : ℕ, ‖gramCauchyCoefficient P d z n‖ ≤ Real.exp 1 * (d : ℝ) ^ n) ∧
  HasFPowerSeriesOnBall (gramCauchyCoordinate P z) (gramCauchySeries P d z) 0 ⊤ ∧
  (∀ w : ℂ, HasSum (fun n : ℕ => w ^ n * gramCauchyCoefficient P d z n)
    (gramCauchyCoordinate P z w)) := by
  intro P d z hd hp hP hz
  exact ⟨fun n => gram_cauchy_coefficient_bound P d z n hd hp hP hz,
    gram_cauchy_actual_series P d z hd, fun w => gram_cauchy_hasSum P d z w hd⟩


end QuantumAlgorithmResearch.QSPZeroMarginDeflation
