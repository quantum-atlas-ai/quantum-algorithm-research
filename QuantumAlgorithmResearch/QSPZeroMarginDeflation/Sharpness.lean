module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.Model

@[expose] public section

open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! # Exact-completion sensitivity at the unit-ball boundary

The explicit rationally parametrised family has a canonical completion.  Its
input distance is attained at the saturated point of the limiting input, while
every exact completion has the same endpoint norm.  This concerns polynomial
completion, not canonical QSP phases or the unscaled FFT algorithm.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial

private theorem sharp_semicircle_identity (u : ℝ) :
    sharpA u ^ 2 + sharpT u ^ 2 = 1 := by
  have hd : 1 + u ^ 2 ≠ 0 := ne_of_gt (by positivity)
  dsimp only [sharpA, sharpT]
  field_simp [hd]
  ring

private theorem sharp_parameter_bounds (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
    0 < sharpA u ∧ sharpA u ≤ 1 ∧ 0 ≤ sharpT u ∧ sharpT u < 1 ∧
      0 ≤ sharpDelta u := by
  have hd : 0 < 1 + u ^ 2 := by positivity
  have hu2 : u ^ 2 < 1 := by nlinarith
  have ha : 0 < sharpA u := by
    exact div_pos (by nlinarith : 0 < 1 - u ^ 2) hd
  have ha1 : sharpA u ≤ 1 := by
    exact (div_le_iff₀ hd).2 (by nlinarith : 1 - u ^ 2 ≤ 1 * (1 + u ^ 2))
  have ht : 0 ≤ sharpT u := by
    exact div_nonneg (by positivity : 0 ≤ 2 * u) hd.le
  have ht1 : sharpT u < 1 := by
    apply (div_lt_iff₀ hd).2
    nlinarith [sq_pos_of_pos (sub_pos.mpr hu1)]
  have hδ : 0 ≤ sharpDelta u := by
    dsimp only [sharpDelta]
    linarith
  exact ⟨ha, ha1, ht, ht1, hδ⟩

private theorem sharp_factor_degree (u : ℝ) : (sharpFactor u).natDegree ≤ 1 := by
  dsimp only [sharpFactor]
  apply le_trans (natDegree_sub_le _ _)
  simp only [natDegree_C, max_le_iff, zero_le, true_and]
  exact natDegree_mul_le.trans (by simp)

private theorem sharp_circle_completion (u : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(sharpInput u).eval z‖ ^ 2 + ‖(sharpFactor u).eval z‖ ^ 2 = 1 := by
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hh := Complex.sq_norm z
    rw [hz] at hh
    simp only [Complex.normSq_apply, one_pow] at hh
    nlinarith
  have hat := sharp_semicircle_identity u
  simp only [sharpInput, sharpFactor, eval_mul, eval_C, eval_add, eval_one,
    eval_X, eval_sub, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, zero_mul, zero_add, add_zero]
  linear_combination
    ((sharpA u ^ 2 + (1 - sharpT u) ^ 2) / 4) * hz2 +
      ((1 + z.re) / 2) * hat

private theorem sharp_factor_open_disk (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1)
    (z : ℂ) (hz : ‖z‖ < 1) : (sharpFactor u).eval z ≠ 0 := by
  obtain ⟨_, _, ht, ht1, _⟩ := sharp_parameter_bounds u hu hu1
  have hα : 0 < (1 + sharpT u) / 2 := by linarith
  have hβ : 0 < (1 - sharpT u) / 2 := by linarith
  intro hzero
  have he : (((1 + sharpT u) / 2 : ℝ) : ℂ) =
      (((1 - sharpT u) / 2 : ℝ) : ℂ) * z := by
    apply sub_eq_zero.mp
    simpa only [sharpFactor, eval_sub, eval_C, eval_mul, eval_X] using hzero
  have hn : (1 + sharpT u) / 2 = (1 - sharpT u) / 2 * ‖z‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hα.le, abs_of_nonneg hβ.le] using congrArg norm he
  have hlt := mul_lt_mul_of_pos_left hz hβ
  nlinarith

private theorem sharp_boundary_canonical (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
    BoundaryCanonical (sharpInput u) (sharpFactor u) 1 := by
  obtain ⟨_, _, ht, _, _⟩ := sharp_parameter_bounds u hu hu1
  refine ⟨sharp_factor_degree u, sharp_circle_completion u, Or.inr ?_⟩
  refine ⟨?_, ?_, sharp_factor_open_disk u hu hu1⟩
  · simp only [sharpFactor, eval_sub, eval_C, eval_mul, eval_X, mul_zero,
      sub_zero, Complex.ofReal_re]
    linarith
  · simp only [sharpFactor, eval_sub, eval_C, eval_mul, eval_X, mul_zero,
      sub_zero, Complex.ofReal_im]

private theorem sharp_input_eval_one (u : ℝ) :
    (sharpInput u).eval 1 = (sharpA u : ℂ) := by
  simp only [sharpInput, eval_mul, eval_C, eval_add, eval_one, eval_X]
  push_cast
  ring

private theorem sharp_input_difference (u : ℝ) (z : ℂ) :
    (sharpInput u).eval z - (sharpInput 0).eval z =
      (((-sharpDelta u / 2 : ℝ) : ℂ)) * (1 + z) := by
  have ha0 : sharpA 0 = 1 := by norm_num [sharpA]
  simp only [sharpInput, eval_mul, eval_C, eval_add, eval_one, eval_X, ha0,
    sharpDelta]
  push_cast
  ring

private theorem sharp_input_uniform_distance (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(sharpInput u).eval z - (sharpInput 0).eval z‖ ≤ sharpDelta u := by
  obtain ⟨_, _, _, _, hδ⟩ := sharp_parameter_bounds u hu hu1
  have hc : ‖(((-sharpDelta u / 2 : ℝ) : ℂ))‖ = sharpDelta u / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hz2 : ‖(1 : ℂ) + z‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, hz]; norm_num
  calc
    ‖(sharpInput u).eval z - (sharpInput 0).eval z‖ =
        sharpDelta u / 2 * ‖(1 : ℂ) + z‖ := by
          rw [sharp_input_difference, norm_mul, hc]
    _ ≤ sharpDelta u / 2 * 2 := mul_le_mul_of_nonneg_left hz2 (by linarith)
    _ = sharpDelta u := by ring

private theorem sharp_input_endpoint_distance (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
    ‖(sharpInput u).eval 1 - (sharpInput 0).eval 1‖ = sharpDelta u := by
  obtain ⟨_, _, _, _, hδ⟩ := sharp_parameter_bounds u hu hu1
  have ha0 : sharpA 0 = 1 := by norm_num [sharpA]
  have he : (sharpInput u).eval 1 - (sharpInput 0).eval 1 =
      ((-sharpDelta u : ℝ) : ℂ) := by
    rw [sharp_input_eval_one, sharp_input_eval_one, ha0]
    dsimp only [sharpDelta]
    push_cast
    ring
  rw [he]
  simpa only [Complex.ofReal_neg, norm_neg] using Complex.norm_of_nonneg hδ

private theorem sharp_all_complements_endpoint (u : ℝ) (R S : Polynomial ℂ)
    (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(sharpInput u).eval z‖ ^ 2 + ‖R.eval z‖ ^ 2 = 1)
    (hS : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(sharpInput 0).eval z‖ ^ 2 + ‖S.eval z‖ ^ 2 = 1) :
    ‖R.eval 1 - S.eval 1‖ = sharpT u := by
  obtain ⟨ha, _, ht, _, _⟩ := sharp_parameter_bounds u hu hu1
  have hr := hR 1 (by simp)
  rw [sharp_input_eval_one, Complex.norm_of_nonneg ha.le] at hr
  have hs := hS 1 (by simp)
  have hzero : (sharpInput 0).eval 1 = 1 := by
    rw [sharp_input_eval_one]
    norm_num [sharpA]
  rw [hzero, norm_one, one_pow] at hs
  have hs2 : ‖S.eval 1‖ ^ 2 = 0 := by linarith
  have hs0 : S.eval 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hs2)
  have hrT : ‖R.eval 1‖ = sharpT u := by
    apply (sq_eq_sq₀ (norm_nonneg _) ht).1
    nlinarith [sharp_semicircle_identity u]
  rw [hs0, sub_zero, hrT]

private theorem sharp_no_uniform_lipschitz (L : ℝ) (hL : 0 ≤ L) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ L * sharpDelta u < sharpT u := by
  let u : ℝ := 1 / (2 * (L + 1))
  have hd : 0 < 2 * (L + 1) := by linarith
  have hu : 0 < u := by dsimp only [u]; exact div_pos zero_lt_one hd
  have hu1 : u < 1 := by
    dsimp only [u]
    apply (div_lt_iff₀ hd).2
    linarith
  have hprod : (2 * (L + 1)) * u = 1 := by
    dsimp only [u]
    field_simp
  have hLu : L * u < 1 := by nlinarith
  have hden : 0 < 1 + u ^ 2 := by positivity
  have hδ : sharpDelta u = 2 * u ^ 2 / (1 + u ^ 2) := by
    dsimp only [sharpDelta, sharpA]
    field_simp
    ring
  refine ⟨u, hu, hu1, ?_⟩
  rw [hδ, sharpT, ← mul_div_assoc]
  apply (div_lt_div_iff_of_pos_right hden).2
  nlinarith [mul_lt_mul_of_pos_right hLu hu]

/-- Every exact complement of the explicit input family has the same square-root
endpoint sensitivity, and hence no uniform Lipschitz completion bound holds at
this unit-ball boundary.  The main type is exactly the expanded frozen G3. -/
theorem exact_completion_sharpness :
    (∀ u : ℝ, 0 ≤ u → u < 1 → BoundaryCanonical (sharpInput u) (sharpFactor u) 1 ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(sharpInput u).eval z - (sharpInput 0).eval z‖ ≤ sharpDelta u) ∧
      ‖(sharpInput u).eval 1 - (sharpInput 0).eval 1‖ = sharpDelta u ∧
      sharpT u ^ 2 = sharpDelta u * (2 - sharpDelta u)) ∧
    (∀ (u : ℝ) (R S : Polynomial ℂ), 0 ≤ u → u < 1 →
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(sharpInput u).eval z‖ ^ 2 + ‖R.eval z‖ ^ 2 = 1) →
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(sharpInput 0).eval z‖ ^ 2 + ‖S.eval z‖ ^ 2 = 1) →
      ‖R.eval 1 - S.eval 1‖ = sharpT u) ∧
    (∀ L : ℝ, 0 ≤ L → ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      L * sharpDelta u < sharpT u) := by
  refine ⟨?_, sharp_all_complements_endpoint, sharp_no_uniform_lipschitz⟩
  intro u hu hu1
  refine ⟨sharp_boundary_canonical u hu hu1,
    sharp_input_uniform_distance u hu hu1,
    sharp_input_endpoint_distance u hu hu1, ?_⟩
  dsimp only [sharpDelta]
  nlinarith [sharp_semicircle_identity u]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
