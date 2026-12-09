import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChartCoordinates
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# Contraction of the calibrated forward row chart

The map `step` uses the calibrated forward action. Its inverse occurs only in
`fixed`, which identifies the mathematical target of the iteration.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def step (ell : E →L[ℂ] ℂ) (h : E)
    (R : E ≃ₗᵢ[ℂ] E) (x : E) : E := x + h - chart ell (R x)

noncomputable def fixed (ell : E →L[ℂ] ℂ) (h : E)
    (R : E ≃ₗᵢ[ℂ] E) : E := chart ell (R.symm h)

private theorem coord_bound (ell : E →L[ℂ] ℂ) (hell : ‖ell‖ ≤ 1) (z : E) :
    ‖ell z‖ ≤ ‖z‖ := by
  calc
    ‖ell z‖ ≤ ‖ell‖ * ‖z‖ := ell.le_opNorm z
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hell (norm_nonneg _)
    _ = ‖z‖ := one_mul _

private theorem inv_bound (a : ℂ) (ha : 3/4 ≤ ‖a‖) : ‖a⁻¹‖ ≤ 4/3 := by
  rw [norm_inv]
  have hp : (0 : ℝ) < 3/4 := by norm_num
  have := (inv_le_inv₀ (lt_of_lt_of_le hp ha) hp).2 ha
  norm_num at this ⊢
  exact this

private theorem inv_one_bound (a : ℂ) (ha : 3/4 ≤ ‖a‖) :
    ‖a⁻¹ - 1‖ ≤ (4/3) * ‖a - 1‖ := by
  have hne : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hid : a⁻¹ - 1 = -(a⁻¹ * (a - 1)) := by field_simp; ring
  rw [hid, norm_neg, norm_mul]
  exact mul_le_mul_of_nonneg_right (inv_bound a ha) (norm_nonneg _)

private theorem inv_difference_bound (a b : ℂ)
    (ha : 3/4 ≤ ‖a‖) (hb : 3/4 ≤ ‖b‖) :
    ‖a⁻¹ - b⁻¹‖ ≤ (16/9) * ‖a - b‖ := by
  have hane : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hbne : b ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [inv_sub_inv hane hbne, div_eq_mul_inv, mul_inv, norm_mul, norm_mul,
    norm_sub_rev]
  calc
    ‖a - b‖ * (‖a⁻¹‖ * ‖b⁻¹‖) ≤ ‖a - b‖ * ((4/3) * (4/3)) := by
      gcongr
      · exact inv_bound a ha
      · exact inv_bound b hb
    _ = (16/9) * ‖a - b‖ := by ring

theorem step_contraction (ell : E →L[ℂ] ℂ) (h : E)
    (R : E ≃ₗᵢ[ℂ] E) (gamma : ℝ) (x y : E)
    (hell : ‖ell‖ ≤ 1) (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1/128)
    (hR : ∀ z : E, ‖R z-z‖ ≤ gamma*‖z‖)
    (hx : ell x = 1) (hy : ell y = 1)
    (hnx : ‖x‖ ≤ 5/4) (hny : ‖y‖ ≤ 5/4) :
    ‖step ell h R x-step ell h R y‖ ≤ 8*gamma*‖x-y‖ := by
  let d : ℂ := ell (R x)
  let e : ℂ := ell (R y)
  have hd : 3/4 ≤ ‖d‖ := chart_denominator ell x (R x) gamma hell hx hnx hg0 hg1 (hR x)
  have he : 3/4 ≤ ‖e‖ := chart_denominator ell y (R y) gamma hell hy hny hg0 hg1 (hR y)
  have hd1 : ‖d - 1‖ ≤ gamma * (5/4) := by
    calc
      ‖d - 1‖ = ‖ell (R x - x)‖ := by simp [d, hx]
      _ ≤ ‖R x - x‖ := coord_bound ell hell _
      _ ≤ gamma * ‖x‖ := hR x
      _ ≤ gamma * (5/4) := mul_le_mul_of_nonneg_left hnx hg0
  have hde : ‖d - e‖ ≤ gamma * ‖x-y‖ := by
    calc
      ‖d - e‖ = ‖ell (R (x-y) - (x-y))‖ := by simp [d, e, hx, hy]
      _ ≤ ‖R (x-y) - (x-y)‖ := coord_bound ell hell _
      _ ≤ gamma * ‖x-y‖ := hR (x-y)
  have hd1inv : ‖d⁻¹ - 1‖ ≤ (5/3) * gamma := by
    calc
      ‖d⁻¹ - 1‖ ≤ (4/3) * ‖d - 1‖ := inv_one_bound d hd
      _ ≤ (4/3) * (gamma * (5/4)) := by gcongr
      _ = (5/3) * gamma := by ring
  have hdeinv : ‖d⁻¹ - e⁻¹‖ ≤ (16/9) * (gamma * ‖x-y‖) :=
    (inv_difference_bound d e hd he).trans (by gcongr)
  have hid : step ell h R x - step ell h R y =
      -((d⁻¹ - 1) • (x-y) + d⁻¹ • (R (x-y) - (x-y)) +
        (d⁻¹-e⁻¹) • R y) := by
    dsimp [step, chart, d, e]
    rw [map_sub]
    module
  rw [hid, norm_neg]
  calc
    ‖(d⁻¹ - 1) • (x-y) + d⁻¹ • (R (x-y) - (x-y)) + (d⁻¹-e⁻¹) • R y‖
        ≤ ‖(d⁻¹ - 1) • (x-y)‖ + ‖d⁻¹ • (R (x-y) - (x-y))‖ +
          ‖(d⁻¹-e⁻¹) • R y‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = ‖d⁻¹ - 1‖ * ‖x-y‖ + ‖d⁻¹‖ * ‖R (x-y) - (x-y)‖ +
        ‖d⁻¹-e⁻¹‖ * ‖y‖ := by simp only [norm_smul, R.norm_map]
    _ ≤ ((5/3)*gamma) * ‖x-y‖ + (4/3) * (gamma * ‖x-y‖) +
        ((16/9) * (gamma * ‖x-y‖)) * (5/4) := by
      gcongr
      · exact inv_bound d hd
      · exact hR (x-y)
    _ ≤ 8*gamma*‖x-y‖ := by nlinarith [mul_nonneg hg0 (norm_nonneg (x-y))]

theorem fixed_properties (ell : E →L[ℂ] ℂ) (h : E)
    (R : E ≃ₗᵢ[ℂ] E) (gamma : ℝ)
    (hell : ‖ell‖ ≤ 1) (hh : ell h = 1) (hnh : ‖h‖ = 1)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1/128)
    (hR : ∀ z : E, ‖R z-z‖ ≤ gamma*‖z‖) :
    ell (fixed ell h R) = 1 ∧ ‖fixed ell h R-h‖ ≤ 6*gamma ∧
      step ell h R (fixed ell h R) = fixed ell h R := by
  have hv : ‖R.symm h‖ = 1 := by simpa using (R.symm.norm_map h).trans hnh
  have hclose : ‖R.symm h-h‖ ≤ gamma := by
    calc
      ‖R.symm h-h‖ = ‖h-R h‖ := by rw [← R.norm_map (R.symm h-h)]; simp
      _ = ‖R h-h‖ := norm_sub_rev _ _
      _ ≤ gamma := by simpa [hnh] using hR h
  have hden : 3/4 ≤ ‖ell (R.symm h)‖ :=
    chart_denominator ell h (R.symm h) gamma hell hh (by rw [hnh]; norm_num)
      hg0 hg1 (by simpa [hnh] using hclose)
  have hne : ell (R.symm h) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hchart : chart ell h = h := by simp [chart, hh]
  refine ⟨chart_coord ell (R.symm h) hne, ?_, ?_⟩
  · calc
      ‖fixed ell h R-h‖ = ‖chart ell (R.symm h)-chart ell h‖ := by rw [hchart]; rfl
      _ ≤ 6 * ‖R.symm h-h‖ := chart_stability ell _ _ hell (by rw [hnh])
        (by linarith) (by norm_num [hh])
      _ ≤ 6*gamma := by gcongr
  · have himage : R (fixed ell h R) = (ell (R.symm h))⁻¹ • h := by
      simp [fixed, chart]
    have htarget : chart ell (R (fixed ell h R)) = h := by
      rw [himage, chart_smul ell h _ (inv_ne_zero hne), hchart]
    simp [step, htarget]

theorem step_maps_ball (ell : E →L[ℂ] ℂ) (h : E)
    (R : E ≃ₗᵢ[ℂ] E) (gamma : ℝ) (x : E)
    (hell : ‖ell‖ ≤ 1) (hh : ell h = 1) (hnh : ‖h‖ = 1)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1/128)
    (hR : ∀ z : E, ‖R z-z‖ ≤ gamma*‖z‖)
    (hx : ell x = 1) (hball : ‖x-h‖ ≤ 1/4) :
    ‖step ell h R x-h‖ ≤ 1/16 := by
  have hnx : ‖x‖ ≤ 5/4 := by
    have := norm_le_norm_sub_add x h
    rw [hnh] at this
    linarith
  have hden : 3/4 ≤ ‖ell (R h)‖ :=
    chart_denominator ell h (R h) gamma hell hh (by rw [hnh]; norm_num) hg0 hg1 (hR h)
  have hchart : chart ell h = h := by simp [chart, hh]
  have hcenter : ‖step ell h R h-h‖ ≤ 6*gamma := by
    calc
      ‖step ell h R h-h‖ = ‖chart ell (R h)-chart ell h‖ := by
        rw [hchart]; dsimp [step]; rw [← norm_neg]; congr 1; abel
      _ ≤ 6*‖R h-h‖ := chart_stability ell _ _ hell (by rw [hnh])
        (by linarith) (by norm_num [hh])
      _ ≤ 6*gamma := by have := hR h; rw [hnh, mul_one] at this; gcongr
  have hcontract := step_contraction ell h R gamma x h hell hg0 hg1 hR hx hh hnx
    (by rw [hnh]; norm_num)
  calc
    ‖step ell h R x-h‖ ≤ ‖step ell h R x-step ell h R h‖ + ‖step ell h R h-h‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (8*gamma)*(1/4) + 6*gamma := by
      apply add_le_add _ hcenter
      exact hcontract.trans (mul_le_mul_of_nonneg_left hball (by positivity))
    _ ≤ 1/16 := by nlinarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart
