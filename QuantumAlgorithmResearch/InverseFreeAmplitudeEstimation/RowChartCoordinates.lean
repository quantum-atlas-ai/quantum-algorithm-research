import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-! # Coordinates for the deterministic adaptive row chart

The chart removes the phase and scale of a nonzero coordinate. Its estimates
use a genuine complex normed space and a contractive continuous coordinate.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def chart (ell : E →L[ℂ] ℂ) (y : E) : E := (ell y)⁻¹ • y

noncomputable def normalized (x : E) : E := (‖x‖ : ℂ)⁻¹ • x

theorem chart_coord (ell : E →L[ℂ] ℂ) (y : E) (hy : ell y ≠ 0) :
    ell (chart ell y) = 1 := by
  simp [chart, hy]

theorem chart_smul (ell : E →L[ℂ] ℂ) (y : E) (z : ℂ) (hz : z ≠ 0) :
    chart ell (z • y) = chart ell y := by
  simp only [chart, map_smul, smul_eq_mul, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]

private theorem coordinate_norm_le (ell : E →L[ℂ] ℂ) (hell : ‖ell‖ ≤ 1)
    (x : E) : ‖ell x‖ ≤ ‖x‖ := by
  calc
    ‖ell x‖ ≤ ‖ell‖ * ‖x‖ := ell.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hell (norm_nonneg x)
    _ = ‖x‖ := one_mul _

theorem one_le_norm_of_coord (ell : E →L[ℂ] ℂ) (x : E)
    (hell : ‖ell‖ ≤ 1) (hx : ell x = 1) : 1 ≤ ‖x‖ := by
  simpa only [hx, norm_one] using coordinate_norm_le ell hell x

theorem normalized_norm (x : E) (hx : x ≠ 0) : ‖normalized x‖ = 1 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp [normalized, norm_smul, hn]

theorem chart_normalized (ell : E →L[ℂ] ℂ) (x : E) (hx : x ≠ 0) :
    chart ell (normalized x) = chart ell x := by
  exact chart_smul ell x (‖x‖ : ℂ)⁻¹
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)))

theorem chart_denominator (ell : E →L[ℂ] ℂ) (x y : E) (gamma : ℝ)
    (hell : ‖ell‖ ≤ 1) (hx : ell x = 1) (hnx : ‖x‖ ≤ 5/4)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1/128)
    (herror : ‖y-x‖ ≤ gamma * ‖x‖) : 3/4 ≤ ‖ell y‖ := by
  have hcoord := coordinate_norm_le ell hell (y-x)
  rw [map_sub, hx] at hcoord
  have hreverse := norm_sub_norm_le (ell x) (ell y)
  rw [hx, norm_one, norm_sub_rev] at hreverse
  have hmul : gamma * ‖x‖ ≤ gamma * (5/4) :=
    mul_le_mul_of_nonneg_left hnx hg0
  have hgamma : gamma * (5/4) ≤ (1/128 : ℝ) * (5/4) :=
    mul_le_mul_of_nonneg_right hg1 (by norm_num)
  linarith

private theorem inverse_norm_le_two (a : ℂ) (ha : 1/2 ≤ ‖a‖) :
    ‖a⁻¹‖ ≤ 2 := by
  rw [norm_inv]
  have hpos : 0 < ‖a‖ := by linarith
  apply (inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)).2
  simpa only [one_div] using ha

theorem chart_stability (ell : E →L[ℂ] ℂ) (u v : E)
    (hell : ‖ell‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hu : 1/2 ≤ ‖ell u‖) (hdenv : 1/2 ≤ ‖ell v‖) :
    ‖chart ell u-chart ell v‖ ≤ 6 * ‖u-v‖ := by
  have hau : ell u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hav : ell v ≠ 0 := norm_pos_iff.mp (by linarith)
  have hiu := inverse_norm_le_two (ell u) hu
  have hiv := inverse_norm_le_two (ell v) hdenv
  have hcoord : ‖ell v-ell u‖ ≤ ‖u-v‖ := by
    calc
      ‖ell v-ell u‖ = ‖ell (v-u)‖ := by rw [map_sub]
      _ ≤ ‖v-u‖ := coordinate_norm_le ell hell (v-u)
      _ = ‖u-v‖ := norm_sub_rev v u
  have hinverse : ‖(ell u)⁻¹-(ell v)⁻¹‖ ≤ 4 * ‖u-v‖ := by
    calc
      ‖(ell u)⁻¹-(ell v)⁻¹‖ = ‖(ell u)⁻¹‖ * ‖ell v-ell u‖ * ‖(ell v)⁻¹‖ := by
        rw [inv_sub_inv' hau hav, norm_mul, norm_mul]
      _ ≤ 2 * ‖u-v‖ * 2 := by gcongr
      _ = 4 * ‖u-v‖ := by ring
  have hdecomp : chart ell u-chart ell v =
      (ell u)⁻¹ • (u-v) + ((ell u)⁻¹-(ell v)⁻¹) • v := by
    unfold chart
    module
  rw [hdecomp]
  calc
    ‖(ell u)⁻¹ • (u-v) + ((ell u)⁻¹-(ell v)⁻¹) • v‖ ≤
        ‖(ell u)⁻¹ • (u-v)‖ + ‖((ell u)⁻¹-(ell v)⁻¹) • v‖ := norm_add_le _ _
    _ = ‖(ell u)⁻¹‖ * ‖u-v‖ + ‖(ell u)⁻¹-(ell v)⁻¹‖ * ‖v‖ := by
      rw [norm_smul, norm_smul]
    _ ≤ 2 * ‖u-v‖ + (4 * ‖u-v‖) * 1 := by gcongr
    _ = 6 * ‖u-v‖ := by ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RowChart
