import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurColumnStability
set_option autoImplicit false

theorem sqrt_sub_sq_le_abs {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u-Real.sqrt v)^2 ≤ |u-v| := by
  have hu2 := Real.sq_sqrt hu
  have hv2 := Real.sq_sqrt hv
  rcases le_total u v with huv | hvu
  · have hprod : 0 ≤ Real.sqrt u*(Real.sqrt v-Real.sqrt u) :=
      mul_nonneg (Real.sqrt_nonneg u) (sub_nonneg.mpr (Real.sqrt_le_sqrt huv))
    rw [abs_of_nonpos (sub_nonpos.mpr huv)]
    nlinarith [hu2,hv2,hprod]
  · have hprod : 0 ≤ Real.sqrt v*(Real.sqrt u-Real.sqrt v) :=
      mul_nonneg (Real.sqrt_nonneg v) (sub_nonneg.mpr (Real.sqrt_le_sqrt hvu))
    rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    nlinarith [hu2,hv2,hprod]

/-- Scalar squared Euclidean error of the positive-angle two-amplitude column.
The duplicated cosine rows of the actual three-row PREP have this same error. -/
theorem root_column_sq_error (theta p : ℝ) (ht0 : 0 ≤ theta)
    (ht1 : theta ≤ Real.pi/2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Real.cos theta-Real.sqrt p)^2+(Real.sin theta-Real.sqrt (1-p))^2 ≤
      2*|(Real.cos theta)^2-p| := by
  have hc : 0 ≤ Real.cos theta :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],ht1⟩
  have hs : 0 ≤ Real.sin theta :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
  have hcos := sqrt_sub_sq_le_abs (sq_nonneg (Real.cos theta)) hp0
  have hsin := sqrt_sub_sq_le_abs (sq_nonneg (Real.sin theta)) (sub_nonneg.mpr hp1)
  rw [Real.sqrt_sq hc] at hcos
  rw [Real.sqrt_sq hs] at hsin
  have hcomp : (Real.sin theta)^2-(1-p) = -((Real.cos theta)^2-p) := by
    nlinarith [Real.sin_sq_add_cos_sq theta]
  rw [hcomp,abs_neg] at hsin
  linarith

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurColumnStability
