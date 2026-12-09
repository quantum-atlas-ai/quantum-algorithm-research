import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FivePhaseCalibration
set_option backward.isDefEq.respectTransparency false
/-! # Variable-precision angular recovery at a fixed coherent depth

The observed coordinates and previous classical estimate are the algorithm's
inputs. Unknown radius and true phase appear only in correctness analysis.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

private theorem arg_error_bound (z : ℂ) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1/4)
    (hz : ‖z-1‖ ≤ e) : |z.arg| ≤ 4*e := by
  have hr : 1-e ≤ z.re := by
    have h := (Complex.abs_re_le_norm (z-1)).trans hz
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith [(abs_le.mp h).1]
  have hi : |z.im| ≤ e := by
    simpa only [Complex.sub_im, Complex.one_im, sub_zero] using
      (Complex.abs_im_le_norm (z-1)).trans hz
  have hn : 1/2 ≤ ‖z‖ := by linarith [Complex.re_le_norm z]
  have ha : |z.arg| ≤ Real.pi/2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have heq : ‖z‖*|Real.sin z.arg| = |z.im| := by
    simpa only [abs_mul, abs_of_nonneg (norm_nonneg z)] using
      congrArg abs (Complex.norm_mul_sin_arg z)
  have hs : |Real.sin z.arg| ≤ 2*e := by
    nlinarith [mul_le_mul_of_nonneg_right hn (abs_nonneg (Real.sin z.arg))]
  have hh := mul_le_mul_of_nonneg_left ((Real.mul_abs_le_abs_sin ha).trans hs) Real.pi_pos.le
  have hc : Real.pi*(2/Real.pi*|z.arg|) = 2*|z.arg| := by field_simp
  rw [hc] at hh
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le he0]

/-- Quantitative wrapped angle error for near-unit coordinate observations. -/
theorem ramsey_atan2_coordinate_error (c s theta e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1/8)
    (hc : |c-Real.cos theta| ≤ e) (hs : |s-Real.sin theta| ≤ e) :
    ∃ k : ℤ, |ramseyAtan2 c s+2*Real.pi*(k:ℝ)-theta| ≤ 8*e := by
  let w : ℂ := ⟨c, s⟩
  let u : ℂ := Real.cos theta + Real.sin theta*Complex.I
  have hu : ‖u‖ = 1 := by
    simpa only [u, Complex.ofReal_cos, Complex.ofReal_sin] using
      Complex.norm_cos_add_sin_mul_I theta
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have herr : ‖w-u‖ ≤ 2*e := by
    have hc2 := (sq_le_sq₀ (abs_nonneg (c-Real.cos theta)) he0).mpr hc
    have hs2 := (sq_le_sq₀ (abs_nonneg (s-Real.sin theta)) he0).mpr hs
    have hn : ‖w-u‖^2 = (c-Real.cos theta)^2 + (s-Real.sin theta)^2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [w, u, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    nlinarith [sq_abs (c-Real.cos theta), sq_abs (s-Real.sin theta), norm_nonneg (w-u)]
  have hw : w ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, hu] at herr
    linarith
  have hq : ‖w/u-1‖ ≤ 2*e := by
    rw [div_sub_one hu0, norm_div, hu, div_one]
    exact herr
  have hsmall := arg_error_bound (w/u) (2*e) (by linarith) (by linarith) hq
  have huarg : (u.arg : Real.Angle) = (theta : Real.Angle) :=
    Complex.arg_cos_add_sin_mul_I_coe_angle (theta : Real.Angle)
  have hatan : (ramseyAtan2 c s : Real.Angle) = (w.arg : Real.Angle) := by
    dsimp only [ramseyAtan2, w]
    split_ifs with h
    · rw [Real.Angle.coe_neg, Real.Angle.neg_coe_pi, h]
    · rfl
  have hang : ((w/u).arg : Real.Angle) = ((ramseyAtan2 c s-theta : ℝ) : Real.Angle) := by
    rw [Complex.arg_div_coe_angle hw hu0, huarg, Real.Angle.coe_sub, hatan]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  refine ⟨k, ?_⟩
  have heq : ramseyAtan2 c s+2*Real.pi*(k:ℝ)-theta = (w/u).arg := by linarith
  rw [heq]
  linarith

/-- Radius remains an analysis variable at arbitrarily fine coordinate precision. -/
theorem ramsey_atan2_damped_error (c s theta r e : ℝ) (hr : 3/4 ≤ r)
    (he0 : 0 ≤ e) (he1 : e ≤ 1/16)
    (hc : |c-r*Real.cos theta| ≤ e) (hs : |s-r*Real.sin theta| ≤ e) :
    ∃ k : ℤ, |ramseyAtan2 c s+2*Real.pi*(k:ℝ)-theta| ≤ 16*e := by
  have hr0 : 0 < r := by linarith
  have hdiv (x y : ℝ) (h : |x-r*y| ≤ e) : |x/r-y| ≤ 2*e := by
    have he : x/r-y = (x-r*y)/r := by field_simp
    rw [he, abs_div, abs_of_pos hr0]
    apply (div_le_iff₀ hr0).mpr
    nlinarith [mul_le_mul_of_nonneg_right hr he0]
  have ht := ramsey_atan2_coordinate_error (c/r) (s/r) theta (2*e)
    (by linarith) (by linarith) (hdiv c _ hc) (hdiv s _ hs)
  have ec : (1/r)*c = c/r := by ring
  have es : (1/r)*s = s/r := by ring
  have he := ramsey_atan2_pos_scale c s (1/r) (by positivity)
  rw [ec, es] at he
  obtain ⟨k, hk⟩ := ht
  refine ⟨k, ?_⟩
  rw [he] at hk
  linarith

/-- One higher-precision readout refines an already resolved real alias.
The new experiment stays at q, however small the desired tau becomes. -/
theorem five_final_lift_accuracy (q prev theta c s r tau : ℝ)
    (hq : 0 < q) (ht : 0 < tau) (hsmall : q*tau ≤ Real.pi/8) (hr : 3/4 ≤ r)
    (hprev : |prev-theta| ≤ Real.pi/(8*q))
    (hc : |c-r*Real.cos (q*theta)| ≤ q*tau/32)
    (hs : |s-r*Real.sin (q*theta)| ≤ q*tau/32) :
    |nearestPhaseLift (2*Real.pi) q prev (ramseyAtan2 c s)-theta| ≤ tau := by
  have he0 : 0 ≤ q*tau/32 := by positivity
  have he1 : q*tau/32 ≤ 1/16 := by nlinarith [Real.pi_lt_four]
  obtain ⟨k, hk⟩ := ramsey_atan2_damped_error c s (q*theta) r (q*tau/32) hr he0 he1 hc hs
  have hp : q*|prev-theta| ≤ Real.pi/8 := by
    have h := (le_div_iff₀ (show 0 < 8*q by positivity)).mp hprev
    nlinarith
  have hnear : |q*prev-(ramseyAtan2 c s+2*Real.pi*(k:ℝ))| < (2*Real.pi)/2 := by
    calc
      _ = |q*(prev-theta)-(ramseyAtan2 c s+2*Real.pi*(k:ℝ)-q*theta)| := by congr 1; ring
      _ ≤ |q*(prev-theta)|+|ramseyAtan2 c s+2*Real.pi*(k:ℝ)-q*theta| := abs_sub _ _
      _ ≤ Real.pi/8+16*(q*tau/32) := by
        rw [abs_mul, abs_of_pos hq]
        exact add_le_add hp hk
      _ < (2*Real.pi)/2 := by nlinarith [Real.pi_pos]
  rw [nearest_phase_lift_eq_of_scaled_close (2*Real.pi) q prev (ramseyAtan2 c s) k
    (by positivity) hq hnear]
  rw [div_sub' hq.ne', abs_div, abs_of_pos hq]
  apply (div_le_iff₀ hq).mpr
  nlinarith [mul_pos hq ht]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
