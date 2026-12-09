import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-!
# A total, explicit multi-scale relative-phase decoder

The decoder knows only the observed wrapped angles. Rounding fixes all ties,
and the zero quadrature pair has angle zero. Theorems here are deterministic;
a good-angle event still has to be obtained from the actual Born distribution.
-/

set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

noncomputable def nearestPhaseLift (p q prev φ : ℝ) : ℝ :=
  (φ + p * (round ((q * prev - φ) / p) : ℝ)) / q

noncomputable def dyadicPhaseUnwrap (φ : ℕ → ℝ) : ℕ → ℝ
  | 0 => φ 0
  | j + 1 => nearestPhaseLift (2 * Real.pi) ((2 : ℝ) ^ (j + 1))
      (dyadicPhaseUnwrap φ j) (φ (j + 1))

noncomputable def ramseyAtan2 (c s : ℝ) : ℝ :=
  let a := Complex.arg (⟨c, s⟩ : ℂ)
  if a = Real.pi then -Real.pi else a

noncomputable def ramseyPhaseUnwrap (c s : ℕ → ℝ) (L : ℕ) : ℝ :=
  dyadicPhaseUnwrap (fun j => ramseyAtan2 (c j) (s j)) L

theorem nearest_phase_lift_eq_of_scaled_close
    (p q prev φ : ℝ) (k : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hclose : |q * prev - (φ + p * (k : ℝ))| < p / 2) :
    nearestPhaseLift p q prev φ = (φ + p * (k : ℝ)) / q := by
  have hr : round ((q * prev - φ) / p) = k := by
    apply round_eq_iff.mpr
    rcases abs_lt.mp hclose with ⟨hl, hu⟩
    constructor
    · apply (le_div_iff₀ hp).mpr
      nlinarith
    · apply (div_lt_iff₀ hp).mpr
      nlinarith
  simp only [nearestPhaseLift, hr]

theorem nearest_phase_lift_accuracy (p q prev φ θ : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hprev : |prev - θ| ≤ p / (8 * q))
    (hphase : ∃ k : ℤ, |φ + p * (k : ℝ) - q * θ| ≤ p / 16) :
    |nearestPhaseLift p q prev φ - θ| ≤ p / (16 * q) := by
  obtain ⟨k, hk⟩ := hphase
  have hprev' : q * |prev - θ| ≤ p / 8 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * q)).mp hprev
    nlinarith
  have hnear : |q * prev - (φ + p * (k : ℝ))| < p / 2 := by
    calc
      _ = |q * (prev - θ) - (φ + p * (k : ℝ) - q * θ)| := by congr 1; ring
      _ ≤ |q * (prev - θ)| + |φ + p * (k : ℝ) - q * θ| := abs_sub _ _
      _ ≤ p / 8 + p / 16 := by
        rw [abs_mul, abs_of_pos hq]
        exact add_le_add hprev' hk
      _ < p / 2 := by linarith
  rw [nearest_phase_lift_eq_of_scaled_close p q prev φ k hp hq hnear]
  rw [div_sub' hq.ne', abs_div, abs_of_pos hq]
  calc
    _ ≤ (p / 16) / q := div_le_div_of_nonneg_right hk hq.le
    _ = p / (16 * q) := by ring

theorem dyadic_phase_unwrap_accuracy (φ : ℕ → ℝ) (θ : ℝ) (L : ℕ)
    (hθ : |θ| ≤ Real.pi / 4) (hprincipal : -Real.pi ≤ φ 0 ∧ φ 0 < Real.pi)
    (hphase : ∀ j ≤ L, ∃ k : ℤ,
      |φ j + 2 * Real.pi * (k : ℝ) - (2 : ℝ) ^ j * θ| ≤ Real.pi / 8) :
    |dyadicPhaseUnwrap φ L - θ| ≤ Real.pi / (8 * (2 : ℝ) ^ L) := by
  induction L with
  | zero =>
    obtain ⟨k, hk⟩ := hphase 0 (by omega)
    have hk0 : k = 0 := by
      rcases abs_le.mp hθ with ⟨hθl, hθu⟩
      rcases abs_le.mp hk with ⟨hkl, hku⟩
      simp only [pow_zero, one_mul] at hkl hku
      by_contra hn
      rcases lt_or_gt_of_ne hn with hn | hn
      · have hn' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have hm := mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 2 * Real.pi)
        nlinarith [Real.pi_pos, hprincipal.2]
      · have hn' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hm := mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 2 * Real.pi)
        nlinarith [Real.pi_pos, hprincipal.1]
    simpa [dyadicPhaseUnwrap, hk0] using hk
  | succ L ih =>
    have hp : 0 < (2 : ℝ) ^ (L + 1) := by positivity
    have hprev := ih (fun j hj => hphase j (by omega))
    have hprev' : |dyadicPhaseUnwrap φ L - θ| ≤
        (2 * Real.pi) / (8 * (2 : ℝ) ^ (L + 1)) := by
      convert hprev using 1
      rw [pow_succ]
      ring
    have hcurrent : ∃ k : ℤ,
        |φ (L + 1) + (2 * Real.pi) * (k : ℝ) - (2 : ℝ) ^ (L + 1) * θ| ≤
          (2 * Real.pi) / 16 := by
      convert hphase (L + 1) (by omega) using 1 <;> ring
    have h := nearest_phase_lift_accuracy (2 * Real.pi) ((2 : ℝ) ^ (L + 1))
      (dyadicPhaseUnwrap φ L) (φ (L + 1)) θ (by positivity) hp hprev' hcurrent
    change |nearestPhaseLift _ _ _ _ - θ| ≤ _
    convert h using 1 <;> ring

private theorem ramseyAtan2_mem (c s : ℝ) :
    -Real.pi ≤ ramseyAtan2 c s ∧ ramseyAtan2 c s < Real.pi := by
  dsimp only [ramseyAtan2]
  split_ifs with h
  · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  · exact ⟨(Complex.neg_pi_lt_arg _).le, lt_of_le_of_ne (Complex.arg_le_pi _) h⟩

theorem ramsey_phase_unwrap_accuracy (c s : ℕ → ℝ) (θ : ℝ) (L : ℕ)
    (hθ : |θ| ≤ Real.pi / 4)
    (hphase : ∀ j ≤ L, ∃ k : ℤ,
      |ramseyAtan2 (c j) (s j) + 2 * Real.pi * (k : ℝ) - (2 : ℝ)^j * θ| ≤ Real.pi / 8) :
    |ramseyPhaseUnwrap c s L - θ| ≤ Real.pi / (8 * (2 : ℝ) ^ L) := by
  exact dyadic_phase_unwrap_accuracy _ θ L hθ (ramseyAtan2_mem _ _) hphase

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

private theorem arg_small_of_norm_sub_one (z : ℂ) (hz : ‖z - 1‖ ≤ 1 / 5) :
    |z.arg| ≤ Real.pi / 8 := by
  have hre : |z.re - 1| ≤ 1 / 5 := by
    simpa using (Complex.abs_re_le_norm (z - 1)).trans hz
  have him : |z.im| ≤ 1 / 5 := by
    simpa using (Complex.abs_im_le_norm (z - 1)).trans hz
  have hr : 4 / 5 ≤ z.re := by linarith [(abs_le.mp hre).1]
  have hn : 4 / 5 ≤ ‖z‖ := hr.trans (Complex.re_le_norm z)
  have ha : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have he : ‖z‖ * |Real.sin z.arg| = |z.im| := by
    simpa only [abs_mul, abs_of_nonneg (norm_nonneg z)] using
      congrArg abs (Complex.norm_mul_sin_arg z)
  have hs : |Real.sin z.arg| ≤ 1 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hn (abs_nonneg (Real.sin z.arg))]
  have hh := (Real.mul_abs_le_abs_sin ha).trans hs
  have hm := mul_le_mul_of_nonneg_left hh Real.pi_pos.le
  have hc : Real.pi * (2 / Real.pi * |z.arg|) = 2 * |z.arg| := by
    field_simp
  rw [hc] at hm
  linarith

/-- Coordinate errors imply the original wrapped-angle contract, including the branch cut. -/
theorem ramsey_atan2_accuracy (c s theta : ℝ)
    (hc : |c - Real.cos theta| ≤ 1 / 8)
    (hs : |s - Real.sin theta| ≤ 1 / 8) :
    ∃ k : ℤ, |ramseyAtan2 c s + 2 * Real.pi * (k : ℝ) - theta| ≤ Real.pi / 8 := by
  let w : ℂ := ⟨c, s⟩
  let u : ℂ := Real.cos theta + Real.sin theta * Complex.I
  have hu : ‖u‖ = 1 := by
    simpa only [u, Complex.ofReal_cos, Complex.ofReal_sin] using
      Complex.norm_cos_add_sin_mul_I theta
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have he : ‖w - u‖ ≤ 1 / 5 := by
    have hc2 := sq_le_sq₀ (abs_nonneg (c - Real.cos theta)) (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.mpr hc
    have hs2 := sq_le_sq₀ (abs_nonneg (s - Real.sin theta)) (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.mpr hs
    have hn : ‖w - u‖ ^ 2 = (c - Real.cos theta)^2 + (s - Real.sin theta)^2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [w, u, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    nlinarith [sq_abs (c - Real.cos theta), sq_abs (s - Real.sin theta), norm_nonneg (w - u)]
  have hw : w ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, hu] at he
    norm_num at he
  have hq : ‖w / u - 1‖ ≤ 1 / 5 := by
    rw [div_sub_one hu0, norm_div, hu, div_one]
    exact he
  have hsmall := arg_small_of_norm_sub_one (w / u) hq
  have huarg : (u.arg : Real.Angle) = (theta : Real.Angle) :=
    Complex.arg_cos_add_sin_mul_I_coe_angle (theta : Real.Angle)
  have hatan : (ramseyAtan2 c s : Real.Angle) = (w.arg : Real.Angle) := by
    dsimp only [ramseyAtan2, w]
    split_ifs with h
    · rw [Real.Angle.coe_neg, Real.Angle.neg_coe_pi, h]
    · rfl
  have hang : ((w / u).arg : Real.Angle) = ((ramseyAtan2 c s - theta : ℝ) : Real.Angle) := by
    rw [Complex.arg_div_coe_angle hw hu0, huarg, Real.Angle.coe_sub, hatan]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  refine ⟨k, ?_⟩
  convert hsmall using 1
  congr 1
  linarith

/-- The old dyadic decoder consumes coordinate estimates without an assumed angle certificate. -/
theorem ramsey_quadrature_unwrap_accuracy (c s : ℕ → ℝ) (theta : ℝ) (L : ℕ)
    (htheta : |theta| ≤ Real.pi / 4)
    (hc : ∀ j ≤ L, |c j - Real.cos ((2 : ℝ)^j * theta)| ≤ 1 / 8)
    (hs : ∀ j ≤ L, |s j - Real.sin ((2 : ℝ)^j * theta)| ≤ 1 / 8) :
    |ramseyPhaseUnwrap c s L - theta| ≤ Real.pi / (8 * (2 : ℝ)^L) := by
  apply ramsey_phase_unwrap_accuracy c s theta L htheta
  intro j hj
  exact ramsey_atan2_accuracy _ _ _ (hc j hj) (hs j hj)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
