module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.Model

/-! # A normalized profile-gap obstruction with fixed boundary geometry

The input has degree at most two and only the circle point one is saturated.
Its coefficient-derived positive profile nevertheless has arbitrarily small
minimum-to-maximum ratio.  This does not claim an impossibility theorem for
zero-margin FFT approximation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial

private theorem profileInput_degree (a : ℝ) : (profileInput a).natDegree ≤ 2 := by
  unfold profileInput
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · calc
        (C (a : ℂ) * X).natDegree ≤ (X : Polynomial ℂ).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
        _ ≤ 2 := by simp
  · calc
      (C ((1 - a : ℝ) : ℂ) * X ^ 2).natDegree ≤
          (X ^ 2 : Polynomial ℂ).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ 2 := by simp

private theorem profileInput_norm_sq (a : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(profileInput a).eval z‖ ^ 2 =
      a ^ 2 / 2 + a * (2 - a) * z.re / 2 + (1 - a) * z.re ^ 2 := by
  have hxy : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hh := Complex.sq_norm z
    rw [hz] at hh
    simp only [Complex.normSq_apply, one_pow] at hh
    nlinarith
  have hunit : z * star z = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  have he : (profileInput a).eval z =
      z * (((a : ℂ) + (1 - (a : ℂ)) * z + star z) / 2) := by
    simp only [profileInput, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast
    linear_combination (- (1 / 2 : ℂ)) * hunit
  rw [he, norm_mul, hz, one_mul, norm_div, Complex.norm_two, div_pow,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, zero_mul, zero_add, add_zero, sub_zero]
  linear_combination (a ^ 2 / 4) * hxy

private theorem profileInput_residual_identity (a : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(profileInput a).eval z‖ ^ 2 + ‖z - 1‖ ^ 2 * profileValue a z = 1 := by
  have hxy : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hh := Complex.sq_norm z
    rw [hz] at hh
    simp only [Complex.normSq_apply, one_pow] at hh
    nlinarith
  have hdist : ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero]
    linear_combination hxy
  rw [profileInput_norm_sq a z hz, hdist]
  unfold profileValue
  ring

private theorem profileValue_positive (a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (z : ℂ) (hz : ‖z‖ = 1) : 0 < profileValue a z := by
  have hx : -1 ≤ z.re := by
    have hh := Complex.abs_re_le_norm z
    rw [hz] at hh
    exact (abs_le.mp hh).1
  have hm : 0 ≤ (1 - a) * (z.re + 1) :=
    mul_nonneg (by linarith) (by linarith)
  have haa : a ^ 2 < a := by
    nlinarith [mul_pos ha (sub_pos.mpr ha1)]
  unfold profileValue
  nlinarith

/-- Fixed degree and one fixed saturation point do not control the normalized
positive profile gap.  The full type is the expanded frozen G2 contract. -/
theorem profile_gap_obstruction :
    (∀ a : ℝ, 0 < a → a < 1 →
      (profileInput a).natDegree ≤ 2 ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(profileInput a).eval z‖ ≤ 1 ∧
        (‖(profileInput a).eval z‖ = 1 ↔ z = 1) ∧
        0 < profileValue a z ∧
        ‖(profileInput a).eval z‖ ^ 2 + ‖z - 1‖ ^ 2 * profileValue a z = 1)) ∧
    (∀ κ : ℝ, 0 < κ → ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      profileValue a (-1) < κ * profileValue a 1) := by
  constructor
  · intro a ha ha1
    refine ⟨profileInput_degree a, ?_⟩
    intro z hz
    have hp := profileValue_positive a ha ha1 z hz
    have hi := profileInput_residual_identity a z hz
    have hmul : 0 ≤ ‖z - 1‖ ^ 2 * profileValue a z :=
      mul_nonneg (sq_nonneg _) hp.le
    have hle : ‖(profileInput a).eval z‖ ≤ 1 := by
      nlinarith [norm_nonneg ((profileInput a).eval z)]
    have he : ‖(profileInput a).eval z‖ = 1 ↔ z = 1 := by
      constructor
      · intro hn
        have hm : ‖z - 1‖ ^ 2 * profileValue a z = 0 := by
          rw [hn] at hi
          nlinarith
        have hs : ‖z - 1‖ ^ 2 = 0 :=
          (mul_eq_zero.mp hm).resolve_right (ne_of_gt hp)
        have hnorm : ‖z - 1‖ = 0 := by nlinarith [norm_nonneg (z - 1)]
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
      · intro hz1
        have hn : ‖z - 1‖ = 0 := by simp [hz1]
        rw [hn] at hi
        nlinarith [norm_nonneg ((profileInput a).eval z)]
    exact ⟨hle, he, hp, hi⟩
  · intro κ hκ
    let a : ℝ := min (κ / 2) (1 / 2)
    have ha : 0 < a := lt_min (by linarith) (by norm_num)
    have hahalf : a ≤ 1 / 2 := min_le_right _ _
    have hak : a < κ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ha1 : a < 1 := by linarith
    have ha2 : a ^ 2 ≤ 1 / 4 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - a by linarith)
        (show 0 ≤ 1 / 2 + a by linarith)]
    have hminus : profileValue a (-1) ≤ a / 2 := by
      norm_num [profileValue]
      nlinarith [sq_nonneg a]
    have hplus : 1 / 2 ≤ profileValue a 1 := by
      norm_num [profileValue]
      nlinarith
    refine ⟨a, ha, ha1, ?_⟩
    calc
      profileValue a (-1) ≤ a / 2 := hminus
      _ < κ / 2 := by linarith
      _ ≤ κ * profileValue a 1 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hplus hκ.le

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
