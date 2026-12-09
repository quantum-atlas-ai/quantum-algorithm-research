module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileGap

@[expose] public section

open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! # Completion sensitivity within the saturated quadratic input class

Both inputs in the counterexample have supremum norm one and the same unique
saturated circle point, by the previously proved profile-gap theorem.  Exact
canonical completions exist, but every pair of exact completions, irrespective
of phase normalization, violates any prescribed uniform Lipschitz constant.
This is a statement about polynomial completion, not QSP phase recovery or an
impossibility theorem for finite-precision FFT approximation.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open Polynomial

private theorem saturated_input_eval_neg_one (a : ℝ) :
    (profileInput a).eval (-1) = ((1 - a : ℝ) : ℂ) := by
  simp only [profileInput, eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X]
  push_cast
  ring

private theorem saturated_input_difference (a b : ℝ) (z : ℂ) :
    (profileInput a).eval z - (profileInput b).eval z =
      (((a - b) / 2 : ℝ) : ℂ) * z * (1 - z) := by
  simp only [profileInput, eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X]
  push_cast
  ring

private theorem saturated_input_uniform_distance (a b : ℝ) (z : ℂ)
    (hz : ‖z‖ = 1) :
    ‖(profileInput a).eval z - (profileInput b).eval z‖ ≤ |a - b| := by
  have hc : ‖((((a - b) / 2 : ℝ) : ℂ))‖ = |a - b| / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
    norm_num
  have hd : ‖(1 : ℂ) - z‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hz]; norm_num
  calc
    ‖(profileInput a).eval z - (profileInput b).eval z‖ =
        |a - b| / 2 * ‖(1 : ℂ) - z‖ := by
          rw [saturated_input_difference, norm_mul, norm_mul, hc, hz, mul_one]
    _ ≤ |a - b| / 2 * 2 := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = |a - b| := by ring

private theorem saturated_input_endpoint_distance (a b : ℝ) :
    ‖(profileInput a).eval (-1) - (profileInput b).eval (-1)‖ = |a - b| := by
  have he : (profileInput a).eval (-1) - (profileInput b).eval (-1) =
      ((-(a - b) : ℝ) : ℂ) := by
    rw [saturated_input_eval_neg_one, saturated_input_eval_neg_one]
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_neg]

private theorem saturated_completion_endpoint_sq (a : ℝ) (R : Polynomial ℂ)
    (hR : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(profileInput a).eval z‖ ^ 2 + ‖R.eval z‖ ^ 2 = 1) :
    ‖R.eval (-1)‖ ^ 2 = 2 * a - a ^ 2 := by
  have hh := hR (-1) (by simp)
  rw [saturated_input_eval_neg_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hh
  nlinarith

/-- No finite uniform Lipschitz completion constant exists even within this
single-saturation, degree-two input class.  The type is the expanded frozen G7. -/
theorem saturated_completion_not_lipschitz :
    ∀ L : ℝ, 0 ≤ L → ∃ a b : ℝ,
      0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      (∃ R S : Polynomial ℂ, BoundaryCanonical (profileInput a) R 2 ∧
        BoundaryCanonical (profileInput b) S 2) ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(profileInput a).eval z - (profileInput b).eval z‖ ≤ |a - b|) ∧
      ‖(profileInput a).eval (-1) - (profileInput b).eval (-1)‖ = |a - b| ∧
      (∀ R S : Polynomial ℂ,
        (∀ z : ℂ, ‖z‖ = 1 →
          ‖(profileInput a).eval z‖ ^ 2 + ‖R.eval z‖ ^ 2 = 1) →
        (∀ z : ℂ, ‖z‖ = 1 →
          ‖(profileInput b).eval z‖ ^ 2 + ‖S.eval z‖ ^ 2 = 1) →
        L * |a - b| < ‖R.eval (-1) - S.eval (-1)‖) := by
  intro L hL
  let u : ℝ := 1 / (4 * (L + 1))
  have hd : 0 < 4 * (L + 1) := by linarith
  have hu : 0 < u := by dsimp only [u]; exact div_pos zero_lt_one hd
  have hu1 : u < 1 := by
    dsimp only [u]
    apply (div_lt_iff₀ hd).2
    linarith
  have hprod : u * (4 * (L + 1)) = 1 := by
    dsimp only [u]
    exact one_div_mul_cancel (ne_of_gt hd)
  have hLu : 3 * L * u < 1 := by
    nlinarith [mul_nonneg hL hu.le]
  have hsmall : L * (3 * u ^ 2 / 4) < u / 4 := by
    nlinarith [mul_pos hu (show 0 < 1 - 3 * L * u by linarith)]
  let a : ℝ := u ^ 2
  let b : ℝ := u ^ 2 / 4
  have ha : 0 < a := by dsimp only [a]; exact sq_pos_of_pos hu
  have ha1 : a < 1 := by dsimp only [a]; nlinarith
  have hb : 0 < b := by dsimp only [b]; positivity
  have hb1 : b < 1 := by dsimp only [b]; nlinarith
  have hau : a = u ^ 2 := rfl
  have hbu : b = u ^ 2 / 4 := rfl
  have hab : |a - b| = 3 * u ^ 2 / 4 := by
    rw [abs_of_pos (show 0 < a - b by rw [hau, hbu]; nlinarith)]
    rw [hau, hbu]
    ring
  have hga := profile_gap_obstruction.1 a ha ha1
  have hgb := profile_gap_obstruction.1 b hb hb1
  obtain ⟨R₀, hR₀⟩ := boundaryCanonical_exists (profileInput a) 2 hga.1
    (fun z hz => (hga.2 z hz).1)
  obtain ⟨S₀, hS₀⟩ := boundaryCanonical_exists (profileInput b) 2 hgb.1
    (fun z hz => (hgb.2 z hz).1)
  refine ⟨a, b, ha, ha1, hb, hb1, ⟨R₀, S₀, hR₀, hS₀⟩,
    saturated_input_uniform_distance a b, saturated_input_endpoint_distance a b, ?_⟩
  intro R S hR hS
  have hr := saturated_completion_endpoint_sq a R hR
  have hs := saturated_completion_endpoint_sq b S hS
  have ha2 : a ^ 2 ≤ a := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1.le)]
  have hRlow : u ≤ ‖R.eval (-1)‖ := by
    nlinarith [norm_nonneg (R.eval (-1))]
  have hSup : ‖S.eval (-1)‖ ≤ 3 * u / 4 := by
    nlinarith [sq_nonneg b, norm_nonneg (S.eval (-1))]
  have hreverse : ‖R.eval (-1)‖ - ‖S.eval (-1)‖ ≤
      ‖R.eval (-1) - S.eval (-1)‖ :=
    (le_abs_self _).trans (abs_norm_sub_norm_le _ _)
  have hout : u / 4 ≤ ‖R.eval (-1) - S.eval (-1)‖ := by linarith
  rw [hab]
  exact hsmall.trans_le hout

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
