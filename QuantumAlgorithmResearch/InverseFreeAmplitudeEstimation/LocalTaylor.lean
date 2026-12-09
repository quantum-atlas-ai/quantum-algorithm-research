import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Local Hilbert-norm linearization

A nonzero vector and a perturbation of at most half its length give an explicit
quadratic error for the real-linear term of the Hilbert norm. An additional
vector remainder is charged by its full norm. The positive denominator is
derived from these hypotheses, not supplied as a correctness certificate.

These are scalar representation bridges for the local estimation route. They
do not assert a matrix-gradient identity, an oracle implementation, or a
success probability for the full amplitude-estimation algorithm.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

/-- The Hilbert norm lies above its linearization, with quadratic error at most
`‖y‖ ^ 2 / ‖x‖` when the perturbation has at most half the base length. -/
theorem norm_add_linearization
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (hx : 0 < ‖x‖) (hy : ‖y‖ ≤ ‖x‖ / 2) :
    0 ≤ ‖x + y‖ - ‖x‖ - (inner ℂ x y).re / ‖x‖ ∧
    ‖x + y‖ - ‖x‖ - (inner ℂ x y).re / ‖x‖ ≤ ‖y‖ ^ 2 / ‖x‖ := by
  let a : ℝ := ‖x‖
  let b : ℝ := ‖x + y‖
  let t : ℝ := ‖y‖
  let u : ℝ := (inner ℂ x y).re / a
  have ha : 0 < a := hx
  have ht_half : t ≤ a / 2 := hy
  have hcs : |(inner ℂ x y).re| ≤ t * a := by
    simpa only [a, t, mul_comm] using
      (Complex.abs_re_le_norm (inner ℂ x y)).trans (norm_inner_le_norm x y)
  have hu_abs : |u| ≤ t := by
    dsimp only [u]
    rw [abs_div, abs_of_pos ha]
    exact (div_le_iff₀ ha).mpr hcs
  have hu_mul : u * a = (inner ℂ x y).re := by
    dsimp only [u]
    exact div_mul_cancel₀ _ ha.ne'
  have hu_sq : u ^ 2 ≤ t ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    simpa only [sq_abs] using h
  have htriangle : a ≤ b + t := by
    simpa only [add_sub_cancel_right] using norm_sub_le (x + y) y
  have hden : a ≤ b + a + u := by
    have hu_lower := (abs_le.mp hu_abs).1
    linarith only [ht_half, htriangle, hu_lower]
  have hden_pos : 0 < b + a + u := ha.trans_le hden
  have hsq : b ^ 2 = a ^ 2 + 2 * (inner ℂ x y).re + t ^ 2 :=
    norm_add_sq (𝕜 := ℂ) x y
  have hfactor : (b - a - u) * (b + a + u) = t ^ 2 - u ^ 2 := by
    nlinarith only [hsq, hu_mul]
  have hproduct_nonneg : 0 ≤ (b - a - u) * (b + a + u) := by
    rw [hfactor]
    exact sub_nonneg.mpr hu_sq
  have hres_nonneg : 0 ≤ b - a - u :=
    (mul_nonneg_iff_of_pos_right hden_pos).mp hproduct_nonneg
  have hbound : (b - a - u) * a ≤ t ^ 2 := by
    calc
      (b - a - u) * a ≤ (b - a - u) * (b + a + u) :=
        mul_le_mul_of_nonneg_left hden hres_nonneg
      _ = t ^ 2 - u ^ 2 := hfactor
      _ ≤ t ^ 2 := sub_le_self _ (sq_nonneg u)
  exact ⟨hres_nonneg, (le_div_iff₀ ha).mpr hbound⟩

/-- An extra Hilbert-space remainder contributes at most its norm to the same
quadratic linearization error. -/
theorem norm_add_linearization_with_remainder
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y r : E) (hx : 0 < ‖x‖) (hy : ‖y‖ ≤ ‖x‖ / 2) :
    |‖x + y + r‖ - ‖x‖ - (inner ℂ x y).re / ‖x‖| ≤
      ‖y‖ ^ 2 / ‖x‖ + ‖r‖ := by
  have hlinear := norm_add_linearization x y hx hy
  have hperturb : |‖x + y + r‖ - ‖x + y‖| ≤ ‖r‖ := by
    simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (x + y + r) (x + y)
  calc
    |‖x + y + r‖ - ‖x‖ - (inner ℂ x y).re / ‖x‖| =
        |(‖x + y + r‖ - ‖x + y‖) +
          (‖x + y‖ - ‖x‖ - (inner ℂ x y).re / ‖x‖)| := by
      congr 1
      ring
    _ ≤ |‖x + y + r‖ - ‖x + y‖| +
        |‖x + y‖ - ‖x‖ - (inner ℂ x y).re / ‖x‖| := abs_add_le _ _
    _ ≤ ‖r‖ + ‖y‖ ^ 2 / ‖x‖ := add_le_add hperturb (by
      rw [abs_of_nonneg hlinear.1]
      exact hlinear.2)
    _ = ‖y‖ ^ 2 / ‖x‖ + ‖r‖ := add_comm _ _

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
