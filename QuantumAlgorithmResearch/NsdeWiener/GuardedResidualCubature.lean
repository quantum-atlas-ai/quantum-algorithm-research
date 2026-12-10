module

public import QuantumAlgorithmResearch.Concepts.Probability.ConditionalDensityBias
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Positive symmetric cubature for guarded residual coordinates

Equal-weight opposite columns reproduce every physical second moment.
When two rules agree on their quadratic approximants, their only
remaining comparison cost is their two weighted Taylor remainders.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- In a uniform symmetric column rule, the linear responses cancel
and any mixed product of two affine physical readouts retains exactly
the corresponding covariance of the column factor. -/
public theorem symmetric_column_rule_bilinear
    {I : Type*} [Fintype I] [Nonempty I]
    (x y scale : ℝ) (dx dy : I → ℝ) :
    (∑ i, ((x + scale * dx i) * (y + scale * dy i) +
      (x - scale * dx i) * (y - scale * dy i))) / (2 * (Fintype.card I : ℝ)) =
      x * y + (scale ^ 2 / (Fintype.card I : ℝ)) * ∑ i, dx i * dy i := by
  let n := (Fintype.card I : ℝ)
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have hSum :
      (∑ i, ((x + scale * dx i) * (y + scale * dy i) +
        (x - scale * dx i) * (y - scale * dy i))) =
      2 * n * (x * y) + 2 * scale ^ 2 * ∑ i, dx i * dy i := by
    calc
      _ = ∑ i, (2 * (x * y) + 2 * scale ^ 2 * (dx i * dy i)) := by
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Finset.mul_sum]
        dsimp only [n]
        ring
  rw [hSum]
  change (2 * n * (x * y) + 2 * scale ^ 2 * ∑ i, dx i * dy i) / (2 * n) =
    x * y + (scale ^ 2 / n) * ∑ i, dx i * dy i
  field_simp [hn.ne']

private theorem abs_weighted_rule_residual_le
    {I : Type*} [Fintype I] (w value quadratic budget : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hBudget : ∀ i, |value i - quadratic i| ≤ budget i) :
    |(∑ i, w i * value i) - ∑ i, w i * quadratic i| ≤ ∑ i, w i * budget i := by
  have hSum :
      (∑ i, w i * value i) - (∑ i, w i * quadratic i) =
      ∑ i, w i * (value i - quadratic i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hSum]
  simpa only [one_mul] using
    abs_weighted_centered_remainder w (fun i => value i - quadratic i)
      (fun _ => 0) (fun i => value i - quadratic i) budget 1 hw
      (fun _ => by simp) (by simp) (fun i => by simpa only [one_mul] using hBudget i)

/-- Agreeing on the quadratic approximants removes all their signed
contributions from the comparison of two finite positive rules. -/
public theorem quadratic_rule_comparison_le
    {I J : Type*} [Fintype I] [Fintype J]
    (w f p e : I → ℝ) (v g q d : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (he : ∀ i, |f i - p i| ≤ e i) (hd : ∀ j, |g j - q j| ≤ d j)
    (hMatch : (∑ i, w i * p i) = ∑ j, v j * q j) :
    |(∑ i, w i * f i) - (∑ j, v j * g j)| ≤ (∑ i, w i * e i) + ∑ j, v j * d j := by
  have hDecompose :
      (∑ i, w i * f i) - (∑ j, v j * g j) =
      ((∑ i, w i * f i) - (∑ i, w i * p i)) -
        ((∑ j, v j * g j) - (∑ j, v j * q j)) := by
    rw [hMatch]
    ring
  rw [hDecompose]
  exact (abs_sub _ _).trans
    (add_le_add (abs_weighted_rule_residual_le w f p e hw he)
      (abs_weighted_rule_residual_le v g q d hv hd))

end QuantumAlgorithmResearch.NsdeWiener
