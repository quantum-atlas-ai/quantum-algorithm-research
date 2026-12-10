module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!

# Heat-frame bounds with orientation weighted by loss gaps
-/

set_option autoImplicit false

open scoped BigOperators

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFWeightedLossGap

private theorem edge_young (a v x y β : ℝ) (hβ : 0 < β) :
    2 * a * |v| * |x| * |y| ≤ (β / 2) * x ^ 2 + (2 * a ^ 2 / β) * v ^ 2 * y ^ 2 := by
  apply le_of_mul_le_mul_right _ hβ
  calc
    _ = 2 * (β * |x|) * (a * |v| * |y|) := by ring
    _ ≤ (β * |x|) ^ 2 / 2 + 2 * (a * |v| * |y|) ^ 2 := by
      nlinarith only [sq_nonneg (β * |x| - 2 * (a * |v| * |y|))]
    _ = _ := by
      simp only [mul_pow, sq_abs]
      rw [add_mul, show (2 * a ^ 2 / β * v ^ 2 * y ^ 2) * β =
          (2 * a ^ 2 / β * β) * v ^ 2 * y ^ 2 by ring,
        div_mul_cancel₀ _ hβ.ne']
      ring

/-- A flip form whose magnitudes carry the loss gap has a dissipative
quadratic bound. The source budget is charged by the weighted outgoing
loss, and the destination budget is charged by the gap-weighted squares
of the transverse fields. Zero gaps contribute zero. -/
theorem weighted_loss_gap_form_le {I : Type*} [Fintype I]
    (gap field : I → I → ℝ) (D f : I → ℝ)
    (a β C : ℝ) (hβ : 0 < β)
    (hgap : ∀ s t, 0 ≤ gap s t)
    (hout : ∀ s, (∑ t, gap s t) ≤ 2 * D s)
    (hin : ∀ t, (∑ s, gap s t * field s t ^ 2) ≤ C) :
    (∑ s, ∑ t, gap s t * (2 * a * |field s t| * |f s| * |f t|)) -
        β * (∑ s, D s * f s ^ 2) ≤
      (2 * a ^ 2 / β) * C * (∑ s, f s ^ 2) := by
  let b := 2 * a ^ 2 / β
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg a)) hβ.le
  have hout' :
      (∑ s, ∑ t, gap s t * ((β / 2) * f s ^ 2)) ≤ β * (∑ s, D s * f s ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    rw [← Finset.sum_mul]
    calc
      _ ≤ (2 * D s) * ((β / 2) * f s ^ 2) :=
        mul_le_mul_of_nonneg_right (hout s) (mul_nonneg (half_pos hβ).le (sq_nonneg _))
      _ = _ := by ring
  have hin' :
      (∑ s, ∑ t, gap s t * (b * field s t ^ 2 * f t ^ 2)) ≤ b * C * (∑ t, f t ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    calc
      _ = ∑ s, (gap s t * field s t ^ 2) * (b * f t ^ 2) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = (∑ s, gap s t * field s t ^ 2) * (b * f t ^ 2) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ C * (b * f t ^ 2) :=
        mul_le_mul_of_nonneg_right (hin t) (mul_nonneg hb (sq_nonneg _))
      _ = _ := by ring
  apply (sub_le_iff_le_add).2
  calc
    _ ≤ ∑ s, ∑ t, gap s t * ((β / 2) * f s ^ 2 + b * field s t ^ 2 * f t ^ 2) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (edge_young a (field s t) (f s) (f t) β hβ) (hgap s t)
    _ = (∑ s, ∑ t, gap s t * ((β / 2) * f s ^ 2)) +
        (∑ s, ∑ t, gap s t * (b * field s t ^ 2 * f t ^ 2)) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add hin' hout'

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFWeightedLossGap
