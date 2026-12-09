module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!

# Quadratic field budget from oriented loss incidence
-/

set_option autoImplicit false

open scoped BigOperators

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFHeatLocalizedOuter

private theorem square_sum_by_endpoint {E S : Type*} [Fintype E] [Fintype S]
    [DecidableEq S] (endpoint : E → S) (f : S → ℝ) :
    (∑ e, f (endpoint e) ^ 2) =
      ∑ s, ((Finset.univ.filter (fun e => endpoint e = s)).card : ℝ) * f s ^ 2 := by
  have hf := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset E)
    (Finset.univ : Finset S) endpoint (fun e => f (endpoint e) ^ 2)
  simp only [Finset.mem_univ, Finset.filter_true] at hf
  rw [← hf]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = ∑ e ∈ Finset.univ.filter (fun e => endpoint e = s), f s ^ 2 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [(Finset.mem_filter.mp he).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem edge_quadratic_bound (a w x y : ℝ) (ha : 0 < a) :
    2 * w * |x| * |y| ≤ a * x ^ 2 + (w ^ 2 / a) * y ^ 2 := by
  apply le_of_mul_le_mul_right _ ha
  calc
    (2 * w * |x| * |y|) * a ≤ (a * |x|) ^ 2 + (w * |y|) ^ 2 := by
      nlinarith only [sq_nonneg (a * |x| - w * |y|)]
    _ = (a * x ^ 2) * a + w ^ 2 * y ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    _ = (a * x ^ 2 + (w ^ 2 / a) * y ^ 2) * a := by
      rw [add_mul, mul_right_comm (w ^ 2 / a) (y ^ 2) a, div_mul_cancel₀ _ ha.ne']

/-- The outgoing loss budget absorbs the source end of the symmetric
flip form. Only the incoming degree multiplies the remaining quadratic
field cost. -/
theorem oriented_heat_form_le {E S : Type*} [Fintype E] [Fintype S] [DecidableEq S]
    (src dst : E → S) (loss f : S → ℝ) (weight : E → ℝ)
    (T β N W : ℝ) (hT : 0 < T) (hβ : 0 < β)
    (hout : ∀ s, ((Finset.univ.filter (fun e => src e = s)).card : ℝ) * T ≤ loss s)
    (hin : ∀ s, ((Finset.univ.filter (fun e => dst e = s)).card : ℝ) ≤ N)
    (hW : ∀ e, weight e ≤ W) :
    (∑ e, 2 * weight e * |f (src e)| * |f (dst e)|) - β * (∑ s, loss s * f s ^ 2) ≤
      (W ^ 2 * N / (β * T)) * ∑ s, f s ^ 2 := by
  have hmass : 0 < β * T := mul_pos hβ hT
  have hsrc :
      (∑ e, (β * T) * f (src e) ^ 2) ≤ β * ∑ s, loss s * f s ^ 2 := calc
    _ = ∑ s, (β * T) * (((Finset.univ.filter (fun e => src e = s)).card : ℝ) *
        f s ^ 2) := by rw [← Finset.mul_sum, square_sum_by_endpoint, Finset.mul_sum]
    _ ≤ ∑ s, β * (loss s * f s ^ 2) := Finset.sum_le_sum fun s _ => by
      calc
        _ = β * ((((Finset.univ.filter (fun e => src e = s)).card : ℝ) * T) *
            f s ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hout s) (sq_nonneg (f s))) hβ.le
    _ = _ := by rw [Finset.mul_sum]
  have hdst :
      (∑ e, (W ^ 2 / (β * T)) * f (dst e) ^ 2) ≤
        (W ^ 2 * N / (β * T)) * ∑ s, f s ^ 2 := calc
    _ = (W ^ 2 / (β * T)) * ∑ s,
        ((Finset.univ.filter (fun e => dst e = s)).card : ℝ) * f s ^ 2 := by
      rw [← Finset.mul_sum, square_sum_by_endpoint]
    _ ≤ (W ^ 2 / (β * T)) * ∑ s, N * f s ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg W) hmass.le)
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hin s) (sq_nonneg (f s))
    _ = _ := by rw [← Finset.mul_sum]; ring
  apply (sub_le_iff_le_add).2
  calc
    _ ≤ ∑ e, ((β * T) * f (src e) ^ 2 + (W ^ 2 / (β * T)) * f (dst e) ^ 2) :=
      Finset.sum_le_sum fun e _ => by
        have hw := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hW e) (by norm_num : (0 : ℝ) ≤ 2))
            (abs_nonneg (f (src e)))) (abs_nonneg (f (dst e)))
        exact hw.trans (edge_quadratic_bound _ _ _ _ hmass)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, add_comm]
      exact add_le_add hdst hsrc

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFHeatLocalizedOuter
