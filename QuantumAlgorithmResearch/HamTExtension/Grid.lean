module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Set
open scoped BigOperators

namespace HamTExtension

@[expose] public noncomputable section

/-- Product giving the endpoint leverage of the half-open discrete Gram polynomial. -/
def gridLeverage (J n : ℕ) : ℝ :=
  (2 * (n : ℝ) + 1) / J * ∏ i ∈ range n, ((J : ℝ) + (i + 1)) / (J - (i + 1))

/-- On the unit interval the log ratio has derivative at least two. -/
private theorem exp_two_mul_le_ratio {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    Real.exp (2 * x) ≤ (1 + x) / (1 - x) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hd (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt f ((1 + t)⁻¹ + (1 - t)⁻¹ - 2) t := by
    have h₁ := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log
      (show 1 + t ≠ 0 by linarith [ht.1])
    have h₂ := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log
      (show 1 - t ≠ 0 by linarith [ht.2])
    convert (h₁.sub h₂).sub ((hasDerivAt_id t).const_mul 2) using 1
    · ext z
      rfl
    · simp only [Pi.add_apply, Pi.sub_apply, id_eq, zero_add, zero_sub, one_div, neg_div,
        sub_neg_eq_add, mul_one]
  have hm : MonotoneOn f (Ioo (-1 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro t ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro t ht
      rw [(hd t ht).deriv]
      have h₁ : 0 < 1 + t := by linarith [ht.1]
      have h₂ : 0 < 1 - t := by linarith [ht.2]
      field_simp
      nlinarith [sq_nonneg t]
  have h := hm (a := 0) (b := x) (by norm_num) ⟨by linarith, hx'⟩ hx
  have h₁ : 0 < 1 + x := by linarith
  have h₂ : 0 < 1 - x := by linarith
  rw [← Real.le_log_iff_exp_le (div_pos h₁ h₂), Real.log_div h₁.ne' h₂.ne']
  simpa [f, sub_nonneg] using h

/-- Exponential amplification in the half-open grid endpoint product. -/
theorem gridLeverage_exp_lower {J n : ℕ} (hn : n < J) :
    (2 * (n : ℝ) + 1) / J * Real.exp ((n : ℝ) * (n + 1) / J) ≤ gridLeverage J n := by
  have hJ : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hsum : ∑ i ∈ range n, 2 * ((i : ℝ) + 1) / J =
      (n : ℝ) * (n + 1) / J := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih (by omega), Nat.cast_succ]
      ring
  unfold gridLeverage
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← hsum, Real.exp_sum]
  apply prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
  intro i hi
  have hiJ : ((i : ℝ) + 1) < J := by exact_mod_cast (show i + 1 < J by have := mem_range.mp hi; omega)
  have hr := exp_two_mul_le_ratio
    (x := ((i : ℝ) + 1) / J) (by positivity) ((div_lt_one hJ).mpr hiJ)
  have h₁ : 2 * ((i : ℝ) + 1) / J = 2 * (((i : ℝ) + 1) / J) := by ring
  have h₂ : (1 + ((i : ℝ) + 1) / J) / (1 - ((i : ℝ) + 1) / J) =
      ((J : ℝ) + (i + 1)) / (J - (i + 1)) := by
    field_simp [hJ.ne', (sub_pos.mpr hiJ).ne']
  rwa [← h₁, h₂] at hr

/-- Replacing queries individually bounds the distance after (q) oracle calls.
The maps include the interleaving unitaries and may depend on the call index. -/
theorem query_hybrid {E : Type*} [NormedAddCommGroup E] (u v : ℕ → E → E)
    (x y : ℕ → E) (μ : ℝ)
    (hx : ∀ k, x (k+1) = u k (x k))
    (hy : ∀ k, y (k+1) = v k (y k))
    (h0 : x 0 = y 0)
    (hu : ∀ k, LipschitzWith 1 (u k))
    (hclose : ∀ k, ‖u k (y k) - v k (y k)‖ ≤ 2 * μ) (q : ℕ) :
    ‖x q - y q‖ ≤ 2 * (q : ℝ) * μ := by
  induction q with
  | zero => simp [h0]
  | succ q ih =>
    have hl := (hu q).dist_le_mul (x q) (y q)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hl
    calc
      _ = ‖u q (x q) - v q (y q)‖ := by rw [hx, hy]
      _ ≤ ‖u q (x q) - u q (y q)‖ + ‖u q (y q) - v q (y q)‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ 2 * (q : ℝ) * μ + 2 * μ := add_le_add (hl.trans ih) (hclose q)
      _ = _ := by push_cast; ring

/-- The two-instance hybrid estimate converts endpoint leverage into a query lower bound.
Here (I_h) is the area of the normalized witness and (P) is its peak squared. -/
theorem uniform_grid_query_bound {J n q : ℕ} {A ε I_h P : ℝ}
    (hJ : n < J) (hA : 0 < A) (hε : 0 < ε) (hI : 0 < I_h) (hP : 0 < P)
    (harea : 1 / (8 * (2 * (n : ℝ)) ^ 2) ≤ I_h)
    (hpeak : gridLeverage J n ≤ P)
    (hhybrid : ε ≤ 2 * (q : ℝ) * (2 * ε / (A * I_h * P))) :
    A * (2 * (n : ℝ) + 1) / (32 * (2 * (n : ℝ)) ^ 2 * J) *
      Real.exp ((n : ℝ) * (n + 1) / J) ≤ q := by
  have hden : 0 < A * I_h * P := by positivity
  have hquery : A * I_h * P / 4 ≤ (q : ℝ) := by
    rw [← mul_div_assoc, le_div_iff₀ hden] at hhybrid
    apply (div_le_iff₀ (show 0 < (4 : ℝ) by norm_num)).mpr
    exact (mul_le_mul_iff_right₀ hε).mp (by linarith only [hhybrid])
  have hl := (gridLeverage_exp_lower hJ).trans hpeak
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hprod := mul_le_mul harea hl (by positivity) hI.le
  calc
    _ = A * ((1 / (8 * (2 * (n : ℝ))^2)) *
        ((2 * (n : ℝ) + 1) / J * Real.exp ((n : ℝ) * (n + 1) / J))) / 4 := by ring
    _ ≤ A * (I_h * P) / 4 := by gcongr
    _ ≤ _ := by simpa only [mul_assoc] using hquery

end

end HamTExtension
