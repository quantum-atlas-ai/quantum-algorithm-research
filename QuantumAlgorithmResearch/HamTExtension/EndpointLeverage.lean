module

public import QuantumAlgorithmResearch.HamTExtension.Grid
public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators Nat

namespace HamTExtension

public noncomputable section

/-- The rising part of the endpoint leverage product, with real factorials. -/
private theorem rising_product (J n : ℕ) :
    ∏ i ∈ range n, ((J : ℝ) + (i+1)) = ((J+n)! : ℝ) / (J ! : ℝ) := by
  induction n with
  | zero => simp [Nat.factorial_ne_zero]
  | succ n ih =>
    rw [prod_range_succ, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

/-- The falling part of the product, excluding the boundary point (J). -/
private theorem falling_product {J n : ℕ} (hn : n < J) :
    ∏ i ∈ range n, ((J : ℝ) - (i+1)) = ((J-1)! : ℝ) / ((J-n-1)! : ℝ) := by
  induction n with
  | zero => simp [Nat.factorial_ne_zero]
  | succ n ih =>
    rw [prod_range_succ, ih (by omega)]
    have hidx : J-n-1 = (J-(n+1)-1)+1 := by omega
    rw [hidx, Nat.factorial_succ]
    push_cast
    have hfac : ((J-(n+1)-1)! : ℝ) ≠ 0 := by positivity
    have hdiff : ((J-(n+1)-1 : ℕ) : ℝ) + 1 = (J : ℝ) - (n + 1) := by
      push_cast [Nat.cast_sub (show n+1 ≤ J by omega),
        Nat.cast_sub (show 1 ≤ J-(n+1) by omega)]
      ring
    rw [hdiff]
    have hpos : (0 : ℝ) < (J : ℝ) - (n+1) := by
      exact sub_pos.mpr (by exact_mod_cast hn)
    field_simp

/-- The binomial endpoint leverage equals the S198 finite product. -/
theorem gridLeverage_eq_binomial {J n : ℕ} (hn : n < J) :
    gridLeverage J n =
      ((J+n).choose n : ℝ)^2 / ((Nat.choose (2*n) n : ℝ) * ((J+n).choose (2*n+1) : ℝ)) := by
  have hJ : 0 < J := by omega
  have hA : n ≤ J+n := by omega
  have hB : n ≤ 2*n := by omega
  have hC : 2*n+1 ≤ J+n := by omega
  have hsub : J+n-(2*n+1) = J-n-1 := by omega
  have hJfac : (J ! : ℝ) = (J : ℝ) * ((J-1)! : ℝ) := by
    nth_rw 1 [← Nat.sub_add_cancel (Nat.one_le_of_lt hJ)]
    rw [Nat.factorial_succ]
    push_cast
    have h : ((J-1 : ℕ) : ℝ) + 1 = J := by
      rw [Nat.cast_sub (Nat.one_le_of_lt hJ)]
      simp
    rw [h]
  unfold gridLeverage
  rw [prod_div_distrib, rising_product, falling_product hn,
    Nat.cast_choose ℝ hA, Nat.cast_choose ℝ hB, Nat.cast_choose ℝ hC, hsub]
  rw [show J+n-n = J by omega, show 2*n-n = n by omega, Nat.factorial_succ (2*n)]
  push_cast
  have hfac (k : ℕ) : (k ! : ℝ) ≠ 0 := by positivity
  have hJ' : (J : ℝ) ≠ 0 := by positivity
  have h2n : (2 : ℝ)*n+1 ≠ 0 := by positivity
  field_simp [hfac, hJ', h2n]
  rw [hJfac]

end

end HamTExtension
