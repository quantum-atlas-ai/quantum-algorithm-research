module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Extrapolation on a subset of a regular grid
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Finset
open scoped BigOperators

public section

/-- The normalized grid has endpoints minus one and one. -/
@[expose] noncomputable def interpolationGrid (n : ℕ) (j : Fin (12 * (n + 1))) : ℝ :=
  -1 + (2 / ((12 * (n + 1) - 1 : ℕ) : ℝ)) * (j.val : ℝ)

/-- The evaluated Lagrange basis at the extrapolation point, for an increasing list of nodes. -/
noncomputable def interpolationWeight {n : ℕ} (node : Fin (n + 1) → ℝ)
    (endpoint : ℝ) (i : Fin (n + 1)) : ℝ :=
  (Lagrange.basis univ node i).eval endpoint

/-- Sorted grid indices differ by at least the distance between their ranks. -/
private theorem rank_gap {n m : ℕ} (j : Fin (n + 1) ↪o Fin m)
    {i l : Fin (n + 1)} (h : i ≤ l) : (j i).val + (l.val - i.val) ≤ (j l).val := by
  suffices ∀ (t : ℕ) (ht : t < n + 1), i.val ≤ t →
      (j i).val + (t - i.val) ≤ (j ⟨t, ht⟩).val from this l.val l.isLt h
  intro t
  induction t with
  | zero =>
    intro ht hi
    have he : i = ⟨0, ht⟩ := Fin.ext (show i.val = 0 by omega)
    rw [he]
    simp
  | succ t ih =>
    intro ht hi
    by_cases hi' : i.val ≤ t
    · have ht' : t < n + 1 := by omega
      have ha := ih ht' hi'
      have hb := j.strictMono (show (⟨t, ht'⟩ : Fin (n + 1)) < ⟨t + 1, ht⟩ by
        exact Nat.lt_succ_self t)
      change (j ⟨t, ht'⟩).val < (j ⟨t + 1, ht⟩).val at hb
      omega
    · have he : i = ⟨t + 1, ht⟩ := Fin.ext (show i.val = t + 1 by omega)
      rw [he]
      simp

/-- The product of nonzero rank distances to the i-th node consists of two factorials. -/
private theorem rank_gap_product (n : ℕ) (i : Fin (n + 1)) :
    (∏ j ∈ (univ : Finset (Fin (n + 1))).erase i, |(i.val : ℝ) - j.val|) =
      (i.val.factorial : ℝ) * ((n - i.val).factorial : ℝ) := by
  have h₁ : ∀ t ∈ range i.val, ((i.val - t : ℕ) : ℝ) =
      (((i.val - 1 - t) + 1 : ℕ) : ℝ) := by
    intro t ht
    have := mem_range.mp ht
    norm_cast
    omega
  have h₂ : ∀ f : Fin (n + 1) → ℝ,
      (∏ j ∈ (univ : Finset (Fin (n + 1))).erase i, f j) =
        ∏ j : Fin n, f (i.succAbove j) := by
    intro f
    rw [Fin.univ_succAbove n i, Finset.erase_cons, Finset.prod_map]
    rfl
  rw [h₂]
  let gap (t : ℕ) : ℝ := if t < i.val then (i.val - t : ℕ) else (t + 1 - i.val : ℕ)
  have hg (j : Fin n) : |(i.val : ℝ) - (i.succAbove j).val| = gap j.val := by
    by_cases hj : j.val < i.val
    · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
      simp only [gap, ite_eq_left hj, Fin.val_castSucc]
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj.le)), Nat.cast_sub hj.le]
    · have hj' : i.val ≤ j.val := by omega
      rw [Fin.succAbove_of_le_castSucc _ _ hj']
      simp only [gap, ite_eq_right hj, Fin.val_succ]
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast show i.val ≤ j.val + 1 by omega)),
        Nat.cast_sub (by omega)]
      push_cast
      ring
  simp_rw [hg, Fin.prod_univ_eq_prod_range]
  conv_lhs => rw [show n = i.val + (n - i.val) by omega, prod_range_add]
  congr 1
  · calc
      _ = ∏ t ∈ range i.val, (((i.val - 1 - t) + 1 : ℕ) : ℝ) := by
        apply prod_congr rfl
        intro t ht
        simp only [gap, ite_eq_left (mem_range.mp ht), h₁ t ht]
      _ = ∏ t ∈ range i.val, ((t + 1 : ℕ) : ℝ) :=
        prod_range_reflect (fun t => ((t + 1 : ℕ) : ℝ)) i.val
      _ = _ := by norm_cast; rw [prod_range_add_one_eq_factorial]
  · calc
      _ = ∏ t ∈ range (n - i.val), ((t + 1 : ℕ) : ℝ) := by
        apply prod_congr rfl
        intro t _
        simp only [gap, ite_eq_right (show ¬ i.val + t < i.val by omega)]
        congr 1
        omega
      _ = _ := by norm_cast; rw [prod_range_add_one_eq_factorial]

/-- The sum of absolute Lagrange weights for any sorted n+1 nodes of the prescribed grid
is at most (24e(R+1))^n. -/
theorem grid_interpolation_weights (n : ℕ) (hn : 0 < n)
    (nodes : Fin (n + 1) ↪o Fin (12 * (n + 1))) (R endpoint : ℝ)
    (hR : 0 ≤ R) (he : |endpoint| ≤ R) :
    (∑ i, |interpolationWeight (interpolationGrid n ∘ nodes) endpoint i|) ≤
      (24 * Real.exp 1 * (R + 1)) ^ n := by
  let m := 12 * (n + 1) - 1
  let d : ℝ := 2 / m
  let z := interpolationGrid n ∘ nodes
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hd : 0 < d := by positivity
  have hz (i : Fin (n + 1)) : z i = -1 + d * ((nodes i).val : ℝ) := rfl
  have hNode (i : Fin (n + 1)) : |z i| ≤ 1 := by
    have hi : ((nodes i).val : ℝ) ≤ m := by
      exact_mod_cast (show (nodes i).val ≤ m by dsimp [m]; have := (nodes i).isLt; omega)
    have hh := mul_le_mul_of_nonneg_left hi hd.le
    have hdm : d * m = 2 := by dsimp [d]; field_simp
    have hnon : 0 ≤ d * ((nodes i).val : ℝ) := by positivity
    rw [hz, abs_le]
    constructor <;> linarith
  have hDiff (i j : Fin (n + 1)) :
      d * |(i.val : ℝ) - j.val| ≤ |z i - z j| := by
    suffices h : ∀ i j : Fin (n + 1), j ≤ i →
        d * |(i.val : ℝ) - j.val| ≤ |z i - z j| by
      rcases le_total j i with hj | hj
      · exact h i j hj
      · simpa only [abs_sub_comm] using h j i hj
    intro a b hab
    have h := rank_gap nodes hab
    have hcast : ((nodes b).val : ℝ) + ((a.val : ℝ) - b.val) ≤ (nodes a).val := by
      have hc : b.val ≤ a.val := hab
      exact_mod_cast (show (nodes b).val + (a.val - b.val) ≤ (nodes a).val from h)
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast show b.val ≤ a.val from hab))]
    refine (mul_le_mul_of_nonneg_left (show (a.val : ℝ) - b.val ≤
      (nodes a).val - (nodes b).val by linarith) hd.le).trans ?_
    rw [hz, hz, show -1 + d * ((nodes a).val : ℝ) - (-1 + d * ((nodes b).val : ℝ)) =
      d * ((nodes a).val - (nodes b).val) by ring]
    exact le_abs_self _
  have hSingle (i : Fin (n + 1)) :
      |interpolationWeight z endpoint i| ≤
        ((R + 1) / d) ^ n / ((i.val.factorial : ℝ) * (n - i.val).factorial) := by
    let s := (univ : Finset (Fin (n + 1))).erase i
    have hs : s.card = n := by simp [s]
    have hNum : (∏ j ∈ s, |endpoint - z j|) ≤ (R + 1) ^ n := by
      calc
        _ ≤ ∏ _j ∈ s, (R + 1) := prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ =>
          (abs_sub _ _).trans (add_le_add he (hNode j)))
        _ = _ := by rw [prod_const, hs]
    have hDen : d ^ n * ((i.val.factorial : ℝ) * (n - i.val).factorial) ≤
        ∏ j ∈ s, |z i - z j| := by
      rw [← rank_gap_product n i]
      change d ^ n * (∏ j ∈ s, |(i.val : ℝ) - j.val|) ≤ _
      nth_rewrite 1 [← hs]
      rw [← prod_const, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hDiff i j)
    have hp : 0 < d ^ n * ((i.val.factorial : ℝ) * (n - i.val).factorial) := by positivity
    unfold interpolationWeight Lagrange.basis Lagrange.basisDivisor
    simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, abs_prod, abs_mul, abs_inv]
    change (∏ j ∈ s, |z i - z j|⁻¹ * |endpoint - z j|) ≤ _
    rw [prod_mul_distrib, prod_inv_distrib, mul_comm, ← div_eq_mul_inv, div_pow, div_div]
    exact div_le_div₀ (by positivity) hNum hp hDen
  calc
    _ ≤ ∑ i : Fin (n + 1), ((R + 1) / d) ^ n *
        (n.choose i.val : ℝ) / n.factorial := by
      apply sum_le_sum
      intro i _
      refine (hSingle i).trans_eq ?_
      have hf : (n.choose i.val : ℝ) * i.val.factorial * (n - i.val).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show i.val ≤ n by omega)
      field_simp
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hf.symm
    _ = (2 * ((R + 1) / d)) ^ n / n.factorial := by
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, ← mul_sum,
        Fin.sum_univ_eq_sum_range (fun i => (n.choose i : ℝ)) (n + 1),
        ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      simp only [mul_pow]
      ring
    _ ≤ (24 * Real.exp 1 * (R + 1)) ^ n := by
      have hmr : (m : ℝ) ≤ 24 * n := by
        exact_mod_cast (show m ≤ 24 * n by dsimp [m]; omega)
      have hBase : 2 * ((R + 1) / d) ≤ (24 * (R + 1)) * n := by
        have hh := mul_le_mul_of_nonneg_left hmr (show 0 ≤ R + 1 by positivity)
        dsimp [d]
        calc
          _ = (R + 1) * (m : ℝ) := by field_simp
          _ ≤ _ := by linarith
      calc
        _ ≤ ((24 * (R + 1)) * n) ^ n / n.factorial :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hBase _) (by positivity)
        _ = (24 * (R + 1)) ^ n * ((n : ℝ) ^ n / n.factorial) := by rw [mul_pow, mul_div_assoc]
        _ ≤ (24 * (R + 1)) ^ n * Real.exp n :=
          mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n)
            (by positivity)
        _ = _ := by
          rw [show Real.exp (n : ℝ) = Real.exp 1 ^ n by
            rw [← Real.exp_nat_mul, mul_one], ← mul_pow]
          ring

/-- A Taylor polynomial is evaluated from any selected n+1 grid nodes, with the same weight
bound for every selection. -/
theorem grid_polynomial_eval_bound (n : ℕ) (hn : 0 < n)
    (nodes : Fin (n + 1) ↪o Fin (12 * (n + 1))) (R endpoint U : ℝ)
    (hR : 0 ≤ R) (he : |endpoint| ≤ R) (hU : 0 ≤ U)
    (P : Polynomial ℝ) (hP : P.degree < (n + 1 : ℕ))
    (hNodes : ∀ j, |P.eval (interpolationGrid n (nodes j))| ≤ U) :
    |P.eval endpoint| ≤ (24 * Real.exp 1 * (R + 1)) ^ n * U := by
  let z := interpolationGrid n ∘ nodes
  have hz : Function.Injective z := by
    apply Function.Injective.comp _ nodes.injective
    intro i j h
    have hd : 0 < (2 / ((12 * (n + 1) - 1 : ℕ) : ℝ)) := by
      have hpos : 0 < 12 * (n + 1) - 1 := by omega
      exact div_pos (by norm_num) (by exact_mod_cast hpos)
    unfold interpolationGrid at h
    have heq := (mul_left_cancel₀ (ne_of_gt hd)) (add_left_cancel h)
    exact Fin.ext (by exact_mod_cast heq)
  have hEval : P.eval endpoint = ∑ j, P.eval (z j) * interpolationWeight z endpoint j := by
    have h := Lagrange.eq_interpolate (s := univ) (f := P) hz.injOn
      (by simpa using hP)
    have hh := congrArg (Polynomial.eval endpoint) h
    simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, interpolationWeight] using hh
  rw [hEval]
  calc
    _ ≤ ∑ j, |P.eval (z j) * interpolationWeight z endpoint j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |interpolationWeight z endpoint j| * U := by
      apply sum_le_sum
      intro j _
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hNodes j) (abs_nonneg _)
    _ = (∑ j, |interpolationWeight z endpoint j|) * U := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (grid_interpolation_weights n hn nodes R endpoint hR he) hU

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
