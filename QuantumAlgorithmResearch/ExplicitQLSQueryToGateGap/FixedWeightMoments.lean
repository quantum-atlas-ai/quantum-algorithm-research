module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Qatlib.Concepts.SketchArith.SketchBuild.FiniteBoundedDifferences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

Exponential moments for a row drawn uniformly from a fixed-weight slice.
-/

@[expose] public section

open Finset
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.FixedWeightMoments

/-- The uniform average over all rows with exactly `k` positive entries. -/
noncomputable def mean {m : ℕ} (k : ℕ) (f : Finset (Fin m) → ℝ) : ℝ :=
  (∑ x ∈ (univ : Finset (Fin m)).powersetCard k, f x) / m.choose k

private theorem descFactorial_cross (m k r : ℕ) (hk : k ≤ m) (hr : r ≤ k) :
    (k.descFactorial r : ℝ) * (m : ℝ) ^ r ≤
      (m.descFactorial r : ℝ) * (k : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hf : ((k - r : ℕ) : ℝ) * m ≤ ((m - r : ℕ) : ℝ) * k := by
      rw [Nat.cast_sub (by omega : r ≤ k), Nat.cast_sub (by omega : r ≤ m)]
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
      nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) (sub_nonneg.mpr hkm)]
    calc
      _ = ((k - r : ℕ) : ℝ) * m * ((k.descFactorial r : ℝ) * (m : ℝ) ^ r) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
        ring
      _ ≤ ((m - r : ℕ) : ℝ) * k * ((m.descFactorial r : ℝ) * (k : ℝ) ^ r) :=
        mul_le_mul hf (ih (by omega)) (by positivity) (by positivity)
      _ = _ := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
        ring

/-- The chance that a uniform `k`-subset contains an entire specified set is
at most the corresponding chance under independent Bernoulli sampling. -/
theorem mean_contains_le {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (s : Finset (Fin m)) :
    mean k (fun x => if s ⊆ x then 1 else 0) ≤ ((k : ℝ) / m) ^ s.card := by
  let r := s.card
  by_cases hr : r ≤ k
  · have hrm : r ≤ m := hr.trans hk
    have hk0 : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hr0 : (0 : ℝ) < m.choose r := by exact_mod_cast Nat.choose_pos hrm
    have hc := Finset.card_filter_powersetCard_subset s univ k (subset_univ s) hr
    unfold mean
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hc, card_univ,
      Fintype.card_fin, div_pow]
    have hf := descFactorial_cross m k r hk hr
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc] at hf
    have hf' := (mul_le_mul_iff_right₀ (show (0 : ℝ) < r.factorial by
      exact_mod_cast Nat.factorial_pos r)).mp hf
    have hmul : (m.choose k : ℝ) * (k.choose r : ℝ) =
        (m.choose r : ℝ) * ((m - r).choose (k - r) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := m) hr
    apply (div_le_div_iff₀ hk0 (pow_pos hm0 r)).2
    apply (mul_le_mul_iff_right₀ hr0).mp
    calc
      _ = (m.choose k : ℝ) * ((k.choose r : ℝ) * (m : ℝ) ^ r) := by
        rw [← mul_assoc, ← hmul, mul_assoc]
      _ ≤ (m.choose k : ℝ) * ((m.choose r : ℝ) * (k : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left hf' hk0.le
      _ = _ := by ring
  · have hz : (∑ x ∈ (univ : Finset (Fin m)).powersetCard k,
        if s ⊆ x then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have he : x.card = k := (mem_powersetCard.mp hx).2
      exact ite_eq_right (fun hs => hr (he ▸ card_le_card hs))
    rw [mean, hz, zero_div]
    positivity

private theorem prod_indicators {m : ℕ} (s x : Finset (Fin m)) (a : Fin m → ℝ) :
    (∏ j ∈ s, if j ∈ x then a j else 0) = if s ⊆ x then ∏ j ∈ s, a j else 0 := by
  by_cases h : s ⊆ x
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun j hj => ite_eq_left (h hj)
  · rw [ite_eq_right h]
    obtain ⟨j, hjs, hjx⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hjs (ite_eq_right hjx)

/-- For nonnegative weights, a fixed-weight row's generating function is
dominated by the product for independent coordinates with the same marginal. -/
theorem mean_product_le {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    (s : Finset (Fin m)) (a : Fin m → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    mean k (fun x => ∏ j ∈ s, (1 + if j ∈ x then a j else 0)) ≤
      ∏ j ∈ s, (1 + ((k : ℝ) / m) * a j) := by
  let p := (k : ℝ) / m
  let f (t : Finset (Fin m)) := ∏ j ∈ t, a j
  calc
    _ = ∑ t ∈ s.powerset, mean k (fun x => if t ⊆ x then 1 else 0) * f t := by
      simp only [mean, Finset.prod_one_add, prod_indicators, div_eq_mul_inv]
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      have h (x : Finset (Fin m)) :
          (if t ⊆ x then f t else 0) = (if t ⊆ x then 1 else 0) * f t := by split <;> simp
      simp_rw [show (∏ j ∈ t, a j) = f t from rfl, h, ← Finset.sum_mul]
      ring
    _ ≤ ∑ t ∈ s.powerset, p ^ t.card * f t := by
      apply Finset.sum_le_sum
      intro t ht
      exact mul_le_mul_of_nonneg_right (mean_contains_le hm hk t)
        (Finset.prod_nonneg fun j hj => ha j (mem_powerset.mp ht hj))
    _ = _ := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem bernoulli_moment (p u : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * Real.exp (u * (0 - p)) + p * Real.exp (u * (1 - p)) ≤
      Real.exp (u ^ 2 / 8) := by
  let law : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist Bool := {
    prob := fun b => if b then p else 1 - p
    nonneg := fun b => by cases b <;> simp [hp, sub_nonneg.mpr hp1]
    sum_one := by simp }
  let f : Bool → ℝ := fun b => if b then 1 else 0
  have hf : ∀ b, f b ∈ Set.Icc (0 : ℝ) 1 := by intro b; cases b <;> simp [f]
  have hmean : law.expect f = p := by
    simp [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, law, f]
  have h := Qatlib.Concepts.SketchArith.SketchBuild.finite_hoeffding_centered_mgf
    Bool law f 0 1 u zero_le_one hf
  rw [hmean] at h
  simpa [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, law, f, add_comm] using h

/-- Centered indicator for the uniform `k`-subset and column `j`. -/
noncomputable def centered {m : ℕ} (k : ℕ) (x : Finset (Fin m)) (j : Fin m) : ℝ :=
  (if j ∈ x then 1 else 0) - (k : ℝ) / m

private theorem mean_const_mul {m k : ℕ} (c : ℝ) (f : Finset (Fin m) → ℝ) :
    mean k (fun x => c * f x) = c * mean k f := by
  simp only [mean, ← Finset.mul_sum]
  ring

/-- For nonnegative coefficients, the centered slice law has the same
Hoeffding exponential-moment bound as independent indicators. -/
theorem mean_exp_nonneg_coefficients {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    (s : Finset (Fin m)) (u : Fin m → ℝ) (hu : ∀ j ∈ s, 0 ≤ u j) :
    mean k (fun x => Real.exp (∑ j ∈ s, u j * centered k x j)) ≤
      Real.exp ((∑ j ∈ s, u j ^ 2) / 8) := by
  let p := (k : ℝ) / m
  let c := Real.exp (∑ j ∈ s, -(u j * p))
  have hp : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (by exact_mod_cast hm)).2 (by exact_mod_cast hk)
  have hsplit (x : Finset (Fin m)) :
      Real.exp (∑ j ∈ s, u j * centered k x j) =
        c * ∏ j ∈ s, (1 + if j ∈ x then Real.exp (u j) - 1 else 0) := by
    have he : (∑ j ∈ s, u j * centered k x j) =
        (∑ j ∈ s, u j * (if j ∈ x then 1 else 0)) + ∑ j ∈ s, -(u j * p) := by
      simp only [centered, sub_eq_add_neg, mul_add, mul_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, p]
    rw [he, Real.exp_add, Real.exp_sum s (fun j => u j * (if j ∈ x then 1 else 0)), mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j ∈ x <;> simp [h]
  simp_rw [hsplit]
  rw [mean_const_mul]
  have hproduct := mean_product_le hm hk s (fun j => Real.exp (u j) - 1) (by
    intro j hj
    exact sub_nonneg.mpr (by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (hu j hj)))
  refine (mul_le_mul_of_nonneg_left hproduct (Real.exp_nonneg _)).trans ?_
  change c * ∏ j ∈ s, (1 + p * (Real.exp (u j) - 1)) ≤ _
  rw [show c = ∏ j ∈ s, Real.exp (-(u j * p)) by exact Real.exp_sum _ _, ← Finset.prod_mul_distrib]
  rw [div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j hj
    have h := sub_nonneg.mpr (show 1 ≤ Real.exp (u j) by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (hu j hj))
    positivity
  · intro j _
    have he : Real.exp (u j * (1 - p)) = Real.exp (u j) * Real.exp (-(u j * p)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hl : Real.exp (u j * (0 - p)) = Real.exp (-(u j * p)) := by
      congr 1
      ring
    have hb := bernoulli_moment p (u j) hp hp1
    rw [he, hl, div_eq_mul_inv] at hb
    convert hb using 1
    ring

private theorem mean_compl {m k : ℕ} (hk : k ≤ m) (f : Finset (Fin m) → ℝ) :
    mean k (fun x => f xᶜ) = mean (m - k) f := by
  unfold mean
  rw [Nat.choose_symm hk]
  congr 1
  apply Finset.sum_bij (fun x _ => xᶜ)
  · intro x hx
    have hxk := (Finset.mem_powersetCard.mp hx).2
    simp [Finset.mem_powersetCard, Finset.card_compl, hxk]
  · intro x _ y _ h
    simpa only [compl_compl] using congrArg (·ᶜ) h
  · intro y hy
    have hyk := (Finset.mem_powersetCard.mp hy).2
    refine ⟨yᶜ, ?_, compl_compl y⟩
    simp [Finset.mem_powersetCard, Finset.card_compl, hyk, Nat.sub_sub_self hk]
  · intros
    rfl

private theorem centered_compl {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    (x : Finset (Fin m)) (j : Fin m) :
    centered (m - k) xᶜ j = -centered k x j := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h : ((m - k : ℕ) : ℝ) / m = 1 - (k : ℝ) / m := by
    rw [Nat.cast_sub hk, sub_div, div_self hm']
  by_cases hj : j ∈ x <;> simp [centered, Finset.mem_compl, hj, h]

private theorem mean_cauchy {m k : ℕ} (f g : Finset (Fin m) → ℝ) :
    mean k (fun x => f x * g x) ^ 2 ≤ mean k (fun x => f x ^ 2) * mean k (fun x => g x ^ 2) := by
  unfold mean
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg _)

private theorem exp_sum_square {α : Type} (s : Finset α) (u : α → ℝ) :
    Real.exp (∑ i ∈ s, u i) ^ 2 = Real.exp (∑ i ∈ s, 2 * u i) := by
  rw [← Finset.mul_sum, pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem mean_exp_square_nonneg {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    (s : Finset (Fin m)) (u : Fin m → ℝ) (hu : ∀ j ∈ s, 0 ≤ u j) :
    mean k (fun x => Real.exp (∑ j ∈ s, u j * centered k x j) ^ 2) ≤
      Real.exp ((∑ j ∈ s, u j ^ 2) / 2) := by
  have h := mean_exp_nonneg_coefficients hm hk s (fun j => 2 * u j)
    (fun j hj => mul_nonneg (by norm_num) (hu j hj))
  simp only [mul_assoc, mul_pow, ← Finset.mul_sum] at h
  simp_rw [exp_sum_square]
  rw [show (2 : ℝ) ^ 2 * (∑ j ∈ s, u j ^ 2) / 8 = (∑ j ∈ s, u j ^ 2) / 2 by ring] at h
  simpa only [← Finset.mul_sum] using h

private theorem mean_exp_square_nonpos {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    (s : Finset (Fin m)) (u : Fin m → ℝ) (hu : ∀ j ∈ s, u j ≤ 0) :
    mean k (fun x => Real.exp (∑ j ∈ s, u j * centered k x j) ^ 2) ≤
      Real.exp ((∑ j ∈ s, u j ^ 2) / 2) := by
  have he (x : Finset (Fin m)) :
      (∑ j ∈ s, u j * centered k x j) =
        ∑ j ∈ s, (-u j) * centered (m - k) xᶜ j := by
    simp only [centered_compl hm hk, neg_mul_neg]
  simp_rw [he]
  rw [mean_compl hk (fun x => Real.exp (∑ j ∈ s, (-u j) * centered (m - k) x j) ^ 2)]
  simpa only [neg_sq] using
    mean_exp_square_nonneg hm (Nat.sub_le _ _) s (fun j => -u j) (fun j hj => neg_nonneg.mpr (hu j hj))

/-- A weighted linear form on one fixed-weight row is centered
sub-Gaussian, including weights with mixed signs. -/
theorem mean_exp_centered {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (u : Fin m → ℝ) :
    mean k (fun x => Real.exp (∑ j, u j * centered k x j)) ≤ Real.exp ((∑ j, u j ^ 2) / 4) := by
  let s : Finset (Fin m) := univ.filter fun j => 0 ≤ u j
  let t : Finset (Fin m) := univ.filter fun j => ¬0 ≤ u j
  let f (x : Finset (Fin m)) := Real.exp (∑ j ∈ s, u j * centered k x j)
  let g (x : Finset (Fin m)) := Real.exp (∑ j ∈ t, u j * centered k x j)
  have hpart (v : Fin m → ℝ) : (∑ j ∈ s, v j) + (∑ j ∈ t, v j) = ∑ j, v j :=
    Finset.sum_filter_add_sum_filter_not _ _ v
  have hsplit (x : Finset (Fin m)) : Real.exp (∑ j, u j * centered k x j) = f x * g x := by
    dsimp only [f, g]
    rw [← Real.exp_add, hpart]
  simp_rw [hsplit]
  have hf := mean_exp_square_nonneg hm hk s u (fun j hj => (mem_filter.mp hj).2)
  have hg := mean_exp_square_nonpos hm hk t u (fun j hj => le_of_lt (lt_of_not_ge (mem_filter.mp hj).2))
  have hnon : 0 ≤ mean k (fun x => f x * g x) := by
    unfold mean
    exact div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      (Nat.cast_nonneg _)
  apply (sq_le_sq₀ hnon (Real.exp_nonneg _)).mp
  calc
    _ ≤ mean k (fun x => f x ^ 2) * mean k (fun x => g x ^ 2) := mean_cauchy f g
    _ ≤ Real.exp ((∑ j ∈ s, u j ^ 2) / 2) * Real.exp ((∑ j ∈ t, u j ^ 2) / 2) :=
      mul_le_mul hf hg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
        (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, pow_two, ← Real.exp_add, ← add_div, hpart]; congr 1; ring

end ExplicitQLS.FixedWeightMoments
