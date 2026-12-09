import QuantumAlgorithmResearch.CouplingQsampleLifting.Weights
import Mathlib.Algebra.BigOperators.Fin
/-! # The legal grand coupling and its exact classical coalescence law -/

namespace QuantumAlgorithmResearch.CouplingQsampleLifting

open scoped BigOperators Matrix

/-- The cyclic part never merges two distinct states. -/
theorem cyclicSuccessor_injective (n : ℕ) :
    Function.Injective (cyclicSuccessor n) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  have hv := congrArg Fin.val h
  unfold cyclicSuccessor at hv
  split_ifs at hv <;> simp only [zeroIndex, Fin.val_mk] at hv <;>
    apply Fin.ext <;> omega

@[simp] theorem cyclicSuccessor_eq_iff (n : ℕ) (x y : State n) :
    cyclicSuccessor n x = cyclicSuccessor n y ↔ x = y :=
  (cyclicSuccessor_injective n).eq_iff

@[simp] theorem cyclicSuccessor_last (n : ℕ) :
    cyclicSuccessor n (lastIndex n) = zeroIndex n := by
  simp [cyclicSuccessor, lastIndex, dimension]

@[simp] theorem cyclicSuccessor_eq_zero_iff (n : ℕ) (j : State n) :
    cyclicSuccessor n j = zeroIndex n ↔ j = lastIndex n := by
  constructor
  · intro h
    apply cyclicSuccessor_injective n
    exact h.trans (cyclicSuccessor_last n).symm
  · rintro rfl
    exact cyclicSuccessor_last n

theorem state_val_pos_of_ne_zero (n : ℕ) (i : State n) (hi : i ≠ zeroIndex n) :
    0 < i.val := by
  by_contra h
  apply hi
  apply Fin.ext
  simp only [zeroIndex, Fin.val_mk]
  omega

theorem cyclicSuccessor_lower (n : ℕ) (i : State n) (hi : i ≠ zeroIndex n) :
    cyclicSuccessor n (lowerIndex n i) = i := by
  have hp := state_val_pos_of_ne_zero n i hi
  have hil := i.isLt
  have hs : (lowerIndex n i).val + 1 < dimension n := by
    dsimp [lowerIndex]
    omega
  unfold cyclicSuccessor
  rw [dif_pos hs]
  apply Fin.ext
  dsimp [lowerIndex]
  omega

theorem eq_cyclicSuccessor_iff (n : ℕ) (i j : State n) (hi : i ≠ zeroIndex n) :
    i = cyclicSuccessor n j ↔ j = lowerIndex n i := by
  constructor
  · intro h
    apply cyclicSuccessor_injective n
    exact h.symm.trans (cyclicSuccessor_lower n i hi).symm
  · rintro rfl
    exact (cyclicSuccessor_lower n i hi).symm

theorem classicalKernel_nonneg (n : ℕ) (i j : State n) :
    0 ≤ classicalKernel n i j := by
  unfold classicalKernel
  split_ifs <;> norm_num

theorem classicalKernel_column_sum (n : ℕ) (j : State n) :
    ∑ i : State n, classicalKernel n i j = 1 := by
  norm_num [classicalKernel, Finset.sum_add_distrib]

theorem classicalKernel_reset_lower (n : ℕ) (j : State n) :
    (3 / 4 : ℝ) ≤ classicalKernel n (zeroIndex n) j := by
  unfold classicalKernel
  rw [if_pos rfl]
  split_ifs <;> norm_num

theorem classicalKernel_shift_pos (n : ℕ) (j : State n) :
    0 < classicalKernel n (cyclicSuccessor n j) j := by
  unfold classicalKernel
  rw [if_pos rfl]
  split_ifs <;> norm_num

/-- The finite geometric normalization, including the wrap correction. -/
theorem partition_mul_three_quarters (n : ℕ) :
    partition n * (3 / 4 : ℝ) = 1 - (1 / 4 : ℝ) ^ dimension n := by
  have h := geom_sum_mul_neg (1 / 4 : ℝ) (dimension n)
  rw [Finset.sum_range] at h
  norm_num at h
  simpa only [partition] using h

theorem stationary_zero_balance (n : ℕ) :
    (3 / 4 : ℝ) + (1 / 4 : ℝ) * stationary n (lastIndex n) =
      stationary n (zeroIndex n) := by
  have hg := partition_mul_three_quarters n
  have hp : (1 / 4 : ℝ) ^ dimension n =
      (1 / 4 : ℝ) ^ (lastIndex n).val * (1 / 4 : ℝ) := by
    simpa [dimension, lastIndex] using (pow_succ (1 / 4 : ℝ) (n + 2))
  unfold stationary
  simp only [zeroIndex, Fin.val_mk, pow_zero]
  apply (eq_div_iff (ne_of_gt (partition_pos n))).2
  have hz : partition n ≠ 0 := ne_of_gt (partition_pos n)
  field_simp
  nlinarith [hg, hp]

theorem stationary_lower_balance (n : ℕ) (i : State n) (hi : i ≠ zeroIndex n) :
    (1 / 4 : ℝ) * stationary n (lowerIndex n i) = stationary n i := by
  have hp := state_val_pos_of_ne_zero n i hi
  have he : i.val - 1 + 1 = i.val := by omega
  dsimp [stationary, lowerIndex]
  rw [← mul_div_assoc, ← pow_succ', he]

/-- Stationarity for the actual column-stochastic reset/shift kernel. -/
theorem stationary_mulVec (n : ℕ) :
    classicalKernel n *ᵥ stationary n = stationary n := by
  funext i
  by_cases hi : i = zeroIndex n
  · subst i
    have hk : ∀ j : State n,
        zeroIndex n = cyclicSuccessor n j ↔ j = lastIndex n := by
      intro j
      rw [eq_comm, cyclicSuccessor_eq_zero_iff]
    simpa [Matrix.mulVec, dotProduct, classicalKernel, hk, add_mul, ite_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, stationary_sum]
      using stationary_zero_balance n
  · have hk : ∀ j : State n,
        i = cyclicSuccessor n j ↔ j = lowerIndex n i :=
      fun j => eq_cyclicSuccessor_iff n i j hi
    simpa [Matrix.mulVec, dotProduct, classicalKernel, hi, hk, ite_mul]
      using stationary_lower_balance n i hi

theorem classicalKernel_pow_nonneg (n m : ℕ) (i j : State n) :
    0 ≤ (classicalKernel n ^ m) i j := by
  induction m generalizing i j with
  | zero =>
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (ih i k) (classicalKernel_nonneg n k j)

theorem classicalKernel_pow_column_sum (n m : ℕ) (j : State n) :
    ∑ i : State n, (classicalKernel n ^ m) i j = 1 := by
  induction m generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
      simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ih, one_mul]
      exact classicalKernel_column_sum n j

/-- A reset followed by enough forward steps gives positive mass at every reachable index. -/
theorem classicalKernel_pow_pos_of_lt (n m : ℕ) :
    ∀ i j : State n, i.val < m → 0 < (classicalKernel n ^ m) i j := by
  induction m with
  | zero =>
      intro i j hi
      omega
  | succ m ih =>
      intro i j hi
      by_cases hi0 : i = zeroIndex n
      · subst i
        calc
          0 < (3 / 4 : ℝ) * ∑ k : State n, (classicalKernel n ^ m) k j := by
            rw [classicalKernel_pow_column_sum]
            norm_num
          _ ≤ (classicalKernel n ^ (m + 1)) (zeroIndex n) j := by
            rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]
            exact Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right (classicalKernel_reset_lower n k)
                (classicalKernel_pow_nonneg n m k j)
      · have hpos := state_val_pos_of_ne_zero n i hi0
        have hl : (lowerIndex n i).val < m := by
          dsimp [lowerIndex]
          omega
        have hs : 0 < classicalKernel n i (lowerIndex n i) := by
          have h := classicalKernel_shift_pos n (lowerIndex n i)
          rwa [cyclicSuccessor_lower n i hi0] at h
        rw [pow_succ', Matrix.mul_apply]
        apply lt_of_lt_of_le (mul_pos hs (ih (lowerIndex n i) j hl))
        exact Finset.single_le_sum
          (fun k _ => mul_nonneg (classicalKernel_nonneg n i k)
            (classicalKernel_pow_nonneg n m k j))
          (Finset.mem_univ (lowerIndex n i))

/-- A primitive transition matrix, hence an explicit finite-state ergodicity certificate. -/
theorem classicalKernel_pow_positive (n : ℕ) (i j : State n) :
    0 < (classicalKernel n ^ dimension n) i j :=
  classicalKernel_pow_pos_of_lt n (dimension n) i j i.isLt

theorem couplingKernel_nonneg (n : ℕ) (p q : State n × State n) :
    0 ≤ couplingKernel n p q := by
  unfold couplingKernel
  split_ifs <;> norm_num

theorem couplingKernel_column_sum (n : ℕ) (q : State n × State n) :
    ∑ p : State n × State n, couplingKernel n p q = 1 := by
  norm_num [couplingKernel, Finset.sum_add_distrib]

private theorem sum_pair_delta_fst (n : ℕ) (i a b : State n) (c : ℝ) :
    (∑ x : State n, if i = a ∧ x = b then c else 0) =
      if i = a then c else 0 := by
  by_cases h : i = a <;>
    simp only [h, true_and, false_and, ite_true, ite_false,
      Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero]

private theorem sum_pair_delta_snd (n : ℕ) (j a b : State n) (c : ℝ) :
    (∑ x : State n, if x = a ∧ j = b then c else 0) =
      if j = b then c else 0 := by
  by_cases h : j = b <;>
    simp only [h, and_true, and_false, ite_true, ite_false,
      Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero]

theorem couplingKernel_fst_marginal (n : ℕ) (i : State n)
    (q : State n × State n) :
    ∑ j : State n, couplingKernel n (i, j) q = classicalKernel n i q.1 := by
  simp only [couplingKernel, classicalKernel, Finset.sum_add_distrib, Prod.mk.injEq]
  rw [sum_pair_delta_fst, sum_pair_delta_fst]

theorem couplingKernel_snd_marginal (n : ℕ) (j : State n)
    (q : State n × State n) :
    ∑ i : State n, couplingKernel n (i, j) q = classicalKernel n j q.2 := by
  simp only [couplingKernel, classicalKernel, Finset.sum_add_distrib, Prod.mk.injEq]
  rw [sum_pair_delta_snd, sum_pair_delta_snd]

/-- Equal copies remain equal under the shared random map. -/
theorem couplingKernel_absorbing (n : ℕ) (p : State n × State n)
    (x : State n) (hp : p.1 ≠ p.2) :
    couplingKernel n p (x, x) = 0 := by
  have hr : p ≠ (zeroIndex n, zeroIndex n) := by
    intro h
    apply hp
    simp [h]
  have hs : p ≠ (cyclicSuccessor n x, cyclicSuccessor n x) := by
    intro h
    apply hp
    simp [h]
  simp [couplingKernel, hr, hs]

theorem couplingKernel_swap (n : ℕ) (p q : State n × State n) :
    couplingKernel n p.swap q.swap = couplingKernel n p q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨x, y⟩
  simp [couplingKernel, Prod.mk.injEq, and_comm]

theorem classicalSurvival_zero (n : ℕ) (q : State n × State n) :
    classicalSurvival n 0 q = if q.1 = q.2 then 0 else 1 := by
  unfold classicalSurvival
  rw [pow_zero]
  calc
    (∑ p : State n × State n,
      if p.1 ≠ p.2 then (1 : Matrix (State n × State n) (State n × State n) ℝ) p q
      else 0) =
        ∑ p : State n × State n,
          if p = q then (if q.1 = q.2 then (0 : ℝ) else 1) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p = q
      · subst p
        by_cases hq : q.1 = q.2 <;> simp [hq]
      · simp [hp]
    _ = _ := by simp

/-- A first-step decomposition derived from the actual coupling matrix. -/
theorem classicalSurvival_succ (n m : ℕ) (q : State n × State n) :
    classicalSurvival n (m + 1) q =
      (3 / 4 : ℝ) * classicalSurvival n m (zeroIndex n, zeroIndex n) +
      (1 / 4 : ℝ) * classicalSurvival n m
        (cyclicSuccessor n q.1, cyclicSuccessor n q.2) := by
  calc
    classicalSurvival n (m + 1) q =
        ∑ p : State n × State n, if p.1 ≠ p.2 then
          ((3 / 4 : ℝ) * (couplingKernel n ^ m) p (zeroIndex n, zeroIndex n) +
          (1 / 4 : ℝ) * (couplingKernel n ^ m) p
            (cyclicSuccessor n q.1, cyclicSuccessor n q.2)) else 0 := by
      unfold classicalSurvival
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.1 ≠ p.2
      · simp [hp, pow_succ, Matrix.mul_apply, couplingKernel, mul_add, mul_ite,
          Finset.sum_add_distrib, mul_comm]
      · simp [hp]
    _ = _ := by
      simp only [classicalSurvival, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.1 ≠ p.2 <;> simp [hp]

/-- Exact survival, without taking the survival formula as an assumption. -/
theorem classicalSurvival_eq (n m : ℕ) (q : State n × State n) :
    classicalSurvival n m q = if q.1 = q.2 then 0 else (1 / 4 : ℝ) ^ m := by
  induction m generalizing q with
  | zero => simpa using classicalSurvival_zero n q
  | succ m ih =>
      rw [classicalSurvival_succ, ih, ih]
      by_cases hq : q.1 = q.2 <;> simp [hq, pow_succ, mul_comm]

/-- The least uniform time at survival threshold `1/4` is exactly one. -/
theorem classicalCouplingTime_eq_one (n m : ℕ) :
    (∀ q : State n × State n, classicalSurvival n m q ≤ 1 / 4) ↔ 1 ≤ m := by
  constructor
  · intro h
    by_contra hm
    have hm0 : m = 0 := by omega
    subst m
    have hn : zeroIndex n ≠ lastIndex n := by
      intro he
      have hv := congrArg Fin.val he
      dsimp [zeroIndex, lastIndex] at hv
      omega
    have hb := h (zeroIndex n, lastIndex n)
    rw [classicalSurvival_eq] at hb
    norm_num [hn] at hb
  · intro hm q
    rw [classicalSurvival_eq]
    by_cases hq : q.1 = q.2
    · simp [hq]
    · rw [if_neg hq]
      have hp : (1 / 4 : ℝ) ^ (m - 1) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      rw [show m = (m - 1) + 1 by omega, pow_succ]
      nlinarith

end QuantumAlgorithmResearch.CouplingQsampleLifting
