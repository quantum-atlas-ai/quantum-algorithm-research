import QuantumAlgorithmResearch.CouplingQsampleLifting.Core
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-! # Normalization and small positive-index probabilities -/

namespace QuantumAlgorithmResearch.CouplingQsampleLifting

open scoped BigOperators

theorem partition_ge_one (n : ℕ) : 1 ≤ partition n := by
  have h := Finset.single_le_sum
    (s := Finset.univ) (a := zeroIndex n)
    (fun j _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) j.val)
    (Finset.mem_univ (zeroIndex n))
  simpa [partition, zeroIndex] using h

theorem partition_pos (n : ℕ) : 0 < partition n :=
  lt_of_lt_of_le zero_lt_one (partition_ge_one n)

theorem stationary_pos (n : ℕ) (j : State n) : 0 < stationary n j :=
  div_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 4) _) (partition_pos n)

theorem stationary_sum (n : ℕ) : ∑ j : State n, stationary n j = 1 := by
  simp only [stationary, ← Finset.sum_div]
  exact div_self (ne_of_gt (partition_pos n))

theorem stationary_le_quarter (n : ℕ) (j : State n) (hj : 0 < j.val) :
    stationary n j ≤ 1 / 4 := by
  have hn : 0 ≤ (1 / 4 : ℝ) ^ j.val := pow_nonneg (by norm_num) _
  have hdiv : stationary n j ≤ (1 / 4 : ℝ) ^ j.val := by
    apply (div_le_iff₀ (partition_pos n)).2
    nlinarith [mul_le_mul_of_nonneg_left (partition_ge_one n) hn]
  have he : j.val = (j.val - 1) + 1 := by omega
  have hp : (1 / 4 : ℝ) ^ (j.val - 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : (1 / 4 : ℝ) ^ j.val ≤ 1 / 4 := by
    rw [he, pow_succ]
    nlinarith
  exact hdiv.trans hpow

theorem half_pow_sq (k : ℕ) :
    ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
  norm_num

theorem sqrt_stationary (n : ℕ) (j : State n) :
    Real.sqrt (stationary n j) =
      (1 / 2 : ℝ) ^ j.val / Real.sqrt (partition n) := by
  rw [stationary,
    Real.sqrt_div (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) _) (partition n),
    ← half_pow_sq j.val,
    Real.sqrt_sq (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]

theorem qsampleAmplitude_eq_sqrt (n : ℕ) (j : State n) :
    qsampleAmplitude n j = (Real.sqrt (stationary n j) : ℂ) := by
  rw [sqrt_stationary]
  simp only [qsampleAmplitude, Complex.ofReal_div, Complex.ofReal_pow]
  norm_num

theorem partition_complete (n : ℕ) :
    (3 / 4 : ℝ) * partition n + (1 / 4 : ℝ) ^ dimension n = 1 := by
  have h := geom_sum_mul_neg (1 / 4 : ℝ) (dimension n)
  have hp : partition n =
      ∑ j ∈ Finset.range (dimension n), (1 / 4 : ℝ) ^ j := by
    unfold partition
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / 4 : ℝ) ^ j) (dimension n)
  rw [← hp] at h
  norm_num at h
  nlinarith

theorem qsampleAmplitude_norm_sq (n : ℕ) (j : State n) :
    ‖qsampleAmplitude n j‖ ^ 2 = stationary n j := by
  rw [qsampleAmplitude_eq_sqrt]
  simpa only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] using
    Real.sq_sqrt (le_of_lt (stationary_pos n j))

theorem qsampleAmplitude_normalized (n : ℕ) :
    Qatlib.Foundations.PureStateMath.Normalized (qsampleAmplitude n) := by
  unfold Qatlib.Foundations.PureStateMath.Normalized
  simp only [qsampleAmplitude_norm_sq]
  exact stationary_sum n

theorem target_diagonal (n : ℕ) (j : State n) :
    (target n j j).re = stationary n j := by
  have h := Real.sq_sqrt (le_of_lt (stationary_pos n j))
  simpa [target, qsampleAmplitude_eq_sqrt, Complex.mul_re, pow_two] using h

end QuantumAlgorithmResearch.CouplingQsampleLifting
