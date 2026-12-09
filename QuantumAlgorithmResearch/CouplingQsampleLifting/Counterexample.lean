import QuantumAlgorithmResearch.CouplingQsampleLifting.Classical
import QuantumAlgorithmResearch.CouplingQsampleLifting.Channel
import QuantumAlgorithmResearch.CouplingQsampleLifting.Trajectory
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# A certified obstruction to minimum-mass-independent qsample mixing

`AllowedResetShift` records only the source model's legality conditions for
our explicit family. The time lower bound is a separate theorem, not a field
assumed by that certificate. The resource is calls to the given lifted channel.
-/

namespace QuantumAlgorithmResearch.CouplingQsampleLifting

open scoped BigOperators Matrix

set_option maxHeartbeats 800000

/-- Source-model legality for the concrete kernels and their actual lift. -/
def AllowedResetShift (n : ℕ) : Prop :=
  (∀ i j : State n, 0 ≤ classicalKernel n i j) ∧
  (∀ j : State n, ∑ i : State n, classicalKernel n i j = 1) ∧
  (∀ i : State n, 0 < stationary n i) ∧
  (∑ i : State n, stationary n i) = 1 ∧
  classicalKernel n *ᵥ stationary n = stationary n ∧
  (∀ i j : State n, 0 < (classicalKernel n ^ dimension n) i j) ∧
  (∀ p q : State n × State n, 0 ≤ couplingKernel n p q) ∧
  (∀ q : State n × State n, ∑ p : State n × State n, couplingKernel n p q = 1) ∧
  (∀ (i : State n) (q : State n × State n),
    ∑ j : State n, couplingKernel n (i, j) q = classicalKernel n i q.1) ∧
  (∀ (j : State n) (q : State n × State n),
    ∑ i : State n, couplingKernel n (i, j) q = classicalKernel n j q.2) ∧
  (∀ (p : State n × State n) (x : State n),
    p.1 ≠ p.2 → couplingKernel n p (x, x) = 0) ∧
  (∀ p q : State n × State n, couplingKernel n p.swap q.swap = couplingKernel n p q) ∧
  sourceResetKraus n = resetKraus n ∧
  sourceShiftKraus n = shiftKraus n ∧
  CompletelyPositive (step n) ∧ TracePreserving (step n) ∧
  IsDensityOperator (target n) ∧ step n (target n) = target n

theorem allowed_reset_shift (n : ℕ) : AllowedResetShift n := by
  exact ⟨classicalKernel_nonneg n, classicalKernel_column_sum n,
    stationary_pos n, stationary_sum n, stationary_mulVec n,
    classicalKernel_pow_positive n, couplingKernel_nonneg n,
    couplingKernel_column_sum n, couplingKernel_fst_marginal n,
    couplingKernel_snd_marginal n, couplingKernel_absorbing n,
    couplingKernel_swap n, sourceResetKraus_eq n, sourceShiftKraus_eq n,
    step_completelyPositive n, step_tracePreserving n, target_density n, step_target n⟩

/-- The last state has the smallest stationary probability. -/
theorem stationary_last_minimal (n : ℕ) (j : State n) :
    stationary n (lastIndex n) ≤ stationary n j := by
  have hj : j.val ≤ n + 2 := by
    have h := j.isLt
    dsimp [dimension] at h
    omega
  have he : n + 2 = j.val + (n + 2 - j.val) := by omega
  have hb : (1 / 4 : ℝ) ^ (n + 2 - j.val) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hp : (1 / 4 : ℝ) ^ (n + 2) ≤ (1 / 4 : ℝ) ^ j.val := by
    rw [he, pow_add]
    simpa using mul_le_mul_of_nonneg_left hb
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) j.val)
  unfold stationary
  dsimp [lastIndex]
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (partition_pos n).le)

/-- An exact formula, with no asymptotic convention hidden in the model. -/
theorem stationary_last_formula (n : ℕ) :
    stationary n (lastIndex n) = 3 / ((4 : ℝ) ^ dimension n - 1) := by
  have hp : (1 / 4 : ℝ) ^ dimension n * (4 : ℝ) ^ dimension n = 1 := by
    rw [← mul_pow]
    norm_num
  have hs : (1 / 4 : ℝ) ^ dimension n = (1 / 4 : ℝ) ^ (n + 2) * (1 / 4) := by
    change (1 / 4 : ℝ) ^ ((n + 2) + 1) = _
    rw [pow_succ]
  have hg := partition_complete n
  rw [hs] at hp hg
  have hm : (1 / 4 : ℝ) ^ (n + 2) * ((4 : ℝ) ^ dimension n - 1) =
      3 * partition n := by
    nlinarith
  have he : stationary n (lastIndex n) * ((4 : ℝ) ^ dimension n - 1) = 3 := by
    unfold stationary
    dsimp [lastIndex]
    rw [div_mul_eq_mul_div, hm]
    field_simp [ne_of_gt (partition_pos n)]
  have hd : (4 : ℝ) ^ dimension n - 1 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    norm_num at he
  exact (eq_div_iff hd).mpr he

/-- Every proposed uniform time is defeated by a legal member of the family;
the same member's classical coupling threshold is exactly one. -/
theorem reset_shift_counterexample (m : ℕ) :
    ∃ n : ℕ, AllowedResetShift n ∧
      (∀ t : ℕ, (∀ q : State n × State n,
        classicalSurvival n t q ≤ 1 / 4) ↔ 1 ≤ t) ∧
      IsDensityOperator (basisProjector (lastIndex n)) ∧
      (3 / 8 : ℝ) ≤ halfTraceDistance n
        (quantumIterate n m (basisProjector (lastIndex n))) (target n) := by
  exact ⟨m, allowed_reset_shift m, classicalCouplingTime_eq_one m,
    basisProjector_density _, quantum_distance_lower m m (by omega)⟩

end QuantumAlgorithmResearch.CouplingQsampleLifting
