import QuantumAlgorithmResearch.CouplingQsampleLifting.Counterexample
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Strict consumers of the original-lift qsample counterexample -/

open QuantumAlgorithmResearch.CouplingQsampleLifting
open scoped BigOperators Matrix

-- Keep the all-dimension legality and actual-time quantifiers visible.
example (n : ℕ) :
    (∀ i j : State n, 0 < (classicalKernel n ^ dimension n) i j) ∧
    classicalKernel n *ᵥ stationary n = stationary n :=
  ⟨classicalKernel_pow_positive n, stationary_mulVec n⟩

example (n m : ℕ) (q : State n × State n) :
    classicalSurvival n m q = if q.1 = q.2 then 0 else (1 / 4 : ℝ) ^ m :=
  classicalSurvival_eq n m q

example (n m : ℕ) :
    (∀ q : State n × State n, classicalSurvival n m q ≤ 1 / 4) ↔ 1 ≤ m :=
  classicalCouplingTime_eq_one n m

example (n : ℕ) :
    sourceResetKraus n = resetKraus n ∧
    sourceShiftKraus n = shiftKraus n ∧
    CompletelyPositive (step n) ∧ TracePreserving (step n) ∧
    IsDensityOperator (target n) ∧ step n (target n) = target n :=
  ⟨sourceResetKraus_eq n, sourceShiftKraus_eq n,
    step_completelyPositive n, step_tracePreserving n, target_density n, step_target n⟩

example (n m : ℕ) (hm : m ≤ n + 2) :
    quantumIterate n m (basisProjector (lastIndex n)) =
      basisProjector (countdownIndex n m) := quantumIterate_countdown n m hm

example (n m : ℕ) (hm : m ≤ n + 1) :
    (3 / 8 : ℝ) ≤ halfTraceDistance n
      (quantumIterate n m (basisProjector (lastIndex n))) (target n) :=
  quantum_distance_lower n m hm

example (m : ℕ) :
    ∃ n : ℕ, AllowedResetShift n ∧
      (∀ t : ℕ, (∀ q : State n × State n,
        classicalSurvival n t q ≤ 1 / 4) ↔ 1 ≤ t) ∧
      IsDensityOperator (basisProjector (lastIndex n)) ∧
      (3 / 8 : ℝ) ≤ halfTraceDistance n
        (quantumIterate n m (basisProjector (lastIndex n))) (target n) :=
  reset_shift_counterexample m

example :
    ¬ ∃ m : ℕ, ∀ n : ℕ, ∀ ρ : Operator (dimension n),
      IsDensityOperator ρ →
      halfTraceDistance n (quantumIterate n m ρ) (target n) ≤ 1 / 4 :=
  no_uniform_fixed_error_time

-- Explicit model conditions prevent weakening the bundled legality alias.
example (n : ℕ) :
    (∀ i j : State n, 0 ≤ classicalKernel n i j) ∧
    (∀ j : State n, ∑ i : State n, classicalKernel n i j = 1) ∧
    (∀ i : State n, 0 < stationary n i) ∧
    (∑ i : State n, stationary n i) = 1 ∧
    (∀ p q : State n × State n, 0 ≤ couplingKernel n p q) ∧
    (∀ q : State n × State n, ∑ p : State n × State n, couplingKernel n p q = 1) ∧
    (∀ (i : State n) (q : State n × State n),
      ∑ j : State n, couplingKernel n (i, j) q = classicalKernel n i q.1) ∧
    (∀ (j : State n) (q : State n × State n),
      ∑ i : State n, couplingKernel n (i, j) q = classicalKernel n j q.2) ∧
    (∀ (p : State n × State n) (x : State n),
      p.1 ≠ p.2 → couplingKernel n p (x, x) = 0) ∧
    (∀ p q : State n × State n, couplingKernel n p.swap q.swap = couplingKernel n p q) :=
  ⟨classicalKernel_nonneg n, classicalKernel_column_sum n,
    stationary_pos n, stationary_sum n, couplingKernel_nonneg n,
    couplingKernel_column_sum n, couplingKernel_fst_marginal n,
    couplingKernel_snd_marginal n, couplingKernel_absorbing n, couplingKernel_swap n⟩
-- Small exact consumers distinguish the adjoint direction and the wrap weight.
example : stationary 0 (⟨2, by simp [dimension]⟩ : State 0) = 1 / 21 := by
  change (1 / 4 : ℝ) ^ 2 / (∑ i : Fin 3, (1 / 4 : ℝ) ^ i.val) = 1 / 21
  norm_num [Fin.sum_univ_succ]

example : shiftKraus 0 (⟨2, by simp [dimension]⟩ : State 0) (⟨0, by simp [dimension]⟩ : State 0) = 1 / 8 := by
  norm_num [shiftKraus, zeroIndex, lastIndex, dimension]

example : quantumIterate 0 1 (basisProjector (⟨2, by simp [dimension]⟩ : State 0)) =
    basisProjector (⟨1, by simp [dimension]⟩ : State 0) := by
  simpa [lastIndex, countdownIndex] using quantumIterate_countdown 0 1 (by omega)

example : classicalSurvival 0 0 ((⟨0, by simp [dimension]⟩ : State 0), (⟨2, by simp [dimension]⟩ : State 0)) = 1 := by
  norm_num [classicalSurvival_eq, dimension]

example : classicalSurvival 0 1 ((⟨0, by simp [dimension]⟩ : State 0), (⟨2, by simp [dimension]⟩ : State 0)) = 1 / 4 := by
  norm_num [classicalSurvival_eq, dimension]

example (n : ℕ) :
    (∀ j : State n, stationary n (lastIndex n) ≤ stationary n j) ∧
      stationary n (lastIndex n) = 3 / ((4 : ℝ) ^ dimension n - 1) :=
  ⟨stationary_last_minimal n, stationary_last_formula n⟩

#print axioms QuantumAlgorithmResearch.CouplingQsampleLifting.classicalSurvival_eq
#print axioms QuantumAlgorithmResearch.CouplingQsampleLifting.classicalCouplingTime_eq_one
#print axioms QuantumAlgorithmResearch.CouplingQsampleLifting.allowed_reset_shift
#print axioms QuantumAlgorithmResearch.CouplingQsampleLifting.reset_shift_counterexample
#print axioms QuantumAlgorithmResearch.CouplingQsampleLifting.no_uniform_fixed_error_time
#print axioms QuantumAlgorithmResearch.CouplingQsampleLifting.stationary_last_formula
