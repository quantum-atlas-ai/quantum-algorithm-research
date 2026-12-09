import QuantumAlgorithmResearch.CouplingQsampleLifting.Prefactor
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Literal strict consumers of the original-lift complement-mass prefactor

The observable below is the real part of the actual matrix trace against
`1 - target n`. It is not half trace distance or a new target/channel model.
The independent expected types keep every time, density-input and fixed-pair
quantifier visible; no optimal coefficient or complete-cycle claim is tested.
-/

open QuantumAlgorithmResearch.CouplingQsampleLifting
open scoped BigOperators Matrix

-- The basis observable is the complement of the actual stationary probability.
example (n : ℕ) (j : State n) :
    (Matrix.trace ((1 - target n) * basisProjector j)).re =
      1 - stationary n j :=
  basis_complement_mass n j

-- All pre-zero countdown times refer to the actual iterated source lift.
example (n m : ℕ) (hm : m ≤ n + 1) :
    (3 / 4 : ℝ) ≤
      (Matrix.trace ((1 - target n) *
        quantumIterate n m (basisProjector (lastIndex n)))).re :=
  countdown_complement_mass_lower n m hm

-- The fixed DISTINCT pair realizes the geometric survival, rather than zero.
example (n m : ℕ) :
    classicalSurvival n m (zeroIndex n, lastIndex n) = (1 / 4 : ℝ) ^ m :=
  classicalSurvival_zero_last n m

example (n m : ℕ) (q : State n × State n) :
    classicalSurvival n m q ≤ classicalSurvival n m (zeroIndex n, lastIndex n) :=
  classicalSurvival_le_zero_last n m q

example (n : ℕ) :
    (3 / 16 : ℝ) * classicalSurvival n (n + 1) (zeroIndex n, lastIndex n) ≤
      stationary n (lastIndex n) :=
  stationary_last_ge_countdown_survival n

-- A concrete scaled witness is nonvacuous without any hypothetical coefficient.
example (n : ℕ) :
    (9 / 64 : ℝ) * classicalSurvival n (n + 1) (zeroIndex n, lastIndex n) ≤
      stationary n (lastIndex n) *
        (Matrix.trace ((1 - target n) *
          quantumIterate n (n + 1) (basisProjector (lastIndex n)))).re :=
  complement_mass_inverse_mass_witness n

-- The necessary coefficient is consumed with the full literal proposed bound.
-- There is no additional hypothesis that C is nonnegative or already large.
example (n : ℕ) (C : ℝ)
    (hC : ∀ (m : ℕ) (ρ : Operator (dimension n)),
      IsDensityOperator ρ →
      (Matrix.trace ((1 - target n) * quantumIterate n m ρ)).re ≤
        C * classicalSurvival n m (zeroIndex n, lastIndex n)) :
    (9 / 64 : ℝ) / stationary n (lastIndex n) ≤ C :=
  complement_mass_prefactor_lower n C hC

-- Independently pin the entire bundled endpoint, including the true minimum.
example (n : ℕ) :
    AllowedResetShift n ∧
      (∀ j : State n, stationary n (lastIndex n) ≤ stationary n j) ∧
      stationary n (lastIndex n) = 3 / ((4 : ℝ) ^ dimension n - 1) ∧
      (∀ C : ℝ,
        (∀ (m : ℕ) (ρ : Operator (dimension n)), IsDensityOperator ρ →
          (Matrix.trace ((1 - target n) * quantumIterate n m ρ)).re ≤
            C * classicalSurvival n m (zeroIndex n, lastIndex n)) →
        (9 / 64 : ℝ) / stationary n (lastIndex n) ≤ C) :=
  reset_shift_prefactor_necessity n

-- Legality and the classical threshold are independent of any bound on C.
example (n : ℕ) :
    AllowedResetShift n ∧
      IsDensityOperator (basisProjector (lastIndex n)) ∧
      (∀ t : ℕ, (∀ q : State n × State n,
        classicalSurvival n t q ≤ 1 / 4) ↔ 1 ≤ t) ∧
      (∀ j : State n, stationary n (lastIndex n) ≤ stationary n j) ∧
      stationary n (lastIndex n) = 3 / ((4 : ℝ) ^ dimension n - 1) :=
  ⟨allowed_reset_shift n, basisProjector_density _,
    classicalCouplingTime_eq_one n, stationary_last_minimal n,
    stationary_last_formula n⟩

-- Explicit source-ratio/CPTP conditions retain the same physical channel.
example (n : ℕ) :
    sourceResetKraus n = resetKraus n ∧
      sourceShiftKraus n = shiftKraus n ∧
      CompletelyPositive (step n) ∧ TracePreserving (step n) ∧
      IsDensityOperator (target n) ∧ step n (target n) = target n :=
  ⟨sourceResetKraus_eq n, sourceShiftKraus_eq n,
    step_completelyPositive n, step_tracePreserving n, target_density n,
    step_target n⟩

-- For N = 3, one call outputs basis state 1, whose target mass is 4/21.
-- The expected literal complement trace therefore equals 17/21, not 1 or 3/8.
example :
    (Matrix.trace ((1 - target 0) *
      quantumIterate 0 1 (basisProjector (lastIndex 0)))).re = 17 / 21 := by
  change complementMass 0
    (quantumIterate 0 1 (basisProjector (lastIndex 0))) = 17 / 21
  rw [quantumIterate_countdown 0 1 (by omega), basis_complement_mass]
  change 1 - (1 / 4 : ℝ) ^ 1 /
    (∑ i : Fin 3, (1 / 4 : ℝ) ^ i.val) = 17 / 21
  norm_num [Fin.sum_univ_succ]

example : stationary 0 (lastIndex 0) = 1 / 21 := by
  change (1 / 4 : ℝ) ^ 2 / (∑ i : Fin 3, (1 / 4 : ℝ) ^ i.val) = 1 / 21
  norm_num [Fin.sum_univ_succ]

#print axioms QuantumAlgorithmResearch.CouplingQsampleLifting.complement_mass_inverse_mass_witness
#print axioms QuantumAlgorithmResearch.CouplingQsampleLifting.complement_mass_prefactor_lower
#print axioms QuantumAlgorithmResearch.CouplingQsampleLifting.reset_shift_prefactor_necessity
