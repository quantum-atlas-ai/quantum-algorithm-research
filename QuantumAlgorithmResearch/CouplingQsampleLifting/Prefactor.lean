import QuantumAlgorithmResearch.CouplingQsampleLifting.Counterexample
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath

/-!
# Inverse-minimum-mass prefactors are necessary for the original lift

The observable is the actual complement mass `Re tr ((I - Q) ρ)`, not
half trace distance. A single existing countdown witness at time `N - 2`
forces every all-time, all-density-input comparison with the actual classical
noncoalescence probability to have coefficient at least `(9/64) / π_min`.
The lower bound proves the necessary order; it does not claim the sharp
constant, the full-cycle formula, or the perturbation-profile theorems.

The fixed pair `(zeroIndex n, lastIndex n)` is distinct and realizes the
worst classical survival. Source legality remains the independent theorem
`allowed_reset_shift`, and the target is the same normalized qsample.
-/

namespace QuantumAlgorithmResearch.CouplingQsampleLifting

set_option maxHeartbeats 800000

/-- The complement of the actual qsample target, measured by matrix trace. -/
noncomputable def complementMass (n : ℕ) (ρ : Operator (dimension n)) : ℝ :=
  (Matrix.trace ((1 - target n) * ρ)).re

theorem basis_complement_mass (n : ℕ) (j : State n) :
    complementMass n (basisProjector j) = 1 - stationary n j := by
  unfold complementMass
  rw [Matrix.trace_mul_comm, trace_basisProjector_mul]
  simp [Matrix.sub_apply, target_diagonal]

/-- Before reaching zero the original channel has a large actual complement mass. -/
theorem countdown_complement_mass_lower (n m : ℕ) (hm : m ≤ n + 1) :
    (3 / 4 : ℝ) ≤
      complementMass n (quantumIterate n m (basisProjector (lastIndex n))) := by
  rw [quantumIterate_countdown n m (by omega), basis_complement_mass]
  have hj : 0 < (countdownIndex n m).val := by
    dsimp [countdownIndex]
    omega
  have hp := stationary_le_quarter n (countdownIndex n m) hj
  linarith

/-- The chosen distinct pair realizes the actual worst noncoalescence probability. -/
theorem classicalSurvival_zero_last (n m : ℕ) :
    classicalSurvival n m (zeroIndex n, lastIndex n) = (1 / 4 : ℝ) ^ m := by
  have hne : zeroIndex n ≠ lastIndex n := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [zeroIndex, lastIndex] at hv
    omega
  simpa [hne] using classicalSurvival_eq n m (zeroIndex n, lastIndex n)

/-- The fixed pair attains the worst survival over every actual pair. -/
theorem classicalSurvival_le_zero_last (n m : ℕ) (q : State n × State n) :
    classicalSurvival n m q ≤ classicalSurvival n m (zeroIndex n, lastIndex n) := by
  rw [classicalSurvival_eq n m q, classicalSurvival_zero_last]
  split_ifs
  · exact pow_nonneg (by norm_num) _
  · exact le_rfl

/-- At time `N - 2`, the minimum mass still controls the classical survival
from below by a fixed factor. This is scalar geometry of the same family. -/
theorem stationary_last_ge_countdown_survival (n : ℕ) :
    (3 / 16 : ℝ) * classicalSurvival n (n + 1) (zeroIndex n, lastIndex n) ≤
      stationary n (lastIndex n) := by
  rw [classicalSurvival_zero_last]
  have hZ : partition n ≤ 4 / 3 := by
    have hc := partition_complete n
    have hq : 0 ≤ (1 / 4 : ℝ) ^ dimension n := pow_nonneg (by norm_num) _
    linarith
  change (3 / 16 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) ≤
    (1 / 4 : ℝ) ^ (n + 2) / partition n
  apply (le_div_iff₀ (partition_pos n)).2
  have hp : 0 ≤ (1 / 4 : ℝ) ^ (n + 1) := pow_nonneg (by norm_num) _
  have hz := mul_le_mul_of_nonneg_right hZ hp
  have hpow : (1 / 4 : ℝ) ^ (n + 2) = (1 / 4 : ℝ) ^ (n + 1) * (1 / 4) := by
    change (1 / 4 : ℝ) ^ ((n + 1) + 1) = _
    exact pow_succ _ _
  rw [hpow]
  nlinarith

/-- An unconditional scaled witness: no proposed comparison coefficient or
convergence theorem is assumed by this lower bound. -/
theorem complement_mass_inverse_mass_witness (n : ℕ) :
    (9 / 64 : ℝ) * classicalSurvival n (n + 1) (zeroIndex n, lastIndex n) ≤
      stationary n (lastIndex n) * complementMass n
        (quantumIterate n (n + 1) (basisProjector (lastIndex n))) := by
  have hmass := countdown_complement_mass_lower n (n + 1) (by omega)
  have hmin := stationary_last_ge_countdown_survival n
  have hmul := mul_le_mul_of_nonneg_right hmass (stationary_pos n (lastIndex n)).le
  nlinarith

/-- The actual single-time witness already forces the inverse-minimum-mass order. -/
theorem complement_mass_witness_prefactor_lower (n : ℕ) (C : ℝ)
    (hbound : complementMass n
      (quantumIterate n (n + 1) (basisProjector (lastIndex n))) ≤
        C * classicalSurvival n (n + 1) (zeroIndex n, lastIndex n)) :
    (9 / 64 : ℝ) / stationary n (lastIndex n) ≤ C := by
  have hmass := countdown_complement_mass_lower n (n + 1) (by omega)
  have hsurv : 0 < classicalSurvival n (n + 1) (zeroIndex n, lastIndex n) := by
    rw [classicalSurvival_zero_last]
    positivity
  have hC : 0 ≤ C := by
    by_contra hn
    have hneg : C < 0 := lt_of_not_ge hn
    have hprod := mul_neg_of_neg_of_pos hneg hsurv
    linarith
  have hmin := stationary_last_ge_countdown_survival n
  have hmul := mul_le_mul_of_nonneg_left hmin hC
  apply (div_le_iff₀ (stationary_pos n (lastIndex n))).2
  nlinarith

/-- A real consumer of any all-time/all-input complement-mass estimate.
The hypothesis is the proposed estimate, not an assumed necessary coefficient. -/
theorem complement_mass_prefactor_lower (n : ℕ) (C : ℝ)
    (hbound : ∀ (m : ℕ) (ρ : Operator (dimension n)),
      IsDensityOperator ρ →
      (Matrix.trace ((1 - target n) * quantumIterate n m ρ)).re ≤
        C * classicalSurvival n m (zeroIndex n, lastIndex n)) :
    (9 / 64 : ℝ) / stationary n (lastIndex n) ≤ C := by
  apply complement_mass_witness_prefactor_lower n C
  exact hbound (n + 1) (basisProjector (lastIndex n)) (basisProjector_density _)

/-- Keep source legality and the identification of the true minimum mass visible
alongside the stronger prefactor conclusion. -/
theorem reset_shift_prefactor_necessity (n : ℕ) :
    AllowedResetShift n ∧
      (∀ j : State n, stationary n (lastIndex n) ≤ stationary n j) ∧
      stationary n (lastIndex n) = 3 / ((4 : ℝ) ^ dimension n - 1) ∧
      (∀ C : ℝ,
        (∀ (m : ℕ) (ρ : Operator (dimension n)), IsDensityOperator ρ →
          (Matrix.trace ((1 - target n) * quantumIterate n m ρ)).re ≤
            C * classicalSurvival n m (zeroIndex n, lastIndex n)) →
        (9 / 64 : ℝ) / stationary n (lastIndex n) ≤ C) := by
  exact ⟨allowed_reset_shift n, stationary_last_minimal n,
    stationary_last_formula n, complement_mass_prefactor_lower n⟩

end QuantumAlgorithmResearch.CouplingQsampleLifting
