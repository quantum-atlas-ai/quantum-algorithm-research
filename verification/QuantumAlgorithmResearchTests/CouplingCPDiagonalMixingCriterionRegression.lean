import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDiagonalMixingCriterion
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Strict regression tests for diagonal mixing criteria, Frobenius/deficit sandwich, and Doeblin decay

This test module verifies:
1. Full literal type signatures of the real squared Frobenius identity, the two-sided
   Frobenius/deficit sandwich, the finite-step diagonal mixing `iff` criteria, and the
   uniform coalescence / Doeblin exponential decay theorems.
2. Concrete `Fin 3` evaluations exercising the new theorems on `coalescingSource`,
   `independentSource`, `swapSource3`, and `convexSource`.
3. Standard-axiom-only (`{propext, Classical.choice, Quot.sound}`) `#print axioms`
   audits for all main declarations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPDiagonalMixingCriterion

open Matrix

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDiagonalMixingCriterion
open scoped BigOperators ComplexOrder

/-! ## 1. Real Frobenius squared identity & two-sided sandwich contracts -/

abbrev FrobeniusSqReExpectedSurvivalSqContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ),
    (Matrix.trace
      ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
        (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re =
      ∑ x : Ω, ∑ y : Ω,
        π.prob x * π.prob y * (SourcePair.survival S t x y) ^ 2

example : FrobeniusSqReExpectedSurvivalSqContract :=
  @frobenius_sq_re_eq_expected_survival_sq

abbrev FrobeniusSqReLeTargetDeficitReContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ),
    0 ≤ (Matrix.trace
      ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
        (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re ∧
    (Matrix.trace
      ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
        (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re ≤
      1 - (Matrix.trace
        (sourceTarget π * ((weightedLift S π)^[t]) (diagonalTarget π))).re

example : FrobeniusSqReLeTargetDeficitReContract :=
  @frobenius_sq_re_le_target_deficit_re

abbrev PairSurvivalSqLeFrobeniusSqReContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (x y : Ω),
    π.prob x * π.prob y * (SourcePair.survival S t x y) ^ 2 ≤
      (Matrix.trace
        ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
          (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re

example : PairSurvivalSqLeFrobeniusSqReContract :=
  @pair_survival_sq_le_frobenius_sq_re

/-! ## 2. Exact finite-step diagonal mixing `iff` contracts -/

abbrev DiagonalTargetIterEqSourceTargetIffContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ),
    ((weightedLift S π)^[t]) (diagonalTarget π) = sourceTarget π ↔
      ∀ x y : Ω, SourcePair.survival S t x y = 0

example : DiagonalTargetIterEqSourceTargetIffContract :=
  @diagonalTarget_iter_eq_sourceTarget_iff_survival_eq_zero

abbrev TargetOverlapReEqOneIffContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ),
    (Matrix.trace (sourceTarget π * ((weightedLift S π)^[t]) (diagonalTarget π))).re = 1 ↔
      ∀ x y : Ω, SourcePair.survival S t x y = 0

example : TargetOverlapReEqOneIffContract :=
  @target_overlap_re_eq_one_iff_survival_eq_zero

abbrev FrobeniusSqReEqZeroIffContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ),
    (Matrix.trace
      ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
        (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re = 0 ↔
      ∀ x y : Ω, SourcePair.survival S t x y = 0

example : FrobeniusSqReEqZeroIffContract :=
  @frobenius_sq_re_eq_zero_iff_survival_eq_zero

/-! ## 3. Uniform coalescence / Doeblin exponential decay contracts -/

abbrev SurvivalOneLeOneSubOfCoalescenceLowerBoundContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) {γ : ℝ},
    (∀ x y : Ω, x ≠ y → γ ≤ ∑ a : Ω, S.coupling a a x y) →
    ∀ (x y : Ω), x ≠ y →
    SourcePair.survival S 1 x y ≤ 1 - γ

example : SurvivalOneLeOneSubOfCoalescenceLowerBoundContract :=
  @survival_one_le_one_sub_of_coalescence_lower_bound

abbrev SurvivalLePowOfStepOneLeContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) {u : ℝ}, 0 ≤ u →
    (∀ x y : Ω, x ≠ y → SourcePair.survival S 1 x y ≤ u) →
    ∀ (t : ℕ) (x y : Ω),
    SourcePair.survival S t x y ≤ if x = y then 0 else u ^ t

example : SurvivalLePowOfStepOneLeContract :=
  @survival_le_pow_of_step_one_le

abbrev DiagonalTargetMixingRateOfStepOneLeContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) {u : ℝ}, 0 ≤ u →
    (∀ x y : Ω, x ≠ y → SourcePair.survival S 1 x y ≤ u) →
    ∀ t : ℕ,
    1 - (Matrix.trace
        (sourceTarget π * ((weightedLift S π)^[t]) (diagonalTarget π))).re ≤
      (1 - ∑ x : Ω, (π.prob x) ^ 2) * u ^ t ∧
    (Matrix.trace
      ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
        (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π))).re ≤
      (1 - ∑ x : Ω, (π.prob x) ^ 2) * u ^ (2 * t)

example : DiagonalTargetMixingRateOfStepOneLeContract :=
  @diagonalTarget_mixing_rate_of_step_one_le

abbrev DensityTraceDistanceOfStepOneLeContract : Prop :=
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ {u : ℝ}, 0 ≤ u →
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ u) →
    ∀ (t : ℕ) (ρ : Operator n), ρ.PosSemidef → Matrix.trace ρ = 1 →
    ∀ c : ℝ, 0 ≤ c → (∀ x : Fin n, 1 ≤ c * π.prob x) →
    Matrix.traceNorm (((weightedLift S π)^[t]) ρ - sourceTarget π) / 2 ≤
      Real.sqrt (c * u ^ t)

example : DensityTraceDistanceOfStepOneLeContract :=
  @density_trace_distance_of_step_one_le

/-! ## 4. Concrete `Fin 3` evaluations on `coalescingSource`, `independentSource`, `swapSource3`, and `convexSource` -/

noncomputable def unif3 : Fin 3 → ℝ := fun _ => 1 / 3

theorem unif3_pos : ∀ x : Fin 3, 0 < unif3 x :=
  fun _ => by norm_num [unif3]

theorem unif3_sum : (∑ x : Fin 3, unif3 x) = 1 := by
  norm_num [unif3, Fin.sum_univ_three]

-- 4a. `coalescingSource`: Frobenius distance vanishes for all `t + 1` via `frobenius_sq_re_eq_zero_iff_survival_eq_zero`.
example (t : ℕ) :
    (Matrix.trace
      ((((weightedLift (coalescingSource unif3 unif3_pos unif3_sum)
          (coalescingLaw unif3 unif3_pos unif3_sum))^[t + 1])
            (diagonalTarget (coalescingLaw unif3 unif3_pos unif3_sum)) -
          sourceTarget (coalescingLaw unif3 unif3_pos unif3_sum)).conjTranspose *
        (((weightedLift (coalescingSource unif3 unif3_pos unif3_sum)
          (coalescingLaw unif3 unif3_pos unif3_sum))^[t + 1])
            (diagonalTarget (coalescingLaw unif3 unif3_pos unif3_sum)) -
          sourceTarget (coalescingLaw unif3 unif3_pos unif3_sum)))).re = 0 :=
  (frobenius_sq_re_eq_zero_iff_survival_eq_zero
    (coalescingSource unif3 unif3_pos unif3_sum)
    (coalescingLaw unif3 unif3_pos unif3_sum) (t + 1)).mpr
    (survival_coalescingSource_succ unif3 unif3_pos unif3_sum t)

-- 4b. `independentSource`: Frobenius squared distance at step `t` equals `(2/3) * (2/3)^(2*t)`.
example (t : ℕ) :
    (Matrix.trace
      ((((weightedLift (independentSource unif3 unif3_pos unif3_sum)
          (independentLaw unif3 unif3_pos unif3_sum))^[t])
            (diagonalTarget (independentLaw unif3 unif3_pos unif3_sum)) -
          sourceTarget (independentLaw unif3 unif3_pos unif3_sum)).conjTranspose *
        (((weightedLift (independentSource unif3 unif3_pos unif3_sum)
          (independentLaw unif3 unif3_pos unif3_sum))^[t])
            (diagonalTarget (independentLaw unif3 unif3_pos unif3_sum)) -
          sourceTarget (independentLaw unif3 unif3_pos unif3_sum)))).re ≤
      (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 * t) := by
  have h1 : ∀ x y : Fin 3, x ≠ y →
      SourcePair.survival (independentSource unif3 unif3_pos unif3_sum) 1 x y ≤ 2 / 3 := by
    intro x y hxy
    rw [survival_independentSource, ite_eq_right hxy]
    norm_num [unif3, Fin.sum_univ_three]
  have hrate := (diagonalTarget_mixing_rate_of_step_one_le
    (independentSource unif3 unif3_pos unif3_sum)
    (independentLaw unif3 unif3_pos unif3_sum) (by norm_num : (0 : ℝ) ≤ 2 / 3) h1 t).2
  have hmass : 1 - ∑ x : Fin 3, ((independentLaw unif3 unif3_pos unif3_sum).prob x) ^ 2 = 2 / 3 := by
    norm_num [independentLaw, unif3, Fin.sum_univ_three]
  rwa [hmass] at hrate

-- 4c. `swapSource3`: never mixes diagonalTarget at any step `t` (`((weightedLift swapSource3 swapLaw3)^[t]) (diagonalTarget swapLaw3) ≠ sourceTarget swapLaw3`).
example (t : ℕ) :
    ((weightedLift swapSource3 swapLaw3)^[t]) (diagonalTarget swapLaw3) ≠
      sourceTarget swapLaw3 := by
  intro h
  have h01 := (diagonalTarget_iter_eq_sourceTarget_iff_survival_eq_zero
    swapSource3 swapLaw3 t).mp h 0 1
  rw [survival_swapSource3] at h01
  norm_num at h01

-- 4d. `convexSource`: `ε`-coalescing perturbation of `swapSource3` has survival at most `(1 - ε)^t`.
theorem swapSource3_kernel_eq_coalescing :
    swapSource3.kernel = (coalescingSource unif3 unif3_pos unif3_sum).kernel :=
  rfl

example (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℕ) (x y : Fin 3) :
    SourcePair.survival
        (convexSource swapSource3 (coalescingSource unif3 unif3_pos unif3_sum)
          swapSource3_kernel_eq_coalescing ε hε0 hε1) t x y ≤
      if x = y then 0 else (1 - ε) ^ t :=
  survival_convexSource_coalescingSource_le swapSource3 unif3 unif3_pos unif3_sum
    swapSource3_kernel_eq_coalescing ε hε0 hε1 t x y

/-! ## 5. Axiom audits -/

#print axioms frobenius_sq_re_eq_expected_survival_sq
#print axioms frobenius_sq_re_le_target_deficit_re
#print axioms pair_survival_sq_le_frobenius_sq_re
#print axioms diagonalTarget_iter_eq_sourceTarget_iff_survival_eq_zero
#print axioms target_overlap_re_eq_one_iff_survival_eq_zero
#print axioms frobenius_sq_re_eq_zero_iff_survival_eq_zero
#print axioms survival_one_eq_one_sub_coalescence_mass
#print axioms survival_one_le_one_sub_of_coalescence_lower_bound
#print axioms survival_le_pow_of_step_one_le
#print axioms survival_le_pow_uniform_of_step_one_le
#print axioms diagonalTarget_mixing_rate_of_step_one_le
#print axioms density_trace_distance_of_step_one_le
#print axioms density_trace_distance_sharpened_of_step_one_le
#print axioms convexSource_coalescingSource_coalescence_lower_bound
#print axioms survival_convexSource_coalescingSource_le

end Tests.CouplingCPDiagonalMixingCriterion
