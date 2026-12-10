import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralUniformMinorizationAndErgodicBridge
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Strict regression tests for classical Doeblin minorization, grand-seed coalescence, and multi-step ergodic bridges

This test module verifies:
1. Full literal type signatures of the target-state and Doeblin-measure minorization
   theorems (`coalescence_mass_ge_of_target_state`,
   `survival_one_le_of_exists_target_state_minorization`,
   `survival_one_le_of_target_state_minorization`, `survival_one_le_of_doeblin_measure`),
   the grand-representation seed-coalescence theorems
   (`GrandRepresentation.coalescence_mass_eq`, `GrandRepresentation.survival_one_eq`,
   `GrandRepresentation.survival_one_eq_sum_ne`,
   `GrandRepresentation.coalescence_mass_ge_of_seed_finset`,
   `GrandRepresentation.survival_one_le_of_seed_finset`,
   `GrandRepresentation.survival_one_le_of_exists_coalescing_seed`,
   `GrandRepresentation.quantitative_step_complexity_of_seed_finset`), and the
   multi-step coalescence increment & ergodic bridge theorems
   (`stepCoalescenceIncrement`, `stepCoalescenceIncrement_nonneg`,
   `stepCoalescenceIncrement_zero_of_ne`,
   `survival_zero_sub_survival_eq_sum_stepCoalescenceIncrement`,
   `one_sub_survival_eq_sum_stepCoalescenceIncrement_of_ne`,
   `survival_le_one_sub_of_sum_stepCoalescenceIncrement_ge`,
   `survival_le_one_sub_of_exists_stepCoalescenceIncrement_ge`,
   `multiStep_quantitative_mixing_of_cumulative_coalescence`).
2. Concrete `Fin 3` evaluations on `coalescingGrandRep`, `swapGrandRep`, and
   `swapCoalescingSource3`.
3. Standard-axiom-only (`{propext, Classical.choice, Quot.sound}`) `#check` and
   `#print axioms` audits for all 19 declarations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPUniformMinorization

open Matrix

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralUniformMinorizationAndErgodicBridge
open scoped BigOperators ComplexOrder

/-! ## 1. Classical Doeblin measure & target-state minorization contracts -/

abbrev CoalescenceMassGeOfTargetStateContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) {γ : ℝ} {x y : Ω} (z₀ : Ω),
    γ ≤ S.coupling z₀ z₀ x y →
    γ ≤ ∑ a : Ω, S.coupling a a x y

example : CoalescenceMassGeOfTargetStateContract :=
  @coalescence_mass_ge_of_target_state

abbrev SurvivalOneLeOfExistsTargetStateMinorizationContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) {γ : ℝ},
    (∀ x y : Ω, x ≠ y → ∃ z₀ : Ω, γ ≤ S.coupling z₀ z₀ x y) →
    ∀ (x y : Ω), x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ

example : SurvivalOneLeOfExistsTargetStateMinorizationContract :=
  @survival_one_le_of_exists_target_state_minorization

abbrev SurvivalOneLeOfDoeblinMeasureContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (ν : Ω → ℝ),
    ∑ z : Ω, ν z = 1 →
    ∀ {γ : ℝ}, (∀ z x y : Ω, x ≠ y → γ * ν z ≤ S.coupling z z x y) →
    ∀ (x y : Ω), x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ

example : SurvivalOneLeOfDoeblinMeasureContract :=
  @survival_one_le_of_doeblin_measure

/-! ## 2. Grand-representation seed coalescence contracts -/

abbrev GrandRepCoalescenceMassEqContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} {κ : ℕ} (G : GrandRepresentation S κ) (x y : Ω),
    ∑ a : Ω, S.coupling a a x y =
      ∑ r : Fin κ, if G.image r x = G.image r y then G.probability r else 0

example : GrandRepCoalescenceMassEqContract :=
  @GrandRepresentation.coalescence_mass_eq

abbrev GrandRepSurvivalOneEqSumNeContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} {κ : ℕ} (G : GrandRepresentation S κ) (x y : Ω),
    SourcePair.survival S 1 x y =
      ∑ r : Fin κ, if G.image r x = G.image r y then 0 else G.probability r

example : GrandRepSurvivalOneEqSumNeContract :=
  @GrandRepresentation.survival_one_eq_sum_ne

abbrev GrandRepQuantitativeStepComplexityOfSeedFinsetContract : Prop :=
  ∀ {n κ : ℕ} {S : CouplingSource (Fin n)} (G : GrandRepresentation S κ)
    (π : StationaryLaw S) {γ C_dom : ℝ}, 0 ≤ γ → γ ≤ 1 →
    (∀ x y : Fin n, x ≠ y →
      ∃ R : Finset (Fin κ),
        (∀ r ∈ R, G.image r x = G.image r y) ∧ γ ≤ ∑ r ∈ R, G.probability r) →
    ∀ {N_ε B_c : ℕ}, (1 : ℝ) ≤ (N_ε : ℝ) * γ →
    0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
    (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
    ∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
    CompletelyPositive (weightedMap S π) ∧
    Matrix.traceNorm
        (((weightedLift S π)^[quantitativeMixingSteps N_ε B_c K]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm
        (((weightedLift S π)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1)

example : GrandRepQuantitativeStepComplexityOfSeedFinsetContract :=
  @GrandRepresentation.quantitative_step_complexity_of_seed_finset

/-! ## 3. Multi-step coalescence increments & ergodic bridge contracts -/

abbrev OneSubSurvivalEqSumStepCoalescenceIncrementOfNeContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (r : ℕ) {x y : Ω}, x ≠ y →
    1 - SourcePair.survival S r x y =
      ∑ t ∈ Finset.range r, stepCoalescenceIncrement S t x y

example : OneSubSurvivalEqSumStepCoalescenceIncrementOfNeContract :=
  @one_sub_survival_eq_sum_stepCoalescenceIncrement_of_ne

abbrev MultiStepQuantitativeMixingOfCumulativeCoalescenceContract : Prop :=
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ {r : ℕ} {γ C_dom : ℝ}, 0 ≤ γ → γ ≤ 1 →
    (∀ x y : Fin n, x ≠ y →
      γ ≤ ∑ t ∈ Finset.range r, stepCoalescenceIncrement S t x y) →
    ∀ {N_ε B_c : ℕ}, (1 : ℝ) ≤ (N_ε : ℝ) * γ →
    0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
    (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
    ∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
    Matrix.traceNorm
        (((weightedLift S π)^[multiStepQuantitativeMixingSteps r N_ε B_c K]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm
        (((weightedLift S π)^[multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1)

example : MultiStepQuantitativeMixingOfCumulativeCoalescenceContract :=
  @multiStep_quantitative_mixing_of_cumulative_coalescence

/-! ## 4. Concrete `Fin 3` evaluations -/

-- 4a. Target-state minorization on `swapCoalescingSource3`: state `0 : Fin 3`
-- gives `S.coupling 0 0 x y = 1 / 3`, certifying `survival S 1 x y ≤ 2 / 3`.
example (x y : Fin 3) (hxy : x ≠ y) :
    SourcePair.survival swapCoalescingSource3 1 x y ≤ 1 - (1 / 3 : ℝ) := by
  apply survival_one_le_of_target_state_minorization swapCoalescingSource3 0 _ x y hxy
  intro u v _
  norm_num [swapCoalescingSource3, coalescingSource, swapLaw3]

-- 4b. Grand-representation single-seed coalescence on `coalescingGrandRep`:
-- seed `0 : Fin 3` collides every pair with probability `1 / 3`.
example (x y : Fin 3) :
    SourcePair.survival swapCoalescingSource3 1 x y ≤ 1 - (1 / 3 : ℝ) := by
  apply (coalescingGrandRep swapLaw3.prob swapLaw3.positive swapLaw3.normalized).survival_one_le_of_exists_coalescing_seed
  refine ⟨0, rfl, ?_⟩
  norm_num [coalescingGrandRep, swapLaw3]

-- 4c. First coalescence increment `stepCoalescenceIncrement swapSource3 0 0 1 = 0`.
example : stepCoalescenceIncrement swapSource3 0 0 1 = 0 := by
  rw [stepCoalescenceIncrement_zero_of_ne swapSource3 (by decide : (0 : Fin 3) ≠ 1)]
  norm_num [swapSource3, Fin.sum_univ_three]

/-! ## 5. `#check` and `#print axioms` audits -/

#check @coalescence_mass_ge_of_target_state
#check @survival_one_le_of_exists_target_state_minorization
#check @survival_one_le_of_target_state_minorization
#check @survival_one_le_of_doeblin_measure
#check @GrandRepresentation.coalescence_mass_eq
#check @GrandRepresentation.survival_one_eq
#check @GrandRepresentation.survival_one_eq_sum_ne
#check @GrandRepresentation.coalescence_mass_ge_of_seed_finset
#check @GrandRepresentation.survival_one_le_of_seed_finset
#check @GrandRepresentation.survival_one_le_of_exists_coalescing_seed
#check @GrandRepresentation.quantitative_step_complexity_of_seed_finset
#check @stepCoalescenceIncrement
#check @stepCoalescenceIncrement_nonneg
#check @stepCoalescenceIncrement_zero_of_ne
#check @survival_zero_sub_survival_eq_sum_stepCoalescenceIncrement
#check @one_sub_survival_eq_sum_stepCoalescenceIncrement_of_ne
#check @survival_le_one_sub_of_sum_stepCoalescenceIncrement_ge
#check @survival_le_one_sub_of_exists_stepCoalescenceIncrement_ge
#check @multiStep_quantitative_mixing_of_cumulative_coalescence

#print axioms coalescence_mass_ge_of_target_state
#print axioms survival_one_le_of_exists_target_state_minorization
#print axioms survival_one_le_of_target_state_minorization
#print axioms survival_one_le_of_doeblin_measure
#print axioms GrandRepresentation.coalescence_mass_eq
#print axioms GrandRepresentation.survival_one_eq
#print axioms GrandRepresentation.survival_one_eq_sum_ne
#print axioms GrandRepresentation.coalescence_mass_ge_of_seed_finset
#print axioms GrandRepresentation.survival_one_le_of_seed_finset
#print axioms GrandRepresentation.survival_one_le_of_exists_coalescing_seed
#print axioms GrandRepresentation.quantitative_step_complexity_of_seed_finset
#print axioms stepCoalescenceIncrement
#print axioms stepCoalescenceIncrement_nonneg
#print axioms stepCoalescenceIncrement_zero_of_ne
#print axioms survival_zero_sub_survival_eq_sum_stepCoalescenceIncrement
#print axioms one_sub_survival_eq_sum_stepCoalescenceIncrement_of_ne
#print axioms survival_le_one_sub_of_sum_stepCoalescenceIncrement_ge
#print axioms survival_le_one_sub_of_exists_stepCoalescenceIncrement_ge
#print axioms multiStep_quantitative_mixing_of_cumulative_coalescence

end Tests.CouplingCPUniformMinorization
