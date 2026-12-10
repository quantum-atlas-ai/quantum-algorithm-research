import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCoalescenceMixing
set_option backward.isDefEq.respectTransparency false
/-!
# Strict regression tests for coalescence vs. quantum mixing synthesis and survival trajectories

This test module verifies:
1. Full literal type signatures of the entrywise, Frobenius, and target-deficit
   identities for iterated `diagonalTarget`, the zero-coalescence rigidity theorems,
   and the exact `t`-step trajectories for the canonical trio (`coalescingSource`,
   `independentSource`, `swapSource3`).
2. Concrete `Fin 3` evaluations comparing the 3-state survival and target-deficit
   trajectories of `coalescingSource`, `independentSource`, and `swapSource3`.
3. Standard-axiom-only (`{propext, Classical.choice, Quot.sound}`) `#print axioms`
   audits for all main declarations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPCoalescenceMixing

open Matrix

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCoalescenceMixing
open scoped BigOperators ComplexOrder

/-! ## 1. Entrywise, Frobenius, and target-deficit contracts for iterated `diagonalTarget` -/

abbrev DiagonalTargetEqSourcePairContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S),
    diagonalTarget π = SourcePair.diagonal π

example : DiagonalTargetEqSourcePairContract :=
  @diagonalTarget_eq_sourcePair_diagonal

abbrev WeightedLiftIterDiagonalTargetSubContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) (t : ℕ) (x y : Ω),
    (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π) x y =
      -(sourceAmplitude π x * sourceAmplitude π y *
        (SourcePair.survival S t x y : ℂ))

example : WeightedLiftIterDiagonalTargetSubContract :=
  @weightedLift_iter_diagonalTarget_sub_sourceTarget_apply

abbrev WeightedLiftIterDiagonalTargetFrobeniusContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) (t : ℕ),
    Matrix.trace
        ((((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π).conjTranspose *
          (((weightedLift S π)^[t]) (diagonalTarget π) - sourceTarget π)) =
      ∑ x : Ω, ∑ y : Ω,
        (π.prob x : ℂ) * (π.prob y : ℂ) * (SourcePair.survival S t x y : ℂ) ^ 2

example : WeightedLiftIterDiagonalTargetFrobeniusContract :=
  @weightedLift_iter_diagonalTarget_frobenius_sq

abbrev TargetDeficitReExpectedSurvivalContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) (t : ℕ),
    1 - (Matrix.trace (sourceTarget π * ((weightedLift S π)^[t]) (diagonalTarget π))).re =
      ∑ x : Ω, ∑ y : Ω, π.prob x * π.prob y * SourcePair.survival S t x y

example : TargetDeficitReExpectedSurvivalContract :=
  @target_deficit_re_eq_expected_survival

abbrev PairSurvivalLeTargetDeficitContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S) (t : ℕ) (x y : Ω),
    π.prob x * π.prob y * SourcePair.survival S t x y ≤
      1 - (Matrix.trace (sourceTarget π * ((weightedLift S π)^[t]) (diagonalTarget π))).re

example : PairSurvivalLeTargetDeficitContract :=
  @pair_survival_le_target_deficit_re

/-! ## 2. Zero-coalescence rigidity contracts -/

abbrev SurvivalEqIteOfNoCoalescenceContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω},
    (∀ a x y : Ω, x ≠ y → S.coupling a a x y = 0) →
    ∀ (t : ℕ) (x y : Ω),
    SourcePair.survival S t x y = if x = y then 0 else 1

example : SurvivalEqIteOfNoCoalescenceContract :=
  @survival_eq_ite_of_no_coalescence

abbrev WeightedLiftIterDiagonalTargetNoCoalescenceContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {S : CouplingSource Ω} (π : StationaryLaw S),
    (∀ a x y : Ω, x ≠ y → S.coupling a a x y = 0) →
    ∀ t : ℕ,
    ((weightedLift S π)^[t]) (diagonalTarget π) = diagonalTarget π

example : WeightedLiftIterDiagonalTargetNoCoalescenceContract :=
  @weightedLift_iter_diagonalTarget_of_no_coalescence

/-! ## 3. Canonical trio trajectory contracts -/

abbrev SurvivalCoalescingSourceSuccContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) (t : ℕ) (x y : Ω),
    SourcePair.survival (coalescingSource π hpos hsum) (t + 1) x y = 0

example : SurvivalCoalescingSourceSuccContract :=
  @survival_coalescingSource_succ

abbrev WeightedLiftIterSuccCoalescingDiagonalContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (πLaw : StationaryLaw (coalescingSource π hpos hsum)) (t : ℕ),
    ((weightedLift (coalescingSource π hpos hsum) πLaw)^[t + 1]) (diagonalTarget πLaw) =
      sourceTarget πLaw

example : WeightedLiftIterSuccCoalescingDiagonalContract :=
  @weightedLift_iter_succ_coalescingSource_diagonalTarget

abbrev SurvivalIndependentSourceContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) (t : ℕ) (x y : Ω),
    SourcePair.survival (independentSource π hpos hsum) t x y =
      if x = y then 0 else (1 - ∑ a : Ω, (π a) ^ 2) ^ t

example : SurvivalIndependentSourceContract :=
  @survival_independentSource

abbrev TargetDeficitReIndependentSourceContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1) (t : ℕ),
    1 - (Matrix.trace
        (sourceTarget (independentStationaryLaw π hpos hsum) *
          ((weightedLift (independentSource π hpos hsum) (independentStationaryLaw π hpos hsum))^[t])
            (diagonalTarget (independentStationaryLaw π hpos hsum)))).re =
      (1 - ∑ a : Ω, (π a) ^ 2) ^ (t + 1)

example : TargetDeficitReIndependentSourceContract :=
  @target_deficit_re_independentSource

abbrev WeightedLiftIterSuccIndependentPhaseProjectorContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    {z : Ω → ℂ}, UnitPhases z → (∑ a, (π a : ℂ) * z a = 0) →
    ∀ (t : ℕ) (x y : Ω),
    (((weightedLift (independentSource π hpos hsum) (independentStationaryLaw π hpos hsum))^[t + 1])
        (phaseProjector (independentStationaryLaw π hpos hsum) z)) x y =
      sourceAmplitude (independentStationaryLaw π hpos hsum) x *
        sourceAmplitude (independentStationaryLaw π hpos hsum) y *
          (1 - (SourcePair.survival (independentSource π hpos hsum) t x y : ℂ))

example : WeightedLiftIterSuccIndependentPhaseProjectorContract :=
  @weightedLift_iter_succ_independentSource_phaseProjector_of_sum_zero

abbrev SurvivalSwapSource3Contract : Prop :=
  ∀ (t : ℕ) (x y : Fin 3),
    SourcePair.survival swapSource3 t x y = if x = y then 0 else 1

example : SurvivalSwapSource3Contract :=
  survival_swapSource3

abbrev TargetDeficitReSwapSource3Contract : Prop :=
  ∀ t : ℕ,
    1 - (Matrix.trace
        (sourceTarget swapStationaryLaw3 *
          ((weightedLift swapSource3 swapStationaryLaw3)^[t])
            (diagonalTarget swapStationaryLaw3))).re =
      2 / 3

example : TargetDeficitReSwapSource3Contract :=
  target_deficit_re_swapSource3

/-! ## 4. Concrete `Fin 3` evaluations for the canonical trio -/

noncomputable def unif3 : Fin 3 → ℝ := fun _ => 1 / 3

theorem unif3_pos : ∀ x : Fin 3, 0 < unif3 x :=
  fun _ => by norm_num [unif3]

theorem unif3_sum : (∑ x : Fin 3, unif3 x) = 1 := by
  norm_num [unif3, Fin.sum_univ_three]

example (t : ℕ) (x y : Fin 3) :
    SourcePair.survival (coalescingSource unif3 unif3_pos unif3_sum) (t + 1) x y = 0 :=
  survival_coalescingSource_succ unif3 unif3_pos unif3_sum t x y

example (t : ℕ) :
    1 - (Matrix.trace
        (sourceTarget (independentLaw unif3 unif3_pos unif3_sum) *
          ((weightedLift (independentSource unif3 unif3_pos unif3_sum)
            (independentLaw unif3 unif3_pos unif3_sum))^[t])
            (diagonalTarget (independentLaw unif3 unif3_pos unif3_sum)))).re =
      (2 / 3 : ℝ) ^ (t + 1) := by
  rw [target_deficit_re_independentSource]
  congr 1
  norm_num [unif3, Fin.sum_univ_three]

example (t : ℕ) :
    1 - (Matrix.trace
        (sourceTarget swapLaw3 *
          ((weightedLift swapSource3 swapLaw3)^[t]) (diagonalTarget swapLaw3))).re =
      2 / 3 :=
  target_deficit_re_swapSource3 t

/-! ## 5. Axiom audits -/

#print axioms diagonalTarget_eq_sourcePair_diagonal
#print axioms weightedLift_iter_diagonalTarget_apply
#print axioms weightedLift_iter_diagonalTarget_sub_sourceTarget_apply
#print axioms weightedLift_iter_diagonalTarget_frobenius_sq
#print axioms target_deficit_re_eq_expected_survival
#print axioms pair_survival_le_target_deficit_re
#print axioms survival_eq_ite_of_no_coalescence
#print axioms weightedLift_iter_diagonalTarget_of_no_coalescence
#print axioms survival_coalescingSource_succ
#print axioms weightedLift_iter_succ_coalescingSource_diagonalTarget
#print axioms sum_prob_mul_prob_ite_ne
#print axioms survival_independentSource
#print axioms target_deficit_re_independentSource
#print axioms weightedLift_iter_succ_independentSource_phaseProjector_of_sum_zero
#print axioms survival_swapSource3
#print axioms weightedLift_iter_swapSource3_diagonalTarget
#print axioms target_deficit_re_swapSource3

end Tests.CouplingCPCoalescenceMixing
