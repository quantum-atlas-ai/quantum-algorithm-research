import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonSeedMixedBridge
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ObservedRisk
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Actual mixed leaf probabilities when classical randomness also selects the
initial input. The seed law, state family, trees and decoder are fixed before U.
This is a conditional preparation policy, not the common-input instrument with
its input replaced by the unconditional average state.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder
variable {D s : ℕ}

/-- Complete randomized Kraus leaf mass, using the initial density selected by
that seed. Rejecting histories and zero-weight seeds remain in the sum. -/
noncomputable def seedDependentMixedEventMass (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin s → Operator D) (E : Fin s → List (ℕ×ℕ) → Prop) : ℝ :=
  ∑ r : Σ j, Fin (observedLeafCount (P j)),
    if E r.1 (PaidCoarse.leafRecord (P r.1) r.2) then
      instrumentProb (randomizedObservedInstrument p O hO P hP) (rho r.1) r else 0

/-- Actual queries of the same conditional preparation and complete leaf law. -/
noncomputable def seedDependentMixedExpectedQueries (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin s → Operator D) : ℝ :=
  ∑ r : Σ j, Fin (observedLeafCount (P j)),
    instrumentProb (randomizedObservedInstrument p O hO P hP) (rho r.1) r *
      (observedLeaf O (P r.1) r.2).queries

/-- Each event has nonnegative mass for every positive initial component. -/
theorem seed_dependent_mixed_event_nonneg (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin s → Operator D) (hrho : ∀ j, (rho j).PosSemidef)
    (E : Fin s → List (ℕ×ℕ) → Prop) :
    0 ≤ seedDependentMixedEventMass p P hP O hO rho E := by
  apply Finset.sum_nonneg
  intro r _
  split_ifs
  · exact instrumentProb_nonneg (randomizedObservedInstrument p O hO P hP) (hrho r.1) r
  · exact le_rfl

/-- Constant initial families recover the original exact instrument event. -/
theorem seedDependentMixedEventMass_const (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Operator D) (E : Fin s → List (ℕ×ℕ) → Prop) :
    seedDependentMixedEventMass p P hP O hO (fun _ => rho) E =
      amplitudeSeedEventMass p P hP O hO rho E := rfl

/-- Average law derived from physical Kraus leaves, without normalization. -/
theorem seed_dependent_mixed_event_average (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin s → Operator D) (E : Fin s → List (ℕ×ℕ) → Prop) :
    seedDependentMixedEventMass p P hP O hO rho E =
      ∑ j, p.prob j * mixedObservedEventMass O (P j) (rho j)
        (fun _ rec => decide (E j rec)) := by
  unfold seedDependentMixedEventMass
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = p.prob j * Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation O (P j) (rho j)
        (fun rec => if E j rec then (1 : ℝ) else 0) := by
      rw [Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation_eq_instrument O hO (P j) (hP j),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [PaidCoarse.observed_leaf_record O (P j) i,
        (randomized_observed_branch_law p O hO P hP (rho j) j i).2]
      by_cases h : E j (PaidCoarse.leafRecord (P j) i)
      · simp only [if_pos h, mul_one]
      · simp only [if_neg h, mul_zero]
    _ = _ := by
      simp only [Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation, mixedObservedEventMass,
        mul_ite, mul_one, mul_zero, decide_eq_true_eq]

/-- The actual expected query count uses the same per-seed input. -/
theorem seed_dependent_mixed_expected_average (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin s → Operator D) :
    seedDependentMixedExpectedQueries p P hP O hO rho =
      ∑ j, p.prob j * mixedExpectedQueries O (P j) (rho j) := by
  unfold seedDependentMixedExpectedQueries
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [mixedExpectedQueries_eq_instrumentProb O hO (P j) (hP j) (rho j),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(randomized_observed_branch_law p O hO P hP (rho j) j i).2]
  ring

/-- All original histories together have unit mass on every oracle. -/
theorem seed_dependent_mixed_mass_one (p : FinDist (Fin s))
    (P : Fin s → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Fin s → Operator D) (hrho : ∀ j, IsDensityOperator (rho j)) :
    seedDependentMixedEventMass p P hP O hO rho (fun _ _ => True) = 1 := by
  rw [seed_dependent_mixed_event_average]
  have hm (j : Fin s) : mixedObservedEventMass O (P j) (rho j) (fun _ _ => true) = 1 := by
    simpa [mixedObservedEventMass] using
      (observedMixedTraces_mass_and_density O hO (P j) (hP j) (rho j)).2.2 (hrho j)
  simpa only [decide_true, hm, mul_one] using p.sum_one
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
