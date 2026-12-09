import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.AdaptiveHybrid
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse.LeafRecords
import Qatlib.Concepts.AdversaryBounds.AdvDuality.RandomizedObservedExecution
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ObservedRisk
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Two-point discrimination by the actual randomized adaptive instrument

The seed law, observed control trees, initial state, and history decoder are
fixed for both oracles. Event masses sum over every structural leaf of the real
randomized Kraus instrument, including rejecting leaves and zero-mass outcomes.
The query cap is the syntax maximum over all seeds and branches.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

variable {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- Mass of a seed-and-observed-history event in the actual full instrument.
Neither the event nor the history table receives the unknown oracle. -/
noncomputable def amplitudeSeedEventMass (p : FinDist J)
    (P : J → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (U : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Operator D) (E : J → List (ℕ × ℕ) → Prop) : ℝ := by
  classical
  exact ∑ r : Σ j, Fin (observedLeafCount (P j)),
    if E r.1 (PaidCoarse.leafRecord (P r.1) r.2) then
      instrumentProb (randomizedObservedInstrument p U hU P hP) rho r else 0

/-- Seed averaging is derived from the actual randomized leaf probabilities
and their oracle-independent observed records. No product output law is assumed. -/
theorem amplitude_seed_event_eq_average (p : FinDist J)
    (P : J → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (U : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Operator D) (E : J → List (ℕ × ℕ) → Prop) :
    amplitudeSeedEventMass p P hP U hU rho E =
      ∑ j, p.prob j * Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation U (P j) rho
        (fun record => if E j record then (1 : ℝ) else 0) := by
  classical
  rw [amplitudeSeedEventMass, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation_eq_instrument U hU (P j) (hP j),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [PaidCoarse.observed_leaf_record U (P j) i,
    (randomized_observed_branch_law p U hU P hP rho j i).2]
  by_cases he : E j (PaidCoarse.leafRecord (P j) i)
  · simp only [ite_eq_left he, mul_one]
  · simp only [ite_eq_right he, mul_zero]

/-- An oracle replacement for one fixed finite randomized adaptive algorithm.
The initial positive state need not be normalized; its full trace is retained. -/
theorem amplitude_seed_event_hybrid (p : FinDist J)
    (P : J → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (N : ℕ) (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Operator D) (hrho : rho.PosSemidef)
    (E : J → List (ℕ × ℕ) → Prop) :
    |amplitudeSeedEventMass p P hP U hU rho E -
        amplitudeSeedEventMass p P hP V hV rho E| ≤
      (N : ℝ) * ‖U - V‖ * (trace rho).re := by
  classical
  rw [amplitude_seed_event_eq_average, amplitude_seed_event_eq_average,
    ← Finset.sum_sub_distrib]
  have hmass : 0 ≤ (trace rho).re := (RCLike.nonneg_iff.mp hrho.trace_nonneg).1
  calc
    _ ≤ ∑ j, |p.prob j * Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation U (P j) rho
          (fun record => if E j record then (1 : ℝ) else 0) -
        p.prob j * Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation V (P j) rho
          (fun record => if E j record then (1 : ℝ) else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, p.prob j * ((N : ℝ) * ‖U - V‖ * (trace rho).re) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul, abs_of_nonneg (p.nonneg j)]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg j)
      have hbudget : (observedQueryBudget (P j) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hN j
      have hhybrid := Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observed_record_oracle_hybrid U V hU hV (P j) (hP j)
        rho hrho (fun record => if E j record then (1 : ℝ) else 0)
        (by intro record; split_ifs <;> norm_num)
      exact hhybrid.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbudget (norm_nonneg (U - V))) hmass)
    _ = _ := by rw [← Finset.sum_mul, p.sum_one, one_mul]

/-- Disjoint observed events share the conserved mass of the same actual
instrument. Positivity is obtained from its physical branch maps. -/
theorem amplitude_seed_disjoint_event_mass_le_trace (p : FinDist J)
    (P : J → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (U : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Operator D) (hrho : rho.PosSemidef)
    (E F : J → List (ℕ × ℕ) → Prop)
    (hEF : ∀ j record, ¬ (E j record ∧ F j record)) :
    amplitudeSeedEventMass p P hP U hU rho E +
        amplitudeSeedEventMass p P hP U hU rho F ≤ (trace rho).re := by
  classical
  unfold amplitudeSeedEventMass
  rw [← Finset.sum_add_distrib,
    ← sum_instrumentProb (randomizedObservedInstrument p U hU P hP) rho]
  apply Finset.sum_le_sum
  intro r _
  have hprob := instrumentProb_nonneg (randomizedObservedInstrument p U hU P hP) hrho r
  by_cases he : E r.1 (PaidCoarse.leafRecord (P r.1) r.2)
  · have hf : ¬ F r.1 (PaidCoarse.leafRecord (P r.1) r.2) :=
      fun hf => hEF _ _ ⟨he, hf⟩
    simp only [ite_eq_left he, ite_eq_right hf, add_zero, le_refl]
  · by_cases hf : F r.1 (PaidCoarse.leafRecord (P r.1) r.2)
    · simp only [ite_eq_right he, ite_eq_left hf, zero_add, le_refl]
    · simpa only [ite_eq_right he, ite_eq_right hf, zero_add] using hprob

/-- G59: two separated targets, each estimated with probability at least 2/3,
force a 1/3 oracle-discrimination gap. All data defining the algorithm and its
initial state are shared, and the decoder sees only seed and observed history. -/
theorem amplitude_seed_two_point_lower (p : FinDist J)
    (P : J → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (N : ℕ) (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Operator D) (hrho : rho.PosSemidef) (htrace : (trace rho).re = 1)
    (decode : J → List (ℕ × ℕ) → ℝ) (a b epsilon : ℝ)
    (hsep : 2 * epsilon < b - a)
    (hsuccessU : (2 / 3 : ℝ) ≤ amplitudeSeedEventMass p P hP U hU rho
      (fun j record => |decode j record - a| ≤ epsilon))
    (hsuccessV : (2 / 3 : ℝ) ≤ amplitudeSeedEventMass p P hP V hV rho
      (fun j record => |decode j record - b| ≤ epsilon)) :
    (1 / 3 : ℝ) ≤ (N : ℝ) * ‖U - V‖ := by
  have hdisjoint : ∀ j record,
      ¬ (|decode j record - a| ≤ epsilon ∧ |decode j record - b| ≤ epsilon) := by
    intro j record hgood
    have ha := (abs_le.mp hgood.1).2
    have hb := (abs_le.mp hgood.2).1
    linarith
  have htotal := amplitude_seed_disjoint_event_mass_le_trace p P hP V hV rho hrho
    (fun j record => |decode j record - a| ≤ epsilon)
    (fun j record => |decode j record - b| ≤ epsilon) hdisjoint
  rw [htrace] at htotal
  have hgap : (1 / 3 : ℝ) ≤
      amplitudeSeedEventMass p P hP U hU rho (fun j record => |decode j record - a| ≤ epsilon) -
        amplitudeSeedEventMass p P hP V hV rho
          (fun j record => |decode j record - a| ≤ epsilon) := by
    linarith
  have hhybrid := amplitude_seed_event_hybrid p P hP N hN U V hU hV rho hrho
    (fun j record => |decode j record - a| ≤ epsilon)
  rw [htrace, mul_one] at hhybrid
  exact hgap.trans ((le_abs_self _).trans hhybrid)

/-- A zero-query algorithm cannot succeed at both strictly separated targets. -/
theorem amplitude_seed_zero_query_impossible (p : FinDist J)
    (P : J → ObservedCircuit (Fin D)) (hP : ∀ j, observedWellFormed (P j))
    (hN : ∀ j, observedQueryBudget (P j) ≤ 0)
    (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Operator D) (hrho : rho.PosSemidef) (htrace : (trace rho).re = 1)
    (decode : J → List (ℕ × ℕ) → ℝ) (a b epsilon : ℝ)
    (hsep : 2 * epsilon < b - a)
    (hsuccessU : (2 / 3 : ℝ) ≤ amplitudeSeedEventMass p P hP U hU rho
      (fun j record => |decode j record - a| ≤ epsilon))
    (hsuccessV : (2 / 3 : ℝ) ≤ amplitudeSeedEventMass p P hP V hV rho
      (fun j record => |decode j record - b| ≤ epsilon)) : False := by
  have hlower := amplitude_seed_two_point_lower p P hP 0 hN U V hU hV rho hrho htrace
    decode a b epsilon hsep hsuccessU hsuccessV
  norm_num at hlower

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
