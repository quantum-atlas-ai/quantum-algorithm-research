import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.AdaptiveHybrid
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ObservedRisk
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ProjectiveRisk
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-!
# Common continuity bound for execution-derived projective risk

The decoder is a fixed function of the observed classical history. Both parts
of risk variation are proved: changing the actual adaptive output law and
changing the projective loss target. No continuity of a good-event indicator
or oracle-dependent choice of decoder is used.
-/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ}

/-- A uniform payoff displacement costs its bound times the full input mass. -/
theorem observed_record_payoff_error (O : Operator d)
    (hO : O ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Operator d) (hρ : ρ.PosSemidef)
    (f g : List (ℕ × ℕ) → ℝ) (C : ℝ) (hfg : ∀ h, |f h - g h| ≤ C) :
    |Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation O P ρ f - Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation O P ρ g|
      ≤ C * (trace ρ).re := by
  rw [Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation_eq_instrument O hO P hP,
    Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation_eq_instrument O hO P hP, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |instrumentProb (observedInstrument O hO P hP) ρ i *
          f (observedLeaf O P i).outcomes -
        instrumentProb (observedInstrument O hO P hP) ρ i *
          g (observedLeaf O P i).outcomes| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, instrumentProb (observedInstrument O hO P hP) ρ i * C := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul,
        abs_of_nonneg (instrumentProb_nonneg (observedInstrument O hO P hP) hρ i)]
      exact mul_le_mul_of_nonneg_left (hfg _)
        (instrumentProb_nonneg (observedInstrument O hO P hP) hρ i)
    _ = _ := by rw [← Finset.sum_mul, sum_instrumentProb]; ring

private theorem recordExpectation_div (O : Operator d)
    (hO : O ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Operator d) (f : List (ℕ × ℕ) → ℝ) (c : ℝ) :
    Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation O P ρ (fun h => f h / c) =
      Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation O P ρ f / c := by
  rw [Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation_eq_instrument O hO P hP,
    Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation_eq_instrument O hO P hP, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm

/-- Loss on a history-only unitary decoder, bounded even on every bad record. -/
noncomputable def projectiveRecordLoss (U : Operator d)
    (decode : List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (h : List (ℕ × ℕ)) : ℝ :=
  (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo U (decode h)) ^ 2

theorem projectiveRecordLoss_bounds (U : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (decode : List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (h : List (ℕ × ℕ)) :
    0 ≤ projectiveRecordLoss U decode h ∧ projectiveRecordLoss U decode h ≤ 4 := by
  have h0 := Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo_nonneg U (decode h)
  have h2 := Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo_le_two_of_unitary U (decode h) hU (decode h).property
  dsimp [projectiveRecordLoss]
  exact ⟨sq_nonneg _, by nlinarith⟩

/-- Actual squared projective risk of one fixed observed program and decoder. -/
noncomputable def observedProjectiveRisk (U : Operator d)
    (P : ObservedCircuit (Fin d)) (ρ : Operator d)
    (decode : List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation U P ρ (projectiveRecordLoss U decode)

/-- The common `4(N+1)` risk bound for a real adaptive program. The program
and classical decoder are the same for both unknown oracles. -/
theorem observed_projective_risk_lipschitz (U V : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Operator d) (hρ : ρ.PosSemidef)
    (decode : List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ) :
    |observedProjectiveRisk U P ρ decode - observedProjectiveRisk V P ρ decode|
      ≤ 4 * ((observedQueryBudget P : ℝ) + 1) * ‖U - V‖ * (trace ρ).re := by
  have hscaled : ∀ h, 0 ≤ projectiveRecordLoss U decode h / 4 ∧
      projectiveRecordLoss U decode h / 4 ≤ 1 := by
    intro h
    have hb := projectiveRecordLoss_bounds U hU decode h
    constructor <;> linarith
  have hhybrid := Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observed_record_oracle_hybrid U V hU hV P hP ρ hρ
    (fun h => projectiveRecordLoss U decode h / 4) hscaled
  rw [recordExpectation_div U hU P hP, recordExpectation_div V hV P hP] at hhybrid
  have hdist : |Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation U P ρ (projectiveRecordLoss U decode) -
      Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation V P ρ (projectiveRecordLoss U decode)| ≤
      4 * (observedQueryBudget P : ℝ) * ‖U - V‖ * (trace ρ).re := by
    rw [← sub_div, abs_div] at hhybrid
    norm_num at hhybrid
    linarith
  have hloss := observed_record_payoff_error V hV P hP ρ hρ
    (projectiveRecordLoss U decode) (projectiveRecordLoss V decode) (4 * ‖U - V‖)
    (fun h => Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo_sq_lipschitz_left_of_unitary U V (decode h) hU hV (decode h).property)
  dsimp only [observedProjectiveRisk]
  calc
    _ ≤ |Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation U P ρ (projectiveRecordLoss U decode) -
            Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation V P ρ (projectiveRecordLoss U decode)| +
          |Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation V P ρ (projectiveRecordLoss U decode) -
            Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation V P ρ (projectiveRecordLoss V decode)| := abs_sub_le _ _ _
    _ ≤ 4 * (observedQueryBudget P : ℝ) * ‖U - V‖ * (trace ρ).re +
          (4 * ‖U - V‖) * (trace ρ).re := add_le_add hdist hloss
    _ = _ := by ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse
