import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse.FiniteSeedRisk
import Mathlib.Tactic.FinCases
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.AdaptiveHybrid
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ObservedRisk
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ProjectiveRisk
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.ShadowModels.ShadowChannel

set_option autoImplicit false

namespace Qatlib.Tests.InverseFreePaidCoarseRiskRegression

open Qatlib Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse
open scoped ComplexOrder Matrix.Norms.L2Operator

-- Exact G32a/b/c types retain arbitrary dimension, unnormalized positive input,
-- one fixed adaptive tree, and one history-only decoder for both unknown oracles.
example {d : ℕ} (U V W : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    |(Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo U W)^2 - (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo V W)^2| ≤ 4 * ‖U - V‖ :=
  Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo_sq_lipschitz_left_of_unitary U V W hU hV hW

example {d : ℕ} (U V : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Operator d) (hρ : ρ.PosSemidef)
    (f : List (ℕ × ℕ) → ℝ) (hf : ∀ h, 0 ≤ f h ∧ f h ≤ 1) :
    |Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation U P ρ f - Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation V P ρ f|
      ≤ (observedQueryBudget P : ℝ) * ‖U - V‖ * (Matrix.trace ρ).re :=
  Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observed_record_oracle_hybrid U V hU hV P hP ρ hρ f hf

example {d : ℕ} (U V : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Operator d) (hρ : ρ.PosSemidef)
    (decode : List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ) :
    |observedProjectiveRisk U P ρ decode - observedProjectiveRisk V P ρ decode|
      ≤ 4 * ((observedQueryBudget P : ℝ) + 1) * ‖U - V‖ * (trace ρ).re :=
  observed_projective_risk_lipschitz U V hU hV P hP ρ hρ decode

private noncomputable def plusProjection : Operator 2 := fun _ _ => (1 / 2 : ℂ)

private theorem plusProjection_valid : IsOrthogonalProjector plusProjection := by
  constructor
  · ext i j
    norm_num [plusProjection, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    norm_num [plusProjection, Matrix.conjTranspose_apply]

private theorem plusProjection_positive : plusProjection.PosSemidef := by
  have hp := Matrix.posSemidef_self_mul_conjTranspose plusProjection
  rw [show plusProjectionᴴ = plusProjection from plusProjection_valid.2,
    plusProjection_valid.1] at hp
  exact hp

private noncomputable def xGate : Operator 2 := fun i j => if i = j then 0 else 1
private noncomputable def zGate : Operator 2 :=
  Matrix.diagonal fun i => if i = 0 then 1 else -1

private theorem xGate_unitary : xGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [xGate, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem zGate_unitary : zGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zGate, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

private theorem id_unitary (d : ℕ) : (1 : Operator d) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  Submonoid.one_mem _

-- A coherent input and non-diagonal measurement distinguish I from Z. The
-- selected branch then runs a known X gate and a second query, while the other
-- branch halts. Its zero-mass occurrence still pays the two-query syntax cap.
private noncomputable def adaptive : ObservedCircuit (Fin 2) :=
  .step .query (.project plusProjection (.halt false)
    (.step (.gate xGate) (.step .query (.halt true))))

private theorem adaptive_valid : observedWellFormed adaptive :=
  ⟨plusProjection_valid, trivial, xGate_unitary, trivial⟩

private def recordBit (h : List (ℕ × ℕ)) : ℝ := if (2, 1) ∈ h then 1 else 0

private theorem recordBit_bounds (h : List (ℕ × ℕ)) :
    0 ≤ recordBit h ∧ recordBit h ≤ 1 := by
  unfold recordBit
  split_ifs <;> norm_num

example : observedQueryBudget adaptive = 2 ∧ observedLeafCount adaptive = 2 := ⟨rfl, rfl⟩

private theorem identity_payoff :
    Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation (1 : Operator 2) adaptive plusProjection recordBit = 1 := by
  norm_num [Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation, observedMixedTraces, mixedMass, adaptive, recordBit,
    conjBranch_apply, trace, plusProjection, xGate, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem phase_flip_payoff :
    Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation zGate adaptive plusProjection recordBit = 0 := by
  norm_num [Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation, observedMixedTraces, mixedMass, adaptive, recordBit,
    conjBranch_apply, trace, plusProjection, xGate, zGate, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

example : 0 < |Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation (1 : Operator 2) adaptive plusProjection recordBit -
    Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation zGate adaptive plusProjection recordBit| := by
  rw [identity_payoff, phase_flip_payoff]
  norm_num

example : |Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation (1 : Operator 2) adaptive plusProjection recordBit -
    Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation zGate adaptive plusProjection recordBit| ≤
      (observedQueryBudget adaptive : ℝ) * ‖(1 : Operator 2) - zGate‖ *
        (trace plusProjection).re :=
  Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observed_record_oracle_hybrid 1 zGate (id_unitary 2) zGate_unitary adaptive adaptive_valid
    plusProjection plusProjection_positive recordBit recordBit_bounds

-- Zero input mass is not postselected away and needs no normalization premise.
example (U V : Operator 3) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    |Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation U (.step .query (.halt true)) 0 recordBit -
        Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation V (.step .query (.halt true)) 0 recordBit| ≤ 0 := by
  simpa using Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observed_record_oracle_hybrid U V hU hV (.step .query (.halt true)) trivial
    0 Matrix.PosSemidef.zero recordBit recordBit_bounds

-- The empty basis and the zero-outcome measurement remain covered.
private def emptyMeasure : ObservedCircuit (Fin 0) := .measure 0 Fin.elim0 Fin.elim0

example : |Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation (1 : Operator 0) emptyMeasure 0 recordBit -
    Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation (1 : Operator 0) emptyMeasure 0 recordBit| ≤ 0 := by
  calc
    _ ≤ (observedQueryBudget emptyMeasure : ℝ) * ‖(1 : Operator 0) - 1‖ *
        (trace (0 : Operator 0)).re :=
      Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observed_record_oracle_hybrid 1 1 (id_unitary 0) (id_unitary 0) emptyMeasure
        (fun i => Fin.elim0 i) 0 Matrix.PosSemidef.zero recordBit recordBit_bounds
    _ = 0 := by simp

example : Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo (1 : Operator 0) 1 = 0 := Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo_self _

example (z : unitary ℂ) (V : Operator 3) : Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo ((z : ℂ) • V) V = 0 :=
  Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.dpo_phase_smul z V

-- The same structural label decodes without receiving either oracle matrix.
example (U V : Operator 2) (i : Fin (observedLeafCount adaptive)) :
    (observedLeaf U adaptive i).outcomes = (observedLeaf V adaptive i).outcomes :=
  observed_leaf_history_oracle_independent U V adaptive i

private noncomputable def seedCoin : FinDist Bool where
  prob b := if b then 3 / 4 else 1 / 4
  nonneg b := by cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

private noncomputable def seedPrograms (b : Bool) : ObservedCircuit (Fin 2) :=
  if b then adaptive else .halt false

private theorem seedPrograms_valid (b : Bool) : observedWellFormed (seedPrograms b) := by
  cases b
  · trivial
  · exact adaptive_valid

private noncomputable def seedDecoder (b : Bool) (_ : List (ℕ × ℕ)) :
    Matrix.unitaryGroup (Fin 2) ℂ := if b then ⟨zGate, zGate_unitary⟩ else 1

example : finiteSeedDecode seedPrograms seedDecoder
    ⟨true, ⟨1, by decide⟩⟩ = ⟨zGate, zGate_unitary⟩ := rfl

-- Actual finite coin weights the real rejecting leaf; the impossible accepting
-- leaf stays in the family and in its structural cap.
example : instrumentProb
    (randomizedObservedInstrument seedCoin zGate zGate_unitary seedPrograms seedPrograms_valid)
    plusProjection ⟨true, ⟨0, by decide⟩⟩ = 3 / 4 := by
  rw [(randomized_observed_branch_law seedCoin zGate zGate_unitary seedPrograms
    seedPrograms_valid plusProjection true ⟨0, by decide⟩).2]
  change (3 / 4 : ℝ) * (trace (conjBranch (observedLeaf zGate adaptive (0 : Fin 2)).operator
    plusProjection)).re = 3 / 4
  simp only [observedLeaf, List.get_eq_getElem]
  dsimp only [Fin.cast]
  norm_num [observedKrausLeaves, Qatlib.Concepts.ShadowModels.ShadowChannel.ObservedKrausLeaf.prepend,
    adaptive, conjBranch_apply, plusProjection, zGate, trace, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

example (U V : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    |finiteSeedRisk seedCoin seedPrograms seedPrograms_valid seedDecoder U hU plusProjection -
        finiteSeedRisk seedCoin seedPrograms seedPrograms_valid seedDecoder V hV plusProjection|
      ≤ 4 * ((2 : ℝ) + 1) * ‖U - V‖ * (trace plusProjection).re := by
  apply finite_seed_risk_lipschitz seedCoin seedPrograms seedPrograms_valid seedDecoder 2
    _ U V hU hV plusProjection plusProjection_positive
  intro b
  cases b <;> decide

#print axioms Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observed_record_oracle_hybrid
#print axioms observed_projective_risk_lipschitz
#print axioms finite_seed_risk_lipschitz

end Qatlib.Tests.InverseFreePaidCoarseRiskRegression
