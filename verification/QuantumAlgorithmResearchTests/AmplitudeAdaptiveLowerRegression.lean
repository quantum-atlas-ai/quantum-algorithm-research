import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeAdaptiveLower
import Mathlib.Tactic.FinCases
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ObservedRisk
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Independent full-type consumers for G59, together with actual instrument
fixtures. The equality case has a common scalar midpoint and succeeds with no
queries, so replacing strict separation by a weak inequality is invalid. -/

set_option autoImplicit false

namespace Qatlib.Tests.AmplitudeAdaptiveLowerRegression

open Qatlib Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

-- Lock the actual raw-outcome definition, rather than a postulated output law.
example {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (p : FinDist J) (P : J → ObservedCircuit (Fin D))
    (hP : ∀ j, observedWellFormed (P j))
    (U : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Operator D) (E : J → List (ℕ × ℕ) → Prop) :
    amplitudeSeedEventMass p P hP U hU rho E =
      ∑ r : Σ j, Fin (observedLeafCount (P j)),
        if E r.1 (PaidCoarse.leafRecord (P r.1) r.2) then
          instrumentProb (randomizedObservedInstrument p U hU P hP) rho r else 0 := rfl

-- Full averaging type includes arbitrary input, seed law, and observed event.
example {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (p : FinDist J) (P : J → ObservedCircuit (Fin D))
    (hP : ∀ j, observedWellFormed (P j))
    (U : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Operator D) (E : J → List (ℕ × ℕ) → Prop) :
    amplitudeSeedEventMass p P hP U hU rho E =
      ∑ j, p.prob j * Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation U (P j) rho
        (fun record => if E j record then (1 : ℝ) else 0) :=
  amplitude_seed_event_eq_average p P hP U hU rho E

-- Full hybrid type keeps the input unnormalized and uses a worst-path cap.
example {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (p : FinDist J) (P : J → ObservedCircuit (Fin D))
    (hP : ∀ j, observedWellFormed (P j))
    (N : ℕ) (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (rho : Operator D) (hrho : rho.PosSemidef)
    (E : J → List (ℕ × ℕ) → Prop) :
    |amplitudeSeedEventMass p P hP U hU rho E -
        amplitudeSeedEventMass p P hP V hV rho E| ≤
      (N : ℝ) * ‖U - V‖ * (trace rho).re :=
  amplitude_seed_event_hybrid p P hP N hN U V hU hV rho hrho E

-- Full endpoint type: the same seed, trees, state and decoder occur on both sides.
example {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (p : FinDist J) (P : J → ObservedCircuit (Fin D))
    (hP : ∀ j, observedWellFormed (P j))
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
    (1 / 3 : ℝ) ≤ (N : ℝ) * ‖U - V‖ :=
  amplitude_seed_two_point_lower p P hP N hN U V hU hV rho hrho htrace
    decode a b epsilon hsep hsuccessU hsuccessV

-- The zero-query consequence retains every physical and success hypothesis.
example {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (p : FinDist J) (P : J → ObservedCircuit (Fin D))
    (hP : ∀ j, observedWellFormed (P j))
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
      (fun j record => |decode j record - b| ≤ epsilon)) : False :=
  amplitude_seed_zero_query_impossible p P hP hN U V hU hV rho hrho htrace
    decode a b epsilon hsep hsuccessU hsuccessV

-- All outcomes conserve the actual trace, including arbitrary non-density input.
example {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (p : FinDist J) (P : J → ObservedCircuit (Fin D))
    (hP : ∀ j, observedWellFormed (P j))
    (U : Operator D) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (rho : Operator D) :
    amplitudeSeedEventMass p P hP U hU rho (fun _ _ => True) = (trace rho).re := by
  unfold amplitudeSeedEventMass
  simp only [ite_true]
  exact sum_instrumentProb (randomizedObservedInstrument p U hU P hP) rho

-- Zero mass is covered without normalizing or postselecting it.
example {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (p : FinDist J) (P : J → ObservedCircuit (Fin D))
    (hP : ∀ j, observedWellFormed (P j))
    (N : ℕ) (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (U V : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (E : J → List (ℕ × ℕ) → Prop) :
    |amplitudeSeedEventMass p P hP U hU 0 E -
        amplitudeSeedEventMass p P hP V hV 0 E| ≤ 0 := by
  simpa using amplitude_seed_event_hybrid p P hP N hN U V hU hV 0 Matrix.PosSemidef.zero E

private theorem id_unitary (D : ℕ) : (1 : Operator D) ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  Submonoid.one_mem _

private noncomputable def unitSeed : FinDist Unit where
  prob _ := 1
  nonneg _ := by norm_num
  sum_one := by simp

private def haltProgram (_ : Unit) : ObservedCircuit (Fin 1) := .halt false

private theorem haltProgram_valid (j : Unit) : observedWellFormed (haltProgram j) := trivial

private theorem scalar_midpoint_mass (target : ℝ)
    (hgood : |(1 / 2 : ℝ) - target| ≤ 1 / 2) :
    amplitudeSeedEventMass unitSeed haltProgram haltProgram_valid 1 (id_unitary 1) 1
      (fun _ _ => |(1 / 2 : ℝ) - target| ≤ 1 / 2) = 1 := by
  have hevent : (fun (_ : Unit) (_ : List (ℕ × ℕ)) => |(1 / 2 : ℝ) - target| ≤ 1 / 2) =
      (fun _ _ => True) := by
    funext _ _
    exact propext ⟨fun _ => True.intro, fun _ => hgood⟩
  rw [hevent]
  unfold amplitudeSeedEventMass
  simp only [ite_true]
  rw [sum_instrumentProb]
  norm_num [trace, Fin.sum_univ_one, Matrix.one_apply]

-- A single scalar report at the common midpoint has success 1 for both closed
-- intervals at separation exactly 2 epsilon, while the proposed lower bound fails.
example :
    amplitudeSeedEventMass unitSeed haltProgram haltProgram_valid 1 (id_unitary 1) 1
      (fun _ _ => |(1 / 2 : ℝ) - 0| ≤ 1 / 2) = 1 ∧
    amplitudeSeedEventMass unitSeed haltProgram haltProgram_valid 1 (id_unitary 1) 1
      (fun _ _ => |(1 / 2 : ℝ) - 1| ≤ 1 / 2) = 1 ∧
    2 * (1 / 2 : ℝ) ≤ 1 - 0 ∧
    ¬ ((1 / 3 : ℝ) ≤ (0 : ℝ) * ‖(1 : Operator 1) - 1‖) := by
  rw [scalar_midpoint_mass 0 (by norm_num), scalar_midpoint_mass 1 (by norm_num)]
  norm_num

example : observedQueryBudget (haltProgram ()) = 0 := rfl

-- The common-midpoint fixture uses a genuine scalar density input.
example : (1 : Operator 1).PosSemidef ∧ (trace (1 : Operator 1)).re = 1 := by
  constructor
  · simpa using Matrix.posSemidef_self_mul_conjTranspose (1 : Operator 1)
  · norm_num [trace, Fin.sum_univ_one, Matrix.one_apply]

-- The scalar overlap mechanism also holds at every ordered pair of targets.
example (a b : ℝ) (hab : a ≤ b) :
    |(a + b) / 2 - a| ≤ (b - a) / 2 ∧
    |(a + b) / 2 - b| ≤ (b - a) / 2 ∧
    2 * ((b - a) / 2) = b - a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ (a + b) / 2 - a)]
    linarith
  · rw [abs_of_nonpos (by linarith : (a + b) / 2 - b ≤ 0)]
    linarith
  · ring

-- A real one-query experiment distinguishes I and Z on a coherent positive
-- input. Both success masses below are computed from its actual mixed branches.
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

private noncomputable def zGate : Operator 2 :=
  Matrix.diagonal fun i => if i = 0 then 1 else -1

private theorem zGate_unitary : zGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zGate, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

private noncomputable def oneQueryProgram (_ : Unit) : ObservedCircuit (Fin 2) :=
  .step .query (.project plusProjection (.halt false) (.halt true))

private theorem oneQueryProgram_valid (j : Unit) : observedWellFormed (oneQueryProgram j) :=
  ⟨plusProjection_valid, trivial, trivial⟩

private def bitDecode (_ : Unit) (record : List (ℕ × ℕ)) : ℝ :=
  if (2, 1) ∈ record then 0 else 1

private theorem identity_success :
    amplitudeSeedEventMass unitSeed oneQueryProgram oneQueryProgram_valid 1 (id_unitary 2)
      plusProjection (fun j record => |bitDecode j record - 0| ≤ (1 / 4 : ℝ)) = 1 := by
  rw [amplitude_seed_event_eq_average]
  norm_num [unitSeed, oneQueryProgram, bitDecode, Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation,
    observedMixedTraces, mixedMass, conjBranch_apply, trace, plusProjection,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem phase_flip_success :
    amplitudeSeedEventMass unitSeed oneQueryProgram oneQueryProgram_valid zGate zGate_unitary
      plusProjection (fun j record => |bitDecode j record - 1| ≤ (1 / 4 : ℝ)) = 1 := by
  rw [amplitude_seed_event_eq_average]
  norm_num [unitSeed, oneQueryProgram, bitDecode, Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation,
    observedMixedTraces, mixedMass, conjBranch_apply, trace, plusProjection, zGate,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Fin.sum_univ_two]

example : (1 / 3 : ℝ) ≤ (1 : ℝ) * ‖(1 : Operator 2) - zGate‖ := by
  have h := amplitude_seed_two_point_lower unitSeed oneQueryProgram oneQueryProgram_valid 1
    (by intro j; exact le_rfl) 1 zGate (id_unitary 2) zGate_unitary
    plusProjection plusProjection_positive
    (by norm_num [trace, plusProjection, Fin.sum_univ_two]) bitDecode 0 1 (1 / 4)
    (by norm_num) (by rw [identity_success]; norm_num)
    (by rw [phase_flip_success]; norm_num)
  simpa only [Nat.cast_one] using h

-- A zero-weight seed still retains both outcomes and a longer adaptive branch.
private noncomputable def zeroSeed : FinDist Bool where
  prob j := if j then 0 else 1
  nonneg j := by cases j <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

private def unequalPrograms (j : Bool) : ObservedCircuit (Fin 1) :=
  if j then .project 1 (.halt false) (.step .query (.halt true)) else .halt false

private theorem unequalPrograms_valid (j : Bool) : observedWellFormed (unequalPrograms j) := by
  cases j
  · trivial
  · have hone : IsOrthogonalProjector (1:Operator 1) := ⟨mul_one _,star_one _⟩
    exact ⟨hone,trivial,trivial⟩

example : observedLeafCount (unequalPrograms true) = 2 ∧
    observedLeafCount (unequalPrograms false) = 1 ∧
    observedQueryBudget (unequalPrograms true) = 1 ∧
    observedQueryBudget (unequalPrograms false) = 0 := ⟨rfl, rfl, rfl, rfl⟩

example (i : Fin (observedLeafCount (unequalPrograms true))) :
    instrumentProb (randomizedObservedInstrument zeroSeed 1 (id_unitary 1)
      unequalPrograms unequalPrograms_valid) (1 : Operator 1) ⟨true, i⟩ = 0 := by
  rw [(randomized_observed_branch_law zeroSeed 1 (id_unitary 1) unequalPrograms
    unequalPrograms_valid 1 true i).2]
  simp [zeroSeed]

#print axioms amplitude_seed_event_eq_average
#print axioms amplitude_seed_event_hybrid
#print axioms amplitude_seed_two_point_lower
#print axioms amplitude_seed_zero_query_impossible

end Qatlib.Tests.AmplitudeAdaptiveLowerRegression
