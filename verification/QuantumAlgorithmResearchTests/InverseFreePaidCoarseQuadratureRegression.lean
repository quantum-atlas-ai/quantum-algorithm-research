import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse.SeedQuadrature
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FinCases
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.AdaptiveHybrid
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.PaidCoarse.ObservedRisk
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointWord
import Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false

namespace Qatlib.Tests.InverseFreePaidCoarseQuadratureRegression

open Qatlib Matrix MeasureTheory
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse
open scoped Classical ComplexOrder NNReal Matrix.Norms.L2Operator

-- Exact grid approximation type: one finite table precedes every grid target;
-- the source seed space need not be finite or countable.
example {S T : Type} [MeasurableSpace S] [Fintype T] {d : ℕ}
    (μ : Measure S) [IsProbabilityMeasure μ]
    (P : S → ObservedCircuit (Fin d)) (hP : ∀ s, observedWellFormed (P s))
    (decode : S → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Operator d) (targets : T → Matrix.unitaryGroup (Fin d) ℂ)
    (hF : Integrable (fun s => fun t => observedProjectiveRisk (targets t) (P s) ρ (decode s)) μ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (s : Finset S) (p : FinDist s), ∀ t,
      |finiteSeedRisk p (fun j => P j) (fun j => hP j) (fun j => decode j)
          (targets t) (targets t).property ρ -
        (∫ j, (fun t => observedProjectiveRisk (targets t) (P j) ρ (decode j)) ∂μ) t| < η :=
  finite_source_grid_risk_approx μ P hP decode ρ targets hF η hη

example {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] {d : ℕ}
    (p : FinDist J) (P : J → ObservedCircuit (Fin d)) (hP : ∀ j, observedWellFormed (P j))
    (decode : J → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Operator d) (hρ : IsDensityOperator ρ) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (targets : T → Matrix.unitaryGroup (Fin d) ℂ) (h R : ℝ)
    (hcover : ∀ (U : Operator d), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      ∃ t, ‖U - (targets t : Operator d)‖ ≤ h)
    (hgrid : ∀ t, finiteSeedRisk p P hP decode (targets t) (targets t).property ρ ≤ R) :
    ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
      finiteSeedRisk p P hP decode U hU ρ ≤ R + 4 * ((N : ℝ) + 1) * h :=
  finite_seed_grid_upper_extension p P hP decode ρ hρ N hN targets h R hcover hgrid

private noncomputable def zGate : Operator 2 := Matrix.diagonal ![(1 : ℂ), -1]

private theorem zGate_unitary : zGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zGate, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

private noncomputable def programs (b : Bool) : ObservedCircuit (Fin 2) :=
  if b then .step .query (.halt true) else .halt false

private theorem programs_valid (b : Bool) : observedWellFormed (programs b) := by
  cases b <;> trivial

private noncomputable def decode (b : Bool) (_ : List (ℕ × ℕ)) :
    Matrix.unitaryGroup (Fin 2) ℂ := if b then ⟨zGate, zGate_unitary⟩ else 1

private noncomputable def targets (b : Bool) : Matrix.unitaryGroup (Fin 2) ℂ :=
  if b then ⟨zGate, zGate_unitary⟩ else 1

private noncomputable def input : Operator 2 := outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))

private theorem input_density : IsDensityOperator input :=
  isDensityOperator_outerProduct (normalized_ket _)

local instance : MeasurableSpace Bool := ⊤

private noncomputable def sourceMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨3 / 4, by norm_num, by norm_num⟩
private instance : IsProbabilityMeasure sourceMeasure := by
  unfold sourceMeasure
  infer_instance

private theorem mean_vector (t : Bool) :
    (∫ b, (fun t => observedProjectiveRisk (targets t) (programs b) input (decode b))
      ∂sourceMeasure) t =
      (1 / 4) * observedProjectiveRisk (targets t) (programs false) input (decode false) +
      (3 / 4) * observedProjectiveRisk (targets t) (programs true) input (decode true) := by
  unfold sourceMeasure
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

-- Two different known outputs and 0/1-query programs give the actual vector
-- mean. This tests the simultaneous approximation, without claiming tomography.
example : ∃ (s : Finset Bool) (p : FinDist s), ∀ t : Bool,
    |finiteSeedRisk p (fun j => programs j) (fun j => programs_valid j) (fun j => decode j)
        (targets t) (targets t).property input -
      ((1 / 4) * observedProjectiveRisk (targets t) (programs false) input (decode false) +
        (3 / 4) * observedProjectiveRisk (targets t) (programs true) input (decode true))|
      < 1 / 1000 := by
  obtain ⟨s, p, hp⟩ := finite_source_grid_risk_approx sourceMeasure programs programs_valid
    decode input targets Integrable.of_finite (1 / 1000) (by norm_num)
  exact ⟨s, p, fun t => by simpa only [mean_vector] using! hp t⟩

example (b : Bool) : observedQueryBudget (programs b) ≤ 1 := by cases b <;> decide

example : observedQueryBudget (programs false) = 0 ∧ observedQueryBudget (programs true) = 1 :=
  ⟨rfl, rfl⟩

private noncomputable def finiteCoin : FinDist Bool where
  prob b := if b then 3 / 4 else 1 / 4
  nonneg b := by cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

private theorem program_risk (U : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (b : Bool) :
    observedProjectiveRisk U (programs b) input (decode b) =
      projectiveRecordLoss U (decode b) [] := by
  cases b with
  | false =>
    simp [programs, observedProjectiveRisk, Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation, observedMixedTraces,
      mixedMass, input_density.2]
  | true =>
    simp only [programs, ite_true, observedProjectiveRisk, Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.recordExpectation_query]
    simp only [Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.PaidCoarse.observedRecordExpectation, observedMixedTraces, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, mixedMass]
    rw [trace_conjBranch_unitary U hU, input_density.2]
    simp

private theorem actual_risk_bound (U : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    finiteSeedRisk finiteCoin programs programs_valid decode U hU input ≤ 4 := by
  rw [finite_seed_risk_eq_average]
  calc
    _ ≤ ∑ j, finiteCoin.prob j * 4 := by
      apply Finset.sum_le_sum
      intro j _
      rw [program_risk U hU j]
      exact mul_le_mul_of_nonneg_left (projectiveRecordLoss_bounds U hU (decode j) []).2
        (finiteCoin.nonneg j)
    _ = 4 := by rw [← Finset.sum_mul, finiteCoin.sum_one, one_mul]

-- A deliberately broad actual grid exercises the mesh penalty 4(N+1)*h.
-- It is a continuity consumer, not a precision guarantee for tomography.
example (U : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    finiteSeedRisk finiteCoin programs programs_valid decode U hU input ≤ 20 := by
  have hcover : ∀ (V : Operator 2), V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      ∃ t : Bool, ‖V - (targets t : Operator 2)‖ ≤ 2 := by
    intro V hV
    refine ⟨false, ?_⟩
    change ‖V - (1 : Operator 2)‖ ≤ 2
    have hb := norm_sub_le V (1 : Operator 2)
    have h1 : ‖(1 : Operator 2)‖ ≤ 1 := l2_norm_one_le
    linarith [l2_norm_unitary_le_one hV]
  have h := finite_seed_grid_upper_extension finiteCoin programs programs_valid decode input
    input_density 1 (by intro b; cases b <;> decide) targets 2 4 hcover
    (fun t => actual_risk_bound (targets t) (targets t).property) U hU
  convert h using 1
  norm_num

private def emptyTargets : Fin 0 → Matrix.unitaryGroup (Fin 2) ℂ := Fin.elim0

-- The empty target grid still uses one finite distribution chosen before t.
example : ∃ (s : Finset Bool) (p : FinDist s), ∀ t : Fin 0,
    |finiteSeedRisk p (fun j => programs j) (fun j => programs_valid j) (fun j => decode j)
        (emptyTargets t) (emptyTargets t).property input -
      (∫ b, (fun t : Fin 0 => observedProjectiveRisk (emptyTargets t) (programs b) input (decode b))
        ∂sourceMeasure) t| < 1 :=
  finite_source_grid_risk_approx sourceMeasure programs programs_valid decode input
    emptyTargets Integrable.of_finite 1 (by norm_num)

#print axioms finite_source_grid_risk_approx
#print axioms finite_seed_grid_upper_extension

end Qatlib.Tests.InverseFreePaidCoarseQuadratureRegression
