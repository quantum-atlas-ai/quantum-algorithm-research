import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse.SeedUniformization
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.FinCases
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
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
namespace Qatlib.Tests.InverseFreePaidCoarseUniformRegression
open Matrix MeasureTheory
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PaidCoarse
open scoped Classical ComplexOrder NNReal Matrix.Norms.L2Operator

-- Complete types retain one table before all unknown oracles and every cap.
example {d : ℕ} (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (P : ObservedCircuit (Fin d)) (hP : observedWellFormed P)
    (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (decode : List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ) :
    0 ≤ observedProjectiveRisk U P ρ decode ∧ observedProjectiveRisk U P ρ decode ≤ 4 :=
  observed_projective_risk_bounds U hU P hP ρ hρ decode

example {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}
    (p : FinDist J) (P : J → ObservedCircuit (Fin d))
    (hP : ∀ j, observedWellFormed (P j))
    (decode : J → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (N : ℕ) (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (η : ℝ) (hη : 0 < η) :
    ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → J),
      (∀ i, observedQueryBudget (P (seed i)) ≤ N) ∧
      ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
        finiteSeedRisk (uniformSeedDist M hM) (fun i => P (seed i)) (fun i => hP (seed i))
          (fun i => decode (seed i)) U hU ρ ≤ finiteSeedRisk p P hP decode U hU ρ + η :=
  finite_seed_uniform_risk_upper p P hP decode ρ hρ N hN η hη

example {S T : Type} [MeasurableSpace S] [Fintype T] {d : ℕ}
    (μ : Measure S) [IsProbabilityMeasure μ]
    (P : S → ObservedCircuit (Fin d)) (hP : ∀ s, observedWellFormed (P s))
    (decode : S → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (N : ℕ) (hN : ∀ s, observedQueryBudget (P s) ≤ N)
    (targets : T → Matrix.unitaryGroup (Fin d) ℂ)
    (hF : Integrable (fun s => fun t => observedProjectiveRisk (targets t) (P s) ρ (decode s)) μ)
    (η : ℝ) (hη : 0 < η) :
    ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → S),
      (∀ i, observedQueryBudget (P (seed i)) ≤ N) ∧ ∀ t,
        finiteSeedRisk (uniformSeedDist M hM) (fun i => P (seed i)) (fun i => hP (seed i))
          (fun i => decode (seed i)) (targets t) (targets t).property ρ ≤
          (∫ j, (fun t => observedProjectiveRisk (targets t) (P j) ρ (decode j)) ∂μ) t + η :=
  finite_source_grid_uniform_upper μ P hP decode ρ hρ N hN targets hF η hη

example {S T : Type} [MeasurableSpace S] [Fintype T] {d : ℕ}
    (μ : Measure S) [IsProbabilityMeasure μ]
    (P : S → ObservedCircuit (Fin d)) (hP : ∀ s, observedWellFormed (P s))
    (decode : S → List (ℕ × ℕ) → Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (N : ℕ) (hN : ∀ s, observedQueryBudget (P s) ≤ N)
    (targets : T → Matrix.unitaryGroup (Fin d) ℂ)
    (hF : Integrable (fun s => fun t => observedProjectiveRisk (targets t) (P s) ρ (decode s)) μ)
    (h R : ℝ)
    (hcover : ∀ (U : Operator d), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      ∃ t, ‖U - (targets t : Operator d)‖ ≤ h)
    (hsource : ∀ t,
      (∫ j, (fun t => observedProjectiveRisk (targets t) (P j) ρ (decode j)) ∂μ) t ≤ R)
    (η : ℝ) (hη : 0 < η) :
    ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → S),
      (∀ i, observedQueryBudget (P (seed i)) ≤ N) ∧
      ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
        finiteSeedRisk (uniformSeedDist M hM) (fun i => P (seed i)) (fun i => hP (seed i))
          (fun i => decode (seed i)) U hU ρ ≤ R + η + 4 * ((N : ℝ) + 1) * h :=
  finite_source_uniform_cover_upper μ P hP decode ρ hρ N hN targets hF h R hcover hsource η hη

example (i : Fin 4) : (uniformSeedDist 4 (by decide)).prob i = 1 / 4 := rfl
example : ∑ i : Fin 4, (uniformSeedDist 4 (by decide)).prob i = 1 :=
  (uniformSeedDist 4 (by decide)).sum_one
example : (uniformSeedDist 1 (by decide)).prob 0 = 1 := by
  norm_num [uniformSeedDist]

private noncomputable def zGate : Operator 2 := Matrix.diagonal ![(1 : ℂ), -1]
private theorem zGate_unitary : zGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zGate, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

private noncomputable def programs (b : Bool) : ObservedCircuit (Fin 2) :=
  if b then .step .query (.step .query (.halt true)) else .halt false
private theorem programs_valid (b : Bool) : observedWellFormed (programs b) := by
  cases b <;> trivial
private noncomputable def decode (b : Bool) (_ : List (ℕ × ℕ)) :
    Matrix.unitaryGroup (Fin 2) ℂ := if b then ⟨zGate, zGate_unitary⟩ else 1
private noncomputable def targets (b : Bool) : Matrix.unitaryGroup (Fin 2) ℂ :=
  if b then ⟨zGate, zGate_unitary⟩ else 1
private noncomputable def input : Operator 2 := outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))
private theorem input_density : IsDensityOperator input :=
  isDensityOperator_outerProduct (normalized_ket _)
private noncomputable def finiteCoin : FinDist Bool where
  prob b := if b then 3 / 4 else 1 / 4
  nonneg b := by cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]
private noncomputable def zeroCoin : FinDist Bool where
  prob b := if b then 0 else 1
  nonneg b := by cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]
private theorem cap (b : Bool) : observedQueryBudget (programs b) ≤ 2 := by
  cases b <;> decide

-- Nonuniform source weights are replaced by a common uniform table, while
-- selected programs still execute actual 0/2-query instruments and known outputs.
example : ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → Bool),
    (∀ i, observedQueryBudget (programs (seed i)) ≤ 2) ∧
    ∀ (U : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ),
      finiteSeedRisk (uniformSeedDist M hM) (fun i => programs (seed i))
        (fun i => programs_valid (seed i)) (fun i => decode (seed i)) U hU input ≤
        finiteSeedRisk finiteCoin programs programs_valid decode U hU input + 1 / 1000 :=
  finite_seed_uniform_risk_upper finiteCoin programs programs_valid decode input input_density
    2 cap (1 / 1000) (by norm_num)

-- A zero-probability two-query seed stays within the original syntax contract;
-- its budget is not replaced by the expected zero query count.
example : zeroCoin.prob true = 0 ∧ observedQueryBudget (programs true) = 2 := ⟨rfl, rfl⟩
example : ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → Bool),
    (∀ i, observedQueryBudget (programs (seed i)) ≤ 2) ∧
    ∀ (U : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ),
      finiteSeedRisk (uniformSeedDist M hM) (fun i => programs (seed i))
        (fun i => programs_valid (seed i)) (fun i => decode (seed i)) U hU input ≤
        finiteSeedRisk zeroCoin programs programs_valid decode U hU input + 1 / 1000 :=
  finite_seed_uniform_risk_upper zeroCoin programs programs_valid decode input input_density
    2 cap (1 / 1000) (by norm_num)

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

example : ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → Bool),
    (∀ i, observedQueryBudget (programs (seed i)) ≤ 2) ∧ ∀ t : Bool,
      finiteSeedRisk (uniformSeedDist M hM) (fun i => programs (seed i))
        (fun i => programs_valid (seed i)) (fun i => decode (seed i))
        (targets t) (targets t).property input ≤
        ((1 / 4) * observedProjectiveRisk (targets t) (programs false) input (decode false) +
          (3 / 4) * observedProjectiveRisk (targets t) (programs true) input (decode true)) +
            1 / 1000 := by
  obtain ⟨M, hM, seed, hcap, hgrid⟩ := finite_source_grid_uniform_upper sourceMeasure programs
    programs_valid decode input input_density 2 cap targets Integrable.of_finite
    (1 / 1000) (by norm_num)
  exact ⟨M, hM, seed, hcap, fun t => by simpa only [mean_vector] using hgrid t⟩

-- The source-grid and continuity bridges really compose to a table fixed
-- before all U. This broad mesh tests the coefficient, not tomography accuracy.
example : ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → Bool),
    (∀ i, observedQueryBudget (programs (seed i)) ≤ 2) ∧
    ∀ (U : Operator 2) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ),
      finiteSeedRisk (uniformSeedDist M hM) (fun i => programs (seed i))
        (fun i => programs_valid (seed i)) (fun i => decode (seed i)) U hU input ≤ 29 := by
  have hcover : ∀ (V : Operator 2), V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      ∃ t : Bool, ‖V - (targets t : Operator 2)‖ ≤ 2 := by
    intro V hV
    refine ⟨false, ?_⟩
    change ‖V - (1 : Operator 2)‖ ≤ 2
    have hb := norm_sub_le V (1 : Operator 2)
    have h1 : ‖(1 : Operator 2)‖ ≤ 1 := l2_norm_one_le
    linarith [l2_norm_unitary_le_one hV]
  have hsource : ∀ t : Bool,
      (∫ b, (fun t => observedProjectiveRisk (targets t) (programs b) input (decode b))
        ∂sourceMeasure) t ≤ 4 := by
    intro t
    rw [mean_vector]
    have h0 : observedProjectiveRisk (targets t) (programs false) input (decode false) ≤ 4 :=
      (observed_projective_risk_bounds (d := 2) (targets t) (targets t).property
      (programs false) (programs_valid false) input input_density (decode false)).2
    have h1 : observedProjectiveRisk (targets t) (programs true) input (decode true) ≤ 4 :=
      (observed_projective_risk_bounds (d := 2) (targets t) (targets t).property
      (programs true) (programs_valid true) input input_density (decode true)).2
    linarith
  obtain ⟨M, hM, seed, hcap, hglobal⟩ := finite_source_uniform_cover_upper sourceMeasure
    programs programs_valid decode input input_density 2 cap targets Integrable.of_finite
    2 4 hcover hsource 1 (by norm_num)
  refine ⟨M, hM, seed, hcap, ?_⟩
  intro U hU
  convert hglobal U hU using 1
  norm_num

private def emptyTargets : Fin 0 → Matrix.unitaryGroup (Fin 2) ℂ := Fin.elim0
example : ∃ (M : ℕ) (hM : 0 < M) (seed : Fin M → Bool),
    (∀ i, observedQueryBudget (programs (seed i)) ≤ 2) ∧ ∀ t : Fin 0,
      finiteSeedRisk (uniformSeedDist M hM) (fun i => programs (seed i))
        (fun i => programs_valid (seed i)) (fun i => decode (seed i))
        (emptyTargets t) (emptyTargets t).property input ≤
        (∫ b, (fun t : Fin 0 => observedProjectiveRisk (emptyTargets t) (programs b)
          input (decode b)) ∂sourceMeasure) t + 1 :=
  finite_source_grid_uniform_upper sourceMeasure programs programs_valid decode input input_density
    2 cap emptyTargets Integrable.of_finite 1 (by norm_num)

#print axioms observed_projective_risk_bounds
#print axioms finite_seed_uniform_risk_upper
#print axioms finite_source_grid_uniform_upper
#print axioms finite_source_uniform_cover_upper
end Qatlib.Tests.InverseFreePaidCoarseUniformRegression
