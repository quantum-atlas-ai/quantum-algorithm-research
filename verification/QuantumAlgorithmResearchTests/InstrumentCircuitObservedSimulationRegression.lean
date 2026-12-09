import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.InstrumentCircuitObservedSimulation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.Execution.CircuitCompile

set_option autoImplicit false

namespace Qatlib.Tests.InstrumentCircuitObservedSimulationRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder

-- A complete literal consumer: witnesses precede every oracle and accuracy event.
example {d r : ℕ} (k : ℕ) (P : Fin r → InstrumentCircuit (d*k))
    (hP : ∀ j, instrumentCircuitWellFormed (P j))
    (rho : Fin r → Operator (d*k)) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin r → List (ℕ × ℕ) → ℝ) :
    ∃ (l : ℕ) (R : Fin r → ObservedCircuit (Fin (d*l)))
      (sigma : Fin r → Operator (d*l)) (report : Fin r → List (ℕ × ℕ) → ℝ),
      (∀ j, observedWellFormed (R j)) ∧
      (∀ j, IsDensityOperator (sigma j)) ∧
      ∀ U : Operator d,
        (∀ (j : Fin r) (a epsilon : ℝ),
          mixedObservedEventMass (amplitudeOracleLift l U) (R j) (sigma j)
            (fun _ rec => decide (|report j rec-a| ≤ epsilon)) =
          instrumentCircuitEventMass (amplitudeOracleLift k U) (P j) (rho j)
            (fun _ rec => decide (|decode j rec-a| ≤ epsilon))) ∧
        (∀ j : Fin r,
          mixedExpectedQueries (amplitudeOracleLift l U) (R j) (sigma j) =
          instrumentCircuitExpectedQueries (amplitudeOracleLift k U) (P j) (rho j)) :=
  instrument_circuit_observed_simulation k P hP rho hrho decode

noncomputable def coinK (o : Fin 2) : Operator 1 :=
  if o = 0 then (3/5 : ℂ) • 1 else (4/5 : ℂ) • 1

lemma coinK_complete : ∑ o, (coinK o).conjTranspose * coinK o = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [coinK, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply]

noncomputable def coinInstrument : Instrument (Fin 2) 1 1 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus coinK coinK_complete

noncomputable def deterministicInstrument : Instrument (Fin 1) 1 1 :=
  unitaryInstrument 1 (Matrix.unitaryGroup (Fin 1) ℂ).one_mem

-- The two seeds have different arities and query lengths. The implementation
-- must accommodate both original control trees on one common workspace.
noncomputable def seedProgram (j : Fin 2) : InstrumentCircuit 1 :=
  if j = 0 then
    .instrument 1 deterministicInstrument (fun _ => .step .query (.halt true))
  else
    .instrument 2 coinInstrument (fun o => .step .query
      (if o = 0 then .halt false else .step .query (.halt true)))

lemma seedProgram_wellFormed (j : Fin 2) : instrumentCircuitWellFormed (seedProgram j) := by
  fin_cases j <;> simp [seedProgram, instrumentCircuitWellFormed]

lemma scalar_density : IsDensityOperator (1 : Operator 1) := by
  constructor
  · exact Matrix.PosSemidef.one
  · norm_num [Matrix.trace]

def nativeDecode (_ : Fin 2) (rec : List (ℕ × ℕ)) : ℝ :=
  if rec = [(2,1)] then 1 else 0

lemma lifted_scalar (z : ℂ) : amplitudeOracleLift 1 (z • (1 : Operator 1)) = z • 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [amplitudeOracleLift, relabelGate, TensorGate]

lemma native_cost_zero :
    instrumentCircuitExpectedQueries (1 : Operator 1) (seedProgram 0) 1 = 1 := by
  norm_num [instrumentCircuitExpectedQueries, seedProgram, deterministicInstrument,
    unitaryInstrument, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches, instrumentCircuitMixedTraces,
    List.ofFn_succ, mixedMass, conjBranch_apply, Matrix.trace,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]

lemma native_cost_one :
    instrumentCircuitExpectedQueries (1 : Operator 1) (seedProgram 1) 1 = 41/25 := by
  norm_num [instrumentCircuitExpectedQueries, seedProgram, coinInstrument,
    Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch, coinK, instrumentCircuitMixedTraces,
    List.ofFn_succ, mixedMass, Matrix.trace,
    conjBranch_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]

lemma native_event_one :
    instrumentCircuitEventMass (1 : Operator 1) (seedProgram 1) 1
      (fun _ rec => decide (|nativeDecode 1 rec-1| ≤ 0)) = 16/25 := by
  norm_num [instrumentCircuitEventMass, seedProgram, coinInstrument,
    Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch, coinK, instrumentCircuitMixedTraces,
    List.ofFn_succ, mixedMass, Matrix.trace, nativeDecode,
    conjBranch_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]

-- The algebraic correspondence must also cover this deliberately nonunitary
-- oracle, where every query multiplies branch mass by four.
lemma native_nonunitary_cost_one :
    instrumentCircuitExpectedQueries ((2:ℂ) • (1 : Operator 1)) (seedProgram 1) 1 = 548/25 := by
  norm_num [instrumentCircuitExpectedQueries, seedProgram, coinInstrument,
    Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch, coinK, instrumentCircuitMixedTraces,
    List.ofFn_succ, mixedMass, Matrix.trace,
    conjBranch_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]

example : ∃ (l : ℕ) (R : Fin 2 → ObservedCircuit (Fin (1*l)))
    (sigma : Fin 2 → Operator (1*l)) (report : Fin 2 → List (ℕ × ℕ) → ℝ),
    (∀ j, observedWellFormed (R j)) ∧
    (∀ j, IsDensityOperator (sigma j)) ∧
    mixedExpectedQueries (amplitudeOracleLift l (1 : Operator 1)) (R 0) (sigma 0) = 1 ∧
    mixedExpectedQueries (amplitudeOracleLift l (1 : Operator 1)) (R 1) (sigma 1) = 41/25 ∧
    mixedObservedEventMass (amplitudeOracleLift l (1 : Operator 1)) (R 1) (sigma 1)
      (fun _ rec => decide (|report 1 rec-1| ≤ 0)) = 16/25 ∧
    mixedExpectedQueries (amplitudeOracleLift l ((2:ℂ) • (1 : Operator 1))) (R 1) (sigma 1) =
      548/25 := by
  obtain ⟨l, R, sigma, report, hR, hsigma, hsim⟩ :=
    instrument_circuit_observed_simulation (d := 1) 1 seedProgram seedProgram_wellFormed
      (fun _ => 1) (fun _ => scalar_density) nativeDecode
  have h1 : amplitudeOracleLift 1 (1 : Operator 1) = 1 := by
    simpa using lifted_scalar 1
  have h2 : amplitudeOracleLift 1 ((2:ℂ) • (1 : Operator 1)) = (2:ℂ) • (1 : Operator 1) :=
    lifted_scalar 2
  refine ⟨l, R, sigma, report, hR, hsigma, ?_, ?_, ?_, ?_⟩
  · exact ((hsim 1).2 0).trans (by rw [h1]; exact native_cost_zero)
  · exact ((hsim 1).2 1).trans (by rw [h1]; exact native_cost_one)
  · exact ((hsim 1).1 1 1 0).trans (by rw [h1]; exact native_event_one)
  · exact ((hsim ((2:ℂ) • (1 : Operator 1))).2 1).trans
      (by rw [h2]; exact native_nonunitary_cost_one)

end Qatlib.Tests.InstrumentCircuitObservedSimulationRegression
