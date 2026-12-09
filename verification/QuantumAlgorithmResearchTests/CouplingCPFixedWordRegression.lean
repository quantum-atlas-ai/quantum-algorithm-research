import QuantumAlgorithmResearch.CouplingCPCharacterization.Implementation
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Complete frozen types for the same prescribed contextual-step backend.
These tests distinguish actual H/T words from arbitrary known-gate matrices,
and preserve all measured paths including environment-reset costs.
-/
set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Matrix.Norms.L2Operator

example : trineWord.length = 92 ∧
    ‖wordMatrix trineWord - trineTarget‖ ≤ (1 / 1024 : ℝ) :=
  certificate_endpoint

example :
    (∀ word : List Bool,
      finiteWordLegal 1 (word.map (code 0)) = true ∧
      finiteCodeWordMatrix 1 (word.map (code 0)) = wireGate 1 0 (wordMatrix word)) ∧
    (∀ word : List Bool,
      finiteWordLegal 2 (controlledWord word) = true ∧
      (controlledWord word).length = 2 * word.length + 2 ∧
      finiteCodeWordMatrix 2 (controlledWord word) =
        controlledMatrix
          (wordMatrix word * PauliX * (wordMatrix word).conjTranspose * PauliX)) :=
  semantics_endpoint

example :
    (∀ site : Bool,
      finiteWordLegal 11 (contextualWord site) = true ∧
      (contextualWord site).length = if site then 976 else 975) ∧
    observedWellFormed contextualProgram ∧
    (∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg 11),
      ((observedTraces 1 contextualProgram ψ).map
        (fun trace => (trace.queries, trace.gates, trace.measurements))) =
        [(0,975,3),(0,976,3),(0,976,3),(0,977,3),
         (0,976,3),(0,977,3),(0,977,3),(0,978,3)]) :=
  program_endpoint

example :
    finiteWordLegal 2 (controlledWord trineWord) = true ∧
    (controlledWord trineWord).length = 186 ∧
    QueryCount (finiteCodeCircuit 2 (controlledWord trineWord)) = 0 ∧
    GateCount (finiteCodeCircuit 2 (controlledWord trineWord)) = 186 ∧
    ‖finiteCodeWordMatrix 2 (controlledWord trineWord) -
      controlledMatrix (trineTarget * trineTarget)‖ ≤ (1 / 512 : ℝ) :=
  trine_controlled_backend

-- Raw complex matrices and every finite spectator, not merely pure/density inputs.
example (r : ℕ) (X : Matrix (Fin 4 × Fin r) (Fin 4 × Fin r) ℂ) :
    Matrix.traceNorm
      (TensorGate backendUnitary (1 : Operator r) * X *
          (TensorGate backendUnitary (1 : Operator r)).conjTranspose -
       TensorGate backendTarget (1 : Operator r) * X *
          (TensorGate backendTarget (1 : Operator r)).conjTranspose) / 2 ≤
      (1 / 512 : ℝ) * Matrix.traceNorm X :=
  trine_backend_reference_error r X

-- Phase cancellation must be a coherent matrix equality, not a Born symmetry.
example (W : Matrix Bool Bool ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    gadgetMatrix (z • W) = gadgetMatrix W := gadgetMatrix_phase_cancel W z hz

-- The padding-free numerical gate target uses the source Euler convention's minus sign.
example : trineTarget * trineTarget =
    qubitEulerRotation (-(4 * Real.pi / 3)) := trineTarget_squared

#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord.certificate_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord.semantics_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord.program_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord.trine_backend_reference_error
