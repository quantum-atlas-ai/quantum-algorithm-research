import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGateParameters
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PellGateParameters FixedGateExecution LocalMacroCompiler

-- Execute the bounded recurrence/first-crossing search, not a certificate input.
example : pair 5 = (99, 70) := by decide +kernel
example : parameters 1 = (99, 70) := by decide +kernel
example : parameters (1 / 2) = (99, 70) := by decide +kernel
example : parameters (1 / 3) = (239, 169) := by decide +kernel
example : parameters (1 / 10) = (577, 408) := by decide +kernel
example : address 99 70 1 = 29 := by decide +kernel
example : address 99 70 69 = 41 := by decide +kernel
example : (meshCodes 5 1 2 3).length = 104 := by decide +kernel
example : (meshCodes 5 1 2 3).take 2 = [.rz, .rz] := by decide +kernel

example (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    32 ≤ (parameters ζ).2 * ζ ∧ (parameters ζ).2 * ζ < 96 := precision_scale ζ hζ hζ1

example (ζ : ℚ) : (parameters ζ).1.Coprime (parameters ζ).2 ∧
    |((parameters ζ).1 : ℝ) ^ 2 - 2 * ((parameters ζ).2 : ℝ) ^ 2| = 1 ∧
    |Real.sqrt 2 - ((parameters ζ).1 : ℝ) / (parameters ζ).2| <
      1 / ((parameters ζ).2 : ℝ) ^ 2 :=
  ⟨parameters_coprime ζ, parameters_pell ζ, parameters_sqrt_error ζ⟩

example (threshold : ℕ) (h : 0 < threshold) (j : ℕ) (hj : j ≤ firstIndex threshold) :
    denominator j < 3 * threshold ∧ numerator j < 6 * threshold := visited_size threshold h j hj

-- Extended Euclid fixes both the residue and its integer winding.
example (k r : ℕ) : meshIndex k r < denominator k ∧
    (meshIndex k r : ℤ) * numerator k = meshWinding k r * denominator k + r ∧
    |(meshIndex k r : ℝ) * Real.sqrt 2 - (r : ℝ) / denominator k - (meshWinding k r : ℝ)| <
      1 / (denominator k : ℝ) := ⟨meshIndex_lt k r, mesh_identity k r, mesh_residual k r⟩

example (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (r s t : ℕ) :
    ((meshCodes (precisionIndex ζ) r s t).length : ℚ) < 288 / ζ :=
  meshCodes_precision_length ζ hζ hζ1 r s t

-- Actual head-first finite opcodes act on arbitrary inputs on the original wire.
example {n : ℕ} (w : Fin n) (k : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) :
    Run 1 (fixedCircuit (onWire w (yCodes k))) ψ =
      ApplyGate (MatchingAugmentedSDP.embedOneQubit w
        (relabelGate boolEquivFin2 (qubitEulerRotation (-(k : ℝ) * fixedAngle)))) ψ := yCodes_run w k ψ
example {n : ℕ} (w : Fin n) (k : ℕ) :
    QueryCount (fixedCircuit (onWire w (zCodes k))) = 0 ∧
      GateCount (fixedCircuit (onWire w (zCodes k))) = k := axis_codes_counts w .rz k

-- The three segments are emitted in right-to-left product order.
example (k r s t : ℕ) : oneWordMatrix (meshCodes k r s t) =
    relabelGate boolEquivFin2
      (qubitEulerPhase (-(meshIndex k r : ℝ) * fixedAngle) *
        qubitEulerRotation (-(meshIndex k s : ℝ) * fixedAngle) *
        qubitEulerPhase (-(meshIndex k t : ℝ) * fixedAngle)) := meshCodes_matrix k r s t
