import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellAxisApproximation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.CopyEvolution.Discriminate

set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution LocalMacroCompiler PellGateParameters PellAxisApproximation

-- Ordinary equality needs the sign at a 2*pi winding, on both axes.
example : windingPhase (1 : ℤ) = (-1 : ℂ) := by norm_num [windingPhase]
example : windingPhase (-1 : ℤ) = (-1 : ℂ) := by norm_num [windingPhase]
example (a : ℝ) (l : ℤ) :
    qubitEulerRotation (a + 2 * (l : ℝ) * Real.pi) = windingPhase l • qubitEulerRotation a ∧
    qubitEulerPhase (a + 2 * (l : ℝ) * Real.pi) = windingPhase l • qubitEulerPhase a :=
  ⟨rotation_winding a l, phase_winding a l⟩

-- These are spectral L2 norms, not entrywise norms or bare function sup norms.
example (s t : ℝ) : ‖qubitEulerRotation s - qubitEulerRotation t‖ ≤ |s - t| ∧
    ‖qubitEulerPhase s - qubitEulerPhase t‖ ≤ |s - t| / 2 :=
  ⟨rotation_lipschitz s t, phase_lipschitz s t⟩

example (k r : ℕ) : ‖axisPhase k r‖ = 1 ∧
    ‖oneWordMatrix (yCodes (meshIndex k r)) -
      axisPhase k r • relabelGate boolEquivFin2 (qubitEulerRotation (gridAngle k r))‖ <
        2 * Real.pi / denominator k ∧
    ‖oneWordMatrix (zCodes (meshIndex k r)) -
      axisPhase k r • relabelGate boolEquivFin2 (qubitEulerPhase (gridAngle k r))‖ <
        Real.pi / denominator k := ⟨axisPhase_norm k r, yCodes_projective k r, zCodes_projective k r⟩

example (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (r s t : ℕ) :
    let k := precisionIndex ζ
    ‖meshPhase k r s t‖ = 1 ∧
      ‖oneWordMatrix (meshCodes k r s t) - meshPhase k r s t • gridMesh k r s t‖ < (ζ : ℝ) / 2 :=
  meshCodes_precision_projective ζ hζ hζ1 r s t

-- Actual executed word, arbitrary normalized input: spectator entanglement
-- adds no dimension factor to the full trace norm.
example {n : ℕ} (w : Fin n) (k r s t : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    (outerProduct (Run 1 (fixedCircuit (onWire w (meshCodes k r s t))) ψ) -
      outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w (gridMesh k r s t)) ψ)).traceNorm <
        8 * Real.pi / denominator k := meshCodes_wire_density w k r s t ψ hψ
