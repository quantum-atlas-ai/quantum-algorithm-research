import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellMeshCoverage
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution LocalMacroCompiler PellGateParameters PellAxisApproximation PellMeshCoverage
open PhysicalGlobalState UPMMacroPreparation

-- All real angles, including negative angles and angles outside a principal
-- interval; the integer winding remains part of the literal conclusion.
example (k : ℕ) (a : ℝ) :
    ∃ (r : ℕ) (_ : r < denominator k) (l : ℤ),
      |a - (gridAngle k r + 2 * (l : ℝ) * Real.pi)| ≤ Real.pi / denominator k := angle_covered k a

-- The finite grid has q^3 points, and its phase can be enumerated as two signs.
example (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1) :
    ∃ (r s t : Fin (denominator k)) (c : ℂ), (c = 1 ∨ c = -1) ∧
      ‖U - c • gridMesh k r s t‖ ≤ 2 * Real.pi / denominator k := grid_covers_su2 k U hU hdet

-- Actual complex-phase Schmidt macros satisfy the determinant-one premise.
-- These are opcode words of the original fixed alphabet, with a length bound;
-- no externally supplied approximation or angular certificate is accepted.
example (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (η : ℂ) (hη : ‖η‖ = 1) :
    let k := precisionIndex ζ
    ∃ (r s t : Fin (denominator k)) (c : ℂ), (c = 1 ∨ c = -1) ∧
      ‖oneWordMatrix (meshCodes k r s t) - c • schmidtGate η‖ < (ζ : ℝ) ∧
      ((meshCodes k r s t).length : ℚ) < 288 / ζ :=
  precision_covers_su2 ζ hζ hζ1 _ (schmidtGate_unitary η hη) (schmidtGate_det η hη)

-- Frame coverage includes the chart poles: no nonzero component premise.
example (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (a : Fin 3 → ℝ) (ha : ∑ k, a k ^ 2 = 1) :
    let k := precisionIndex ζ
    ∃ (r s t : Fin (denominator k)) (c : ℂ), (c = 1 ∨ c = -1) ∧
      ‖oneWordMatrix (meshCodes k r s t) - c • spinorFrame a‖ < (ζ : ℝ) ∧
      ((meshCodes k r s t).length : ℚ) < 288 / ζ :=
  precision_covers_su2 ζ hζ hζ1 _ (spinorFrame_correct a ha).1 (spinorFrame_det a ha)

-- The physical Run consumer permits arbitrary spectator entanglement.
example {n : ℕ} (w : Fin n) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    let k := precisionIndex ζ
    ∃ (r s t : Fin (denominator k)),
      (outerProduct (Run 1 (fixedCircuit (onWire w (meshCodes k r s t))) ψ) -
        outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w U) ψ)).traceNorm < 2 * (ζ : ℝ) :=
  precision_wire_density w ζ hζ hζ1 U hU hdet ψ hψ
