import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurAngleBitPrepHadamard
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurAngleBitPrepFold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/- Independent complete-type consumers for the same actual static words.
 No dynamic angle, matrix or correctness promise is
supplied. These do not yet compose the negative-control H, cleaned arithmetic
angle-bank preparation, or full PREP/error semantics. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.Tests
open Matrix
set_option autoImplicit false

private theorem expected_bit_run : ∀ (b : ℕ) (j : Fin b)
    (x : Reg (width b)) (phi : Qatlib.Foundations.PureStateMath.QState Bool),
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (bitSteps b j)) (multiWireState (highWire b) x phi) =
      multiWireState (highWire b) x (ApplyGate
        (if x (angleWire b j) then
          qubitEulerRotation (-2*Real.pi*(2:ℝ)^j.val/(2:ℝ)^b) else 1) phi) := bit_run

private theorem expected_bit_rotation_false : ∀ (b : ℕ) (j : Fin b),
    ApplyGate (qubitEulerRotation (-2*Real.pi*(2:ℝ)^j.val/(2:ℝ)^b)) (Qatlib.Foundations.PureStateMath.Ket false) =
      (Real.cos (Real.pi*(2:ℝ)^j.val/(2:ℝ)^b) : ℂ) • Qatlib.Foundations.PureStateMath.Ket false +
      (Real.sin (Real.pi*(2:ℝ)^j.val/(2:ℝ)^b) : ℂ) • Qatlib.Foundations.PureStateMath.Ket true := bit_rotation_false

private theorem expected_prep_resources : ∀ b : ℕ,
    reflectionLegal (prepSteps b) ∧
      (prepSteps b).length=6*b+8 ∧ width b=b+2 ∧
      reflectionProgramMatrix (prepSteps b) ∈ Matrix.unitaryGroup (Reg (width b)) ℂ ∧
      QueryCount (reflectionCompile (prepSteps b))=0 ∧
      GateCount (reflectionCompile (prepSteps b))=6*b+8 := prep_resources

private theorem expected_h_angles_exact :
    knownQubitUnitary hAngles=Hadamard := h_angles_exact

private theorem expected_controlled_h_run : ∀ (b : ℕ)
    (x : Reg (width b)) (phi : Qatlib.Foundations.PureStateMath.QState Bool),
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (multiKnownPairSteps (highWire b) (lowWire b) hAngles))
      (multiWireState (lowWire b) x phi) =
      multiWireState (lowWire b) x
        (ApplyGate (if x (highWire b) then Hadamard else 1) phi) := controlled_h_run

private theorem expected_angle_run : ∀ (b : ℕ)
    (x : Reg (width b)) (phi : Qatlib.Foundations.PureStateMath.QState Bool),
    let r := booleanWordLSBValue b (fun j => x (angleWire b j))
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (angleSteps b)) (multiWireState (highWire b) x phi) =
      multiWireState (highWire b) x
        (ApplyGate (qubitEulerRotation (-2*Real.pi*(r:ℝ)/(2:ℝ)^b)) phi) := angle_run

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.bit_run
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.bit_rotation_false
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.prep_resources
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.h_angles_exact
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.controlled_h_run
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.angle_run
end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.Tests
