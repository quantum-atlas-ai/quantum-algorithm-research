import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurAngleBitPrepClean
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/- Independent exact-type consumers.
The negative control is the same actual X/six-step-H/X word. The whole clean
column reads its angle from actual physical bits. No arbitrary theta, supplied
matrix or root-accuracy/positivity promise is an input. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.CleanTests
open Matrix
set_option autoImplicit false

private theorem expected_negative_h_run : ∀ (b : ℕ)
    (x : Reg (width b)) (phi : Qatlib.Foundations.PureStateMath.QState Bool),
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (negativeHSteps b)) (multiWireState (lowWire b) x phi) =
      multiWireState (lowWire b) x
        (ApplyGate (if x (highWire b) then 1 else Hadamard) phi) := negative_h_run

private theorem expected_prep_clean_run : ∀ (b : ℕ)
    (x : Reg (width b)) (_hlo : x (lowWire b)=false) (_hhi : x (highWire b)=false),
    let r := booleanWordLSBValue b (fun j => x (angleWire b j))
    let theta := Real.pi*(r:ℝ)/(2:ℝ)^b
    Run (1 : Matrix (Reg (width b)) (Reg (width b)) ℂ)
      (reflectionCompile (prepSteps b)) (Qatlib.Foundations.PureStateMath.Ket x) =
      ((Real.cos theta : ℂ)/(Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket x+
      ((Real.cos theta : ℂ)/(Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (Function.update x (lowWire b) true)+
      (Real.sin theta : ℂ) • Qatlib.Foundations.PureStateMath.Ket (Function.update x (highWire b) true) := prep_clean_run

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.negative_h_run
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.prep_clean_run
end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurAngleBitPrep.CleanTests
