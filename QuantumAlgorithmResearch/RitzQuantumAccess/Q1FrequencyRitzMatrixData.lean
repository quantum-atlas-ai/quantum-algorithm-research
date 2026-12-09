import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyRitzThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailMatrixData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Matrix access whose original inputs are frequencies and entry bits.
All cosine, scalar, W/L/K and threshold work belongs to the same graph. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1FrequencyRitzThresholdProgram

def q1FrequencyRitzMatrixProgram (N B d b : ℕ) : BooleanDAGWord (2*N.size+4) (b+6) :=
  q1FrequencyRitzThresholdProgram N N.size (q1ScalarRitzPrecision N B) b d
attribute [local irreducible] q1FrequencyRitzMatrixProgram

def q1FrequencyRitzMatrixPrefix (N : ℕ) (j l : Fin N) : Reg (2*N.size) :=
  booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)
noncomputable def q1FrequencyRitzMatrixFrame (N : ℕ) (j l : Fin N) (B d b : ℕ) :
    Matrix (Reg (q1ComputedMeanWires (q1FrequencyRitzMatrixProgram N B d b))) (Fin 2 × Fin 2) ℂ :=
  q1TailMatrixFrame (2*N.size) (b+6) (q1FrequencyRitzMatrixProgram N B d b) (q1FrequencyRitzMatrixPrefix N j l)
noncomputable def q1FrequencyRitzMatrixSteps (N B d b : ℕ) :
    List (ReflectionGate (q1ComputedMeanWires (q1FrequencyRitzMatrixProgram N B d b))) :=
  q1TailMatrixSteps (2*N.size) (b+6) (q1FrequencyRitzMatrixProgram N B d b)
def q1FrequencyRitzMatrixNodeBound (N B d b : ℕ) : ℕ :=
  q1FrequencyRitzNodeBound N N.size (q1ScalarRitzPrecision N B) b d

end QuantumAlgorithmResearch.RitzQuantumAccess
