import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosRitzInputData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailMatrixData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! Matrix access from two original cosine words; all scalar/W/L/K work is internal. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1CosScalarThresholdProgram q1CosScalarPrefix q1CosScalarPrefix0
  q1DyadicScalarWordProgram q1ScalarRitzThresholdProgram q1SchurInverseWordProgram

noncomputable def q1CosRitzMatrixFrame (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) :
    Matrix (Reg (q1ComputedMeanWires (q1CosRitzProgram N B d b))) (Fin 2 × Fin 2) ℂ :=
  q1TailMatrixFrame (q1CosRitzPrefixWidth N B) (b+6) (q1CosRitzProgram N B d b) (q1CosRitzPrefix N j l B)
noncomputable def q1CosRitzMatrixSteps (N B d b : ℕ) :
    List (ReflectionGate (q1ComputedMeanWires (q1CosRitzProgram N B d b))) :=
  q1TailMatrixSteps (q1CosRitzPrefixWidth N B) (b+6) (q1CosRitzProgram N B d b)
def q1CosRitzMatrixNodeBound (N B d b : ℕ) : ℕ :=
  q1CosScalarNodeBound N.size (q1CosRitzCosWidth N B) (q1ScalarRitzPrecision N B) b d

end QuantumAlgorithmResearch.RitzQuantumAccess
