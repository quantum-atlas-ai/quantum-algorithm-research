import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosRitzMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalScalarRitzData
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Matrix access from two original cosine words; all scalar/W/L/K work is internal. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1CosScalarThresholdProgram q1CosScalarPrefix q1CosScalarPrefix0
  q1DyadicScalarWordProgram q1ScalarRitzThresholdProgram q1SchurInverseWordProgram

noncomputable def q1GlobalCosRitzFrame (N : ℕ) [NeZero N] (B d b : ℕ) :
    Matrix (Reg (q1ComputedMeanWires (q1CosRitzProgram N B d b))) (Q1AliasCoords N) ℂ :=
  q1TailFamilyFrame (q1CosRitzPrefixWidth N B) (b+6) (q1CosRitzProgram N B d b)
    (fun k : Fin N × Fin N => q1CosRitzPrefix N k.1 k.2 B)

end QuantumAlgorithmResearch.RitzQuantumAccess
