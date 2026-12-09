import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyRitzMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalScalarRitzData
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! One frequency-only circuit and frame for the entire Ritz family. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1FrequencyRitzMatrixProgram q1FrequencyRitzThresholdProgram

noncomputable def q1GlobalFrequencyRitzFrame (N : ℕ) (B d b : ℕ) :
    Matrix (Reg (q1ComputedMeanWires (q1FrequencyRitzMatrixProgram N B d b))) (Q1AliasCoords N) ℂ :=
  q1TailFamilyFrame (2*N.size) (b+6) (q1FrequencyRitzMatrixProgram N B d b)
    (fun k : Fin N × Fin N => q1FrequencyRitzMatrixPrefix N k.1 k.2)

end QuantumAlgorithmResearch.RitzQuantumAccess
