import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailFamilyData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ScalarRitzMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalAliasData
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# The full Ritz frequency family in one six-scalar physical program

The frequency register already present among the raw inputs distinguishes all
frames. Preparation of those scalar-dependent frames remains a separate cost.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1ScalarRitzThresholdProgram q1SchurInverseWordProgram q1SchurInverseWordWidth

noncomputable def q1RoundedAliasRitzMatrix (N : ℕ) [NeZero N] (B d b : ℕ) :
    Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.blockDiagonal fun k : Fin N × Fin N => q1RoundedRitzMatrix N k.1 k.2 B d b

noncomputable def q1GlobalScalarRitzFrame (N : ℕ) [NeZero N] (B d b : ℕ) :
    Matrix (Reg (q1ComputedMeanWires (q1ScalarRitzMatrixProgram N B d b))) (Q1AliasCoords N) ℂ :=
  q1TailFamilyFrame (q1ScalarRitzPrefixWidth N B) (b+6) (q1ScalarRitzMatrixProgram N B d b)
    (fun k : Fin N × Fin N => q1ScalarRitzAnglePrefix N k.1 k.2 B)

end QuantumAlgorithmResearch.RitzQuantumAccess
