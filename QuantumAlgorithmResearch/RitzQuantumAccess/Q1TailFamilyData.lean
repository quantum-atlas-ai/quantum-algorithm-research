import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailMatrixData
import Mathlib.LinearAlgebra.Matrix.Block
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# A family of distinct raw prefixes in the same physical tail circuit

Only the input frame changes across labels. The matrix steps and wire count
are exactly the existing tail program, without a controlled-matrix oracle.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

noncomputable def q1TailFamilyFrame {A : Type*} (M m : ℕ) (p : BooleanDAGWord (M+4) m)
    (s : A → Reg M) : Matrix (Reg (q1ComputedMeanWires p)) ((Fin 2 × Fin 2) × A) ℂ :=
  fun x k => q1TailMatrixFrame M m p (s k.2) x k.1

end QuantumAlgorithmResearch.RitzQuantumAccess
