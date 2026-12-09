import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalQFT
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The grouped alias index is a literal fine-frequency label in any wire context. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

/-- G125: the alias permutation changes the column label without executing a gate. -/
theorem q1_mass_coordinate_literal_alias_port :
  ∀ (n L : ℕ) (e : Fin (q1NodalQFTWidth n) ↪ Fin L) (s : Reg L),
    q1NodalQFTLiftNodeFrame n e s*q1MassCoordinateAliasToFine (2^n)=
      q1NodalQFTLiftAliasFrame n e s := by
  intro n L e s
  ext x a
  simp only [Matrix.mul_apply, q1MassCoordinateAliasToFine, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s
    (q1NodalQFTNodeWord n (q1NodalAliasIndex2D (2^n) a))) x =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e s (q1NodalQFTAliasWord n a)) x
  rw [← (q1_nodal_qft_original_W n).1 a]

end QuantumAlgorithmResearch.RitzQuantumAccess
