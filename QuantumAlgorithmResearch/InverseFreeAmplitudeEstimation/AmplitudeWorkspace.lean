import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError

/-! # Ordinary oracle access with an arbitrary finite auxiliary register

The oracle remains U tensor I, not controlled U or U-adjoint. The known
relabeling only identifies the product register with the library's Fin type.
All dimensions, including empty auxiliary registers, are allowed algebraically.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}

noncomputable def amplitudeOracleLift (k : ℕ) (U : Operator d) : Operator (d*k) :=
  relabelGate finProdFinEquiv (TensorGate U (1 : Operator k))

theorem amplitude_oracle_lift_unitary (k : ℕ) (U : Operator d)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    amplitudeOracleLift k U ∈ Matrix.unitaryGroup (Fin (d*k)) ℂ :=
  relabelGate_mem_unitary (tensorGate_unitary hU (Matrix.unitaryGroup _ _).one_mem) _

/-- Identity workspaces never amplify the oracle's operator distance. -/
theorem amplitude_oracle_lift_distance (k : ℕ) (U V : Operator d) :
    ‖amplitudeOracleLift k U-amplitudeOracleLift k V‖ ≤ ‖U-V‖ := by
  rw [amplitudeOracleLift, amplitudeOracleLift, l2_norm_relabelGate_sub,
    tensorGate_sub_left, l2_norm_tensorGate]
  exact mul_le_of_le_one_right (norm_nonneg _) l2_norm_one_le

/-- Every nonempty auxiliary dimension preserves the distance exactly. -/
theorem amplitude_oracle_lift_distance_eq (k : ℕ) (hk : 0 < k) (U V : Operator d) :
    ‖amplitudeOracleLift k U-amplitudeOracleLift k V‖ = ‖U-V‖ := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  rw [amplitudeOracleLift, amplitudeOracleLift, l2_norm_relabelGate_sub]
  exact (l2_tensor_ancilla_error U V).1

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
