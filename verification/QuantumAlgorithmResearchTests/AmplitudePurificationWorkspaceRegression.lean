import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudePurificationWorkspace
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-! Complete type and empty-register consumers of the ordinary-oracle regrouping. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.AmplitudePurificationWorkspaceRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

example {d : ℕ} (k e : ℕ) (U : Operator d) :
    relabelGate (amplitudePurificationEquiv d k e)
      (TensorGate (amplitudeOracleLift k U) (1 : Operator e)) =
        amplitudeOracleLift (k*e) U := amplitude_purification_oracle k e U

example {d : ℕ} (e : ℕ) (U : Operator d) :
    relabelGate (amplitudePurificationEquiv d 0 e)
      (TensorGate (amplitudeOracleLift 0 U) (1 : Operator e)) =
        amplitudeOracleLift (0*e) U := amplitude_purification_oracle 0 e U

example {d : ℕ} (k : ℕ) (U : Operator d) :
    relabelGate (amplitudePurificationEquiv d k 0)
      (TensorGate (amplitudeOracleLift k U) (1 : Operator 0)) =
        amplitudeOracleLift (k*0) U := amplitude_purification_oracle k 0 U

example (U : Operator 2) :
    relabelGate (amplitudePurificationEquiv 2 3 2)
      (TensorGate (amplitudeOracleLift 3 U) (1 : Operator 2)) =
        amplitudeOracleLift 6 U := amplitude_purification_oracle 3 2 U
#print axioms amplitude_purification_oracle
end Qatlib.Tests.AmplitudePurificationWorkspaceRegression
