import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AllFormedQuotientData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedThresholdData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThresholdData
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Actual all-frequency Ritz threshold words

The threshold bits are the output selectors of the actual forming, dispatch
and signed-offset graph, using the original initial coefficient/label inputs.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
set_option autoImplicit false

def q1AllFormedThresholdWord (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ)
    (i k : Fin 2 × Fin 2) : Reg (b+6) :=
  booleanWordThresholdResult N.size (q1AngleFormingWidth N B d) b d
    (q1AllFormedQuotientInput N j l B d i k)

end QuantumAlgorithmResearch.RitzQuantumAccess
