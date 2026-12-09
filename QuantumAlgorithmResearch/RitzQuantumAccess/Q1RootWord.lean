import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRoot
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRoot
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# The actual root circuit matches the retained integer scan value

Only the lower output is identified. The circuit has its own paid node, gate
and space bounds; the old declared scan charge is not used as a gate count.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
set_option autoImplicit false

private theorem root_approx_scan (A D k : ℕ) : booleanRootApprox A D k=(q1RootScan A D k).lower := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [booleanRootApprox,q1RootScan,q1_root_scan_step_value]
    simp only [ih]

theorem q1_root_word_value (w k : ℕ) (x : Reg (2*w)) :
    booleanWordLSBValue k (booleanRootResult w k x) =
      (q1RootScan (booleanWordLSBValue w (booleanWordAdderLeft w x))
        (booleanWordLSBValue w (booleanWordAdderRight w x)) k).lower
 := by
  rw [boolean_root_value]
  exact root_approx_scan _ _ _

end QuantumAlgorithmResearch.RitzQuantumAccess
