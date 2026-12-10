import QuantumAlgorithmResearch.CouplingCPCharacterization.TrineWordCertificate
import QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWordSemantics
import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualProgram
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Actual finite-word backend consumer

The input word is literal data, not a synthesis oracle. Its exact reversed
adjoint cancels phase on the whole coherent controlled matrix. The reference
error is uniform over all finite references and all raw complex inputs.
The contextual program's structural ledger is also available, but its complete
source-channel comparison is NOT claimed by this backend theorem.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

/-- The actual emitted controlled gadget, reindexed without a physical gate. -/
noncomputable def backendUnitary : Operator 4 :=
  relabelGate (bitVecEquiv 2) (finiteCodeWordMatrix 2 (controlledWord trineWord))

/-- Exact comparison: controlled textbook Ry(4π/3). -/
noncomputable def backendTarget : Operator 4 :=
  relabelGate (bitVecEquiv 2) (controlledMatrix (trineTarget * trineTarget))

/-- A literal 186-instruction backend, including both paid word executions. -/
theorem trine_controlled_backend :
    finiteWordLegal 2 (controlledWord trineWord) = true ∧
    (controlledWord trineWord).length = 186 ∧
    QueryCount (finiteCodeCircuit 2 (controlledWord trineWord)) = 0 ∧
    GateCount (finiteCodeCircuit 2 (controlledWord trineWord)) = 186 ∧
    ‖finiteCodeWordMatrix 2 (controlledWord trineWord) -
      controlledMatrix (trineTarget * trineTarget)‖ ≤ (1 / 512 : ℝ) := by
  have hlen : (controlledWord trineWord).length = 186 := by
    rw [controlled_word_length, certificate_endpoint.1]
  have he := controlled_word_error trineWord 1 (1 / 1024)
    (by simp) (by simpa using trine_word_error)
  refine ⟨controlled_word_legal trineWord, hlen,
    (finiteCodeCircuit_counts 2 _).1, ?_, ?_⟩
  · rw [(finiteCodeCircuit_counts 2 _).2, hlen]
  · norm_num at he ⊢
    exact he

/-- Half trace error is at most 1/512 uniformly over references and raw matrices. -/
theorem trine_backend_reference_error (r : ℕ)
    (X : Matrix (Fin 4 × Fin r) (Fin 4 × Fin r) ℂ) :
    Matrix.traceNorm
      (TensorGate backendUnitary (1 : Operator r) * X *
          (TensorGate backendUnitary (1 : Operator r)).conjTranspose -
       TensorGate backendTarget (1 : Operator r) * X *
          (TensorGate backendTarget (1 : Operator r)).conjTranspose) / 2 ≤
      (1 / 512 : ℝ) * Matrix.traceNorm X := by
  have h := controlled_word_reference_error trineWord 1 (1 / 1024)
    (by simp) (by simpa using trine_word_error) r X
  norm_num only [show (2 : ℝ) * (1 / 1024) = 1 / 512 by norm_num] at h
  exact h

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
