import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandBooleanExecution
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Paid resources of the same actual Boolean subword

Every shared node is computed once per direction; inverse native CCX emits
its full positive fifteen-gate word again. No truth table, oracle or classical
DAG-generation bound is supplied by these gate-count statements.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 300000
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic

private theorem node_length {n A L : ℕ} (node : BooleanNode n) (h : n < A)
    (e : Fin A ↪ Fin L) :
    (nativeLower (grandBooleanNodeNative node h e)).length = (booleanNodeSteps node h).length := by
  classical
  cases node with
  | constant b => cases b <;> rfl
  | neg a => rfl
  | xor a b => rfl
  | conj a b =>
    by_cases hab : a=b <;>
      simp [grandBooleanNodeNative, nativeLower, nativeGateCode, booleanNodeSteps, hab,
        FixedWord.toffoliCode_length, toffoliLocalSteps_length]

private theorem compute_length {m n A L : ℕ} (g : BooleanDAG m n)
    (h : m+n ≤ A) (e : Fin A ↪ Fin L) :
    (nativeLower (grandBooleanComputeNative e g h)).length = (booleanDAGComputeInto g h).length := by
  induction g with
  | nil => rfl
  | snoc g node ih =>
    simp only [grandBooleanComputeNative_snoc, nativeLower_append, List.length_append,
      booleanDAGComputeInto, node_length]
    rw [ih]

private theorem copy_length {m n o L : ℕ} (e : Fin (m+n+o) ↪ Fin L)
    (out : Fin o → Fin (m+n)) : (nativeLower (grandBooleanCopyNative e out)).length = o := by
  simp [grandBooleanCopyNative, nativeLower, List.flatMap_map, nativeGateCode]

private theorem reverse_length {L : ℕ} (word : List (NativeGate L)) :
    (nativeLower word.reverse).length = (nativeLower word).length := by
  simpa only [← List.map_reverse, sharedLower_base] using
    sharedReverse_length (word.map SharedGate.base)

/-- Exact cost of both forward and re-emitted inverse, plus the output CXs. -/
theorem grandBooleanCode_exact_length {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) :
    (grandBooleanCode g out e).length =
      2*(nativeLower (grandBooleanComputeNative e g (by omega))).length+o := by
  simp only [grandBooleanCode, grandBooleanNative, nativeLower_append, List.length_append,
    reverse_length, copy_length]
  omega

/-- The actual fixed-gate count agrees with the Frozen count despite the
nonliteral NOT and reverse differences. This is a separate syntactic proof. -/
theorem grandBooleanCode_frozen_length {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) :
    (grandBooleanCode g out e).length = (booleanDAGSteps g out).length := by
  rw [grandBooleanCode_exact_length, compute_length]
  simp only [booleanDAGSteps, List.length_append, reflectionAdjoint_length,
    booleanDAGCopy, List.length_map, List.length_finRange, booleanDAGCompute]
  omega

/-- Legality, the actual gate count, no queries and the node-count bound refer
to the SAME emitted code as the full phase/coherent execution theorem. -/
theorem grandBooleanCode_resources {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) :
    finiteWordLegal L (grandBooleanCode g out e) = true ∧
      QueryCount (finiteCodeCircuit L (grandBooleanCode g out e)) = 0 ∧
      GateCount (finiteCodeCircuit L (grandBooleanCode g out e)) = (grandBooleanCode g out e).length ∧
      (grandBooleanCode g out e).length ≤ 30*n+o := by
  refine ⟨grandBooleanCode_legal g out e, (finiteCodeCircuit_counts L _).1,
    (finiteCodeCircuit_counts L _).2, ?_⟩
  rw [grandBooleanCode_frozen_length]
  exact (boolean_dag_resources g out).2.1
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
