import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandBooleanNative
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual Boolean word execution in the grand source frontend

The concrete native compute/copy/reversed-native word is lowered through the
rejecting finite-code backend. Its full matrix equals the mapped Frozen DAG
word. The coherent family theorem permits entangled outside wires; only node
workspace is initially zero. Raw invalid outputs are retained without masking.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators

private theorem native_reverse_matrix {L : ℕ} (word : List (NativeGate L))
    (hd : ∀ gate ∈ word, (nativeWires gate).Nodup) :
    finiteCodeWordMatrix L (nativeLower word.reverse) =
      (finiteCodeWordMatrix L (nativeLower word)).conjTranspose := by
  have hs := sharedReverse_matrix (word.map SharedGate.base) (by
    intro gate hg
    obtain ⟨g,ha,rfl⟩ := List.mem_map.mp hg
    exact hd g ha)
  simpa only [← List.map_reverse, sharedLower_base] using hs

private theorem mapped_adjoint {A L : ℕ} (e : Fin A ↪ Fin L)
    (gs : List (ReflectionGate A)) :
    (reflectionAdjoint gs).map (knownWireGateMap e) =
      reflectionAdjoint (gs.map (knownWireGateMap e)) := by
  simp only [reflectionAdjoint, List.map_reverse, List.map_map]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

/-- Full ambient-matrix identity of the actual word, including dirty work.
Clean-work assumptions enter only the subsequent XOR consumer. -/
theorem grandBooleanCode_matrix {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) :
    finiteCodeWordMatrix L (grandBooleanCode g out e) =
      reflectionProgramMatrix ((booleanDAGSteps g out).map (knownWireGateMap e)) := by
  have hc := grandBooleanCompute_legal g (by omega : m+n ≤ m+n+o) e
  have he := grandBooleanCompute_matrix g (by omega : m+n ≤ m+n+o) e
  have hlegal := knownWireMapList_legal e (booleanDAGCompute g o) (by
    have hr := (boolean_dag_resources g out).1
    intro gate hg
    exact hr gate (by simp [booleanDAGSteps, hg]))
  simp only [grandBooleanCode, grandBooleanNative, nativeLower_append,
    finiteWordMatrix_append, native_reverse_matrix _ hc,
    he, grandBooleanCopy_matrix]
  simp only [booleanDAGSteps, List.map_append, reflectionProgramMatrix_append, mapped_adjoint]
  rw [reflectionAdjoint_matrix _ hlegal]
  rfl

/-- Every native instruction of the actual Boolean word is legal; constants,
source sharing and duplicate output sources do not require a supplied oracle. -/
theorem grandBooleanNative_legal {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) :
    ∀ gate ∈ grandBooleanNative g out e, (nativeWires gate).Nodup := by
  have hc := grandBooleanCompute_legal g (by omega : m+n ≤ m+n+o) e
  have hp := grandBooleanCopy_legal e out
  intro gate hg
  simp only [grandBooleanNative, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact hc gate hg
  · exact hp gate hg
  · exact hc gate hg

theorem grandBooleanCode_legal {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) :
    finiteWordLegal L (grandBooleanCode g out e) = true :=
  (nativeLower_legal_iff _).mpr (grandBooleanNative_legal g out e)

/-- A complete phase-one basis column of the actual finite code at arbitrary
physical wire positions. Initial outputs are arbitrary XOR targets. -/
theorem grandBooleanCode_basis {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L)
    (background : Reg L) (x : Reg m) (y : Reg o) :
    ApplyGate (finiteCodeWordMatrix L (grandBooleanCode g out e))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e background (booleanDAGInput m n o x y))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e background
        (booleanDAGInput m n o x (booleanDAGOutput g out x y))) := by
  rw [grandBooleanCode_matrix, ← run_reflectionCompile, ← wire_context_ket]
  rw [wire_context_program _ _ e background _ (boolean_dag_resources g out).1,
    boolean_dag_basis, wire_context_ket]

/-- Arbitrary coherent input/output states and a finite coherent family of
outside backgrounds, including entangled selectors and reference registers.
Node scratch is zero in each summand, and is restored in every output. -/
theorem grandBooleanCode_coherent_family {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L)
    (T : Type) [Fintype T] (background : T → Reg L)
    (amplitude : T → Reg m → Reg o → ℂ) :
    ApplyGate (finiteCodeWordMatrix L (grandBooleanCode g out e))
      (∑ t, ∑ x, ∑ y, amplitude t x y •
        Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (background t) (booleanDAGInput m n o x y))) =
      ∑ t, ∑ x, ∑ y, amplitude t x y •
        Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (background t)
          (booleanDAGInput m n o x (booleanDAGOutput g out x y))) := by
  classical
  simp only [ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
  simp_rw [show ∀ t x y, finiteCodeWordMatrix L (grandBooleanCode g out e) *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (background t) (booleanDAGInput m n o x y)) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (background t)
        (booleanDAGInput m n o x (booleanDAGOutput g out x y))) from
      fun t x y => grandBooleanCode_basis g out e (background t) x y]

/-- The rejecting public interpreter accepts the same actual code. -/
theorem grandBooleanWordRun {m n o L : ℕ} (g : BooleanDAG m n)
    (out : Fin o → Fin (m+n)) (e : Fin (m+n+o) ↪ Fin L) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg L)) :
    finiteWordRun L (grandBooleanCode g out e) ψ =
      some (ApplyGate (finiteCodeWordMatrix L (grandBooleanCode g out e)) ψ) := by
  rw [finiteWordRun, grandBooleanCode_legal, if_pos rfl, finite_phase_word_run]
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
