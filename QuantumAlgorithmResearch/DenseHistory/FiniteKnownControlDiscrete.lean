import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWord
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual discrete external controls on the same global clean frame as Word.
The X and CNOT branches are literally prefix placements of known finite
controlled words, so all old wires remain arbitrary and the additional work
wire is a spectator even when it is dirty. The third Toffoli wire is the old
target, never the new AND scratch. The CNOT semantic results require distinct
old control and target; they do not use Word's aliased-tag empty fallback.

This bounded bridge supplies the global rectangular laws, their literal
inverse laws and exact paid resources. The reference matrices below evaluate
the displayed finite old-prefix words. Their identification with the shared
canonical gateReference is supplied by FiniteKnownControlCanonicalDiscrete.
No matrix is read by an instruction producer.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlDiscrete

open Matrix TaylorFiniteInstructions TaylorInstructionEmbedding
open scoped Classical

/-- One actual CNOT on the external control and shifted old target. -/
def oldCtrlXword {N : ℕ} (t : Fin N) : List (Instruction (N + 1)) :=
  [.cnot 0 t.succ]

/-- Actual fifteen-tag Toffoli; its third address is the shifted old target. -/
def oldCtrlCNOTword {N : ℕ} (c t : Fin N) : List (Instruction (N + 1)) :=
  toffoliInstructions 0 c.succ t.succ

private theorem succ_ne_succ {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    c.succ ≠ t.succ := fun h => hct (Fin.succ_injective N h)

theorem oldCtrlXword_legal {N : ℕ} (t : Fin N) :
    reflectionLegal ((oldCtrlXword t).map interpret) := by
  intro g hg
  have he : g = Sum.inr ((0 : Fin (N + 1)), t.succ) := by
    simpa [oldCtrlXword, interpret] using hg
  subst g
  exact Ne.symm (Fin.succ_ne_zero t)

theorem oldCtrlCNOTword_legal {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    reflectionLegal ((oldCtrlCNOTword c t).map interpret) := by
  rw [oldCtrlCNOTword, interpret_toffoliInstructions]
  exact (local_toffoli_fifteen_exact (N + 1) 0 c.succ t.succ
    (Ne.symm (Fin.succ_ne_zero c)) (Ne.symm (Fin.succ_ne_zero t))
    (succ_ne_succ c t hct)).2.1

theorem oldCtrlXword_length {N : ℕ} (t : Fin N) : (oldCtrlXword t).length = 1 := rfl

theorem oldCtrlCNOTword_length {N : ℕ} (c t : Fin N) :
    (oldCtrlCNOTword c t).length = 15 := toffoliInstructions_length _ _ _

private theorem prefix_zero (N : ℕ) :
    TaylorPrefixLift.prefixEmbedding (N + 1) 1 (0 : Fin (N + 1)) = FiniteKnownControlWord.outer N := rfl

private theorem prefix_succ {N : ℕ} (t : Fin N) :
    TaylorPrefixLift.prefixEmbedding (N + 1) 1 t.succ = FiniteKnownControlWord.oldWire t := by
  apply Fin.ext
  rfl

/-- Literal list equality, before interpretation or any clean-state premise. -/
theorem x_stepWord_eq_prefix {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.stepWord b (.x t) = TaylorPrefixLift.prefixWord 1 (oldCtrlXword t) := by
  simp only [FiniteKnownControlWord.stepWord, FiniteKnownControlConstants.controlledX, oldCtrlXword,
    TaylorPrefixLift.prefixWord, renameWord, List.map_cons, List.map_nil, rename,
    FiniteKnownControlWord.localFin3_zero, FiniteKnownControlWord.localFin3_one, prefix_zero, prefix_succ]

/-- Every emitted Toffoli tag has its actual old-prefix address. -/
theorem cnot_stepWord_eq_prefix {N : ℕ} (c t : Fin N) (hct : c ≠ t) (b : ℕ) :
    FiniteKnownControlWord.stepWord b (.cnot c t) = TaylorPrefixLift.prefixWord 1 (oldCtrlCNOTword c t) := by
  simp only [FiniteKnownControlWord.stepWord, dif_pos hct, FiniteKnownControlConstants.controlledCNOT,
    oldCtrlCNOTword, TaylorPrefixLift.prefixWord, toffoliInstructions, renameWord,
    List.map_cons, List.map_nil, rename, FiniteKnownControlWord.localToffoli_zero, FiniteKnownControlWord.localToffoli_one,
    FiniteKnownControlWord.localToffoli_two, prefix_zero, prefix_succ]

noncomputable def xReference {N : ℕ} (t : Fin N) :
    Matrix (Reg (N + 1)) (Reg (N + 1)) ℂ := FiniteKnownControlWord.matrix (oldCtrlXword t)

noncomputable def cnotReference {N : ℕ} (c t : Fin N) :
    Matrix (Reg (N + 1)) (Reg (N + 1)) ℂ := FiniteKnownControlWord.matrix (oldCtrlCNOTword c t)

/-- The prefix reference is the actual controlled X, with every old bit free. -/
theorem xReference_basis {N : ℕ} (t : Fin N) (x : Reg (N + 1)) :
    ApplyGate (xReference t) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t.succ (x t.succ ^^ x 0)) := by
  simpa [xReference, FiniteKnownControlWord.matrix, oldCtrlXword,
    reflectionProgramMatrix, interpret, reflectionGateMatrix] using
    applyGate_cnotGate_ket (N + 1) 0 t.succ (Ne.symm (Fin.succ_ne_zero t)) x

/-- The prefix Toffoli toggles the old target; no old/new clean premise. -/
theorem cnotReference_basis {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (x : Reg (N + 1)) :
    ApplyGate (cnotReference c t) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t.succ (x t.succ ^^ (x 0 && x c.succ))) := by
  simpa only [cnotReference, FiniteKnownControlWord.matrix, oldCtrlCNOTword,
    interpret_toffoliInstructions, run_reflectionCompile] using
    (local_toffoli_fifteen_exact (N + 1) 0 c.succ t.succ
      (Ne.symm (Fin.succ_ne_zero c)) (Ne.symm (Fin.succ_ne_zero t))
      (succ_ne_succ c t hct)).2.2 x

theorem xReference_unitary {N : ℕ} (t : Fin N) :
    xReference t ∈ Matrix.unitaryGroup (Reg (N + 1)) ℂ :=
  reflectionProgramMatrix_unitary _ (oldCtrlXword_legal t)

theorem cnotReference_unitary {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    cnotReference c t ∈ Matrix.unitaryGroup (Reg (N + 1)) ℂ :=
  reflectionProgramMatrix_unitary _ (oldCtrlCNOTword_legal c t hct)

/-- Full arbitrary-new-work matrix law, stronger than clean compression. -/
theorem x_matrix_full {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.x t)) =
      relabelGate (regAppendEquiv (N + 1) 1).symm
        (TensorGate (xReference t) (1 : Matrix (Reg 1) (Reg 1) ℂ)) := by
  rw [x_stepWord_eq_prefix]
  exact TaylorPrefixLift.prefixWord_matrix 1 _ (oldCtrlXword_legal t)

theorem cnot_matrix_full {N : ℕ} (c t : Fin N) (hct : c ≠ t) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.cnot c t)) =
      relabelGate (regAppendEquiv (N + 1) 1).symm
        (TensorGate (cnotReference c t) (1 : Matrix (Reg 1) (Reg 1) ℂ)) := by
  rw [cnot_stepWord_eq_prefix c t hct b]
  exact TaylorPrefixLift.prefixWord_matrix 1 _ (oldCtrlCNOTword_legal c t hct)

/-- Same global J as all Word phase and rotation components. -/
theorem x_intertwining {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.x t)) * FiniteKnownControlWord.cleanFrame N = FiniteKnownControlWord.cleanFrame N * xReference t := by
  rw [x_stepWord_eq_prefix]
  exact FiniteKnownControlWord.prefix_intertwining _ (oldCtrlXword_legal t)

theorem cnot_intertwining {N : ℕ} (c t : Fin N) (hct : c ≠ t) (b : ℕ) :
    FiniteKnownControlWord.matrix (FiniteKnownControlWord.stepWord b (.cnot c t)) * FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * cnotReference c t := by
  rw [cnot_stepWord_eq_prefix c t hct b]
  exact FiniteKnownControlWord.prefix_intertwining _ (oldCtrlCNOTword_legal c t hct)

/-- Literal inverse of the emitted physical word, with the same global J. -/
theorem x_inverse_intertwining {N : ℕ} (t : Fin N) (b : ℕ) :
    FiniteKnownControlWord.matrix (wordAdjoint (FiniteKnownControlWord.stepWord b (.x t))) * FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * (xReference t)ᴴ := by
  rw [FiniteKnownControlWord.matrix_wordAdjoint _ (FiniteKnownControlWord.stepWord_legal (.x t) b)]
  exact FiniteKnownControlWord.adjoint_intertwining _ _ _
    (reflectionProgramMatrix_unitary _ (FiniteKnownControlWord.stepWord_legal (.x t) b))
    (xReference_unitary t) (x_intertwining t b)

theorem cnot_inverse_intertwining {N : ℕ} (c t : Fin N) (hct : c ≠ t) (b : ℕ) :
    FiniteKnownControlWord.matrix (wordAdjoint (FiniteKnownControlWord.stepWord b (.cnot c t))) * FiniteKnownControlWord.cleanFrame N =
      FiniteKnownControlWord.cleanFrame N * (cnotReference c t)ᴴ := by
  rw [FiniteKnownControlWord.matrix_wordAdjoint _ (FiniteKnownControlWord.stepWord_legal (.cnot c t) b)]
  exact FiniteKnownControlWord.adjoint_intertwining _ _ _
    (reflectionProgramMatrix_unitary _ (FiniteKnownControlWord.stepWord_legal (.cnot c t) b))
    (cnotReference_unitary c t hct) (cnot_intertwining c t hct b)

theorem x_resources {N : ℕ} (t : Fin N) (b : ℕ) :
    reflectionLegal ((FiniteKnownControlWord.stepWord b (.x t)).map interpret) ∧
      (FiniteKnownControlWord.stepWord b (.x t)).length = 1 ∧
      QueryCount (reflectionCompile ((FiniteKnownControlWord.stepWord b (.x t)).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((FiniteKnownControlWord.stepWord b (.x t)).map interpret)) = 1 := by
  rw [x_stepWord_eq_prefix]
  simpa only [oldCtrlXword_length] using
    TaylorPrefixLift.prefixWord_resources 1 _ (oldCtrlXword_legal t)

theorem cnot_resources {N : ℕ} (c t : Fin N) (hct : c ≠ t) (b : ℕ) :
    reflectionLegal ((FiniteKnownControlWord.stepWord b (.cnot c t)).map interpret) ∧
      (FiniteKnownControlWord.stepWord b (.cnot c t)).length = 15 ∧
      QueryCount (reflectionCompile ((FiniteKnownControlWord.stepWord b (.cnot c t)).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((FiniteKnownControlWord.stepWord b (.cnot c t)).map interpret)) = 15 := by
  rw [cnot_stepWord_eq_prefix c t hct b]
  simpa only [oldCtrlCNOTword_length] using
    TaylorPrefixLift.prefixWord_resources 1 _ (oldCtrlCNOTword_legal c t hct)

private theorem inverse_resources_of_length {N G : ℕ} (word : List (Instruction N))
    (hw : reflectionLegal (word.map interpret)) (hlen : word.length = G) :
    reflectionLegal ((wordAdjoint word).map interpret) ∧
      (wordAdjoint word).length = G ∧
      QueryCount (reflectionCompile ((wordAdjoint word).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((wordAdjoint word).map interpret)) = G := by
  refine ⟨?_, ?_, queryCount_reflectionCompile _, ?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ hw
  · rw [wordAdjoint_length, hlen]
  · rw [gateCount_reflectionCompile, List.length_map, wordAdjoint_length, hlen]

theorem x_inverse_resources {N : ℕ} (t : Fin N) (b : ℕ) :
    reflectionLegal ((wordAdjoint (FiniteKnownControlWord.stepWord b (.x t))).map interpret) ∧
      (wordAdjoint (FiniteKnownControlWord.stepWord b (.x t))).length = 1 ∧
      QueryCount (reflectionCompile
        ((wordAdjoint (FiniteKnownControlWord.stepWord b (.x t))).map interpret)) = 0 ∧
      GateCount (reflectionCompile
        ((wordAdjoint (FiniteKnownControlWord.stepWord b (.x t))).map interpret)) = 1 :=
  inverse_resources_of_length _ (x_resources t b).1 (x_resources t b).2.1

theorem cnot_inverse_resources {N : ℕ} (c t : Fin N) (hct : c ≠ t) (b : ℕ) :
    reflectionLegal
        ((wordAdjoint (FiniteKnownControlWord.stepWord b (.cnot c t))).map interpret) ∧
      (wordAdjoint (FiniteKnownControlWord.stepWord b (.cnot c t))).length = 15 ∧
      QueryCount (reflectionCompile
        ((wordAdjoint (FiniteKnownControlWord.stepWord b (.cnot c t))).map interpret)) = 0 ∧
      GateCount (reflectionCompile
        ((wordAdjoint (FiniteKnownControlWord.stepWord b (.cnot c t))).map interpret)) = 15 :=
  inverse_resources_of_length _ (cnot_resources c t hct b).1 (cnot_resources c t hct b).2.1

end QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlDiscrete
