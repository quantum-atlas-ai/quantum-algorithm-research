import QuantumAlgorithmResearch.DenseHistory.TaylorConstantCompare
import QuantumAlgorithmResearch.DenseHistory.TaylorBooleanInstructions
import QuantumAlgorithmResearch.DenseHistory.TaylorInstructionEmbedding
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual finite comparison flags for the Taylor length register.
The same word computes XOR into an arbitrary output bit and restores its
node workspace. These are local flags, not a routed oracle SELECT circuit. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorLengthFlags

open Matrix TaylorConstantCompare TaylorFiniteInstructions
open scoped Classical BigOperators

def activeInstructions (q K j : ℕ) :
    List (Instruction (q + (activeProgram q K j).nodes + 1)) :=
  let p := activeProgram q K j
  TaylorBooleanInstructions.produce p.graph p.output

def equalityInstructions (q c : ℕ) :
    List (Instruction (q + (eqProgram q c).nodes + 1)) :=
  let p := eqProgram q c
  TaylorBooleanInstructions.produce p.graph p.output

theorem active_resources (q K j : ℕ) :
    reflectionLegal ((activeInstructions q K j).map interpret) ∧
      (activeInstructions q K j).length ≤ 600*q+301 ∧
      QueryCount (reflectionCompile ((activeInstructions q K j).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((activeInstructions q K j).map interpret)) =
        (activeInstructions q K j).length := by
  have h := TaylorBooleanInstructions.resources
    (activeProgram q K j).graph (activeProgram q K j).output
  have hn := activeProgram_nodes_le q K j
  exact ⟨h.1, by dsimp only [activeInstructions]; omega, h.2.2⟩

theorem equality_resources (q c : ℕ) :
    reflectionLegal ((equalityInstructions q c).map interpret) ∧
      (equalityInstructions q c).length ≤ 600*q+301 ∧
      QueryCount (reflectionCompile ((equalityInstructions q c).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((equalityInstructions q c).map interpret)) =
        (equalityInstructions q c).length := by
  have h := TaylorBooleanInstructions.resources (eqProgram q c).graph (eqProgram q c).output
  have hn := eqProgram_nodes_le q c
  exact ⟨h.1, by dsimp only [equalityInstructions]; omega, h.2.2⟩

theorem active_basis (q K j : ℕ) (x : Reg q) (y : Reg 1) :
    Run 1 (reflectionCompile ((activeInstructions q K j).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (activeProgram q K j).nodes 1 x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (activeProgram q K j).nodes 1 x
        (fun i => y i ^^ decide (j ≤ booleanWordLSBValue q x ∧
          booleanWordLSBValue q x ≤ K))) := by
  have h := TaylorBooleanInstructions.basis
    (activeProgram q K j).graph (activeProgram q K j).output x y
  have ho : booleanDAGOutput (activeProgram q K j).graph
      (activeProgram q K j).output x y =
      fun i => y i ^^ decide (j ≤ booleanWordLSBValue q x ∧
        booleanWordLSBValue q x ≤ K) := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp only [booleanDAGOutput, activeProgram_value]
  simpa only [activeInstructions, ho] using h

theorem equality_basis (q c : ℕ) (x : Reg q) (y : Reg 1) :
    Run 1 (reflectionCompile ((equalityInstructions q c).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (eqProgram q c).nodes 1 x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (eqProgram q c).nodes 1 x
        (fun i => y i ^^ decide (booleanWordLSBValue q x = c))) := by
  have h := TaylorBooleanInstructions.basis
    (eqProgram q c).graph (eqProgram q c).output x y
  have ho : booleanDAGOutput (eqProgram q c).graph (eqProgram q c).output x y =
      fun i => y i ^^ decide (booleanWordLSBValue q x = c) := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp only [booleanDAGOutput, eqProgram_value]
  simpa only [equalityInstructions, ho] using h

/-- Both padding labels, and all larger raw inputs, leave the output bit unchanged. -/
theorem padding_basis (q K j : ℕ) (x : Reg q) (y : Reg 1)
    (hx : K < booleanWordLSBValue q x) :
    Run 1 (reflectionCompile ((activeInstructions q K j).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (activeProgram q K j).nodes 1 x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput q (activeProgram q K j).nodes 1 x y) := by
  rw [active_basis]
  have hn : ¬ booleanWordLSBValue q x ≤ K := by omega
  simp only [hn, and_false, decide_false, Bool.xor_false]

/-- Every j uses the same physical capacity and the same final flag wire. -/
def activeEmbedding (q K j : ℕ) :
    Fin (q + (activeProgram q K j).nodes + 1) ↪ Fin (q + (20*q+10) + 1) :=
  TaylorInstructionEmbedding.flagEmbedding q _ _ (activeProgram_nodes_le q K j)

def equalityEmbedding (q c : ℕ) :
    Fin (q + (eqProgram q c).nodes + 1) ↪ Fin (q + (20*q+10) + 1) :=
  TaylorInstructionEmbedding.flagEmbedding q _ _ (eqProgram_nodes_le q c)

def fixedActiveInstructions (q K j : ℕ) : List (Instruction (q+(20*q+10)+1)) :=
  TaylorInstructionEmbedding.renameWord (activeEmbedding q K j) (activeInstructions q K j)

def fixedEqualityInstructions (q c : ℕ) : List (Instruction (q+(20*q+10)+1)) :=
  TaylorInstructionEmbedding.renameWord (equalityEmbedding q c) (equalityInstructions q c)

theorem fixed_active_resources (q K j : ℕ) :
    reflectionLegal ((fixedActiveInstructions q K j).map interpret) ∧
      (fixedActiveInstructions q K j).length ≤ 600*q+301 ∧
      QueryCount (reflectionCompile ((fixedActiveInstructions q K j).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((fixedActiveInstructions q K j).map interpret)) =
        (fixedActiveInstructions q K j).length := by
  have h := TaylorInstructionEmbedding.renameWord_resources (activeEmbedding q K j)
    (activeInstructions q K j) (active_resources q K j).1
  have hl : (fixedActiveInstructions q K j).length = (activeInstructions q K j).length :=
    TaylorInstructionEmbedding.renameWord_length _ _
  exact ⟨h.1, hl ▸ (active_resources q K j).2.1, h.2.1, hl.symm ▸ h.2.2⟩

/-- Unused capacity bits retain their arbitrary background contents. -/
theorem fixed_active_basis (q K j : ℕ) (s : Reg (q+(20*q+10)+1))
    (x : Reg q) (y : Reg 1) :
    Run 1 (reflectionCompile ((fixedActiveInstructions q K j).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (activeEmbedding q K j) s
        (booleanDAGInput q (activeProgram q K j).nodes 1 x y))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (activeEmbedding q K j) s
        (booleanDAGInput q (activeProgram q K j).nodes 1 x
          (fun i => y i ^^ decide (j ≤ booleanWordLSBValue q x ∧
            booleanWordLSBValue q x ≤ K)))) :=
  TaylorInstructionEmbedding.context_basis (activeEmbedding q K j) s
    (activeInstructions q K j) (active_resources q K j).1 _ _ (active_basis q K j x y)

theorem fixed_equality_basis (q c : ℕ) (s : Reg (q+(20*q+10)+1))
    (x : Reg q) (y : Reg 1) :
    Run 1 (reflectionCompile ((fixedEqualityInstructions q c).map interpret))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (equalityEmbedding q c) s
        (booleanDAGInput q (eqProgram q c).nodes 1 x y))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend (equalityEmbedding q c) s
        (booleanDAGInput q (eqProgram q c).nodes 1 x
          (fun i => y i ^^ decide (booleanWordLSBValue q x = c)))) :=
  TaylorInstructionEmbedding.context_basis (equalityEmbedding q c) s
    (equalityInstructions q c) (equality_resources q c).1 _ _ (equality_basis q c x y)

end QuantumAlgorithmResearch.DenseHistory.TaylorLengthFlags
