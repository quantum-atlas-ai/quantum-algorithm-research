import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredNodeCounts
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSpliceData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Exact output addresses for the pinned multiplier used by registered
arithmetic. The last adder's outputs are all fresh nodes, so selecting them
does not require evaluating an operand callback or constructing a graph.
These equalities do not replace any compiled Frozen definition. -/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredArithmeticSelectors
set_option autoImplicit false
open RegisteredNodeCounts

/-- Both sum bits and the final carry select fresh adder nodes. -/
theorem appendAdderSelect_val {M K : ℕ} (v : ℕ)
    (a b : Fin v → Fin (M+K)) (j : Fin (v+1)) :
    (booleanDAGAppendAdderSelect v a b j).val=
      M+K+(if j.val<v then 5*j.val+2 else 5*v) := by
  by_cases hj : j.val<v
  · simp only [booleanDAGAppendAdderSelect,booleanWordAdderSelect,dif_pos hj,if_pos hj]
    have hf : ¬2*v+5*j.val+2<2*v := by omega
    simp only [booleanSpliceSource,Fin.val_mk,dif_neg hf]
    omega
  · simp only [booleanDAGAppendAdderSelect,booleanWordAdderSelect,dif_neg hj,if_neg hj]
    have hf : ¬2*v+5*v<2*v := by omega
    simp only [booleanSpliceSource,Fin.val_mk,dif_neg hf]
    omega

/-- One multiplier round, including its retained carry address. -/
theorem mulRound_output_val (w i : ℕ) (hi : i<w)
    (p : BooleanDAGWord (2*w) (w+i)) (j : Fin (w+i+1)) :
    ((booleanWordMulRound w i hi p).output j).val=
      (2*w+(p.nodes+w))+(if j.val<w+i then 5*j.val+2 else 5*(w+i)) := by
  exact appendAdderSelect_val (w+i) _ _ j

/-- The full multiplier's last round. Width zero has no output addresses. -/
theorem mulSelect_val (w : ℕ) (j : Fin (2*w)) :
    (booleanWordMulSelect w j).val=
      (2*w+mulPrefixNodes w (w-1)+w)+
        (if j.val<2*w-1 then 5*j.val+2 else 5*(2*w-1)) := by
  cases w with
  | zero => exact Fin.elim0 j
  | succ w =>
    change ((booleanWordMulRound (w+1) w (by omega)
      (booleanWordMulPrefix (w+1) w (by omega))).output
      ⟨j.val,by have := j.isLt; omega⟩).val=_
    rw [mulRound_output_val,mulPrefix_nodes]
    have he : w+1+w=2*(w+1)-1 := by omega
    simp only [Nat.add_sub_cancel,he]
    omega

/-- A typed output selector using only natural-number size data. The bound
comes from the original selector equality, rather than a new layout axiom. -/
def mulSelectFast (w : ℕ) (j : Fin (2*w)) :
    Fin (2*w+(booleanWordMulProgram w).nodes) :=
  ⟨(2*w+mulPrefixNodes w (w-1)+w)+
      (if j.val<2*w-1 then 5*j.val+2 else 5*(2*w-1)),by
    rw [← mulSelect_val w j]
    exact (booleanWordMulSelect w j).isLt⟩

theorem mulSelectFast_eq (w : ℕ) : mulSelectFast w=booleanWordMulSelect w := by
  funext j
  apply Fin.ext
  exact (mulSelect_val w j).symm

/-- Complete dependent-function identity, with the original output type and
all original widths. It is deliberately not registered as a compiler rule. -/
theorem mulSelect_function_eq : @mulSelectFast=@booleanWordMulSelect := by
  funext w
  exact mulSelectFast_eq w

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredArithmeticSelectors
