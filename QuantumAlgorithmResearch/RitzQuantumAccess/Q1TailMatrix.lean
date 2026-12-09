import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TailMatrixData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1EntryMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMean
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.BlockEncoding

/-!
# Physical matrix access from any actual word program with four tail inputs

The diagonal corner is derived from the program's own raw-input mean corner,
then the paid Hadamard/SWAP wrapper gives a matrix corner in the same frame.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

private abbrev ttE (M m : ℕ) (p : BooleanDAGWord (M+4) m) := q1TailMatrixLabelInject M m p
private def ttB (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :=
  q1ComputedMeanInput p (q1TailInput M s (fun _ => false))
private def ttX (M : ℕ) (s : Reg M) (j : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : Reg (M+4) :=
  q1TailInput M s (q1FormedEntryBits j.1 j.2)
private theorem tt_at (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M)
    (i k : Fin 2 × Fin 2) (j : Fin 4) :
    q1ComputedMeanInput p (q1TailInput M s (q1FormedEntryBits i k)) ((ttE M m p) j) = q1FormedEntryBits i k j := by
  change (if hj : M+j.val < M+4 then q1TailInput M s (q1FormedEntryBits i k) ⟨M+j.val,hj⟩ else false) = _
  have hj := j.isLt
  have hn : ¬M+j.val < M := by omega
  simp (disch := omega) [q1TailInput,hn]
private theorem tt_input (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) (i k : Fin 2 × Fin 2) :
    q1EntryLabelInput (ttE M m p) (ttB M m p s) i k = q1ComputedMeanInput p (q1TailInput M s (q1FormedEntryBits i k)) := by
  funext j
  by_cases hj : ∃ t, (ttE M m p) t=j
  · obtain ⟨t,rfl⟩ := hj
    rw [q1EntryLabelInput,(wire_context_extend _ _ _ _).1,tt_at]
  · rw [q1EntryLabelInput,(wire_context_extend _ _ _ _).2.1 _ j hj]
    by_cases hm : j.val < M+4
    · have hb : j.val < M := by
        by_contra hn
        let t : Fin 4 := ⟨j.val-M,by omega⟩
        apply hj
        refine ⟨t,?_⟩
        apply Fin.ext
        change M+(j.val-M)=j.val
        omega
      simp [ttB,q1ComputedMeanInput,q1TailInput,hm,hb]
    · simp [ttB,q1ComputedMeanInput,hm]
private theorem tt_inj (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) : Function.Injective (ttX M s) := by
  intro j k h
  apply @q1_entry_label_input_injective (q1ComputedMeanWires p) (ttE M m p) (ttB M m p s) j k
  simp only [tt_input]
  exact congrArg (q1ComputedMeanInput p) h
private theorem tt_entry (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :
    (q1EntryLabelFrame (ttE M m p) (ttB M m p s))ᴴ * reflectionProgramMatrix (q1ComputedMeanSteps p) *
      q1EntryLabelFrame (ttE M m p) (ttB M m p s) = Matrix.diagonal (fun j => q1TailMatrixSignal M m p s j.1 j.2) := by
  ext j k
  have hr := congrFun (congrFun (q1_computed_mean_corner _ _ p) (ttX M s j)) (ttX M s k)
  simp only [Matrix.diagonal_apply,(tt_inj M m p s).eq_iff] at hr
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,q1EntryLabelFrame,tt_input,q1ComputedMeanFrame,
    Matrix.diagonal_apply,q1TailMatrixSignal,ttX] using hr

theorem q1_tail_matrix_isometry (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (q1TailMatrixFrame M m p s) := (q1_entry_frames_isometry _ (ttE M m p) (ttB M m p s)).2

theorem q1_tail_matrix_corner (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :
    (q1TailMatrixFrame M m p s)ᴴ * reflectionProgramMatrix (q1TailMatrixSteps M m p) * q1TailMatrixFrame M m p s =
      (fun i k => q1TailMatrixSignal M m p s i k/4) := q1_entry_matrix_corner _ _ _ _ _ (tt_entry M m p s)

theorem q1_tail_matrix_resources (M m : ℕ) (p : BooleanDAGWord (M+4) m) :
    let gs := q1TailMatrixSteps M m p
    reflectionLegal gs ∧ gs.length=(q1ComputedMeanSteps p).length+10 ∧
      gs.length=2*(booleanDAGSteps p.graph p.output).length+16*m^2+28*m+11 ∧
      gs.length ≤ 60*p.nodes+16*m^2+30*m+11 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1ComputedMeanWires p=M+4+p.nodes+(4*m+1) ∧
      reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ := by
  have hg := q1_computed_mean_resources _ _ p
  have hw := q1_entry_matrix_resources _ (ttE M m p) (q1ComputedMeanSteps p) hg.1
  have hl : (q1TailMatrixSteps M m p).length=(q1ComputedMeanSteps p).length+10 := hw.2.1
  refine ⟨hw.1,hl,?_,?_,hw.2.2.1,hw.2.2.2.1,rfl,hw.2.2.2.2⟩
  · rw [hl,hg.2.1]
  · have hb := hg.2.2.1
    rw [hl]
    omega

theorem q1_tail_matrix_block_encoding (M m : ℕ) (p : BooleanDAGWord (M+4) m) (s : Reg M) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (q1TailMatrixSignal M m p s)
      (reflectionProgramMatrix (q1TailMatrixSteps M m p))
      (q1TailMatrixFrame M m p s) (q1TailMatrixFrame M m p s) 4 0 := by
  have hr := q1_tail_matrix_resources M m p
  have hi := q1_tail_matrix_isometry M m p s
  refine ⟨hr.2.2.2.2.2.2.2,hi,hi,by norm_num,le_rfl,?_⟩
  have he : (4:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1TailMatrixFrame M m p s)
      (reflectionProgramMatrix (q1TailMatrixSteps M m p)) (q1TailMatrixFrame M m p s) = q1TailMatrixSignal M m p s := by
    rw [Qatlib.Concepts.Execution.WorkspaceCP.compress,q1_tail_matrix_corner]
    ext i k
    simp
    ring
  rw [he,sub_self,norm_zero]

end QuantumAlgorithmResearch.RitzQuantumAccess
