import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftTable
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RawTable
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# One physical graph produces lift coefficients and consumes the table

No intermediate word is re-encoded or supplied at the boundary. Prefix outputs
are mapped directly to the existing table threshold graph's physical sources.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

private abbrev qpV (w q d : ℕ) := q1LiftThresholdWordWidth w q d
private abbrev qpM (n w q d : ℕ) := q1LiftThresholdInputWidth n w q d
private abbrev qpP (n w q d : ℕ) := q1LiftThresholdPrefix n w q d
private theorem qp_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem qp_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  boolean_dag_splice_value _ _ _ _ _
private theorem qp_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih
private theorem qp_pad_map {α : Type*} (w v : ℕ) (hw : w ≤ v) (z : α)
    (a : Fin (w+1) → α) (f : α → Bool) (hz : f z = false) :
    (fun j => f (booleanSignedWordPadTo w v hw z a j)) =
      booleanSignedWordPadTo w v hw false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz

private def qp_raw (n w q d : ℕ) : Fin (4*(w+1)) → Fin (qpM n w q d+0) :=
  fun j => ⟨j.val,by have := j.isLt; dsimp only [qpM,q1LiftThresholdInputWidth]; omega⟩
private theorem qp_prefix_word (n w q d : ℕ) (x : Reg (qpM n w q d)) :
    (fun j => booleanDAGValue (qpP n w q d).graph x ((qpP n w q d).output j)) =
      q1LiftTableResult w q (q1LiftThresholdScalars n w q d x) := by
  funext j
  exact qp_append_value (.nil : BooleanDAG (qpM n w q d) 0) (qp_raw n w q d) (q1LiftTableProgram w q) x j
private theorem qp_prefix_zero (n w q d : ℕ) (x : Reg (qpM n w q d)) :
    booleanDAGValue (qpP n w q d).graph x (qpP n w q d).zero = false :=
  (qp_append_zero (.nil : BooleanDAG (qpM n w q d) 0) (qp_raw n w q d) (q1LiftTableProgram w q) x).trans
    (q1_lift_table_zero w q (q1LiftThresholdScalars n w q d x))
private theorem qp_word (n w q d : ℕ) (x : Reg (qpM n w q d)) (s : Fin 13) :
    (fun j => booleanDAGValue (qpP n w q d).graph x (q1LiftThresholdWordSelect n w q d s j)) =
      booleanSignedWordPadTo (q1LiftTableWidth w q) (qpV w q d) (Nat.le_max_left _ _) false
        (fun j => q1LiftTableResult w q (q1LiftThresholdScalars n w q d x)
          ⟨s.val*(q1LiftTableWidth w q+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩) := by
  unfold q1LiftThresholdWordSelect
  rw [qp_pad_map _ _ _ _ _ _ (qp_prefix_zero n w q d x)]
  congr 1
  funext j
  exact congrFun (qp_prefix_word n w q d x) _

private theorem qp_sources (n w q d : ℕ) (x : Reg (qpM n w q d)) :
    (fun j => booleanDAGValue (qpP n w q d).graph x (q1LiftThresholdSources n w q d j)) =
      booleanTableThresholdInput n (qpV w q d) (q1LiftProducedTable n w q d x)
        (q1LiftThresholdFrequency n w q d x) (q1LiftThresholdEntry n w q d x) := by
  funext j
  have hj : j.val < 22*((q1LiftThresholdWordWidth w q d)+1)+2*n+4 := j.isLt
  by_cases h22 : j.val < 22*((q1LiftThresholdWordWidth w q d)+1)
  · rw [booleanTableThresholdInput,dif_pos h22]
    unfold q1LiftThresholdSources q1LiftProducedTable
    dsimp only
    by_cases h12 : j.val < 12*((q1LiftThresholdWordWidth w q d)+1)
    · simp [h12]
      exact congrFun (qp_word n w q d x _) _
    · by_cases h21 : j.val < 21*((q1LiftThresholdWordWidth w q d)+1)
      · simp [h12,h21]
        exact qp_input (qpP n w q d).graph x
          ⟨4*(w+1)+(j.val-12*((q1LiftThresholdWordWidth w q d)+1)),by change _ < 4*(w+1)+9*((q1LiftThresholdWordWidth w q d)+1)+2*n+4; omega⟩
      · simp [h12,h21,h22]
        exact congrFun (qp_word n w q d x 12) _
  · by_cases hf : j.val < 22*((q1LiftThresholdWordWidth w q d)+1)+2*n
    · have h12 : ¬j.val < 12*((q1LiftThresholdWordWidth w q d)+1) := by omega
      have h21 : ¬j.val < 21*((q1LiftThresholdWordWidth w q d)+1) := by omega
      rw [booleanTableThresholdInput,dif_neg h22,dif_pos hf]
      unfold q1LiftThresholdSources
      simp [h12,h21,h22]
      rw [show booleanDAGValue (qpP n w q d).graph x
          ⟨4*(w+1)+9*((q1LiftThresholdWordWidth w q d)+1)+(j.val-22*((q1LiftThresholdWordWidth w q d)+1)),_⟩ =
          x ⟨4*(w+1)+9*((q1LiftThresholdWordWidth w q d)+1)+(j.val-22*((q1LiftThresholdWordWidth w q d)+1)),by change _ < 4*(w+1)+9*((q1LiftThresholdWordWidth w q d)+1)+2*n+4; omega⟩
        from qp_input (qpP n w q d).graph x
          ⟨4*(w+1)+9*(q1LiftThresholdWordWidth w q d+1)+(j.val-22*(q1LiftThresholdWordWidth w q d+1)),by
            change _ < 4*(w+1)+9*(q1LiftThresholdWordWidth w q d+1)+2*n+4; omega⟩]
      rfl
    · have h12 : ¬j.val < 12*((q1LiftThresholdWordWidth w q d)+1) := by omega
      have h21 : ¬j.val < 21*((q1LiftThresholdWordWidth w q d)+1) := by omega
      rw [booleanTableThresholdInput,dif_neg h22,dif_neg hf]
      unfold q1LiftThresholdSources
      simp [h12,h21,h22]
      rw [show booleanDAGValue (qpP n w q d).graph x
          ⟨4*(w+1)+9*((q1LiftThresholdWordWidth w q d)+1)+(j.val-22*((q1LiftThresholdWordWidth w q d)+1)),_⟩ =
          x ⟨4*(w+1)+9*((q1LiftThresholdWordWidth w q d)+1)+(j.val-22*((q1LiftThresholdWordWidth w q d)+1)),by change _ < 4*(w+1)+9*((q1LiftThresholdWordWidth w q d)+1)+2*n+4; omega⟩
        from qp_input (qpP n w q d).graph x
          ⟨4*(w+1)+9*(q1LiftThresholdWordWidth w q d+1)+(j.val-22*(q1LiftThresholdWordWidth w q d+1)),by
            change _ < 4*(w+1)+9*(q1LiftThresholdWordWidth w q d+1)+2*n+4; omega⟩]
      congr 1
      apply Fin.ext
      dsimp only [qpV]
      omega

theorem q1_lift_threshold_value (n w q b d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) :
    q1LiftThresholdResult n w q b d x =
      booleanTableThresholdResult n (q1LiftThresholdWordWidth w q d) b d
        (booleanTableThresholdInput n (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x)
          (q1LiftThresholdFrequency n w q d x) (q1LiftThresholdEntry n w q d x)) := by
  funext j
  rw [q1LiftThresholdResult,q1LiftThresholdProgram,qp_append_value,qp_sources]
  rfl

theorem q1_lift_threshold_zero (n w q b d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) :
    booleanDAGValue (q1LiftThresholdProgram n w q b d).graph x (q1LiftThresholdProgram n w q b d).zero = false := by
  rw [q1LiftThresholdProgram,qp_append_zero,qp_sources]
  exact boolean_table_threshold_zero _ _ _ _ _

theorem q1_lift_threshold_resources (n w q b d : ℕ) :
    let v := q1LiftThresholdWordWidth w q d
    let V := booleanWordBilinearQuotientWidth v b d
    let p := q1LiftThresholdProgram n w q b d
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ 40*V^2+68*V+242*v^2+954*v+22*w^2+33*w+6*n+821 ∧ reflectionLegal gs ∧
      gs.length ≤ 1200*V^2+2040*V+7260*v^2+28620*v+660*w^2+990*w+180*n+b+24636 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      q1LiftThresholdInputWidth n w q d+p.nodes+(b+6) ≤
        40*V^2+68*V+242*v^2+963*v+22*w^2+37*w+8*n+b+844 := by
  let v := qpV w q d
  let V := booleanWordBilinearQuotientWidth v b d
  let p := q1LiftThresholdProgram n w q b d
  have hl := (q1_lift_table_resources w q).1
  have ht := (boolean_table_threshold_resources n v b d).1
  change (booleanTableThresholdProgram n v b d).nodes ≤ 40*V^2+68*V+242*v^2+954*v+6*n+803 at ht
  have hn : p.nodes ≤ 40*V^2+68*V+242*v^2+954*v+22*w^2+33*w+6*n+821 := by
    change 0+(q1LiftTableProgram w q).nodes+(booleanTableThresholdProgram n v b d).nodes ≤ _
    omega
  obtain ⟨hg,hfee,hquery,hcount⟩ := boolean_dag_resources p.graph p.output
  refine ⟨hn,hg,?_,hquery,hcount,?_⟩
  · change (booleanDAGSteps p.graph p.output).length ≤
      1200*V^2+2040*V+7260*v^2+28620*v+660*w^2+990*w+180*n+b+24636
    omega
  · change 4*(w+1)+9*(v+1)+2*n+4+p.nodes+(b+6) ≤
      40*V^2+68*V+242*v^2+963*v+22*w^2+37*w+8*n+b+844
    omega

theorem q1_lift_threshold_basis (n w q b d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) (y : Reg (b+6)) :
    let M := q1LiftThresholdInputWidth n w q d
    let p := q1LiftThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x (fun j => y j ^^ q1LiftThresholdResult n w q b d x j)) := boolean_dag_basis (q1LiftThresholdProgram n w q b d).graph
  (q1LiftThresholdProgram n w q b d).output x y

theorem q1_lift_threshold_coherent (n w q b d : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1LiftThresholdInputWidth n w q d) × Reg (b+6))) :
    let M := q1LiftThresholdInputWidth n w q d
    let p := q1LiftThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed M p.nodes (b+6) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) xy.1 (fun j => xy.2 j ^^ q1LiftThresholdResult n w q b d xy.1 j)) := boolean_dag_coherent (q1LiftThresholdProgram n w q b d).graph
  (q1LiftThresholdProgram n w q b d).output ψ

end QuantumAlgorithmResearch.RitzQuantumAccess
