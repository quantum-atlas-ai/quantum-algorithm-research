import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ScalarRitzThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SchurInverseWord
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftThreshold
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

/-! One actual graph produces W/L/K before the Ritz threshold. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1ScalarRitzThresholdProgram q1SchurInverseWordProgram q1SchurInverseWordWidth
  q1IntegerSchurMatrixScan q1IntegerSchurInverseScan q1IntegerRitzLiftScan

private theorem sr_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem sr_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _



private theorem sr_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih

private theorem sr_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  boolean_dag_splice_value _ _ _ _ _
theorem q1_scalar_ritz_threshold_value (n w q b d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    q1ScalarRitzThresholdResult n w q b d x =
      q1LiftThresholdResult n (q1ScalarRitzLiftWidth w q d) q b d (q1ScalarRitzIntermediateInput n w q d x) := by
  funext j
  unfold q1ScalarRitzThresholdResult q1ScalarRitzThresholdProgram
  rw [sr_append_value]
  rfl

theorem q1_scalar_ritz_threshold_zero (n w q b d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    let p := q1ScalarRitzThresholdProgram n w q b d
    booleanDAGValue p.graph x p.zero=false := by
  unfold q1ScalarRitzThresholdProgram
  dsimp only
  rw [sr_append_zero]
  exact q1_lift_threshold_zero n (q1ScalarRitzLiftWidth w q d) q b d (q1ScalarRitzIntermediateInput n w q d x)

private theorem sr_nodes (n w q b d : ℕ) :
    let s := w+q+d+1
    let V := b+d+260*s+6
    let C := 144128*(32*s+1)^2+1+40*V^2+68*V+242*(65*s)^2+954*(65*s)+22*(32*s)^2+33*(32*s)+6*n+821
    (q1ScalarRitzThresholdProgram n w q b d).nodes ≤ C := by
  dsimp only
  let s := w+q+d+1
  let W := q1ScalarRitzLiftWidth w q d
  let v := q1ScalarRitzWordWidth w q d
  let A := booleanWordBilinearQuotientWidth v b d
  let V := b+d+260*s+6
  have hu : q1SchurInverseWordWidth w q d ≤ 32*s := (q1_schur_inverse_word_resources w q d).1
  have hw : W ≤ 32*s := by
    change max w (q1SchurInverseWordWidth w q d) ≤ 32*s
    exact max_le (by dsimp only [s]; omega) hu
  have hv : v ≤ 65*s := by
    change max (2*W+q+1) (d+1) ≤ 65*s
    apply max_le <;> dsimp only [s] at hw ⊢ <;> omega
  have ha : A ≤ V := by
    change b+d+4*v+6 ≤ b+d+260*s+6
    omega
  have hp := (q1_schur_inverse_word_resources w q d).2.2.1
  have hpm := Nat.add_le_add_right (Nat.mul_le_mul_left 144128
    (Nat.pow_le_pow_left (Nat.add_le_add_right hu 1) 2)) 1
  have hpc := hp.trans hpm
  have ht := (q1_lift_threshold_resources n W q b d).1
  change (q1LiftThresholdProgram n W q b d).nodes ≤ 40*A^2+68*A+242*v^2+954*v+22*W^2+33*W+6*n+821 at ht
  have hw2 := Nat.pow_le_pow_left hw 2
  have hv2 := Nat.pow_le_pow_left hv 2
  have ha2 := Nat.pow_le_pow_left ha 2
  have htc : (q1LiftThresholdProgram n W q b d).nodes ≤
      40*V^2+68*V+242*(65*s)^2+954*(65*s)+22*(32*s)^2+33*(32*s)+6*n+821 := by nlinarith
  unfold q1ScalarRitzThresholdProgram q1ScalarRitzPrefix
  change 0+(q1SchurInverseWordProgram w q d).nodes+(q1LiftThresholdProgram n W q b d).nodes ≤
    144128*(32*s+1)^2+1+40*V^2+68*V+242*(65*s)^2+954*(65*s)+22*(32*s)^2+33*(32*s)+6*n+821
  nlinarith

theorem q1_scalar_ritz_threshold_resources (n w q b d : ℕ) :
    let s := w+q+d+1
    let V := b+d+260*s+6
    let C := 144128*(32*s+1)^2+1+40*V^2+68*V+242*(65*s)^2+954*(65*s)+22*(32*s)^2+33*(32*s)+6*n+821
    let p := q1ScalarRitzThresholdProgram n w q b d
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+b+6 ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧
      q1ScalarRitzInputWidth n w+p.nodes+(b+6) ≤ 6*(w+1)+2*n+4+C+b+6 := by
  have hn := sr_nodes n w q b d
  have h := boolean_dag_resources (q1ScalarRitzThresholdProgram n w q b d).graph (q1ScalarRitzThresholdProgram n w q b d).output
  refine ⟨hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,?_⟩
  dsimp only [q1ScalarRitzInputWidth]
  omega

theorem q1_scalar_ritz_threshold_basis (n w q b d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) (y : Reg (b+6)) :
    let M := q1ScalarRitzInputWidth n w
    let p := q1ScalarRitzThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x (fun j => y j ^^ q1ScalarRitzThresholdResult n w q b d x j)) :=
  boolean_dag_basis _ _ _ _

theorem q1_scalar_ritz_threshold_coherent (n w q b d : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1ScalarRitzInputWidth n w) × Reg (b+6))) :
    let M := q1ScalarRitzInputWidth n w
    let p := q1ScalarRitzThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed M p.nodes (b+6) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) xy.1
        (fun j => xy.2 j ^^ q1ScalarRitzThresholdResult n w q b d xy.1 j)) :=
  boolean_dag_coherent _ _ _

private def srDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))

private theorem sr_pad_value (w v : ℕ) (hw : w ≤ v) (a : Reg (w+1)) :
    srDecode v (booleanSignedWordPadTo w v hw false a) = srDecode w a := by
  rcases Nat.exists_eq_add_of_le hw with ⟨e,rfl⟩
  have he : booleanSignedWordPadTo w (w+e) (by omega) false a = booleanSignedWordPad w e false a := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value w e a
private def sr_lift_word (w q : ℕ) (x : Reg (4*(w+1))) (s : Fin 13) : Reg (q1LiftTableWidth w q+1) :=
  fun t => q1LiftTableResult w q x ⟨s.val*(q1LiftTableWidth w q+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩

private theorem sr_produced_L_word (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) (s : Fin 12) :
    q1RawTableWord (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) ⟨s.val,by have := s.isLt; omega⟩ =
      booleanSignedWordPadTo (q1LiftTableWidth w q) (q1LiftThresholdWordWidth w q d) (Nat.le_max_left _ _) false
        (sr_lift_word w q (q1LiftThresholdScalars n w q d x) ⟨s.val,by have := s.isLt; omega⟩) := by
  funext t
  have ht := t.isLt
  have hs := s.isLt
  have hmul := Nat.mul_le_mul_right (q1LiftThresholdWordWidth w q d+1) (show s.val ≤ 11 by omega)
  have h12 : s.val*(q1LiftThresholdWordWidth w q d+1)+t.val < 12*(q1LiftThresholdWordWidth w q d+1) := by omega
  have hd : (s.val*(q1LiftThresholdWordWidth w q d+1)+t.val)/(q1LiftThresholdWordWidth w q d+1)=s.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_div (by omega),Nat.div_eq_of_lt t.isLt,add_zero]
  have hm : (s.val*(q1LiftThresholdWordWidth w q d+1)+t.val)%(q1LiftThresholdWordWidth w q d+1)=t.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_mod,Nat.mod_eq_of_lt t.isLt]
  simp only [q1RawTableWord,q1LiftProducedTable,dif_pos h12,hd,hm]
  rfl
private theorem sr_produced_K_word (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) :
    q1RawTableWord (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) 21 =
      booleanSignedWordPadTo (q1LiftTableWidth w q) (q1LiftThresholdWordWidth w q d) (Nat.le_max_left _ _) false
        (sr_lift_word w q (q1LiftThresholdScalars n w q d x) 12) := by
  funext t
  have ht := t.isLt
  have h12 : ¬21*(q1LiftThresholdWordWidth w q d+1)+t.val < 12*(q1LiftThresholdWordWidth w q d+1) := by omega
  have h21 : ¬21*(q1LiftThresholdWordWidth w q d+1)+t.val < 21*(q1LiftThresholdWordWidth w q d+1) := by omega
  change q1LiftProducedTable n w q d x ⟨21*(q1LiftThresholdWordWidth w q d+1)+t.val,by omega⟩ = _
  simp only [q1LiftProducedTable,dif_neg h12,dif_neg h21,Nat.add_sub_cancel_left]
  rfl
private theorem sr_produced_W_word (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) (s : Fin 9) :
    q1RawTableWord (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) ⟨12+s.val,by have := s.isLt; omega⟩ =
      (fun t => q1LiftThresholdW n w q d x
        ⟨s.val*(q1LiftThresholdWordWidth w q d+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩) := by
  funext t
  have ht := t.isLt
  have hs := s.isLt
  have hlo := Nat.mul_le_mul_right (q1LiftThresholdWordWidth w q d+1) (show 12 ≤ 12+s.val by omega)
  have hhi := Nat.mul_le_mul_right (q1LiftThresholdWordWidth w q d+1) (show 12+s.val ≤ 20 by omega)
  have h12 : ¬(12+s.val)*(q1LiftThresholdWordWidth w q d+1)+t.val < 12*(q1LiftThresholdWordWidth w q d+1) := by omega
  have h21 : (12+s.val)*(q1LiftThresholdWordWidth w q d+1)+t.val < 21*(q1LiftThresholdWordWidth w q d+1) := by omega
  have he : (12+s.val)*(q1LiftThresholdWordWidth w q d+1)+t.val =
      12*(q1LiftThresholdWordWidth w q d+1)+(s.val*(q1LiftThresholdWordWidth w q d+1)+t.val) := by ring
  simp only [q1RawTableWord,q1LiftProducedTable,dif_neg h12,dif_pos h21]
  simp only [he,Nat.add_sub_cancel_left]

private theorem sr_produced_lift (n w q d : ℕ) (x : Reg (q1LiftThresholdInputWidth n w q d)) :
    let L := q1IntegerRitzLiftScan (q1LiftInputValue w (q1LiftThresholdScalars n w q d x) 0)
      (q1LiftInputValue w (q1LiftThresholdScalars n w q d x) 1)
      (q1LiftInputValue w (q1LiftThresholdScalars n w q d x) 2)
      (q1LiftInputValue w (q1LiftThresholdScalars n w q d x) 3) q
    q1RawTableLift (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x)=L.entries ∧
      q1RawTableValue (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) 21=L.denominator := by
  dsimp only
  have h := q1_lift_table_value w q (q1LiftThresholdScalars n w q d x)
  refine ⟨?_,?_⟩
  · funext i k
    let s : Fin 12 := ⟨3*(2*i.1.val+i.2.val)+k.val,by have := i.1.isLt; have := i.2.isLt; have := k.isLt; omega⟩
    change srDecode (q1LiftThresholdWordWidth w q d)
      (q1RawTableWord (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) ⟨s.val,by have := s.isLt; omega⟩) = _
    rw [sr_produced_L_word,sr_pad_value]
    exact h.1 i k
  · change srDecode (q1LiftThresholdWordWidth w q d)
      (q1RawTableWord (q1LiftThresholdWordWidth w q d) (q1LiftProducedTable n w q d x) 21) = _
    rw [sr_produced_K_word,sr_pad_value]
    exact h.2

private abbrev srW (w q d : ℕ) := q1ScalarRitzLiftWidth w q d
private abbrev srV (w q d : ℕ) := q1ScalarRitzWordWidth w q d
private abbrev srU (w q d : ℕ) := q1SchurInverseWordWidth w q d
private theorem sr_prefix_word (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    (fun j => booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x ((q1ScalarRitzPrefix n w q d).output j)) =
      q1SchurInverseWordResult w q d (q1ScalarRitzRawInput n w x) := by
  funext j
  unfold q1ScalarRitzPrefix
  rw [sr_append_value]
  rfl
private theorem sr_prefix_zero (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x (q1ScalarRitzPrefix n w q d).zero=false := by
  unfold q1ScalarRitzPrefix
  rw [sr_append_zero]
  exact q1_schur_inverse_word_zero w q d (q1ScalarRitzRawInput n w x)
private theorem sr_U_le_v (w q d : ℕ) : srU w q d ≤ srV w q d := by
  have hu : srU w q d ≤ srW w q d := Nat.le_max_right _ _
  have hv : 2*srW w q d+q+1 ≤ srV w q d := Nat.le_max_left _ _
  omega
private theorem sr_raw_scalar (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) (s : Fin 6) (j : Fin (w+1)) :
    booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x (q1ScalarRitzRawScalar n w q d s j) =
      q1ScalarRitzRawInput n w x ⟨s.val*(w+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩ :=
  sr_input _ x ⟨s.val*(w+1)+j.val,by have := s.isLt; have := j.isLt; dsimp only [q1ScalarRitzInputWidth]; nlinarith⟩
private theorem sr_pad_map {α : Type*} (w v : ℕ) (hw : w ≤ v) (z : α) (a : Fin (w+1) → α)
    (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordPadTo w v hw z a j))=booleanSignedWordPadTo w v hw false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz
private theorem sr_scalar_select_word (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) (s : Fin 4) :
    (fun j => booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x (q1ScalarRitzScalarSelect n w q d s j)) =
      booleanSignedWordPadTo w (srW w q d) (Nat.le_max_left _ _) false
        (fun j => q1ScalarRitzRawInput n w x ⟨s.val*(w+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩) := by
  unfold q1ScalarRitzScalarSelect
  rw [sr_pad_map _ _ _ _ _ _ (sr_prefix_zero n w q d x)]
  exact congrArg (booleanSignedWordPadTo w (srW w q d) (Nat.le_max_left _ _) false)
    (funext (fun j => sr_raw_scalar n w q d x ⟨s.val,by have := s.isLt; omega⟩ j))
private theorem sr_W_select_word (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) (s : Fin 9) :
    (fun j => booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x (q1ScalarRitzWSelect n w q d s j)) =
      booleanSignedWordPadTo (srU w q d) (srV w q d) (sr_U_le_v w q d) false
        (fun j => q1SchurInverseWordResult w q d (q1ScalarRitzRawInput n w x)
          ⟨s.val*(srU w q d+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩) := by
  dsimp only [q1ScalarRitzWSelect]
  rw [sr_pad_map _ _ _ _ _ _ (sr_prefix_zero n w q d x)]
  exact congrArg (booleanSignedWordPadTo (srU w q d) (srV w q d) (sr_U_le_v w q d) false)
    (funext (fun j => congrFun (sr_prefix_word n w q d x) _))
private theorem sr_frequency_view (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    q1LiftThresholdFrequency n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)=q1ScalarRitzRawFrequency n w x := by
  funext j
  have h0 : ¬4*(srW w q d+1)+9*(srV w q d+1)+j.val < 4*(srW w q d+1) := by omega
  have h1 : ¬4*(srW w q d+1)+9*(srV w q d+1)+j.val < 4*(srW w q d+1)+9*(srV w q d+1) := by omega
  change booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x (q1ScalarRitzSource n w q d
    ⟨4*(srW w q d+1)+9*(srV w q d+1)+j.val,by
      have := j.isLt
      change 4*(srW w q d+1)+9*(srV w q d+1)+j.val < 4*(srW w q d+1)+9*(srV w q d+1)+2*n+4
      omega⟩)=_
  dsimp only [q1ScalarRitzSource]
  rw [dif_neg h0,dif_neg h1]
  simp only [Nat.add_sub_cancel_left,q1ScalarRitzRawFrequency]
  exact sr_input _ x ⟨6*(w+1)+j.val,by have := j.isLt; dsimp only [q1ScalarRitzInputWidth]; omega⟩
private theorem sr_entry_view (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    q1LiftThresholdEntry n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)=q1ScalarRitzRawEntry n w x := by
  funext j
  have h0 : ¬4*(srW w q d+1)+9*(srV w q d+1)+2*n+j.val < 4*(srW w q d+1) := by omega
  have h1 : ¬4*(srW w q d+1)+9*(srV w q d+1)+2*n+j.val < 4*(srW w q d+1)+9*(srV w q d+1) := by omega
  change booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x (q1ScalarRitzSource n w q d
    ⟨4*(srW w q d+1)+9*(srV w q d+1)+2*n+j.val,by
      have := j.isLt
      change 4*(srW w q d+1)+9*(srV w q d+1)+2*n+j.val < 4*(srW w q d+1)+9*(srV w q d+1)+2*n+4
      omega⟩)=_
  dsimp only [q1ScalarRitzSource]
  rw [dif_neg h0,dif_neg h1]
  refine (congrArg (booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x) ?_).trans
    (sr_input (q1ScalarRitzPrefix n w q d).graph x
      ⟨6*(w+1)+2*n+j.val,by have := j.isLt; dsimp only [q1ScalarRitzInputWidth]; omega⟩)
  apply Fin.ext
  change 6*(w+1)+((4*(srW w q d+1)+9*(srV w q d+1)+2*n+j.val)-(4*(srW w q d+1)+9*(srV w q d+1)))=6*(w+1)+2*n+j.val
  omega

private theorem sr_scalar_source (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) (s : Fin 4) (j : Fin (srW w q d+1)) :
    q1LiftThresholdScalars n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)
      ⟨s.val*(srW w q d+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩ =
      booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x (q1ScalarRitzScalarSelect n w q d s j) := by
  have h4 : s.val*(srW w q d+1)+j.val < 4*(srW w q d+1) := by have := s.isLt; have := j.isLt; nlinarith
  have hd : (s.val*(srW w q d+1)+j.val)/(srW w q d+1)=s.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_div (by omega),Nat.div_eq_of_lt j.isLt,add_zero]
  have hm : (s.val*(srW w q d+1)+j.val)%(srW w q d+1)=j.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  change booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x (q1ScalarRitzSource n w q d
    ⟨s.val*(srW w q d+1)+j.val,by
      change s.val*(srW w q d+1)+j.val < 4*(srW w q d+1)+9*(srV w q d+1)+2*n+4
      omega⟩)=_
  dsimp only [q1ScalarRitzSource]
  rw [dif_pos h4]
  simp only [hd,hm]
private theorem sr_W_source (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) (s : Fin 9) (j : Fin (srV w q d+1)) :
    q1LiftThresholdW n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)
      ⟨s.val*(srV w q d+1)+j.val,by change s.val*(srV w q d+1)+j.val < 9*(srV w q d+1); have := s.isLt; have := j.isLt; nlinarith⟩ =
      booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x (q1ScalarRitzWSelect n w q d s j) := by
  have h9 : s.val*(srV w q d+1)+j.val < 9*(srV w q d+1) := by have := s.isLt; have := j.isLt; nlinarith
  have h0 : ¬4*(srW w q d+1)+(s.val*(srV w q d+1)+j.val) < 4*(srW w q d+1) := by omega
  have h1 : 4*(srW w q d+1)+(s.val*(srV w q d+1)+j.val) < 4*(srW w q d+1)+9*(srV w q d+1) := by omega
  have hd : (s.val*(srV w q d+1)+j.val)/(srV w q d+1)=s.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_div (by omega),Nat.div_eq_of_lt j.isLt,add_zero]
  have hm : (s.val*(srV w q d+1)+j.val)%(srV w q d+1)=j.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  change booleanDAGValue (q1ScalarRitzPrefix n w q d).graph x (q1ScalarRitzSource n w q d
    ⟨4*(srW w q d+1)+(s.val*(srV w q d+1)+j.val),by
      change 4*(srW w q d+1)+(s.val*(srV w q d+1)+j.val) < 4*(srW w q d+1)+9*(srV w q d+1)+2*n+4
      omega⟩)=_
  dsimp only [q1ScalarRitzSource]
  rw [dif_neg h0,dif_pos h1]
  simp only [Nat.add_sub_cancel_left,hd,hm]
private theorem sr_scalar_word (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) (s : Fin 4) :
    (fun j : Fin (srW w q d+1) => q1LiftThresholdScalars n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)
      ⟨s.val*(srW w q d+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩) =
      booleanSignedWordPadTo w (srW w q d) (Nat.le_max_left _ _) false
        (fun j => q1ScalarRitzRawInput n w x ⟨s.val*(w+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩) :=
  (funext (fun j => sr_scalar_source n w q d x s j)).trans (sr_scalar_select_word n w q d x s)
private theorem sr_W_word (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) (s : Fin 9) :
    (fun j : Fin (srV w q d+1) => q1LiftThresholdW n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)
      ⟨s.val*(srV w q d+1)+j.val,by change s.val*(srV w q d+1)+j.val < 9*(srV w q d+1); have := s.isLt; have := j.isLt; nlinarith⟩) =
      booleanSignedWordPadTo (srU w q d) (srV w q d) (sr_U_le_v w q d) false
        (fun j => q1SchurInverseWordResult w q d (q1ScalarRitzRawInput n w x)
          ⟨s.val*(srU w q d+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩) :=
  (funext (fun j => sr_W_source n w q d x s j)).trans (sr_W_select_word n w q d x s)
private theorem sr_scalar_value (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) (s : Fin 4) :
    q1LiftInputValue (srW w q d) (q1LiftThresholdScalars n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)) s =
      booleanSignedExprInputValue w (q1ScalarRitzRawInput n w x) ⟨s.val,by have := s.isLt; omega⟩ := by
  change srDecode (srW w q d) (fun j => q1LiftThresholdScalars n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)
    ⟨s.val*(srW w q d+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩)=_
  rw [sr_scalar_word,sr_pad_value]
  rfl
private theorem sr_inverse_value (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    let z := booleanSignedExprInputValue w (q1ScalarRitzRawInput n w x)
    let R := q1IntegerSchurMatrixScan (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) q
    q1RawTableInverse (srV w q d) (q1LiftProducedTable n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)) =
      (q1IntegerSchurInverseScan R.denominator R.entries d).entries := by
  dsimp only
  funext i j
  let s := q1SchurInverseEntrySlot i j
  unfold q1RawTableInverse
  simp only [Nat.add_assoc]
  change srDecode (q1LiftThresholdWordWidth (srW w q d) q d) (q1RawTableWord (q1LiftThresholdWordWidth (srW w q d) q d)
    (q1LiftProducedTable n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)) ⟨12+s.val,by have := s.isLt; omega⟩)=_
  rw [sr_produced_W_word]
  change srDecode (srV w q d) (fun k => q1LiftThresholdW n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)
    ⟨s.val*(srV w q d+1)+k.val,by change s.val*(srV w q d+1)+k.val < 9*(srV w q d+1); have := s.isLt; have := k.isLt; nlinarith⟩)=_
  rw [sr_W_word,sr_pad_value]
  exact q1_schur_inverse_word_value w q d (q1ScalarRitzRawInput n w x) i j

theorem q1_scalar_ritz_produced_values (n w q d : ℕ) (x : Reg (q1ScalarRitzInputWidth n w)) :
    let W := q1ScalarRitzLiftWidth w q d
    let v := q1ScalarRitzWordWidth w q d
    let z := booleanSignedExprInputValue w (q1ScalarRitzRawInput n w x)
    let R := q1IntegerSchurMatrixScan (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) q
    let L := q1IntegerRitzLiftScan (z 0) (z 1) (z 2) (z 3) q
    let Y := q1ScalarRitzIntermediateInput n w q d x
    let a := q1LiftProducedTable n W q d Y
    q1RawTableLift v a=L.entries ∧ q1RawTableValue v a 21=L.denominator ∧
      q1RawTableInverse v a=(q1IntegerSchurInverseScan R.denominator R.entries d).entries ∧
      q1LiftThresholdFrequency n W q d Y=q1ScalarRitzRawFrequency n w x ∧
      q1LiftThresholdEntry n W q d Y=q1ScalarRitzRawEntry n w x := by
  dsimp only
  have hl := sr_produced_lift n (srW w q d) q d (q1ScalarRitzIntermediateInput n w q d x)
  dsimp only at hl
  simp only [sr_scalar_value] at hl
  exact ⟨hl.1,hl.2,sr_inverse_value n w q d x,sr_frequency_view n w q d x,sr_entry_view n w q d x⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
