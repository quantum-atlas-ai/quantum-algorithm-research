import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosScalarThresholdData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1DyadicScalarWord
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ScalarRitzThreshold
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

/-! Both original cosine words produce all scalar and Ritz work in one paid graph. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1CosScalarThresholdProgram q1CosScalarPrefix q1CosScalarPrefix0
  q1DyadicScalarWordProgram q1ScalarRitzThresholdProgram q1SchurInverseWordProgram

private theorem cs_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem cs_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _



private theorem cs_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih

private theorem cs_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  boolean_dag_splice_value _ _ _ _ _
theorem q1_cos_scalar_threshold_value (n w q b d : ℕ) (x : Reg (q1CosScalarInputWidth n w)) :
    q1CosScalarThresholdResult n w q b d x=
      q1ScalarRitzThresholdResult n (q1CosScalarWidth w q) q b d (q1CosScalarIntermediateInput n w q x) := by
  funext j
  unfold q1CosScalarThresholdResult q1CosScalarThresholdProgram
  rw [cs_append_value]
  rfl

private theorem cs_prefix0 (n w q : ℕ) (x : Reg (q1CosScalarInputWidth n w))
    (j : Fin (3*(q1CosScalarWidth w q+1))) :
    booleanDAGValue (q1CosScalarPrefix0 n w q).graph x ((q1CosScalarPrefix0 n w q).output j)=
      q1DyadicScalarWordResult w q q q (q1CosScalarRawCos n w x 0) j := by
  unfold q1CosScalarPrefix0
  rw [cs_append_value]
  have hi : (fun t : Fin (w+1) => booleanDAGValue (.nil : BooleanDAG (q1CosScalarInputWidth n w) 0) x
      ⟨t.val,by have := t.isLt; dsimp only [q1CosScalarInputWidth]; omega⟩) = q1CosScalarRawCos n w x 0 := by
    funext t
    simp only [booleanDAGValue,q1CosScalarRawCos,Fin.val_zero,zero_mul,zero_add]
  rw [hi]
  rfl
private theorem cs_prefix1 (n w q : ℕ) (x : Reg (q1CosScalarInputWidth n w))
    (j : Fin (3*(q1CosScalarWidth w q+1))) :
    booleanDAGValue (q1CosScalarPrefix n w q).graph x ((q1CosScalarPrefix n w q).output j)=
      q1DyadicScalarWordResult w q q q (q1CosScalarRawCos n w x 1) j := by
  unfold q1CosScalarPrefix
  rw [cs_append_value]
  have hi : (fun t => booleanDAGValue (q1CosScalarPrefix0 n w q).graph x
      (⟨w+1+t.val,by have := t.isLt; dsimp only [q1CosScalarInputWidth]; omega⟩)) =
      q1CosScalarRawCos n w x 1 := by
    funext t
    change booleanDAGValue (q1CosScalarPrefix0 n w q).graph x
      (Fin.castLE (by omega) (⟨w+1+t.val,by have := t.isLt; dsimp only [q1CosScalarInputWidth]; omega⟩ : Fin (q1CosScalarInputWidth n w))) = _
    rw [cs_input]
    simp only [q1CosScalarRawCos,Fin.val_one,one_mul]
  rw [hi]
  rfl
private def csWord (n w q : ℕ) (x : Reg (q1CosScalarInputWidth n w)) (s : Fin 6) :
    Reg (q1CosScalarWidth w q+1) :=
  fun j => q1ScalarRitzRawInput n (q1CosScalarWidth w q) (q1CosScalarIntermediateInput n w q x)
    ⟨s.val*(q1CosScalarWidth w q+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩
private theorem cs_word (n w q : ℕ) (x : Reg (q1CosScalarInputWidth n w)) (s : Fin 6) :
    csWord n w q x s =
      q1DyadicScalarWord w q q q (q1CosScalarRawCos n w x ⟨s.val%2,Nat.mod_lt _ (by omega)⟩)
        ⟨s.val/2,by omega⟩ := by
  funext j
  have hs := s.isLt
  have hj := j.isLt
  have hmul : s.val*(q1CosScalarWidth w q+1)+j.val < 6*(q1CosScalarWidth w q+1) := by nlinarith
  have hd : (s.val*(q1CosScalarWidth w q+1)+j.val)/(q1CosScalarWidth w q+1)=s.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_div (by omega),Nat.div_eq_of_lt j.isLt,add_zero]
  have hm : (s.val*(q1CosScalarWidth w q+1)+j.val)%(q1CosScalarWidth w q+1)=j.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  simp only [csWord,q1ScalarRitzRawInput,q1CosScalarIntermediateInput,q1CosScalarSource,dif_pos hmul,hd,hm]
  unfold q1CosScalarSelect
  dsimp only
  by_cases he : s.val%2=0
  · rw [if_pos he]
    unfold q1CosScalarPrefix
    rw [cs_append_old,cs_prefix0]
    have hside : (⟨s.val%2,Nat.mod_lt s.val (by omega)⟩ : Fin 2)=0 := Fin.ext he
    simp only [hside,q1DyadicScalarWord]
    rfl
  · rw [if_neg he,cs_prefix1]
    have hside : (⟨s.val%2,Nat.mod_lt s.val (by omega)⟩ : Fin 2)=1 := by apply Fin.ext; dsimp only; omega
    simp only [hside,q1DyadicScalarWord]
    rfl
private theorem cs_frequency (n w q : ℕ) (x : Reg (q1CosScalarInputWidth n w)) :
    q1ScalarRitzRawFrequency n (q1CosScalarWidth w q) (q1CosScalarIntermediateInput n w q x)=
      q1CosScalarRawFrequency n w x := by
  funext j
  have hn : ¬6*(q1CosScalarWidth w q+1)+j.val < 6*(q1CosScalarWidth w q+1) := by omega
  simp only [q1ScalarRitzRawFrequency,q1CosScalarIntermediateInput,q1CosScalarSource,dif_neg hn,Nat.add_sub_cancel_left]
  change booleanDAGValue (q1CosScalarPrefix n w q).graph x
    (Fin.castLE (by omega) (⟨2*(w+1)+j.val,by have := j.isLt; dsimp only [q1CosScalarInputWidth]; omega⟩ : Fin (q1CosScalarInputWidth n w))) = _
  rw [cs_input]
  rfl
private theorem cs_entry (n w q : ℕ) (x : Reg (q1CosScalarInputWidth n w)) :
    q1ScalarRitzRawEntry n (q1CosScalarWidth w q) (q1CosScalarIntermediateInput n w q x)=
      q1CosScalarRawEntry n w x := by
  funext j
  have hn : ¬6*(q1CosScalarWidth w q+1)+2*n+j.val < 6*(q1CosScalarWidth w q+1) := by omega
  simp only [q1ScalarRitzRawEntry,q1CosScalarIntermediateInput,q1CosScalarSource,dif_neg hn]
  have he : 6*(q1CosScalarWidth w q+1)+2*n+j.val-6*(q1CosScalarWidth w q+1)=2*n+j.val := by omega
  simp only [he,←Nat.add_assoc]
  change booleanDAGValue (q1CosScalarPrefix n w q).graph x
    (Fin.castLE (by omega) (⟨2*(w+1)+2*n+j.val,by have := j.isLt; dsimp only [q1CosScalarInputWidth]; omega⟩ : Fin (q1CosScalarInputWidth n w))) = _
  rw [cs_input]
  rfl

theorem q1_cos_scalar_produced_values (n w q : ℕ) (x : Reg (q1CosScalarInputWidth n w)) :
    let U := q1CosScalarWidth w q
    let Y := q1CosScalarIntermediateInput n w q x
    let z := q1CosScalarInputValue n w x
    (∀ s : Fin 6, booleanSignedExprInputValue U (q1ScalarRitzRawInput n U Y) s=
      (![q1DyadicTNumerator (z 0) q q,q1DyadicTNumerator (z 1) q q,
        q1DyadicRNumerator (z 0) q q q,q1DyadicRNumerator (z 1) q q q,
        q1DyadicSNumerator (z 0) q q,q1DyadicSNumerator (z 1) q q] : Fin 6 → ℤ) s) ∧
      q1ScalarRitzRawFrequency n U Y=q1CosScalarRawFrequency n w x ∧
      q1ScalarRitzRawEntry n U Y=q1CosScalarRawEntry n w x := by
  dsimp only
  refine ⟨?_,cs_frequency n w q x,cs_entry n w q x⟩
  intro s
  change booleanWordSignedValue (q1CosScalarWidth w q) (fun j => csWord n w q x s j.castSucc)
    (csWord n w q x s (Fin.last (q1CosScalarWidth w q))) = _
  rw [cs_word]
  have h := q1_dyadic_scalar_word_value w q q q
    (q1CosScalarRawCos n w x ⟨s.val%2,Nat.mod_lt _ (by omega)⟩) ⟨s.val/2,by omega⟩
  change q1DyadicScalarWordValue w q q q _ _ = _
  rw [h]
  fin_cases s <;> rfl

theorem q1_cos_scalar_threshold_zero (n w q b d : ℕ) (x : Reg (q1CosScalarInputWidth n w)) :
    let p := q1CosScalarThresholdProgram n w q b d
    booleanDAGValue p.graph x p.zero=false := by
  unfold q1CosScalarThresholdProgram
  dsimp only
  rw [cs_append_zero]
  exact q1_scalar_ritz_threshold_zero n (q1CosScalarWidth w q) q b d (q1CosScalarIntermediateInput n w q x)

private theorem cs_nodes (n w q b d : ℕ) :
    (q1CosScalarThresholdProgram n w q b d).nodes ≤ q1CosScalarNodeBound n w q b d := by
  let s := w+3*q+1
  let U := q1CosScalarWidth w q
  let t := 32*s+q+d+1
  let v := U+q+d+1
  let V := b+d+260*t+6
  have hu : U ≤ 32*s := by
    have h := (q1_dyadic_scalar_word_resources w q q q).1
    have he : w+q+q+q+1=s := by dsimp only [s]; omega
    simpa only [U,q1CosScalarWidth,he] using h
  have hv : v ≤ t := by dsimp only [v,t]; omega
  have hp : (q1DyadicScalarWordProgram w q q q).nodes ≤ 4194304*s^3 := by
    have h := (q1_dyadic_scalar_word_resources w q q q).2.1
    have he : w+q+q+q+1=s := by dsimp only [s]; omega
    simpa only [he] using h
  have ht := (q1_scalar_ritz_threshold_resources n U q b d).1
  have hm : (q1ScalarRitzThresholdProgram n U q b d).nodes ≤
      144128*(32*t+1)^2+1+40*V^2+68*V+242*(65*t)^2+954*(65*t)+22*(32*t)^2+33*(32*t)+6*n+821 := by
    apply ht.trans
    change 144128*(32*v+1)^2+1+40*(b+d+260*v+6)^2+68*(b+d+260*v+6)+242*(65*v)^2+954*(65*v)+22*(32*v)^2+33*(32*v)+6*n+821 ≤ _
    dsimp only [V]
    gcongr
  unfold q1CosScalarThresholdProgram q1CosScalarPrefix q1CosScalarPrefix0 q1CosScalarNodeBound
  change 0+(q1DyadicScalarWordProgram w q q q).nodes+(q1DyadicScalarWordProgram w q q q).nodes+
    (q1ScalarRitzThresholdProgram n U q b d).nodes ≤ _
  change _ ≤ 2*4194304*s^3+144128*(32*t+1)^2+1+40*V^2+68*V+242*(65*t)^2+954*(65*t)+22*(32*t)^2+33*(32*t)+6*n+821
  omega

theorem q1_cos_scalar_threshold_resources (n w q b d : ℕ) :
    let C := q1CosScalarNodeBound n w q b d
    let p := q1CosScalarThresholdProgram n w q b d
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+b+6 ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧
      q1CosScalarInputWidth n w+p.nodes+(b+6) ≤ 2*(w+1)+2*n+4+C+b+6 := by
  have hn := cs_nodes n w q b d
  have h := boolean_dag_resources (q1CosScalarThresholdProgram n w q b d).graph (q1CosScalarThresholdProgram n w q b d).output
  refine ⟨hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,?_⟩
  dsimp only [q1CosScalarInputWidth]
  omega

theorem q1_cos_scalar_threshold_basis (n w q b d : ℕ) (x : Reg (q1CosScalarInputWidth n w)) (y : Reg (b+6)) :
    let M := q1CosScalarInputWidth n w
    let p := q1CosScalarThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) x (fun j => y j ^^ q1CosScalarThresholdResult n w q b d x j)) := boolean_dag_basis _ _ _ _

theorem q1_cos_scalar_threshold_coherent (n w q b d : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (q1CosScalarInputWidth n w) × Reg (b+6))) :
    let M := q1CosScalarInputWidth n w
    let p := q1CosScalarThresholdProgram n w q b d
    Run (1 : Matrix (Reg (M+p.nodes+(b+6))) (Reg (M+p.nodes+(b+6))) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed M p.nodes (b+6) ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes (b+6) xy.1 (fun j => xy.2 j ^^ q1CosScalarThresholdResult n w q b d xy.1 j)) := boolean_dag_coherent _ _ _

end QuantumAlgorithmResearch.RitzQuantumAccess
