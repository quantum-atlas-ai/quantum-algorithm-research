import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitude
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerAngle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSplice
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! External G120 strict-consumer draft.
All physical graph consumers use public endpoints. The private source closure below
is copied and reconstructed solely to connect the actual N=1 raw numerator to true
cos(0)=1; it contains no private-FQN reference and does not reduce a concrete DAG. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram q1NodalGreenPrefix0 q1NodalGreenCosPrefix
  q1NodalGreenZeroPrefix q1NodalGreenEntryPrefix q1MassAmplitudeNumeratorProgram
  q1MassAmplitudeRootProgram q1MassAmplitudeProgram q1MassAmplitudeNumeratorExpr
  booleanSignedExprWidth q1AngleCosineNumerator

private theorem check_q1_mass_amplitude_word :
∀ (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)),
  q1MassAmplitudeInteger N p x < 2^(q1MassAmplitudeRootBits p) ∧
  q1MassAmplitudeResult N p x =
    q1MassAmplitudeWord (q1MassAmplitudeRootBits p) (q1MassAmplitudeInteger N p x) :=
  q1_mass_amplitude_word

private theorem check_q1_mass_amplitude_signal_error :
∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2),
  (1/3 : ℝ) ≤ q1MassAmplitude N (j,l) e ∧
    q1MassAmplitude N (j,l) e ≤ 1 ∧
    0 ≤ q1ComparisonValue (q1MassAmplitudeThresholdBits p)
      (q1MassAmplitudeResult N p (q1NodalGreenInput N j l e)) ∧
    q1ComparisonValue (q1MassAmplitudeThresholdBits p)
      (q1MassAmplitudeResult N p (q1NodalGreenInput N j l e)) ≤ 1 ∧
    |q1ComparisonValue (q1MassAmplitudeThresholdBits p)
      (q1MassAmplitudeResult N p (q1NodalGreenInput N j l e)) -
      q1MassAmplitude N (j,l) e| ≤ 1/(2 : ℝ)^p :=
  q1_mass_amplitude_signal_error

private theorem check_q1_mass_amplitude_resources :
∀ (N p : ℕ),
  let P := q1MassAmplitudeProgram N p
  let C := q1MassAmplitudeNodeBound N p
  let m := q1MassAmplitudeThresholdBits p
  let gs := booleanDAGSteps P.graph P.output
  P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+m ∧
    QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
    q1NodalGreenInputWidth N.size+P.nodes+m ≤ q1NodalGreenInputWidth N.size+C+m :=
  q1_mass_amplitude_resources

private theorem cm_append {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value _ _ _ _ _
private theorem cm_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value _ _ _ _ _
private theorem cm_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_prefix _ _ _ _ _
private theorem cm_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
private theorem cm_input {m n : ℕ} (g : BooleanDAG m n) (x : Reg m) (j : Fin m) :
    booleanDAGValue g x (Fin.castLE (by omega) j)=x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x
      (Fin.castLE (by omega) (Fin.castLE (by omega) j : Fin (m+n))) = _
    rw [cm_snoc_old,ih]

private theorem cm_kernel (w : ℕ) (x : Reg (2*w)) :
    booleanDAGValue (q1CosWordNonzeroKernel w).graph x (q1CosWordNonzeroKernel w).zero=false ∧
      booleanDAGValue (q1CosWordNonzeroKernel w).graph x ((q1CosWordNonzeroKernel w).output 0)=
        decide (0<booleanWordLSBValue w (booleanWordAdderRight w x)) := by
  have h := boolean_word_div_prefix w 0 (by omega) x
  exact ⟨h.1,h.2.1⟩


private theorem cm_prefix_old (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (j : Fin (q1NodalGreenInputWidth n+(q1NodalGreenCosPrefix N n q).nodes)) :
    booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
      (Fin.castLE (by
        unfold q1NodalGreenEntryPrefix q1NodalGreenZeroPrefix
        change _ ≤ q1NodalGreenInputWidth n+((q1NodalGreenCosPrefix N n q).nodes+_+2)
        omega) j) =
      booleanDAGValue (q1NodalGreenCosPrefix N n q).graph x j := by
  let u := q1NodalGreenZeroPrefix N n q
  unfold q1NodalGreenEntryPrefix
  dsimp only
  let j' : Fin (q1NodalGreenInputWidth n+u.nodes) := Fin.castLE (by
    unfold u q1NodalGreenZeroPrefix
    change _ ≤ q1NodalGreenInputWidth n+((q1NodalGreenCosPrefix N n q).nodes+_)
    omega) j
  change booleanDAGValue ((u.graph.snoc (.neg (u.output 0))).snoc (.constant true)) x
    j'.castSucc.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
  dsimp only [j',u]
  unfold q1NodalGreenZeroPrefix
  exact cm_old _ _ _ _ _

private theorem cm_prefix_zero (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
      (q1NodalGreenEntryPrefix N n q).zero=false := by
  unfold q1NodalGreenEntryPrefix
  dsimp only
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
  unfold q1NodalGreenZeroPrefix
  rw [cm_append_zero]
  exact (cm_kernel _ _).1

private def cmSource (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) : Reg (6*(q+2)) :=
  fun j => booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
    (q1NodalGreenEntryExprSource N n q j)

private theorem cm_slot (i q : ℕ) (k : Fin (q+2)) :
    (i*(q+2)+k.val)/(q+2)=i ∧ (i*(q+2)+k.val)%(q+2)=k.val := by
  constructor
  · rw [Nat.mul_comm i (q+2),Nat.mul_add_div (by omega : 0<q+2),Nat.div_eq_of_lt k.isLt,add_zero]
  · rw [Nat.mul_comm i (q+2),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt]

private theorem cm_source_cos (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 2) (k : Fin (q+2)) :
    cmSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩ =
      q1CosWordResult N n q (q1NodalGreenFrequency n x i) k := by
  fin_cases i
  · simp only [cmSource,q1NodalGreenEntryExprSource,(cm_slot 0 q k).1,
      (cm_slot 0 q k).2,ite_true]
    have ho := cm_prefix_old N n q x (Fin.castLE (by
      unfold q1NodalGreenCosPrefix
      change q1NodalGreenInputWidth n+(q1NodalGreenPrefix0 N n q).nodes  ≤
        q1NodalGreenInputWidth n+((q1NodalGreenPrefix0 N n q).nodes+(q1CosWordProgram N n q).nodes)
      omega) ((q1NodalGreenPrefix0 N n q).output k))
    have hh : (⟨k.val,by omega⟩ : Fin (q+2))=k := Fin.ext rfl
    simp only [hh]
    change booleanDAGValue _ x (Fin.castLE (by
      unfold q1NodalGreenEntryPrefix q1NodalGreenZeroPrefix
      change _ ≤ q1NodalGreenInputWidth n+((q1NodalGreenCosPrefix N n q).nodes+_+2)
      have h := Nat.le_add_right (q1NodalGreenCosPrefix N n q).nodes
        ((q1CosWordNonzeroKernel (q1NodalGreenInputWidth n)).nodes+2)
      have hFC : (q1NodalGreenPrefix0 N n q).nodes ≤ (q1NodalGreenCosPrefix N n q).nodes := by
        unfold q1NodalGreenCosPrefix
        change _ ≤ _+(q1CosWordProgram N n q).nodes
        omega
      omega) ((q1NodalGreenPrefix0 N n q).output k)) = _
    calc
      _ = _ := ho
      _ = _ := by
        unfold q1NodalGreenCosPrefix
        rw [cm_old]
        unfold q1NodalGreenPrefix0
        rw [cm_append]
        unfold q1CosWordResult
        congr 2
        funext t
        simp only [booleanDAGValue]
        unfold q1NodalGreenFrequency
        congr 1
        apply Fin.ext
        simp
  · simp only [cmSource,q1NodalGreenEntryExprSource,(cm_slot 1 q k).1,
      (cm_slot 1 q k).2,show (1:ℕ)≠0 by decide,ite_false,ite_true]
    rw [cm_prefix_old]
    unfold q1NodalGreenCosPrefix
    rw [cm_append]
    congr 2
    funext j
    change booleanDAGValue _ x (Fin.castLE (by omega)
      (⟨n+j.val,by have := j.isLt; dsimp [q1NodalGreenInputWidth]; omega⟩ : Fin (q1NodalGreenInputWidth n))) = _
    rw [cm_input]
    unfold q1NodalGreenFrequency
    congr 1
    apply Fin.ext
    simp

private theorem cm_source_cos_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 2) :
    booleanSignedExprInputValue (q+1) (cmSource N n q x) ⟨i.val,by have:=i.isLt; omega⟩ =
      q1CosWordExpected N n q (q1NodalGreenFrequency n x i) := by
  change q1DyadicScalarInputValue (q+1)
    (fun k : Fin (q+2) => cmSource N n q x
      ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) = _
  rw [funext (cm_source_cos N n q x i)]
  exact q1_cos_word_value N n q _

private theorem cm_small_decode (q : ℕ) (b : Bool) :
    q1DyadicScalarInputValue (q+1) (fun k : Fin (q+2) => if k.val=0 then b else false) =
      if b then 1 else 0 := by
  have hm : booleanWordLSBValue (q+1) (fun k => if k.val=0 then b else false) =
      if b then 1 else 0 := by
    rw [boolean_word_lsb_value]
    rw [Finset.sum_eq_single (0 : Fin (q+1))]
    · simp
    · intro k _ hk
      have hv : k.val ≠ 0 := by
        intro h
        exact hk (Fin.ext h)
      simp [hv]
    · simp
  change (if (if q+1=0 then b else false) then
    -(booleanWordLSBValue (q+1) (fun k => if k.val=0 then b else false) : ℤ) else
    (booleanWordLSBValue (q+1) (fun k => if k.val=0 then b else false) : ℤ)) = _
  rw [ite_eq_right (by omega : q+1≠0)]
  change (booleanWordLSBValue (q+1) (fun k => if k.val=0 then b else false) : ℤ) = _
  cases b <;> simpa using congrArg (fun a : ℕ => (a:ℤ)) hm


private theorem cm_source_small (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 6) (hi : 2 ≤ i.val) (hi' : i.val ≤ 4) (k : Fin (q+2)) :
    cmSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩ =
      if k.val=0 then
        (if h : i.val<4 then x ⟨2*n+(i.val-2),by dsimp [q1NodalGreenInputWidth]; omega⟩
        else booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
          ((q1NodalGreenEntryPrefix N n q).output 0)) else false := by
  have h0 : i.val≠0 := by omega
  have h1 : i.val≠1 := by omega
  simp only [cmSource,q1NodalGreenEntryExprSource,(cm_slot i.val q k).1,
    (cm_slot i.val q k).2,ite_eq_right h0,ite_eq_right h1]
  by_cases h : i.val<4
  · simp only [dite_eq_left h]
    by_cases hk : k.val=0
    · simp only [ite_eq_left hk]
      change booleanDAGValue _ x (Fin.castLE (by omega)
        (⟨2*n+(i.val-2),by dsimp [q1NodalGreenInputWidth]; omega⟩ : Fin (q1NodalGreenInputWidth n))) = _
      rw [cm_input]
    · simp only [ite_eq_right hk]
      exact cm_prefix_zero N n q x
  · have h4 : i.val=4 := by omega
    simp only [dite_eq_right h,ite_eq_left h4]
    by_cases hk : k.val=0
    · simp only [ite_eq_left hk]
    · simp only [ite_eq_right hk]
      exact cm_prefix_zero N n q x

private theorem cm_source_small_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 6) (hi : 2 ≤ i.val) (hi' : i.val ≤ 4) :
    booleanSignedExprInputValue (q+1) (cmSource N n q x) i =
      if (if h : i.val<4 then x ⟨2*n+(i.val-2),by dsimp [q1NodalGreenInputWidth]; omega⟩
        else booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
          ((q1NodalGreenEntryPrefix N n q).output 0)) then 1 else 0 := by
  change q1DyadicScalarInputValue (q+1) (fun k : Fin (q+2) =>
    cmSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) = _
  rw [funext (cm_source_small N n q x i hi hi')]
  exact cm_small_decode q _


private theorem cm_valid_frequency (N : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) (i : Fin 2) :
    q1NodalGreenFrequency N.size (q1NodalGreenInput N j l e) i =
      (![booleanWordEncode N.size j.val,booleanWordEncode N.size l.val] : Fin 2 → Reg N.size) i := by
  fin_cases i
  · change q1NodalGreenFrequency N.size (q1NodalGreenInput N j l e) 0=booleanWordEncode N.size j.val
    funext t
    simp only [q1NodalGreenFrequency,Fin.val_zero,zero_mul,zero_add,q1NodalGreenInput,dite_eq_left t.isLt]
  · change q1NodalGreenFrequency N.size (q1NodalGreenInput N j l e) 1=booleanWordEncode N.size l.val
    funext t
    have h0 : N.size+t.val<2*N.size := by have := t.isLt; omega
    have h1 : ¬N.size+t.val<N.size := by omega
    simp only [q1NodalGreenFrequency,Fin.val_one,one_mul,q1NodalGreenInput,dite_eq_left h0,dite_eq_right h1,
      Nat.add_sub_cancel_left]

private theorem cm_valid_alias (N : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) (i : Fin 2) :
    q1NodalGreenAlias N.size (q1NodalGreenInput N j l e) i =
      decide ((![e.1,e.2] : Fin 2 → Fin 2) i=1) := by
  fin_cases i
  · change q1NodalGreenAlias N.size (q1NodalGreenInput N j l e) 0=decide (e.1=1)
    have h0 : ¬2*N.size<N.size := by omega
    simp only [q1NodalGreenAlias,Fin.val_zero,add_zero,q1NodalGreenInput,dite_eq_right h0,
      dite_eq_right (show ¬2*N.size<2*N.size by omega),ite_true]
  · change q1NodalGreenAlias N.size (q1NodalGreenInput N j l e) 1=decide (e.2=1)
    have h0 : ¬2*N.size+1<N.size := by omega
    have h1 : ¬2*N.size+1<2*N.size := by omega
    have h2 : ¬2*N.size+1=2*N.size := by omega
    simp only [q1NodalGreenAlias,Fin.val_one,q1NodalGreenInput,dite_eq_right h0,dite_eq_right h1,
      ite_eq_right h2]

private theorem cm_cos_label (N : ℕ) [NeZero N] (k : Fin N) (q : ℕ) :
    q1CosWordExpected N N.size q (booleanWordEncode N.size k.val)=q1AngleCosineNumerator N k q q q := by
  rw [←q1_cos_word_value,q1_cos_word_label]

private theorem cm_word_mean (k K : ℕ) (hK : K<2^k) :
    q1ComparisonValue (k+1) (q1MassAmplitudeWord k K)=(K:ℝ)/(2:ℝ)^k := by
  have hl (j : Fin k) : q1MassAmplitudeWord k K (Fin.rev j.castSucc)=booleanWordEncode k K j := by
    have h0 : (Fin.rev j.castSucc).val≠0 := by
      simp only [Fin.val_rev,Fin.val_castSucc]
      have := j.isLt
      omega
    simp only [q1MassAmplitudeWord,dite_eq_right h0]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev,Fin.val_castSucc]
    have := j.isLt
    omega
  have ht : q1MassAmplitudeWord k K (Fin.rev (Fin.last k))=true := by
    simp [q1MassAmplitudeWord]
  have hv : (bitVecEquiv (k+1) (q1MassAmplitudeWord k K)).val=2^k+K := by
    have he : booleanWordLSBValue (k+1) (fun j => q1MassAmplitudeWord k K (Fin.rev j))=
        (bitVecEquiv (k+1) (q1MassAmplitudeWord k K)).val := by
      unfold booleanWordLSBValue
      congr 2
      funext j
      simp only [Fin.rev_rev]
    rw [←he,boolean_word_lsb_value,Fin.sum_univ_castSucc]
    simp only [hl,ht,ite_true,Fin.val_castSucc,Fin.val_last,one_mul]
    rw [←boolean_word_lsb_value,boolean_word_encode_exact _ _ (Nat.size_le.mpr hK)]
    omega
  unfold q1ComparisonValue
  rw [hv]
  push_cast
  rw [pow_succ]
  field_simp
  ring

private theorem cm_valid_numerator (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) :
    let q := q1MassAmplitudePrecision p
    let C1 := q1AngleCosineNumerator N j q q q
    let C2 := q1AngleCosineNumerator N l q q q
    q1MassAmplitudeRawNumerator N p (q1NodalGreenInput N j l e)=
      ((2:ℤ)^(q+1)+(1-2*(if e.1=1 then 1 else 0:ℤ))*C1)*
      ((2:ℤ)^(q+1)+(1-2*(if e.2=1 then 1 else 0:ℤ))*C2) := by
  dsimp only
  let q := q1MassAmplitudePrecision p
  let x := q1NodalGreenInput N j l e
  have h0 := cm_source_cos_value N N.size q x 0
  have h1 := cm_source_cos_value N N.size q x 1
  rw [cm_valid_frequency] at h0 h1
  change booleanSignedExprInputValue (q+1) (cmSource N N.size q x) 0=
    q1CosWordExpected N N.size q (booleanWordEncode N.size j.val) at h0
  change booleanSignedExprInputValue (q+1) (cmSource N N.size q x) 1=
    q1CosWordExpected N N.size q (booleanWordEncode N.size l.val) at h1
  rw [cm_cos_label] at h0 h1
  have h2 := cm_source_small_value N N.size q x 2 (by decide) (by decide)
  have h3 := cm_source_small_value N N.size q x 3 (by decide) (by decide)
  change booleanSignedExprInputValue (q+1) (cmSource N N.size q x) 2=
    (if q1NodalGreenAlias N.size x 0 then 1 else 0) at h2
  change booleanSignedExprInputValue (q+1) (cmSource N N.size q x) 3=
    (if q1NodalGreenAlias N.size x 1 then 1 else 0) at h3
  rw [cm_valid_alias] at h2 h3
  simp only [decide_eq_true_eq] at h2 h3
  change booleanSignedExprInputValue (q+1) (cmSource N N.size q x) 2=
    (if e.1=1 then 1 else 0) at h2
  change booleanSignedExprInputValue (q+1) (cmSource N N.size q x) 3=
    (if e.2=1 then 1 else 0) at h3
  change booleanSignedExprEval (booleanSignedExprInputValue (q+1) (cmSource N N.size q x))
    (q1MassAmplitudeNumeratorExpr q)=_
  simp only [q1MassAmplitudeNumeratorExpr,q1NodalGreenExprX,q1NodalGreenExprY,
    q1NodalGreenExprSign,q1NodalGreenExprSub,booleanSignedExprEval,h0,h1,h2,h3]
  norm_num only [pow_zero,pow_one]
  ring


private theorem cm_saturated_root (D k : ℕ) : booleanRootApprox D D k=2^k-1 := by
  induction k with
  | zero => simp [booleanRootApprox]
  | succ k ih =>
    have hp : 0<(2:ℕ)^k := Nat.two_pow_pos k
    have hc : 2*(2^k-1)+1 ≤ 2^(k+1) := by rw [pow_succ]; omega
    have hs := Nat.pow_le_pow_left hc 2
    have hm := Nat.mul_le_mul_right D hs
    have hh : (2*(2^k-1)+1)^2*D ≤ D*2^(2*(k+1)) := by
      calc
        _ ≤ (2^(k+1))^2*D := hm
        _ = _ := by rw [←pow_mul,show (k+1)*2=2*(k+1) by omega]; ring
    rw [booleanRootApprox,ih,ite_eq_left hh,pow_succ]
    omega

private theorem cm_zero_raw (p : ℕ) :
    q1MassAmplitudeRawNumerator 1 p (q1NodalGreenInput 1 0 0 (0,0))=
      9*(2:ℤ)^(2*q1MassAmplitudePrecision p) := by
  rw [cm_valid_numerator,q1_angle_cosine_zero]
  norm_num
  rw [pow_succ,show 2*q1MassAmplitudePrecision p=q1MassAmplitudePrecision p*2 by omega,pow_mul]
  ring

private theorem cm_zero_integer (p : ℕ) :
    q1MassAmplitudeInteger 1 p (q1NodalGreenInput 1 0 0 (0,0))=
      2^(q1MassAmplitudeRootBits p)-1 := by
  have hn : (q1MassAmplitudeRawNumerator 1 p (q1NodalGreenInput 1 0 0 (0,0))).natAbs=
      9*2^(2*q1MassAmplitudePrecision p) := by
    norm_num [cm_zero_raw,Int.natAbs_mul]
  unfold q1MassAmplitudeInteger
  rw [hn]
  exact cm_saturated_root _ _

private theorem cm_zero_word (p : ℕ) :
    q1MassAmplitudeResult 1 p (q1NodalGreenInput 1 0 0 (0,0))=
      q1MassAmplitudeWord (q1MassAmplitudeRootBits p) (2^(q1MassAmplitudeRootBits p)-1) := by
  have h := (q1_mass_amplitude_word 1 p (q1NodalGreenInput 1 0 0 (0,0))).2
  rwa [cm_zero_integer] at h

private theorem cm_zero_mean (p : ℕ) :
    q1ComparisonValue (q1MassAmplitudeThresholdBits p)
      (q1MassAmplitudeResult 1 p (q1NodalGreenInput 1 0 0 (0,0)))=
        1-1/(2:ℝ)^(p+3) := by
  rw [cm_zero_word]
  let k := q1MassAmplitudeRootBits p
  have hp : 0<(2:ℕ)^k := Nat.two_pow_pos k
  change q1ComparisonValue (k+1) (q1MassAmplitudeWord k (2^k-1))=1-1/(2:ℝ)^k
  rw [cm_word_mean k (2^k-1) (by omega)]
  have hc : ((2^k-1:ℕ):ℝ)=(2:ℝ)^k-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^k)]
    push_cast
    rfl
  rw [hc]
  field_simp

example : q1MassAmplitudeResult 1 0 (q1NodalGreenInput 1 0 0 (0,0))=
    q1MassAmplitudeWord 3 7 := cm_zero_word 0
example : q1MassAmplitudeResult 1 8 (q1NodalGreenInput 1 0 0 (0,0))=
    q1MassAmplitudeWord 11 2047 := cm_zero_word 8
example : q1MassAmplitudeResult 1 12 (q1NodalGreenInput 1 0 0 (0,0))=
    q1MassAmplitudeWord 15 32767 := cm_zero_word 12
example : q1ComparisonValue 4 (q1MassAmplitudeResult 1 0 (q1NodalGreenInput 1 0 0 (0,0)))=
    (7/8:ℝ) := by
  have h := cm_zero_mean 0
  norm_num at h
  exact h
example : q1ComparisonValue 12 (q1MassAmplitudeResult 1 8 (q1NodalGreenInput 1 0 0 (0,0)))=
    1-1/(2:ℝ)^11 := cm_zero_mean 8
example : q1ComparisonValue 16 (q1MassAmplitudeResult 1 12 (q1NodalGreenInput 1 0 0 (0,0)))=
    1-1/(2:ℝ)^15 := cm_zero_mean 12

private theorem cm_amp_one_00 : q1MassAmplitude 1 (0,0) (0,0)=1 := by
  norm_num [q1MassAmplitude,q1NodalSignedCos,q1AliasCos]
private theorem cm_amp_one_11 : q1MassAmplitude 1 (0,0) (1,1)=(1/3:ℝ) := by
  norm_num [q1MassAmplitude,q1NodalSignedCos,q1AliasCos]
private theorem cm_amp_one_01 : q1MassAmplitude 1 (0,0) (0,1)=Real.sqrt 3/3 := by
  norm_num [q1MassAmplitude,q1NodalSignedCos,q1AliasCos]

private theorem cm_cos_three_1 : q1AliasCos 3 (1:Fin 3)=(1/2:ℝ) := by
  norm_num [q1AliasCos,Real.cos_pi_div_three]
private theorem cm_cos_three_2 : q1AliasCos 3 (2:Fin 3)=(-1/2:ℝ) := by
  change Real.cos (Real.pi*2/3)=(-1/2:ℝ)
  rw [show Real.pi*2/3=2*(Real.pi/3) by ring,Real.cos_two_mul,Real.cos_pi_div_three]
  norm_num
private theorem cm_amp_three_00 : q1MassAmplitude 3 (1,2) (0,0)=Real.sqrt 15/6 := by
  calc
    _ = Real.sqrt (15/4:ℝ)/3 := by
      norm_num [q1MassAmplitude,q1NodalSignedCos,cm_cos_three_1,cm_cos_three_2]
    _ = _ := by
      rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 15) 4]
      norm_num [div_div]
private theorem cm_amp_three_01 : q1MassAmplitude 3 (1,2) (0,1)=(5/6:ℝ) := by
  norm_num [q1MassAmplitude,q1NodalSignedCos,cm_cos_three_1,cm_cos_three_2]
private theorem cm_amp_three_10 : q1MassAmplitude 3 (1,2) (1,0)=(1/2:ℝ) := by
  norm_num [q1MassAmplitude,q1NodalSignedCos,cm_cos_three_1,cm_cos_three_2]

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 0)
    (q1MassAmplitudeResult 1 0 (q1NodalGreenInput 1 0 0 (1,1)))-((1/3:ℝ))| ≤ 1/(2:ℝ)^0 := by
  simpa only [cm_amp_one_11] using (q1_mass_amplitude_signal_error 1 0 0 0 (1,1)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 0)
    (q1MassAmplitudeResult 1 0 (q1NodalGreenInput 1 0 0 (0,1)))-(Real.sqrt 3/3)| ≤ 1/(2:ℝ)^0 := by
  simpa only [cm_amp_one_01] using (q1_mass_amplitude_signal_error 1 0 0 0 (0,1)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 0)
    (q1MassAmplitudeResult 3 0 (q1NodalGreenInput 3 1 2 (0,0)))-(Real.sqrt 15/6)| ≤ 1/(2:ℝ)^0 := by
  simpa only [cm_amp_three_00] using (q1_mass_amplitude_signal_error 3 0 1 2 (0,0)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 0)
    (q1MassAmplitudeResult 3 0 (q1NodalGreenInput 3 1 2 (0,1)))-((5/6:ℝ))| ≤ 1/(2:ℝ)^0 := by
  simpa only [cm_amp_three_01] using (q1_mass_amplitude_signal_error 3 0 1 2 (0,1)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 0)
    (q1MassAmplitudeResult 3 0 (q1NodalGreenInput 3 1 2 (1,0)))-((1/2:ℝ))| ≤ 1/(2:ℝ)^0 := by
  simpa only [cm_amp_three_10] using (q1_mass_amplitude_signal_error 3 0 1 2 (1,0)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 8)
    (q1MassAmplitudeResult 1 8 (q1NodalGreenInput 1 0 0 (1,1)))-((1/3:ℝ))| ≤ 1/(2:ℝ)^8 := by
  simpa only [cm_amp_one_11] using (q1_mass_amplitude_signal_error 1 8 0 0 (1,1)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 8)
    (q1MassAmplitudeResult 1 8 (q1NodalGreenInput 1 0 0 (0,1)))-(Real.sqrt 3/3)| ≤ 1/(2:ℝ)^8 := by
  simpa only [cm_amp_one_01] using (q1_mass_amplitude_signal_error 1 8 0 0 (0,1)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 8)
    (q1MassAmplitudeResult 3 8 (q1NodalGreenInput 3 1 2 (0,0)))-(Real.sqrt 15/6)| ≤ 1/(2:ℝ)^8 := by
  simpa only [cm_amp_three_00] using (q1_mass_amplitude_signal_error 3 8 1 2 (0,0)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 8)
    (q1MassAmplitudeResult 3 8 (q1NodalGreenInput 3 1 2 (0,1)))-((5/6:ℝ))| ≤ 1/(2:ℝ)^8 := by
  simpa only [cm_amp_three_01] using (q1_mass_amplitude_signal_error 3 8 1 2 (0,1)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 8)
    (q1MassAmplitudeResult 3 8 (q1NodalGreenInput 3 1 2 (1,0)))-((1/2:ℝ))| ≤ 1/(2:ℝ)^8 := by
  simpa only [cm_amp_three_10] using (q1_mass_amplitude_signal_error 3 8 1 2 (1,0)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 12)
    (q1MassAmplitudeResult 1 12 (q1NodalGreenInput 1 0 0 (1,1)))-((1/3:ℝ))| ≤ 1/(2:ℝ)^12 := by
  simpa only [cm_amp_one_11] using (q1_mass_amplitude_signal_error 1 12 0 0 (1,1)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 12)
    (q1MassAmplitudeResult 1 12 (q1NodalGreenInput 1 0 0 (0,1)))-(Real.sqrt 3/3)| ≤ 1/(2:ℝ)^12 := by
  simpa only [cm_amp_one_01] using (q1_mass_amplitude_signal_error 1 12 0 0 (0,1)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 12)
    (q1MassAmplitudeResult 3 12 (q1NodalGreenInput 3 1 2 (0,0)))-(Real.sqrt 15/6)| ≤ 1/(2:ℝ)^12 := by
  simpa only [cm_amp_three_00] using (q1_mass_amplitude_signal_error 3 12 1 2 (0,0)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 12)
    (q1MassAmplitudeResult 3 12 (q1NodalGreenInput 3 1 2 (0,1)))-((5/6:ℝ))| ≤ 1/(2:ℝ)^12 := by
  simpa only [cm_amp_three_01] using (q1_mass_amplitude_signal_error 3 12 1 2 (0,1)).2.2.2.2

example : |q1ComparisonValue (q1MassAmplitudeThresholdBits 12)
    (q1MassAmplitudeResult 3 12 (q1NodalGreenInput 3 1 2 (1,0)))-((1/2:ℝ))| ≤ 1/(2:ℝ)^12 := by
  simpa only [cm_amp_three_10] using (q1_mass_amplitude_signal_error 3 12 1 2 (1,0)).2.2.2.2

-- Total raw consumers include N=0, genuinely off-grid words, and a mesh whose
-- retained N² literal cannot fit the small p=0 numerator input width.
example (p : ℕ) (x : Reg (q1NodalGreenInputWidth (0:ℕ).size)) :
    q1MassAmplitudeInteger 0 p x<2^(q1MassAmplitudeRootBits p) ∧
    q1MassAmplitudeResult 0 p x=q1MassAmplitudeWord (q1MassAmplitudeRootBits p)
      (q1MassAmplitudeInteger 0 p x) := q1_mass_amplitude_word 0 p x
example : q1MassAmplitudeResult 2 0 (fun _ => true)=q1MassAmplitudeWord 3
    (q1MassAmplitudeInteger 2 0 (fun _ => true)) :=
  (q1_mass_amplitude_word 2 0 (fun _ => true)).2
example : q1MassAmplitudeResult 1024 0 (fun _ => false)=q1MassAmplitudeWord 3
    (q1MassAmplitudeInteger 1024 0 (fun _ => false)) :=
  (q1_mass_amplitude_word 1024 0 (fun _ => false)).2
example : ¬2*Nat.size 1024 ≤ q1MassAmplitudePrecision 0 := by decide

example : (q1MassAmplitudeProgram 0 0).nodes ≤ q1MassAmplitudeNodeBound 0 0 ∧
    reflectionLegal (booleanDAGSteps (q1MassAmplitudeProgram 0 0).graph
      (q1MassAmplitudeProgram 0 0).output) ∧
    GateCount (reflectionCompile (booleanDAGSteps (q1MassAmplitudeProgram 0 0).graph
      (q1MassAmplitudeProgram 0 0).output))=
      (booleanDAGSteps (q1MassAmplitudeProgram 0 0).graph
        (q1MassAmplitudeProgram 0 0).output).length := by
  have h := q1_mass_amplitude_resources 0 0
  exact ⟨h.1,h.2.1,h.2.2.2.2.1⟩

example : (q1MassAmplitudeProgram 1 0).nodes ≤ q1MassAmplitudeNodeBound 1 0 ∧
    reflectionLegal (booleanDAGSteps (q1MassAmplitudeProgram 1 0).graph
      (q1MassAmplitudeProgram 1 0).output) ∧
    GateCount (reflectionCompile (booleanDAGSteps (q1MassAmplitudeProgram 1 0).graph
      (q1MassAmplitudeProgram 1 0).output))=
      (booleanDAGSteps (q1MassAmplitudeProgram 1 0).graph
        (q1MassAmplitudeProgram 1 0).output).length := by
  have h := q1_mass_amplitude_resources 1 0
  exact ⟨h.1,h.2.1,h.2.2.2.2.1⟩

example : (q1MassAmplitudeProgram 3 0).nodes ≤ q1MassAmplitudeNodeBound 3 0 ∧
    reflectionLegal (booleanDAGSteps (q1MassAmplitudeProgram 3 0).graph
      (q1MassAmplitudeProgram 3 0).output) ∧
    GateCount (reflectionCompile (booleanDAGSteps (q1MassAmplitudeProgram 3 0).graph
      (q1MassAmplitudeProgram 3 0).output))=
      (booleanDAGSteps (q1MassAmplitudeProgram 3 0).graph
        (q1MassAmplitudeProgram 3 0).output).length := by
  have h := q1_mass_amplitude_resources 3 0
  exact ⟨h.1,h.2.1,h.2.2.2.2.1⟩

example : (q1MassAmplitudeProgram 3 8).nodes ≤ q1MassAmplitudeNodeBound 3 8 ∧
    reflectionLegal (booleanDAGSteps (q1MassAmplitudeProgram 3 8).graph
      (q1MassAmplitudeProgram 3 8).output) ∧
    GateCount (reflectionCompile (booleanDAGSteps (q1MassAmplitudeProgram 3 8).graph
      (q1MassAmplitudeProgram 3 8).output))=
      (booleanDAGSteps (q1MassAmplitudeProgram 3 8).graph
        (q1MassAmplitudeProgram 3 8).output).length := by
  have h := q1_mass_amplitude_resources 3 8
  exact ⟨h.1,h.2.1,h.2.2.2.2.1⟩

example : (q1MassAmplitudeProgram 3 12).nodes ≤ q1MassAmplitudeNodeBound 3 12 ∧
    reflectionLegal (booleanDAGSteps (q1MassAmplitudeProgram 3 12).graph
      (q1MassAmplitudeProgram 3 12).output) ∧
    GateCount (reflectionCompile (booleanDAGSteps (q1MassAmplitudeProgram 3 12).graph
      (q1MassAmplitudeProgram 3 12).output))=
      (booleanDAGSteps (q1MassAmplitudeProgram 3 12).graph
        (q1MassAmplitudeProgram 3 12).output).length := by
  have h := q1_mass_amplitude_resources 3 12
  exact ⟨h.1,h.2.1,h.2.2.2.2.1⟩

example : (q1MassAmplitudeProgram 1024 0).nodes ≤ q1MassAmplitudeNodeBound 1024 0 ∧
    reflectionLegal (booleanDAGSteps (q1MassAmplitudeProgram 1024 0).graph
      (q1MassAmplitudeProgram 1024 0).output) ∧
    GateCount (reflectionCompile (booleanDAGSteps (q1MassAmplitudeProgram 1024 0).graph
      (q1MassAmplitudeProgram 1024 0).output))=
      (booleanDAGSteps (q1MassAmplitudeProgram 1024 0).graph
        (q1MassAmplitudeProgram 1024 0).output).length := by
  have h := q1_mass_amplitude_resources 1024 0
  exact ⟨h.1,h.2.1,h.2.2.2.2.1⟩

#print axioms q1_mass_amplitude_word
#print axioms q1_mass_amplitude_signal_error
#print axioms q1_mass_amplitude_resources

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
