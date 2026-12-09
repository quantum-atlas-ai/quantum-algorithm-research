import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRoot
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenEntry
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRoot
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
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
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! The actual positive mass-amplitude graph: raw semantics, accuracy and paid resources. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram q1NodalGreenPrefix0 q1NodalGreenCosPrefix
  q1NodalGreenZeroPrefix q1NodalGreenEntryPrefix q1MassAmplitudeNumeratorProgram
  q1MassAmplitudeRootProgram q1MassAmplitudeProgram
  q1MassAmplitudeNumeratorExpr booleanSignedExprWidth q1AngleCosineNumerator

private theorem ma_append {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value _ _ _ _ _
private theorem ma_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value _ _ _ _ _
private theorem ma_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_prefix _ _ _ _ _
private theorem ma_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
private theorem ma_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)
private theorem ma_input {m n : ℕ} (g : BooleanDAG m n) (x : Reg m) (j : Fin m) :
    booleanDAGValue g x (Fin.castLE (by omega) j)=x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x
      (Fin.castLE (by omega) (Fin.castLE (by omega) j : Fin (m+n))) = _
    rw [ma_snoc_old,ih]

private theorem ma_kernel (w : ℕ) (x : Reg (2*w)) :
    booleanDAGValue (q1CosWordNonzeroKernel w).graph x (q1CosWordNonzeroKernel w).zero=false ∧
      booleanDAGValue (q1CosWordNonzeroKernel w).graph x ((q1CosWordNonzeroKernel w).output 0)=
        decide (0<booleanWordLSBValue w (booleanWordAdderRight w x)) := by
  have h := boolean_word_div_prefix w 0 (by omega) x
  exact ⟨h.1,h.2.1⟩


private theorem ma_prefix_size (N n q : ℕ) :
    (q1NodalGreenEntryPrefix N n q).nodes ≤ 2*q1CosWordNodeBound N n q+6*n+9 := by
  have h := (q1_cos_word_resources N n q).2.2.1
  have he : (q1NodalGreenCosPrefix N n q).nodes =
      (q1CosWordProgram N n q).nodes+(q1CosWordProgram N n q).nodes := by
    unfold q1NodalGreenCosPrefix
    dsimp only [booleanDAGAppendWord]
    unfold q1NodalGreenPrefix0
    dsimp only [booleanDAGAppendWord]
    omega
  unfold q1NodalGreenEntryPrefix q1NodalGreenZeroPrefix
  change (q1NodalGreenCosPrefix N n q).nodes+(3*(2*n+2)+1)+2 ≤ _
  rw [he]
  omega

private theorem ma_prefix_old (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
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
  exact ma_old _ _ _ _ _

private theorem ma_prefix_zero (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
      (q1NodalGreenEntryPrefix N n q).zero=false := by
  unfold q1NodalGreenEntryPrefix
  dsimp only
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
  unfold q1NodalGreenZeroPrefix
  rw [ma_append_zero]
  exact (ma_kernel _ _).1

private theorem ma_prefix_one (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
      (q1NodalGreenEntryOne N n q)=true := by
  let u := q1NodalGreenZeroPrefix N n q
  unfold q1NodalGreenEntryOne
  unfold q1NodalGreenEntryPrefix
  dsimp only
  change booleanDAGValue ((u.graph.snoc (.neg (u.output 0))).snoc (.constant true)) x (Fin.last _) = true
  simp only [booleanDAGValue,Fin.lastCases_last,booleanNodeValue]

private theorem ma_prefix_bit (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
      ((q1NodalGreenEntryPrefix N n q).output 0) =
      decide (booleanWordLSBValue (q1NodalGreenInputWidth n) x=0) := by
  let u := q1NodalGreenZeroPrefix N n q
  unfold q1NodalGreenEntryPrefix
  dsimp only
  change booleanDAGValue ((u.graph.snoc (.neg (u.output 0))).snoc (.constant true)) x
    (Fin.castLE (by omega) (Fin.last (q1NodalGreenInputWidth n+u.nodes))) = _
  rw [ma_snoc_old,ma_snoc_last]
  simp only [booleanNodeValue]
  dsimp only [u]
  unfold q1NodalGreenZeroPrefix
  rw [ma_append]
  have hx : booleanWordAdderRight (q1NodalGreenInputWidth n)
      (fun t => booleanDAGValue (q1NodalGreenCosPrefix N n q).graph x
        (booleanRootPair (q1NodalGreenInputWidth n)
          (fun _ => (q1NodalGreenCosPrefix N n q).zero)
          (fun i => ⟨i.val,by have := i.isLt; omega⟩) t)) = x := by
    funext j
    simp only [booleanWordAdderRight,booleanRootPair]
    simp only [show ¬q1NodalGreenInputWidth n+j.val<q1NodalGreenInputWidth n by omega,
      Nat.add_sub_cancel_left]
    exact ma_input _ _ _
  rw [(ma_kernel _ _).2,hx]
  by_cases h : booleanWordLSBValue (q1NodalGreenInputWidth n) x=0
  · simp [h]
  · simp [show 0<booleanWordLSBValue (q1NodalGreenInputWidth n) x by omega,h]

private def maSource (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) : Reg (6*(q+2)) :=
  fun j => booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
    (q1NodalGreenEntryExprSource N n q j)

private theorem ma_slot (i q : ℕ) (k : Fin (q+2)) :
    (i*(q+2)+k.val)/(q+2)=i ∧ (i*(q+2)+k.val)%(q+2)=k.val := by
  constructor
  · rw [Nat.mul_comm i (q+2),Nat.mul_add_div (by omega : 0<q+2),Nat.div_eq_of_lt k.isLt,add_zero]
  · rw [Nat.mul_comm i (q+2),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt]

private theorem ma_source_cos (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 2) (k : Fin (q+2)) :
    maSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩ =
      q1CosWordResult N n q (q1NodalGreenFrequency n x i) k := by
  fin_cases i
  · simp only [maSource,q1NodalGreenEntryExprSource,(ma_slot 0 q k).1,
      (ma_slot 0 q k).2,ite_true]
    have ho := ma_prefix_old N n q x (Fin.castLE (by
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
        rw [ma_old]
        unfold q1NodalGreenPrefix0
        rw [ma_append]
        unfold q1CosWordResult
        congr 2
        funext t
        simp only [booleanDAGValue]
        unfold q1NodalGreenFrequency
        congr 1
        apply Fin.ext
        simp
  · simp only [maSource,q1NodalGreenEntryExprSource,(ma_slot 1 q k).1,
      (ma_slot 1 q k).2,show (1:ℕ)≠0 by decide,ite_false,ite_true]
    rw [ma_prefix_old]
    unfold q1NodalGreenCosPrefix
    rw [ma_append]
    congr 2
    funext j
    change booleanDAGValue _ x (Fin.castLE (by omega)
      (⟨n+j.val,by have := j.isLt; dsimp [q1NodalGreenInputWidth]; omega⟩ : Fin (q1NodalGreenInputWidth n))) = _
    rw [ma_input]
    unfold q1NodalGreenFrequency
    congr 1
    apply Fin.ext
    simp

private theorem ma_source_cos_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 2) :
    booleanSignedExprInputValue (q+1) (maSource N n q x) ⟨i.val,by have:=i.isLt; omega⟩ =
      q1CosWordExpected N n q (q1NodalGreenFrequency n x i) := by
  change q1DyadicScalarInputValue (q+1)
    (fun k : Fin (q+2) => maSource N n q x
      ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) = _
  rw [funext (ma_source_cos N n q x i)]
  exact q1_cos_word_value N n q _

private theorem ma_small_decode (q : ℕ) (b : Bool) :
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
  rw [if_neg (by omega : q+1≠0)]
  change (booleanWordLSBValue (q+1) (fun k => if k.val=0 then b else false) : ℤ) = _
  cases b <;> simpa using congrArg (fun a : ℕ => (a:ℤ)) hm


private theorem ma_source_small (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 6) (hi : 2 ≤ i.val) (hi' : i.val ≤ 4) (k : Fin (q+2)) :
    maSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩ =
      if k.val=0 then
        (if h : i.val<4 then x ⟨2*n+(i.val-2),by dsimp [q1NodalGreenInputWidth]; omega⟩
        else booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
          ((q1NodalGreenEntryPrefix N n q).output 0)) else false := by
  have h0 : i.val≠0 := by omega
  have h1 : i.val≠1 := by omega
  simp only [maSource,q1NodalGreenEntryExprSource,(ma_slot i.val q k).1,
    (ma_slot i.val q k).2,if_neg h0,if_neg h1]
  by_cases h : i.val<4
  · simp only [dif_pos h]
    by_cases hk : k.val=0
    · simp only [if_pos hk]
      change booleanDAGValue _ x (Fin.castLE (by omega)
        (⟨2*n+(i.val-2),by dsimp [q1NodalGreenInputWidth]; omega⟩ : Fin (q1NodalGreenInputWidth n))) = _
      rw [ma_input]
    · simp only [if_neg hk]
      exact ma_prefix_zero N n q x
  · have h4 : i.val=4 := by omega
    simp only [dif_neg h,if_pos h4]
    by_cases hk : k.val=0
    · simp only [if_pos hk]
    · simp only [if_neg hk]
      exact ma_prefix_zero N n q x

private theorem ma_source_small_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 6) (hi : 2 ≤ i.val) (hi' : i.val ≤ 4) :
    booleanSignedExprInputValue (q+1) (maSource N n q x) i =
      if (if h : i.val<4 then x ⟨2*n+(i.val-2),by dsimp [q1NodalGreenInputWidth]; omega⟩
        else booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
          ((q1NodalGreenEntryPrefix N n q).output 0)) then 1 else 0 := by
  change q1DyadicScalarInputValue (q+1) (fun k : Fin (q+2) =>
    maSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) = _
  rw [funext (ma_source_small N n q x i hi hi')]
  exact ma_small_decode q _


private theorem ma_width (p : ℕ) :
    q1MassAmplitudeRootWidth p=4*q1MassAmplitudePrecision p+14 := by
  simp only [q1MassAmplitudeRootWidth,q1MassAmplitudeNumeratorExpr,q1NodalGreenExprX,
    q1NodalGreenExprY,q1NodalGreenExprSign,q1NodalGreenExprSub,booleanSignedExprWidth]
  omega

private theorem ma_denominator_fit (p : ℕ) :
    (9*2^(2*q1MassAmplitudePrecision p)).size ≤ q1MassAmplitudeRootWidth p := by
  apply Nat.size_le.mpr
  have hpow : (2:ℕ)^(2*q1MassAmplitudePrecision p+4) ≤
      2^(q1MassAmplitudeRootWidth p) := by
    apply Nat.pow_le_pow_right (by decide)
    rw [ma_width]
    omega
  rw [pow_add] at hpow
  norm_num only [Nat.reducePow] at hpow
  have hp := Nat.two_pow_pos (2*q1MassAmplitudePrecision p)
  omega

/-- Paid resources of the same prefix, signed numerator, shared root and final true node. -/
theorem q1_mass_amplitude_resources :
  ∀ (N p : ℕ),
  let P := q1MassAmplitudeProgram N p
  let C := q1MassAmplitudeNodeBound N p
  let m := q1MassAmplitudeThresholdBits p
  let gs := booleanDAGSteps P.graph P.output
  P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+m ∧
    QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
    q1NodalGreenInputWidth N.size+P.nodes+m ≤ q1NodalGreenInputWidth N.size+C+m := by
  intro N p
  dsimp only
  have hp := ma_prefix_size N N.size (q1MassAmplitudePrecision p)
  have he := (boolean_signed_expr_resources (q1MassAmplitudePrecision p+1)
    (q1MassAmplitudeNumeratorExpr (q1MassAmplitudePrecision p))).1
  have hr := (boolean_root_resources (q1MassAmplitudeRootWidth p) (q1MassAmplitudeRootBits p)).1
  have hn : (q1MassAmplitudeProgram N p).nodes ≤ q1MassAmplitudeNodeBound N p := by
    unfold q1MassAmplitudeProgram q1MassAmplitudeRootProgram q1MassAmplitudeNumeratorProgram
      q1MassAmplitudeNodeBound
    change (q1NodalGreenEntryPrefix N N.size (q1MassAmplitudePrecision p)).nodes+
      (booleanSignedExprProgram (q1MassAmplitudePrecision p+1)
        (q1MassAmplitudeNumeratorExpr (q1MassAmplitudePrecision p))).nodes+
      (booleanRootProgram (q1MassAmplitudeRootWidth p) (q1MassAmplitudeRootBits p)).nodes+1 ≤ _
    dsimp only
    omega
  have hd := boolean_dag_resources (q1MassAmplitudeProgram N p).graph (q1MassAmplitudeProgram N p).output
  exact ⟨hn,hd.1,hd.2.1.trans (by omega),hd.2.2.1,hd.2.2.2,by omega⟩

private def maWord {M O : ℕ} (P : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun i => booleanDAGValue P.graph x (P.output i)

private theorem ma_numerator_word (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    maWord (q1MassAmplitudeNumeratorProgram N p) x=
      booleanSignedExprResult (q1MassAmplitudePrecision p+1)
        (q1MassAmplitudeNumeratorExpr (q1MassAmplitudePrecision p))
        (maSource N N.size (q1MassAmplitudePrecision p) x) := by
  funext j
  unfold maWord q1MassAmplitudeNumeratorProgram
  rw [ma_append]
  rfl

private theorem ma_numerator_value (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    booleanWordLSBValue (q1MassAmplitudeRootWidth p)
      (fun j => maWord (q1MassAmplitudeNumeratorProgram N p) x j.castSucc)=
        (q1MassAmplitudeRawNumerator N p x).natAbs := by
  have hv : booleanWordSignedValue (q1MassAmplitudeRootWidth p)
      (fun j => maWord (q1MassAmplitudeNumeratorProgram N p) x j.castSucc)
      (maWord (q1MassAmplitudeNumeratorProgram N p) x (Fin.last (q1MassAmplitudeRootWidth p)))=
      q1MassAmplitudeRawNumerator N p x := by
    rw [ma_numerator_word]
    change booleanSignedExprValue _ _ _=_
    rw [boolean_signed_expr_value]
    rfl
  rw [←hv]
  cases hs : maWord (q1MassAmplitudeNumeratorProgram N p) x (Fin.last (q1MassAmplitudeRootWidth p)) <;>
    simp [booleanWordSignedValue]

private theorem ma_numerator_zero (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    booleanDAGValue (q1MassAmplitudeNumeratorProgram N p).graph x
      (q1MassAmplitudeNumeratorProgram N p).zero=false := by
  unfold q1MassAmplitudeNumeratorProgram
  dsimp only
  rw [ma_append_zero]
  exact boolean_signed_expr_zero _ _ _

private theorem ma_numerator_one (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    let q := q1MassAmplitudePrecision p
    let P := q1MassAmplitudeNumeratorProgram N p
    booleanDAGValue P.graph x
      (Fin.castLE (by
        dsimp only [P]
        unfold q1MassAmplitudeNumeratorProgram
        change q1NodalGreenInputWidth N.size+(q1NodalGreenEntryPrefix N N.size q).nodes ≤
          q1NodalGreenInputWidth N.size+((q1NodalGreenEntryPrefix N N.size q).nodes+_)
        omega) (q1NodalGreenEntryOne N N.size q))=true := by
  dsimp only
  unfold q1MassAmplitudeNumeratorProgram
  rw [ma_old]
  exact ma_prefix_one _ _ _ _

private def maRootInput (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    Reg (2*q1MassAmplitudeRootWidth p) := fun j =>
  booleanDAGValue (q1MassAmplitudeNumeratorProgram N p).graph x (q1MassAmplitudeRootSource N p j)

private theorem ma_root_left (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    booleanWordAdderLeft (q1MassAmplitudeRootWidth p) (maRootInput N p x)=
      fun j => maWord (q1MassAmplitudeNumeratorProgram N p) x j.castSucc := by
  funext j
  dsimp only [booleanWordAdderLeft,maRootInput,q1MassAmplitudeRootSource]
  simp only [dif_pos j.isLt]
  rfl

private theorem ma_root_right (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    booleanWordAdderRight (q1MassAmplitudeRootWidth p) (maRootInput N p x)=
      booleanWordEncode (q1MassAmplitudeRootWidth p) (9*2^(2*q1MassAmplitudePrecision p)) := by
  funext j
  dsimp only [booleanWordAdderRight,maRootInput,q1MassAmplitudeRootSource]
  have h : ¬q1MassAmplitudeRootWidth p+j.val<q1MassAmplitudeRootWidth p := by omega
  simp only [dif_neg h,Nat.add_sub_cancel_left]
  split_ifs with hb
  · rw [ma_numerator_one]
    exact hb.symm
  · rw [ma_numerator_zero]
    exact Bool.eq_false_iff.mpr hb |>.symm

private theorem ma_root_word (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    maWord (q1MassAmplitudeRootProgram N p) x=
      booleanRootResult (q1MassAmplitudeRootWidth p) (q1MassAmplitudeRootBits p) (maRootInput N p x) := by
  funext j
  unfold maWord q1MassAmplitudeRootProgram
  rw [ma_append]
  rfl

private theorem ma_root_value (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    booleanWordLSBValue (q1MassAmplitudeRootBits p) (maWord (q1MassAmplitudeRootProgram N p) x)=
      q1MassAmplitudeInteger N p x := by
  rw [ma_root_word,boolean_root_value,ma_root_left,ma_root_right,ma_numerator_value,
    boolean_word_encode_exact _ _ (ma_denominator_fit p)]
  rfl

private theorem ma_root_bound (A D k : ℕ) : booleanRootApprox A D k<2^k := by
  induction k with
  | zero => simp [booleanRootApprox]
  | succ k ih =>
    rw [booleanRootApprox,pow_succ]
    split_ifs <;> omega

private theorem ma_lsb_injective (m : ℕ) : Function.Injective (booleanWordLSBValue m) := by
  intro a b h
  have hv : bitVecEquiv m (fun j => a (Fin.rev j))=bitVecEquiv m (fun j => b (Fin.rev j)) := Fin.ext h
  have he := (bitVecEquiv m).injective hv
  funext j
  have hh := congrFun he (Fin.rev j)
  simpa only [Fin.rev_rev] using hh

private theorem ma_root_encode (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    maWord (q1MassAmplitudeRootProgram N p) x=
      booleanWordEncode (q1MassAmplitudeRootBits p) (q1MassAmplitudeInteger N p x) := by
  apply ma_lsb_injective
  have hk : q1MassAmplitudeInteger N p x<2^(q1MassAmplitudeRootBits p) := ma_root_bound _ _ _
  rw [ma_root_value,boolean_word_encode_exact _ _ (Nat.size_le.mpr hk)]

/-- Every raw input produces the canonical lower-root threshold, including saturated endpoints. -/
theorem q1_mass_amplitude_word :
  ∀ (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)),
  q1MassAmplitudeInteger N p x < 2^(q1MassAmplitudeRootBits p) ∧
  q1MassAmplitudeResult N p x =
    q1MassAmplitudeWord (q1MassAmplitudeRootBits p) (q1MassAmplitudeInteger N p x) := by
  intro N p x
  refine ⟨ma_root_bound _ _ _,?_⟩
  funext j
  unfold q1MassAmplitudeResult q1MassAmplitudeProgram
  dsimp only
  unfold q1MassAmplitudeWord
  split_ifs with hj
  · change booleanDAGValue ((q1MassAmplitudeRootProgram N p).graph.snoc (.constant true)) x
      (Fin.last _)=true
    exact ma_snoc_last (q1MassAmplitudeRootProgram N p).graph (.constant true) x
  · change booleanDAGValue ((q1MassAmplitudeRootProgram N p).graph.snoc (.constant true)) x
      (Fin.castLE (by omega) ((q1MassAmplitudeRootProgram N p).output _))=_
    rw [ma_snoc_old]
    exact congrFun (ma_root_encode N p x) _

private theorem ma_cos_error (N : ℕ) [NeZero N] (q : ℕ) (k : Fin N) :
    |(q1AngleCosineNumerator N k q q q : ℝ)/(2:ℝ)^q-q1AliasCos N k| ≤
      (13/4:ℝ)/(2:ℝ)^q := by
  have h := q1_angle_cosine_error N k q q q
  have he : 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)=(13/4:ℝ)/(2:ℝ)^q := by
    rw [pow_add]
    norm_num
    ring
  rwa [he] at h

private theorem ma_valid_frequency (N : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) (i : Fin 2) :
    q1NodalGreenFrequency N.size (q1NodalGreenInput N j l e) i =
      (![booleanWordEncode N.size j.val,booleanWordEncode N.size l.val] : Fin 2 → Reg N.size) i := by
  fin_cases i
  · change q1NodalGreenFrequency N.size (q1NodalGreenInput N j l e) 0=booleanWordEncode N.size j.val
    funext t
    simp only [q1NodalGreenFrequency,Fin.val_zero,zero_mul,zero_add,q1NodalGreenInput,dif_pos t.isLt]
  · change q1NodalGreenFrequency N.size (q1NodalGreenInput N j l e) 1=booleanWordEncode N.size l.val
    funext t
    have h0 : N.size+t.val<2*N.size := by have := t.isLt; omega
    have h1 : ¬N.size+t.val<N.size := by omega
    simp only [q1NodalGreenFrequency,Fin.val_one,one_mul,q1NodalGreenInput,dif_pos h0,dif_neg h1,
      Nat.add_sub_cancel_left]

private theorem ma_valid_alias (N : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) (i : Fin 2) :
    q1NodalGreenAlias N.size (q1NodalGreenInput N j l e) i =
      decide ((![e.1,e.2] : Fin 2 → Fin 2) i=1) := by
  fin_cases i
  · change q1NodalGreenAlias N.size (q1NodalGreenInput N j l e) 0=decide (e.1=1)
    have h0 : ¬2*N.size<N.size := by omega
    simp only [q1NodalGreenAlias,Fin.val_zero,add_zero,q1NodalGreenInput,dif_neg h0,
      dif_neg (show ¬2*N.size<2*N.size by omega),ite_true]
  · change q1NodalGreenAlias N.size (q1NodalGreenInput N j l e) 1=decide (e.2=1)
    have h0 : ¬2*N.size+1<N.size := by omega
    have h1 : ¬2*N.size+1<2*N.size := by omega
    have h2 : ¬2*N.size+1=2*N.size := by omega
    simp only [q1NodalGreenAlias,Fin.val_one,q1NodalGreenInput,dif_neg h0,dif_neg h1,
      if_neg h2]

private theorem ma_signed_fraction (C : ℤ) (a : ℝ) (e : Fin 2) :
    q1NodalSignedCos ((C:ℝ)/a) e=
      (((1-2*(if e=1 then 1 else 0:ℤ))*C:ℤ):ℝ)/a := by
  fin_cases e
  · norm_num [q1NodalSignedCos]
  · norm_num [q1NodalSignedCos]
    ring

private theorem ma_cos_label (N : ℕ) [NeZero N] (k : Fin N) (q : ℕ) :
    q1CosWordExpected N N.size q (booleanWordEncode N.size k.val)=q1AngleCosineNumerator N k q q q := by
  rw [←q1_cos_word_value,q1_cos_word_label]

private theorem mx_product_bounds (a b : ℝ) (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) : 1 ≤ (2+a)*(2+b) ∧ (2+a)*(2+b) ≤ 9 := by
  have hl : (1:ℝ)*1 ≤ (2+a)*(2+b) := mul_le_mul
    (by linarith : 1 ≤ 2+a) (by linarith : 1 ≤ 2+b) (by norm_num) (by linarith)
  have hu : (2+a)*(2+b) ≤ (3:ℝ)*3 := mul_le_mul
    (by linarith : 2+a ≤ 3) (by linarith : 2+b ≤ 3) (by linarith) (by norm_num)
  constructor <;> nlinarith

private theorem mx_sqrt_bounds (a b : ℝ) (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) :
    (1/3:ℝ) ≤ Real.sqrt ((2+a)*(2+b))/3 ∧ Real.sqrt ((2+a)*(2+b))/3 ≤ 1 := by
  have h := mx_product_bounds a b ha hb
  have hl : 1 ≤ Real.sqrt ((2+a)*(2+b)) := Real.one_le_sqrt.mpr h.1
  have hu : Real.sqrt ((2+a)*(2+b)) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
  constructor <;> linarith

private theorem mx_product_error (a b x y η : ℝ)
    (ha : -1 ≤ a ∧ a ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) (hη : 0 ≤ η)
    (hxerr : |x-a| ≤ η) (hyerr : |y-b| ≤ η) :
    |(2+x)*(2+y)-(2+a)*(2+b)| ≤ 6*η := by
  have ha3 : |2+a| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hy3 : |2+y| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
  calc
    _ = |(x-a)*(2+y)+(2+a)*(y-b)| := congrArg abs (by ring)
    _ ≤ |(x-a)*(2+y)|+|(2+a)*(y-b)| := abs_add_le _ _
    _ = |x-a| *|2+y|+|2+a| *|y-b| := by rw [abs_mul,abs_mul]
    _ ≤ η*3+3*η := add_le_add
      (mul_le_mul hxerr hy3 (abs_nonneg _) hη)
      (mul_le_mul ha3 hyerr (abs_nonneg _) (by norm_num))
    _ = 6*η := by ring

private theorem mx_mass_amplitude_sqrt_stability (a b x y η : ℝ)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (hη : 0 ≤ η) (hxerr : |x-a| ≤ η) (hyerr : |y-b| ≤ η) :
    ((1/3:ℝ) ≤ Real.sqrt ((2+a)*(2+b))/3 ∧ Real.sqrt ((2+a)*(2+b))/3 ≤ 1) ∧
    ((1/3:ℝ) ≤ Real.sqrt ((2+x)*(2+y))/3 ∧ Real.sqrt ((2+x)*(2+y))/3 ≤ 1) ∧
    |Real.sqrt ((2+x)*(2+y))/3-Real.sqrt ((2+a)*(2+b))/3| ≤ η := by
  refine ⟨mx_sqrt_bounds a b ha hb,mx_sqrt_bounds x y hx hy,?_⟩
  let r := Real.sqrt ((2+a)*(2+b))
  let s := Real.sqrt ((2+x)*(2+y))
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (mx_product_bounds a b ha hb).1
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (mx_product_bounds x y hx hy).1
  have hr2 : r^2=(2+a)*(2+b) := Real.sq_sqrt (by nlinarith [(mx_product_bounds a b ha hb).1])
  have hs2 : s^2=(2+x)*(2+y) := Real.sq_sqrt (by nlinarith [(mx_product_bounds x y hx hy).1])
  have he := mx_product_error a b x y η ha hy hη hxerr hyerr
  have hid : |s-r| *(s+r) = |(2+x)*(2+y)-(2+a)*(2+b)| := by
    rw [←abs_of_nonneg (by linarith : 0 ≤ s+r),←abs_mul]
    congr 1
    nlinarith only [hr2,hs2]
  have hm : 2*|s-r| ≤ |s-r| *(s+r) := by
    nlinarith [mul_nonneg (abs_nonneg (s-r)) (show 0 ≤ s+r-2 by linarith)]
  rw [hid] at hm
  change |s/3-r/3| ≤ η
  rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
  linarith

private theorem mx_mass_amplitude_precision_margin (p : ℕ) :
    (13/4:ℝ)/(2:ℝ)^(p+8)+1/(2:ℝ)^(p+3) = (141/1024:ℝ)/(2:ℝ)^p ∧
    (13/4:ℝ)/(2:ℝ)^(p+8)+1/(2:ℝ)^(p+3) ≤ 1/(2:ℝ)^p := by
  have hp : (0:ℝ)<(2:ℝ)^p := by positivity
  have he : (13/4:ℝ)/(2:ℝ)^(p+8)+1/(2:ℝ)^(p+3) = (141/1024:ℝ)/(2:ℝ)^p := by
    rw [pow_add,pow_add]
    norm_num
    field_simp
    ring
  exact ⟨he,by rw [he]; exact div_le_div_of_nonneg_right (by norm_num) hp.le⟩


private theorem mx_root_approx_scan (A D k : ℕ) :
    booleanRootApprox A D k = (q1RootScan A D k).lower := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [booleanRootApprox,q1RootScan,q1_root_scan_step_value]
    simp only [ih]

private theorem mx_mass_amplitude_root_error (A D k : ℕ) (hD : 0 < D) (hA : A ≤ D) :
    let K := booleanRootApprox A D k
    0 ≤ (K:ℝ)/(2:ℝ)^k ∧ (K:ℝ)/(2:ℝ)^k ≤ 1 ∧
      |(K:ℝ)/(2:ℝ)^k-Real.sqrt ((A:ℝ)/D)| ≤ 1/(2:ℝ)^k := by
  dsimp only
  rw [mx_root_approx_scan]
  let L : ℝ := ((q1RootScan A D k).lower:ℝ)/(2:ℝ)^k
  let U : ℝ := (((q1RootScan A D k).lower+1:ℕ):ℝ)/(2:ℝ)^k
  have hupper := q1_root_scan_upper A D k hD hA
  change 0<U ∧ Real.sqrt ((A:ℝ)/D)≤U ∧ U≤1 ∧ _ at hupper
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let q : ℚ := (A:ℚ)/D
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    apply (div_le_one (show (0:ℚ)<D by exact_mod_cast hD)).mpr
    exact_mod_cast hA
  have hsq := (rational_sqrt_bracket_actual_interval_and_comparisons q k hq0 hq1).2.2.2.1
  have hid := q1_root_scan_bisection A D k hD
  change rationalSqrtBracket q k = _ at hid
  rw [hid] at hsq
  dsimp only at hsq
  have hLsq : L^2 ≤ (A:ℝ)/D := by
    have ht := (Rat.cast_le (K:=ℝ)).mpr hsq
    dsimp only [q] at ht
    push_cast at ht
    exact ht
  have hr2 := Real.sq_sqrt (show (0:ℝ)≤(A:ℝ)/D by positivity)
  have hr0 := Real.sqrt_nonneg ((A:ℝ)/D)
  have hbelow : L ≤ Real.sqrt ((A:ℝ)/D) := by nlinarith
  have hwidth : U-L = 1/(2:ℝ)^k := by
    dsimp only [U,L]
    push_cast
    ring
  change 0≤L ∧ L≤1 ∧ |L-Real.sqrt ((A:ℝ)/D)| ≤ 1/(2:ℝ)^k
  refine ⟨hL,hbelow.trans (hupper.2.1.trans hupper.2.2.1),?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hbelow)]
  linarith [hupper.2.1]


private theorem ma_word_mean (k K : ℕ) (hK : K<2^k) :
    q1ComparisonValue (k+1) (q1MassAmplitudeWord k K)=(K:ℝ)/(2:ℝ)^k := by
  have hl (j : Fin k) : q1MassAmplitudeWord k K (Fin.rev j.castSucc)=booleanWordEncode k K j := by
    have h0 : (Fin.rev j.castSucc).val≠0 := by
      simp only [Fin.val_rev,Fin.val_castSucc]
      have := j.isLt
      omega
    simp only [q1MassAmplitudeWord,dif_neg h0]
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

private theorem ma_valid_numerator (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) :
    let q := q1MassAmplitudePrecision p
    let C1 := q1AngleCosineNumerator N j q q q
    let C2 := q1AngleCosineNumerator N l q q q
    q1MassAmplitudeRawNumerator N p (q1NodalGreenInput N j l e)=
      ((2:ℤ)^(q+1)+(1-2*(if e.1=1 then 1 else 0:ℤ))*C1)*
      ((2:ℤ)^(q+1)+(1-2*(if e.2=1 then 1 else 0:ℤ))*C2) := by
  dsimp only
  let q := q1MassAmplitudePrecision p
  let x := q1NodalGreenInput N j l e
  have h0 := ma_source_cos_value N N.size q x 0
  have h1 := ma_source_cos_value N N.size q x 1
  rw [ma_valid_frequency] at h0 h1
  change booleanSignedExprInputValue (q+1) (maSource N N.size q x) 0=
    q1CosWordExpected N N.size q (booleanWordEncode N.size j.val) at h0
  change booleanSignedExprInputValue (q+1) (maSource N N.size q x) 1=
    q1CosWordExpected N N.size q (booleanWordEncode N.size l.val) at h1
  rw [ma_cos_label] at h0 h1
  have h2 := ma_source_small_value N N.size q x 2 (by decide) (by decide)
  have h3 := ma_source_small_value N N.size q x 3 (by decide) (by decide)
  change booleanSignedExprInputValue (q+1) (maSource N N.size q x) 2=
    (if q1NodalGreenAlias N.size x 0 then 1 else 0) at h2
  change booleanSignedExprInputValue (q+1) (maSource N N.size q x) 3=
    (if q1NodalGreenAlias N.size x 1 then 1 else 0) at h3
  rw [ma_valid_alias] at h2 h3
  simp only [decide_eq_true_eq] at h2 h3
  change booleanSignedExprInputValue (q+1) (maSource N N.size q x) 2=
    (if e.1=1 then 1 else 0) at h2
  change booleanSignedExprInputValue (q+1) (maSource N N.size q x) 3=
    (if e.2=1 then 1 else 0) at h3
  change booleanSignedExprEval (booleanSignedExprInputValue (q+1) (maSource N N.size q x))
    (q1MassAmplitudeNumeratorExpr q)=_
  simp only [q1MassAmplitudeNumeratorExpr,q1NodalGreenExprX,q1NodalGreenExprY,
    q1NodalGreenExprSign,q1NodalGreenExprSub,booleanSignedExprEval,h0,h1,h2,h3]
  norm_num only [pow_zero,pow_one]
  ring

private theorem ma_signed_bounds (c : ℝ) (e : Fin 2) (hc : -1 ≤ c ∧ c ≤ 1) :
    -1 ≤ q1NodalSignedCos c e ∧ q1NodalSignedCos c e ≤ 1 := by
  unfold q1NodalSignedCos
  split_ifs <;> constructor <;> linarith

private theorem ma_signed_error (c c' η : ℝ) (e : Fin 2) (hc : |c'-c| ≤ η) :
    |q1NodalSignedCos c' e-q1NodalSignedCos c e| ≤ η := by
  unfold q1NodalSignedCos
  split_ifs
  · exact hc
  · simpa only [neg_sub_neg,abs_sub_comm] using hc

private theorem ma_numerator_fraction (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) :
    let q := q1MassAmplitudePrecision p
    let C1 := q1AngleCosineNumerator N j q q q
    let C2 := q1AngleCosineNumerator N l q q q
    let x := q1NodalSignedCos ((C1:ℝ)/(2:ℝ)^q) e.1
    let y := q1NodalSignedCos ((C2:ℝ)/(2:ℝ)^q) e.2
    (q1MassAmplitudeRawNumerator N p (q1NodalGreenInput N j l e):ℝ)=
      ((2:ℝ)^q)^2*((2+x)*(2+y)) := by
  dsimp only
  rw [ma_valid_numerator,ma_signed_fraction,ma_signed_fraction]
  push_cast
  rw [pow_succ]
  field_simp


/-- The actual comparison signal approximates the original positive mass amplitude. -/
theorem q1_mass_amplitude_signal_error :
  ∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2),
  (1/3 : ℝ) ≤ q1MassAmplitude N (j,l) e ∧
    q1MassAmplitude N (j,l) e ≤ 1 ∧
    0 ≤ q1ComparisonValue (q1MassAmplitudeThresholdBits p)
      (q1MassAmplitudeResult N p (q1NodalGreenInput N j l e)) ∧
    q1ComparisonValue (q1MassAmplitudeThresholdBits p)
      (q1MassAmplitudeResult N p (q1NodalGreenInput N j l e)) ≤ 1 ∧
    |q1ComparisonValue (q1MassAmplitudeThresholdBits p)
      (q1MassAmplitudeResult N p (q1NodalGreenInput N j l e)) -
      q1MassAmplitude N (j,l) e| ≤ 1/(2 : ℝ)^p := by
  intro N _ p j l e
  let q := q1MassAmplitudePrecision p
  let k := q1MassAmplitudeRootBits p
  let C1 := q1AngleCosineNumerator N j q q q
  let C2 := q1AngleCosineNumerator N l q q q
  let x := q1NodalSignedCos ((C1:ℝ)/(2:ℝ)^q) e.1
  let y := q1NodalSignedCos ((C2:ℝ)/(2:ℝ)^q) e.2
  let a := q1NodalSignedCos (q1AliasCos N j) e.1
  let b := q1NodalSignedCos (q1AliasCos N l) e.2
  let η := (13/4:ℝ)/(2:ℝ)^q
  let Z := q1MassAmplitudeRawNumerator N p (q1NodalGreenInput N j l e)
  let A := Z.natAbs
  let D := 9*2^(2*q)
  let K := q1MassAmplitudeInteger N p (q1NodalGreenInput N j l e)
  have hx : -1 ≤ x ∧ x ≤ 1 := ma_signed_bounds _ _ (q1_angle_cosine_bounds N j q q q)
  have hy : -1 ≤ y ∧ y ≤ 1 := ma_signed_bounds _ _ (q1_angle_cosine_bounds N l q q q)
  have ha : -1 ≤ a ∧ a ≤ 1 := ma_signed_bounds _ _ (q1_alias_cos_bounds N j)
  have hb : -1 ≤ b ∧ b ≤ 1 := ma_signed_bounds _ _ (q1_alias_cos_bounds N l)
  have he1 : |x-a| ≤ η := ma_signed_error _ _ _ _ (ma_cos_error N q j)
  have he2 : |y-b| ≤ η := ma_signed_error _ _ _ _ (ma_cos_error N q l)
  have hstab := mx_mass_amplitude_sqrt_stability a b x y η ha hb hx hy (by dsimp [η]; positivity) he1 he2
  have hprod := mx_product_bounds x y hx hy
  have hz : (Z:ℝ)=((2:ℝ)^q)^2*((2+x)*(2+y)) := ma_numerator_fraction N p j l e
  have hz0 : 0 ≤ Z := by
    have h : (0:ℝ) ≤ (Z:ℝ) := by
      rw [hz]
      exact mul_nonneg (sq_nonneg _) (by linarith [hprod.1])
    exact_mod_cast h
  have hA : (A:ℝ)=((2:ℝ)^q)^2*((2+x)*(2+y)) := by
    have h : (A:ℤ)=Z := Int.natAbs_of_nonneg hz0
    have hc : (A:ℝ)=(Z:ℝ) := by exact_mod_cast h
    exact hc.trans hz
  have hD : (D:ℝ)=9*((2:ℝ)^q)^2 := by
    dsimp only [D]
    push_cast
    rw [show 2*q=q*2 by omega,pow_mul]
  have hDA : A ≤ D := by
    have hh : (A:ℝ) ≤ (D:ℝ) := by
      rw [hA,hD]
      nlinarith [mul_nonneg (sq_nonneg ((2:ℝ)^q)) (sub_nonneg.mpr hprod.2)]
    exact_mod_cast hh
  have hDp : 0<D := by dsimp only [D]; positivity
  have hf : (A:ℝ)/D=((2+x)*(2+y))/9 := by
    rw [hA,hD]
    field_simp
  have hsqrt : Real.sqrt ((A:ℝ)/D)=Real.sqrt ((2+x)*(2+y))/3 := by
    rw [hf,Real.sqrt_div (by linarith [hprod.1])]
    norm_num
  have hroot := mx_mass_amplitude_root_error A D k hDp hDA
  change 0 ≤ (K:ℝ)/(2:ℝ)^k ∧ (K:ℝ)/(2:ℝ)^k ≤ 1 ∧
    |(K:ℝ)/(2:ℝ)^k-Real.sqrt ((A:ℝ)/D)| ≤ 1/(2:ℝ)^k at hroot
  rw [hsqrt] at hroot
  have hw := q1_mass_amplitude_word N p (q1NodalGreenInput N j l e)
  rw [hw.2]
  change (1/3:ℝ) ≤ Real.sqrt ((2+a)*(2+b))/3 ∧
    Real.sqrt ((2+a)*(2+b))/3 ≤ 1 ∧
    0 ≤ q1ComparisonValue (k+1) (q1MassAmplitudeWord k K) ∧
    q1ComparisonValue (k+1) (q1MassAmplitudeWord k K) ≤ 1 ∧
    |q1ComparisonValue (k+1) (q1MassAmplitudeWord k K)-Real.sqrt ((2+a)*(2+b))/3| ≤ _
  rw [ma_word_mean k K hw.1]
  refine ⟨hstab.1.1,hstab.1.2,hroot.1,hroot.2.1,?_⟩
  calc
    _ = |((K:ℝ)/(2:ℝ)^k-Real.sqrt ((2+x)*(2+y))/3)+
        (Real.sqrt ((2+x)*(2+y))/3-Real.sqrt ((2+a)*(2+b))/3)| := by congr 1; ring
    _ ≤ |(K:ℝ)/(2:ℝ)^k-Real.sqrt ((2+x)*(2+y))/3|+
        |Real.sqrt ((2+x)*(2+y))/3-Real.sqrt ((2+a)*(2+b))/3| := abs_add_le _ _
    _ ≤ 1/(2:ℝ)^k+η := add_le_add hroot.2.2 hstab.2.2
    _ ≤ 1/(2:ℝ)^p := by
      have h := (mx_mass_amplitude_precision_margin p).2
      change η+1/(2:ℝ)^k ≤ _ at h
      linarith

end QuantumAlgorithmResearch.RitzQuantumAccess
