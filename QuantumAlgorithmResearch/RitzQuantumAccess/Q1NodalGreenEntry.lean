import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenEntryData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectEntry
import Mathlib.Tactic.FinCases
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
/-! Semantics, scalar error and complete local resources of the actual guarded
Green threshold graph. The original scalar includes the mesh factor once. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram q1NodalGreenPrefix0 q1NodalGreenCosPrefix
  q1NodalGreenZeroPrefix q1NodalGreenEntryPrefix q1NodalGreenEntryFullProgram q1NodalGreenEntryProgram
private theorem ge_append {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value _ _ _ _ _
private theorem ge_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value _ _ _ _ _
private theorem ge_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_prefix _ _ _ _ _
private theorem ge_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
private theorem ge_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)
private theorem ge_input {m n : ℕ} (g : BooleanDAG m n) (x : Reg m) (j : Fin m) :
    booleanDAGValue g x (Fin.castLE (by omega) j)=x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x
      (Fin.castLE (by omega) (Fin.castLE (by omega) j : Fin (m+n))) = _
    rw [ge_snoc_old,ih]

private theorem ge_kernel (w : ℕ) (x : Reg (2*w)) :
    booleanDAGValue (q1CosWordNonzeroKernel w).graph x (q1CosWordNonzeroKernel w).zero=false ∧
      booleanDAGValue (q1CosWordNonzeroKernel w).graph x ((q1CosWordNonzeroKernel w).output 0)=
        decide (0<booleanWordLSBValue w (booleanWordAdderRight w x)) := by
  have h := boolean_word_div_prefix w 0 (by omega) x
  exact ⟨h.1,h.2.1⟩


private theorem ge_prefix_size (N n q : ℕ) :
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

private theorem ge_width (q s n : ℕ) :
    booleanSignedExprWidth (q+1) (q1NodalGreenEntryExpr q s) ≤ 1024*(q+s+n+1) := by
  simp only [q1NodalGreenEntryExpr,q1NodalGreenEntryQuotientExpr,
    q1NodalGreenExprM,q1NodalGreenExprActive,q1NodalGreenExprX,q1NodalGreenExprY,
    q1NodalGreenExprSign,q1NodalGreenExprSub,booleanSignedExprWidth]
  omega

theorem q1_nodal_green_entry_resources :
  ∀ (N p : ℕ),
  let P := q1NodalGreenEntryProgram N p
  let C := q1NodalGreenEntryNodeBound N p
  let m := q1NodalGreenEntryThresholdBits p
  let q := q1NodalGreenEntryPrecision N p
  let s := q1NodalGreenEntryScaleBits p
  let E := q1NodalGreenEntryExpr q s
  let gs := booleanDAGSteps P.graph P.output
  booleanSignedExprSize E ≤ 512 ∧
  booleanSignedExprWidth (q+1) E ≤ 1024*(q+s+N.size+1) ∧
  booleanSignedExprBudget (q+1) E ≤
    64*booleanSignedExprSize E*(booleanSignedExprWidth (q+1) E+1)^2 ∧
  P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+m ∧
  QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
  q1NodalGreenInputWidth N.size+P.nodes+m ≤ q1NodalGreenInputWidth N.size+C+m := by
  intro N p
  dsimp only
  let q := q1NodalGreenEntryPrecision N p
  let s := q1NodalGreenEntryScaleBits p
  let E := q1NodalGreenEntryExpr q s
  have he := boolean_signed_expr_resources (q+1) E
  have hn : (q1NodalGreenEntryProgram N p).nodes ≤ q1NodalGreenEntryNodeBound N p := by
    have hp := ge_prefix_size N N.size q
    unfold q1NodalGreenEntryProgram q1NodalGreenEntryFullProgram
    change (q1NodalGreenEntryPrefix N N.size q).nodes+
      (booleanSignedExprProgram (q+1) E).nodes ≤ _
    change _ ≤ 2*q1CosWordNodeBound N N.size q+6*N.size+9+booleanSignedExprBudget (q+1) E
    omega
  have hd := boolean_dag_resources (q1NodalGreenEntryProgram N p).graph
    (q1NodalGreenEntryProgram N p).output
  refine ⟨?_,ge_width q s N.size,he.2.1,hn,hd.1,?_,hd.2.2.1,hd.2.2.2,by omega⟩
  · change 59 ≤ 512
    norm_num
  · exact hd.2.1.trans (by omega)


private theorem ge_prefix_old (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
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
  exact ge_old _ _ _ _ _

private theorem ge_prefix_zero (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
      (q1NodalGreenEntryPrefix N n q).zero=false := by
  unfold q1NodalGreenEntryPrefix
  dsimp only
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
  unfold q1NodalGreenZeroPrefix
  rw [ge_append_zero]
  exact (ge_kernel _ _).1

private theorem ge_prefix_one (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
      (q1NodalGreenEntryOne N n q)=true := by
  let u := q1NodalGreenZeroPrefix N n q
  unfold q1NodalGreenEntryOne
  unfold q1NodalGreenEntryPrefix
  dsimp only
  change booleanDAGValue ((u.graph.snoc (.neg (u.output 0))).snoc (.constant true)) x (Fin.last _) = true
  simp only [booleanDAGValue,Fin.lastCases_last,booleanNodeValue]

private theorem ge_prefix_bit (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
      ((q1NodalGreenEntryPrefix N n q).output 0) =
      decide (booleanWordLSBValue (q1NodalGreenInputWidth n) x=0) := by
  let u := q1NodalGreenZeroPrefix N n q
  unfold q1NodalGreenEntryPrefix
  dsimp only
  change booleanDAGValue ((u.graph.snoc (.neg (u.output 0))).snoc (.constant true)) x
    (Fin.castLE (by omega) (Fin.last (q1NodalGreenInputWidth n+u.nodes))) = _
  rw [ge_snoc_old,ge_snoc_last]
  simp only [booleanNodeValue]
  dsimp only [u]
  unfold q1NodalGreenZeroPrefix
  rw [ge_append]
  have hx : booleanWordAdderRight (q1NodalGreenInputWidth n)
      (fun t => booleanDAGValue (q1NodalGreenCosPrefix N n q).graph x
        (booleanRootPair (q1NodalGreenInputWidth n)
          (fun _ => (q1NodalGreenCosPrefix N n q).zero)
          (fun i => ⟨i.val,by have := i.isLt; omega⟩) t)) = x := by
    funext j
    simp only [booleanWordAdderRight,booleanRootPair]
    simp only [show ¬q1NodalGreenInputWidth n+j.val<q1NodalGreenInputWidth n by omega,
      Nat.add_sub_cancel_left]
    exact ge_input _ _ _
  rw [(ge_kernel _ _).2,hx]
  by_cases h : booleanWordLSBValue (q1NodalGreenInputWidth n) x=0
  · simp [h]
  · simp [show 0<booleanWordLSBValue (q1NodalGreenInputWidth n) x by omega,h]

private def geSource (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) : Reg (6*(q+2)) :=
  fun j => booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
    (q1NodalGreenEntryExprSource N n q j)

private theorem ge_slot (i q : ℕ) (k : Fin (q+2)) :
    (i*(q+2)+k.val)/(q+2)=i ∧ (i*(q+2)+k.val)%(q+2)=k.val := by
  constructor
  · rw [Nat.mul_comm i (q+2),Nat.mul_add_div (by omega : 0<q+2),Nat.div_eq_of_lt k.isLt,add_zero]
  · rw [Nat.mul_comm i (q+2),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt]

private theorem ge_source_cos (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 2) (k : Fin (q+2)) :
    geSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩ =
      q1CosWordResult N n q (q1NodalGreenFrequency n x i) k := by
  fin_cases i
  · simp only [geSource,q1NodalGreenEntryExprSource,(ge_slot 0 q k).1,
      (ge_slot 0 q k).2,ite_true]
    have ho := ge_prefix_old N n q x (Fin.castLE (by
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
        rw [ge_old]
        unfold q1NodalGreenPrefix0
        rw [ge_append]
        unfold q1CosWordResult
        congr 2
        funext t
        simp only [booleanDAGValue]
        unfold q1NodalGreenFrequency
        congr 1
        apply Fin.ext
        simp
  · simp only [geSource,q1NodalGreenEntryExprSource,(ge_slot 1 q k).1,
      (ge_slot 1 q k).2,show (1:ℕ)≠0 by decide,ite_false,ite_true]
    rw [ge_prefix_old]
    unfold q1NodalGreenCosPrefix
    rw [ge_append]
    congr 2
    funext j
    change booleanDAGValue _ x (Fin.castLE (by omega)
      (⟨n+j.val,by have := j.isLt; dsimp [q1NodalGreenInputWidth]; omega⟩ : Fin (q1NodalGreenInputWidth n))) = _
    rw [ge_input]
    unfold q1NodalGreenFrequency
    congr 1
    apply Fin.ext
    simp

private theorem ge_source_cos_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 2) :
    booleanSignedExprInputValue (q+1) (geSource N n q x) ⟨i.val,by have:=i.isLt; omega⟩ =
      q1CosWordExpected N n q (q1NodalGreenFrequency n x i) := by
  change q1DyadicScalarInputValue (q+1)
    (fun k : Fin (q+2) => geSource N n q x
      ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) = _
  rw [funext (ge_source_cos N n q x i)]
  exact q1_cos_word_value N n q _

private theorem ge_small_decode (q : ℕ) (b : Bool) :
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


private theorem ge_source_small (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 6) (hi : 2 ≤ i.val) (hi' : i.val ≤ 4) (k : Fin (q+2)) :
    geSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩ =
      if k.val=0 then
        (if h : i.val<4 then x ⟨2*n+(i.val-2),by dsimp [q1NodalGreenInputWidth]; omega⟩
        else booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
          ((q1NodalGreenEntryPrefix N n q).output 0)) else false := by
  have h0 : i.val≠0 := by omega
  have h1 : i.val≠1 := by omega
  simp only [geSource,q1NodalGreenEntryExprSource,(ge_slot i.val q k).1,
    (ge_slot i.val q k).2,if_neg h0,if_neg h1]
  by_cases h : i.val<4
  · simp only [dif_pos h]
    by_cases hk : k.val=0
    · simp only [if_pos hk]
      change booleanDAGValue _ x (Fin.castLE (by omega)
        (⟨2*n+(i.val-2),by dsimp [q1NodalGreenInputWidth]; omega⟩ : Fin (q1NodalGreenInputWidth n))) = _
      rw [ge_input]
    · simp only [if_neg hk]
      exact ge_prefix_zero N n q x
  · have h4 : i.val=4 := by omega
    simp only [dif_neg h,if_pos h4]
    by_cases hk : k.val=0
    · simp only [if_pos hk]
    · simp only [if_neg hk]
      exact ge_prefix_zero N n q x

private theorem ge_source_small_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (i : Fin 6) (hi : 2 ≤ i.val) (hi' : i.val ≤ 4) :
    booleanSignedExprInputValue (q+1) (geSource N n q x) i =
      if (if h : i.val<4 then x ⟨2*n+(i.val-2),by dsimp [q1NodalGreenInputWidth]; omega⟩
        else booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
          ((q1NodalGreenEntryPrefix N n q).output 0)) then 1 else 0 := by
  change q1DyadicScalarInputValue (q+1) (fun k : Fin (q+2) =>
    geSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) = _
  rw [funext (ge_source_small N n q x i hi hi')]
  exact ge_small_decode q _

private theorem ge_source_literal (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (k : Fin (q+2)) :
    geSource N n q x ⟨5*(q+2)+k.val,by have := k.isLt; omega⟩ =
      if hb : k.val<q+1 then booleanWordEncode (q+1) (N*N) ⟨k.val,hb⟩ else false := by
  simp only [geSource,q1NodalGreenEntryExprSource,(ge_slot 5 q k).1,
    (ge_slot 5 q k).2]
  change booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
    (if hb : k.val<q+1 then
      if booleanWordEncode (q+1) (N*N) ⟨k.val,hb⟩ then q1NodalGreenEntryOne N n q
      else (q1NodalGreenEntryPrefix N n q).zero
    else (q1NodalGreenEntryPrefix N n q).zero) = _
  split_ifs with hb hbit
  · rw [ge_prefix_one]
    exact hbit.symm
  · rw [ge_prefix_zero]
    exact Bool.eq_false_iff.mpr hbit |>.symm
  · exact ge_prefix_zero N n q x

private theorem ge_source_literal_value (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (hq : 2*N.size ≤ q) :
    booleanSignedExprInputValue (q+1) (geSource N n q x) 5=(N*N:ℤ) := by
  change q1DyadicScalarInputValue (q+1) (fun k : Fin (q+2) =>
    geSource N n q x ⟨5*(q+2)+k.val,by have := k.isLt; omega⟩) = _
  rw [funext (ge_source_literal N n q x)]
  change booleanWordSignedValue (q+1)
    (fun k => if hb : k.val<q+1 then booleanWordEncode (q+1) (N*N) ⟨k.val,hb⟩ else false)
    (if hb : q+1<q+1 then booleanWordEncode (q+1) (N*N) ⟨q+1,hb⟩ else false)=_
  simp only [lt_self_iff_false,booleanWordSignedValue]
  have he : (fun k : Fin (q+1) => if hb : k.val<q+1 then
      booleanWordEncode (q+1) (N*N) ⟨k.val,hb⟩ else false)=booleanWordEncode (q+1) (N*N) := by
    funext k
    simp only [dif_pos k.isLt]
  rw [he]
  have hN := Nat.lt_size_self N
  have hNN : N*N<2^(q+1) := by
    have hh : N*N<(2^N.size)*(2^N.size) := by nlinarith [Nat.two_pow_pos N.size]
    have hp : (2:ℕ)^(2*N.size) ≤ 2^(q+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [two_mul,pow_add] at hp
    omega
  rw [boolean_word_encode_exact (q+1) (N*N) (Nat.size_le.mpr hNN)]
  norm_cast

private theorem ge_source_values (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (hq : 2*N.size ≤ q) :
    booleanSignedExprInputValue (q+1) (geSource N n q x) =
      ![q1CosWordExpected N n q (q1NodalGreenFrequency n x 0),
        q1CosWordExpected N n q (q1NodalGreenFrequency n x 1),
        if q1NodalGreenAlias n x 0 then 1 else 0,
        if q1NodalGreenAlias n x 1 then 1 else 0,
        if booleanWordLSBValue (q1NodalGreenInputWidth n) x=0 then 1 else 0,(N*N:ℤ)] := by
  funext i
  fin_cases i
  · exact ge_source_cos_value N n q x 0
  · exact ge_source_cos_value N n q x 1
  · simpa [q1NodalGreenAlias] using ge_source_small_value N n q x 2 (by decide) (by decide)
  · simpa [q1NodalGreenAlias] using ge_source_small_value N n q x 3 (by decide) (by decide)
  · change booleanSignedExprInputValue (q+1) (geSource N n q x) 4 =
      (if booleanWordLSBValue (q1NodalGreenInputWidth n) x=0 then 1 else 0)
    have h := ge_source_small_value N n q x 4 (by decide) (by decide)
    change booleanSignedExprInputValue (q+1) (geSource N n q x) 4 =
      (if booleanDAGValue (q1NodalGreenEntryPrefix N n q).graph x
        ((q1NodalGreenEntryPrefix N n q).output 0) then 1 else 0) at h
    rw [ge_prefix_bit] at h
    simpa only [decide_eq_true_eq] using h
  · exact ge_source_literal_value N n q x hq

private theorem ge_full_value (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size)) :
    q1NodalGreenEntryFullValue N p x =
      q1NodalGreenEntryIntegerRaw N p x+(2:ℤ)^(q1NodalGreenEntryScaleBits p) := by
  unfold q1NodalGreenEntryFullValue
  have hw : (fun k => booleanDAGValue (q1NodalGreenEntryFullProgram N p).graph x
      ((q1NodalGreenEntryFullProgram N p).output k)) =
      booleanSignedExprResult (q1NodalGreenEntryPrecision N p+1)
        (q1NodalGreenEntryExpr (q1NodalGreenEntryPrecision N p) (q1NodalGreenEntryScaleBits p))
        (geSource N N.size (q1NodalGreenEntryPrecision N p) x) := by
    funext k
    unfold q1NodalGreenEntryFullProgram
    rw [ge_append]
    rfl
  change booleanWordSignedValue _
    (fun i => (fun k => booleanDAGValue (q1NodalGreenEntryFullProgram N p).graph x
      ((q1NodalGreenEntryFullProgram N p).output k)) i.castSucc)
    ((fun k => booleanDAGValue (q1NodalGreenEntryFullProgram N p).graph x
      ((q1NodalGreenEntryFullProgram N p).output k)) (Fin.last _)) = _
  rw [hw]
  change booleanSignedExprValue _ _ _ = _
  rw [boolean_signed_expr_value,ge_source_values N N.size _ x (by dsimp [q1NodalGreenEntryPrecision]; omega)]
  rfl

private theorem ge_mul_error (x₁ x₂ y₁ y₂ M₁ M₂ e₁ e₂ : ℝ)
    (hx₁ : |x₁| ≤ M₁) (hy₂ : |y₂| ≤ M₂)
    (hx : |x₁-x₂| ≤ e₁) (hy : |y₁-y₂| ≤ e₂)
    (hM₁ : 0 ≤ M₁) (he₁ : 0 ≤ e₁) :
    |x₁*y₁-x₂*y₂| ≤ M₁*e₂+M₂*e₁ := by
  have hid : x₁*y₁-x₂*y₂=x₁*(y₁-y₂)+(x₁-x₂)*y₂ := by ring
  rw [hid]
  have h1 : |x₁*(y₁-y₂)| ≤ M₁*e₂ := by
    rw [abs_mul]
    exact mul_le_mul hx₁ hy (abs_nonneg _) hM₁
  have h2 : |(x₁-x₂)*y₂| ≤ e₁*M₂ := by
    rw [abs_mul]
    exact mul_le_mul hx hy₂ (abs_nonneg _) he₁
  linarith [abs_add_le (x₁*(y₁-y₂)) ((x₁-x₂)*y₂)]

private theorem ge_signed_bounds (c : ℝ) (e : Fin 2) (hc : -1 ≤ c ∧ c ≤ 1) :
    -1 ≤ q1NodalSignedCos c e ∧ q1NodalSignedCos c e ≤ 1 := by
  unfold q1NodalSignedCos
  split_ifs <;> constructor <;> linarith

private theorem ge_signed_error (c c' η : ℝ) (e : Fin 2) (hc : |c'-c| ≤ η) :
    |q1NodalSignedCos c' e-q1NodalSignedCos c e| ≤ η := by
  unfold q1NodalSignedCos
  split_ifs
  · exact hc
  · simpa only [neg_sub_neg,abs_sub_comm] using hc

private theorem ge_mu_v_lipschitz (c d c' d' η : ℝ)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (hc' : -1 ≤ c' ∧ c' ≤ 1) (hd' : -1 ≤ d' ∧ d' ≤ 1)
    (hη : 0 ≤ η) (hec : |c'-c| ≤ η) (hed : |d'-d| ≤ η) (e : Fin 2 × Fin 2) :
    |q1NodalAliasMu c' d' e-q1NodalAliasMu c d e| ≤ 4*η ∧
    |q1NodalAliasV c' d' e-q1NodalAliasV c d e| ≤ η := by
  have hx := ge_signed_bounds c e.1 hc
  have hy := ge_signed_bounds d e.2 hd
  have hx' := ge_signed_bounds c' e.1 hc'
  have hy' := ge_signed_bounds d' e.2 hd'
  have hex := ge_signed_error c c' η e.1 hec
  have hey := ge_signed_error d d' η e.2 hed
  have hp := ge_mul_error _ _ _ _ 1 1 η η (abs_le.mpr hx') (abs_le.mpr hy)
    hex hey (by norm_num) hη
  have hxerr := abs_le.mp hex
  have hyerr := abs_le.mp hey
  have hperr := abs_le.mp hp
  constructor
  · unfold q1NodalAliasMu
    dsimp only
    apply abs_le.mpr
    constructor <;> nlinarith
  · unfold q1NodalAliasV
    apply abs_le.mpr
    constructor <;> nlinarith

private theorem ge_cos_error (N : ℕ) [NeZero N] (q : ℕ) (k : Fin N) :
    |(q1AngleCosineNumerator N k q q q : ℝ)/(2:ℝ)^q-q1AliasCos N k| ≤
      (13/4:ℝ)/(2:ℝ)^q := by
  have h := q1_angle_cosine_error N k q q q
  have he : 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)=(13/4:ℝ)/(2:ℝ)^q := by
    rw [pow_add]
    norm_num
    ring
  rwa [he] at h

private theorem ge_inverse_protection (a b τ δ : ℝ)
    (hτ : 0<τ) (hδ : 0 ≤ δ) (ha : τ ≤ a)
    (he : |b-a| ≤ δ) (hd : δ ≤ τ/2) :
    τ/2 ≤ b ∧ 0 ≤ (τ/4)/b ∧ (τ/4)/b ≤ 1/2 ∧
    |(τ/4)/b-(τ/4)/a| ≤ δ/(2*τ) := by
  have hb : τ/2 ≤ b := by have := (abs_le.mp he).1; linarith
  have hap : 0<a := hτ.trans_le ha
  have hbp : 0<b := by linarith
  have hp : τ^2/2 ≤ a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  refine ⟨hb, div_nonneg (by linarith) hbp.le, ?_, ?_⟩
  · apply (div_le_iff₀ hbp).2; linarith
  · calc
      |(τ/4)/b-(τ/4)/a| = (τ/4)*|b-a|/(a*b) := by
        rw [show (τ/4)/b-(τ/4)/a = -(τ/4)*(b-a)/(a*b) by
          field_simp; ring]
        rw [abs_div, abs_mul, abs_neg, abs_of_pos (by linarith : 0<τ/4),
          abs_of_pos (mul_pos hap hbp)]
      _ ≤ (τ/4)*δ/(a*b) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by linarith))
          (mul_pos hap hbp).le
      _ ≤ (τ/4)*δ/(τ^2/2) :=
        div_le_div_of_nonneg_left (mul_nonneg (by linarith) hδ)
          (by positivity) hp
      _ = δ/(2*τ) := by field_simp; ring

private theorem ge_valid_frequency (N : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) (i : Fin 2) :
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

private theorem ge_valid_alias (N : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) (i : Fin 2) :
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

private def geM (q : ℕ) (C1 C2 : ℤ) (e : Fin 2 × Fin 2) : ℤ :=
  (2:ℤ)^(2*q+2)-(2:ℤ)^q*((1-2*(if e.1=1 then 1 else 0:ℤ))*C1+
    (1-2*(if e.2=1 then 1 else 0:ℤ))*C2)-
    2*((1-2*(if e.1=1 then 1 else 0:ℤ))*C1)*((1-2*(if e.2=1 then 1 else 0:ℤ))*C2)

private theorem ge_signed_fraction (C : ℤ) (a : ℝ) (e : Fin 2) :
    q1NodalSignedCos ((C:ℝ)/a) e=
      (((1-2*(if e=1 then 1 else 0:ℤ))*C:ℤ):ℝ)/a := by
  fin_cases e
  · norm_num [q1NodalSignedCos]
  · norm_num [q1NodalSignedCos]
    ring

private theorem ge_M_cast (q : ℕ) (C1 C2 : ℤ) (e : Fin 2 × Fin 2) :
    (geM q C1 C2 e:ℝ)=
      (3/2:ℝ)*((2:ℝ)^q)^2*
        q1NodalAliasMu ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e := by
  unfold geM q1NodalAliasMu
  simp only [ge_signed_fraction]
  push_cast
  rw [show (2:ℝ)^(2*q+2)=((2:ℝ)^q)^2*4 by
    rw [pow_add,Nat.mul_comm 2 q,pow_mul]; norm_num]
  field_simp
  ring

attribute [local irreducible] booleanSignedRatio

private theorem ge_expr_parse (q s : ℕ) (C1 C2 z A : ℤ) (e : Fin 2 × Fin 2) :
    booleanSignedExprEval ![C1,C2,if e.1=1 then 1 else 0,if e.2=1 then 1 else 0,z,A]
      (q1NodalGreenEntryQuotientExpr q s) =
      booleanSignedRatio ((1-z)*((2:ℤ)^(2*q+s)*3))
        (8*((1-z)*(A*geM q C1 C2 e))+z) := by
  simp only [q1NodalGreenEntryQuotientExpr,q1NodalGreenExprActive,q1NodalGreenExprM,
    q1NodalGreenExprX,q1NodalGreenExprY,q1NodalGreenExprSign,q1NodalGreenExprSub,
    booleanSignedExprEval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  have h4 : (![C1,C2,if e.1=1 then 1 else 0,if e.2=1 then 1 else 0,z,A] : Fin 6 → ℤ) 4=z := rfl
  have h5 : (![C1,C2,if e.1=1 then 1 else 0,if e.2=1 then 1 else 0,z,A] : Fin 6 → ℤ) 5=A := rfl
  rw [h4,h5]
  rcases e with ⟨e,f⟩
  fin_cases e <;> fin_cases f <;>
    congr 1 <;> norm_num [geM] <;> ring

private theorem gw_zero (w : ℕ) (a : Reg w) :
    booleanWordLSBValue w a=0 ↔ ∀ j, a j=false := by
  rw [boolean_word_lsb_value]
  constructor
  · intro h j
    have hj := (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
    cases hb : a j
    · rfl
    · simp [hb] at hj
  · intro h
    simp [h]

private theorem ge_valid_zero (N : ℕ) [NeZero N] (j l : Fin N) (e : Fin 2 × Fin 2) :
    booleanWordLSBValue (q1NodalGreenInputWidth N.size) (q1NodalGreenInput N j l e)=0 ↔
      ((j,l)=(0,0) ∧ e=(0,0)) := by
  rw [gw_zero]
  constructor
  · intro h
    have hjw : ∀ i, booleanWordEncode N.size j.val i=false := by
      intro i
      have hi := h ⟨i.val,by have := i.isLt; dsimp [q1NodalGreenInputWidth]; omega⟩
      simpa only [q1NodalGreenInput,dif_pos i.isLt] using hi
    have hlw : ∀ i, booleanWordEncode N.size l.val i=false := by
      intro i
      have hi := h ⟨N.size+i.val,by have := i.isLt; dsimp [q1NodalGreenInputWidth]; omega⟩
      have hh : ¬N.size+i.val<N.size := by omega
      have hh' : N.size+i.val<2*N.size := by have := i.isLt; omega
      simpa only [q1NodalGreenInput,dif_neg hh,dif_pos hh',Nat.add_sub_cancel_left] using hi
    have hjv := (gw_zero N.size _).mpr hjw
    have hlv := (gw_zero N.size _).mpr hlw
    rw [boolean_word_encode_exact N.size j.val (Nat.size_le_size (Nat.le_of_lt j.isLt))] at hjv
    rw [boolean_word_encode_exact N.size l.val (Nat.size_le_size (Nat.le_of_lt l.isLt))] at hlv
    have ha := h ⟨2*N.size,by dsimp [q1NodalGreenInputWidth]; omega⟩
    have hb := h ⟨2*N.size+1,by dsimp [q1NodalGreenInputWidth]; omega⟩
    have hha : ¬2*N.size<N.size := by omega
    have hhb : ¬2*N.size+1<N.size := by omega
    have hhc : ¬2*N.size+1<2*N.size := by omega
    have hself : ¬2*N.size<2*N.size := Nat.lt_irrefl _
    simp only [q1NodalGreenInput,dif_neg hha,dif_neg hself,ite_true] at ha
    simp only [q1NodalGreenInput,dif_neg hhb,dif_neg hhc,show ¬2*N.size+1=2*N.size by omega,ite_false] at hb
    have hane : e.1≠1 := by
      intro he
      simp [he] at ha
    have hbne : e.2≠1 := by
      intro he
      simp [he] at hb
    have hav : e.1.val=0 := by
      have ht := e.1.isLt
      have hn : e.1.val≠1 := fun he => hane (Fin.ext he)
      omega
    have hbv : e.2.val=0 := by
      have ht := e.2.isLt
      have hn : e.2.val≠1 := fun he => hbne (Fin.ext he)
      omega
    exact ⟨Prod.ext (Fin.ext hjv) (Fin.ext hlv),Prod.ext (Fin.ext hav) (Fin.ext hbv)⟩
  · rintro ⟨hjl,he⟩ i
    have hj : j=0 := congrArg Prod.fst hjl
    have hl : l=0 := congrArg Prod.snd hjl
    subst j
    subst l
    subst e
    have hzero : ∀ k : Fin N.size, booleanWordEncode N.size 0 k=false := by
      apply (gw_zero N.size _).mp
      rw [boolean_word_encode_value]
      simp
    unfold q1NodalGreenInput
    split_ifs <;> simp only [Fin.val_zero,hzero,Fin.zero_ne_one,decide_false]


private theorem gg_cos_square_gap (N : ℕ) [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    4/(N:ℝ)^2 ≤ 1-(q1AliasCos N k)^2 := by
  have hs := q1_frequency_sin_lower N k hk
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hs0 : 0 ≤ Real.sin (Real.pi*(k.val:ℝ)/(N:ℝ)) :=
    (by positivity : (0:ℝ) ≤ 2/(N:ℝ)).trans hs
  have hs2 := mul_le_mul hs hs (by positivity : (0:ℝ) ≤ 2/(N:ℝ)) hs0
  have htr := Real.sin_sq_add_cos_sq (Real.pi*(k.val:ℝ)/(N:ℝ))
  change _ + (q1AliasCos N k)^2 = 1 at htr
  have he : (2/(N:ℝ))*(2/(N:ℝ)) = 4/(N:ℝ)^2 := by ring
  rw [he] at hs2
  nlinarith

private theorem gg_signed_bounds (c : ℝ) (e : Fin 2) (hc : -1 ≤ c ∧ c ≤ 1) :
    -1 ≤ q1NodalSignedCos c e ∧ q1NodalSignedCos c e ≤ 1 := by
  unfold q1NodalSignedCos
  split_ifs <;> constructor <;> linarith

private theorem gg_signed_square (c : ℝ) (e : Fin 2) :
    (q1NodalSignedCos c e)^2 = c^2 := by
  unfold q1NodalSignedCos
  split_ifs <;> ring

private theorem gg_mu_gap_generic (x y t : ℝ) (ht : 0 ≤ t)
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (hgap : 4*t ≤ 1-x^2 ∨ 4*t ≤ 1-y^2) :
    t ≤ (2/3:ℝ)*(4-x-y-2*x*y) := by
  rcases hgap with hg | hg
  · have hm1 := mul_nonneg (sub_nonneg.mpr hx.2) (by linarith : 0 ≤ 1+y)
    have hm2 := mul_nonneg (sub_nonneg.mpr hy.2) (by linarith : 0 ≤ 2+x)
    nlinarith [sq_nonneg (1-x)]
  · have hm1 := mul_nonneg (sub_nonneg.mpr hy.2) (by linarith : 0 ≤ 1+x)
    have hm2 := mul_nonneg (sub_nonneg.mpr hx.2) (by linarith : 0 ≤ 2+y)
    nlinarith [sq_nonneg (1-y)]

private theorem gg_g_gap_generic (A B t : ℝ)
    (hA : 0 ≤ A ∧ A ≤ 1) (hB : 0 ≤ B ∧ B ≤ 1)
    (hgap : 4*t ≤ A ∨ 4*t ≤ B) :
    t ≤ A+B-(4/3:ℝ)*A*B := by
  have hp1 := mul_nonneg hA.1 (sub_nonneg.mpr hB.2)
  have hp2 := mul_nonneg hB.1 (sub_nonneg.mpr hA.2)
  rcases hgap with hg | hg <;> nlinarith

private theorem gg_actual_gaps (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j,l) ≠ (0,0)) :
    (∀ e : Fin 2 × Fin 2,
      1/(N:ℝ)^2 ≤ q1NodalAliasMu (q1AliasCos N j) (q1AliasCos N l) e) ∧
    1/(N:ℝ)^2 ≤ q1NodalAliasG (q1AliasCos N j) (q1AliasCos N l) := by
  have hj : -1 ≤ q1AliasCos N j ∧ q1AliasCos N j ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hl : -1 ≤ q1AliasCos N l ∧ q1AliasCos N l ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hnon : j ≠ 0 ∨ l ≠ 0 := by
    by_cases h : j=0
    · right
      intro hh
      exact hne (Prod.ext h hh)
    · exact Or.inl h
  have hg : 4*(1/(N:ℝ)^2) ≤ 1-(q1AliasCos N j)^2 ∨
      4*(1/(N:ℝ)^2) ≤ 1-(q1AliasCos N l)^2 := by
    rcases hnon with h | h
    · exact Or.inl (by simpa only [mul_one_div] using gg_cos_square_gap N j h)
    · exact Or.inr (by simpa only [mul_one_div] using gg_cos_square_gap N l h)
  constructor
  · intro e
    exact gg_mu_gap_generic _ _ _ (by positivity)
      (gg_signed_bounds _ e.1 hj) (gg_signed_bounds _ e.2 hl)
      (by simpa only [gg_signed_square] using hg)
  · have hA : 0 ≤ 1-(q1AliasCos N j)^2 ∧ 1-(q1AliasCos N j)^2 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (q1AliasCos N j)]
    have hB : 0 ≤ 1-(q1AliasCos N l)^2 ∧ 1-(q1AliasCos N l)^2 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (q1AliasCos N l)]
    exact gg_g_gap_generic _ _ _ hA hB hg



private theorem gg_actual_fine_gap (N : ℕ) [NeZero N] (j l : Fin N)
    (e : Fin 2 × Fin 2) (hne : ¬ ((j,l)=(0,0) ∧ e=(0,0))) :
    1/(N:ℝ)^2 ≤ q1NodalAliasMu (q1AliasCos N j) (q1AliasCos N l) e := by
  by_cases hk : (j,l)=(0,0)
  · have hj : j=0 := congrArg Prod.fst hk
    have hl : l=0 := congrArg Prod.snd hk
    subst j; subst l
    have he : e ≠ (0,0) := fun h => hne ⟨rfl,h⟩
    have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    have hNpos : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
    have hN2 : (1:ℝ) ≤ (N:ℝ)^2 := by nlinarith
    have hg : 1/(N:ℝ)^2 ≤ 1 := (div_le_one (sq_pos_of_pos hNpos)).2 hN2
    rcases e with ⟨e,f⟩
    fin_cases e <;> fin_cases f <;>
      norm_num [q1AliasCos,q1NodalAliasMu,q1NodalSignedCos] at * <;> linarith
  · exact (gg_actual_gaps N j l hk).1 e

private theorem gg_scalar_range (N : ℕ) [NeZero N] (j l : Fin N)
    (e : Fin 2 × Fin 2) :
    0 ≤ q1NodalGreenScalar N j l e ∧ q1NodalGreenScalar N j l e ≤ 1/4 := by
  unfold q1NodalGreenScalar
  split_ifs with hz
  · norm_num
  · have hg := gg_actual_fine_gap N j l e hz
    have hNpos : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
    have hμpos : 0 < q1NodalAliasMu (q1AliasCos N j) (q1AliasCos N l) e :=
      lt_of_lt_of_le (by positivity) hg
    constructor
    · exact div_nonneg (by unfold q1RitzMeshScale; positivity) hμpos.le
    · apply (div_le_iff₀ hμpos).2
      have hκ : q1RitzMeshScale N = (1/(N:ℝ)^2)/4 := by
        unfold q1RitzMeshScale
        push_cast
        field_simp
        ring
      rw [hκ]
      nlinarith


private theorem ge_floor_protection (s : ℕ) (P D : ℤ) (hP : 0 ≤ P) (hD : 0<D)
    (hh : (P:ℝ)/(D:ℝ) ≤ 1/2) :
    let K : ℤ := (2:ℤ)^s*P/D
    0 ≤ K ∧ (K:ℝ)/(2:ℝ)^s ≤ 1/2 ∧
    0 ≤ (P:ℝ)/(D:ℝ)-(K:ℝ)/(2:ℝ)^s ∧
    (P:ℝ)/(D:ℝ)-(K:ℝ)/(2:ℝ)^s ≤ 1/(2:ℝ)^s := by
  dsimp only
  let A : ℤ := (2:ℤ)^s*P
  have hid := Int.mul_ediv_add_emod A D
  have hlo := Int.emod_nonneg A (ne_of_gt hD)
  have hhi := Int.emod_lt_of_pos A hD
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  have hS : (0:ℝ)<(2:ℝ)^s := by positivity
  have hr0 : (0:ℝ) ≤ (A%D:ℤ) := by exact_mod_cast hlo
  have hr1 : ((A%D:ℤ):ℝ) ≤ (D:ℝ) := by exact_mod_cast hhi.le
  have hidR : (D:ℝ)*((A/D:ℤ):ℝ)+((A%D:ℤ):ℝ)=(2:ℝ)^s*(P:ℝ) := by
    exact_mod_cast hid
  have he : (P:ℝ)/(D:ℝ)-((A/D:ℤ):ℝ)/(2:ℝ)^s=
      ((A%D:ℤ):ℝ)/((2:ℝ)^s*(D:ℝ)) := by
    apply (eq_div_iff (ne_of_gt (mul_pos hS hDR))).2
    field_simp
    nlinarith only [hidR]
  have hzero : 0 ≤ (P:ℝ)/(D:ℝ)-((A/D:ℤ):ℝ)/(2:ℝ)^s := by
    rw [he]; exact div_nonneg hr0 (mul_pos hS hDR).le
  have herr : (P:ℝ)/(D:ℝ)-((A/D:ℤ):ℝ)/(2:ℝ)^s ≤ 1/(2:ℝ)^s := by
    rw [he]
    apply (div_le_iff₀ (mul_pos hS hDR)).2
    calc
      ((A%D:ℤ):ℝ) ≤ (D:ℝ) := hr1
      _ = (1/(2:ℝ)^s)*((2:ℝ)^s*(D:ℝ)) := by field_simp
  refine ⟨Int.ediv_nonneg (mul_nonneg (by positivity) hP) hD.le, ?_, hzero, herr⟩
  linarith

private theorem ge_precision (N : ℕ) [NeZero N] (p : ℕ) :
    let q := q1NodalGreenEntryPrecision N p
    let s := q1NodalGreenEntryScaleBits p
    let δ := (13:ℝ)/(2:ℝ)^q
    δ ≤ (1/(N:ℝ)^2)/2 ∧
      δ/(2*(1/(N:ℝ)^2))+1/(2:ℝ)^s ≤ 1/(2:ℝ)^p := by
  dsimp only
  let A := (2:ℝ)^N.size
  let P := (2:ℝ)^p
  have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hA : (N:ℝ) ≤ A := by
    dsimp only [A]
    exact_mod_cast (Nat.lt_size_self N).le
  have hA0 : 0<A := by positivity
  have hP0 : 0<P := by positivity
  have hN0 : 0<(N:ℝ) := lt_of_lt_of_le (by norm_num) hN
  have hN2 : (N:ℝ)^2 ≤ A^2 := pow_le_pow_left₀ (by positivity) hA 2
  have hq : (2:ℝ)^(q1NodalGreenEntryPrecision N p)=P*A^2*256 := by
    simp only [q1NodalGreenEntryPrecision,show 2*N.size=N.size*2 by omega,pow_add,pow_mul]
    norm_num
    rfl
  have hs : (2:ℝ)^(q1NodalGreenEntryScaleBits p)=P*4 := by
    simp only [q1NodalGreenEntryScaleBits,pow_add]
    norm_num
    rfl
  rw [hq,hs]
  change 13/(P*A^2*256) ≤ (1/(N:ℝ)^2)/2 ∧
    13/(P*A^2*256)/(2*(1/(N:ℝ)^2))+1/(P*4) ≤ 1/P
  constructor
  · rw [div_div]
    apply (div_le_div_iff₀ (by positivity : 0<P*A^2*256)
      (by positivity : 0<(N:ℝ)^2*2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ A^2)]
  · have he : 13/(P*A^2*256)/(2*(1/(N:ℝ)^2))+1/(P*4) =
        (13*(N:ℝ)^2+(128:ℝ)*A^2)/(512*P*A^2) := by
      field_simp
      ring
    rw [he]
    apply (div_le_div_iff₀ (by positivity : 0<(512:ℝ)*P*A^2) hP0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hN2 hP0.le]


private theorem ge_cos_label (N : ℕ) [NeZero N] (k : Fin N) (q : ℕ) :
    q1CosWordExpected N N.size q (booleanWordEncode N.size k.val)=q1AngleCosineNumerator N k q q q := by
  rw [←q1_cos_word_value,q1_cos_word_label]

private theorem ge_integer_parse (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2) :
    let q := q1NodalGreenEntryPrecision N p
    let s := q1NodalGreenEntryScaleBits p
    let z : ℤ := if (j,l)=(0,0) ∧ e=(0,0) then 1 else 0
    q1NodalGreenEntryInteger N p j l e=
      booleanSignedRatio ((1-z)*((2:ℤ)^(2*q+s)*3))
        (8*((1-z)*((N*N:ℤ)*geM q (q1AngleCosineNumerator N j q q q)
          (q1AngleCosineNumerator N l q q q) e))+z) := by
  dsimp only
  unfold q1NodalGreenEntryInteger q1NodalGreenEntryIntegerRaw
  simp only [ge_valid_frequency,ge_valid_alias,Matrix.cons_val_zero,Matrix.cons_val_one,
    ge_cos_label,decide_eq_true_eq,ge_valid_zero]
  exact ge_expr_parse _ _ _ _ _ _ _

private theorem ge_ratio_positive (P D : ℤ) (hD : 0<D) :
    booleanSignedRatio P D=P/D := by
  unfold booleanSignedRatio
  rw [if_neg (not_lt.mpr hD.le),Int.natCast_natAbs,abs_of_pos hD]

private theorem ge_quotient_fraction (N q : ℕ) [NeZero N] (C1 C2 : ℤ) (e : Fin 2 × Fin 2)
    (hμ : 0<q1NodalAliasMu ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e) :
    (0<8*(N*N:ℤ)*geM q C1 C2 e) ∧
      ((3*(2:ℤ)^(2*q):ℤ):ℝ)/((8*(N*N:ℤ)*geM q C1 C2 e:ℤ):ℝ)=
        q1RitzMeshScale N/q1NodalAliasMu ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e := by
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hM : (0:ℝ)<(geM q C1 C2 e:ℝ) := by
    rw [ge_M_cast]
    positivity
  constructor
  · have hp : (0:ℝ)<8*(N*N:ℝ)*(geM q C1 C2 e:ℝ) := by positivity
    exact_mod_cast hp
  · push_cast
    rw [ge_M_cast]
    unfold q1RitzMeshScale
    push_cast
    rw [show (2:ℝ)^(2*q)=((2:ℝ)^q)^2 by rw [Nat.mul_comm 2 q,pow_mul]]
    field_simp
    ring


attribute [local irreducible] Int.ediv q1AngleCosineNumerator q1NodalGreenEntryInteger

private theorem ge_integer_certificate (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N)
    (e : Fin 2 × Fin 2) :
    let K := q1NodalGreenEntryInteger N p j l e
    let S := (2:ℝ)^(q1NodalGreenEntryScaleBits p)
    0 ≤ K ∧ (K:ℝ)/S ≤ 1/2 ∧
      |(K:ℝ)/S-q1NodalGreenScalar N j l e| ≤ 1/(2:ℝ)^p ∧
      ((j,l)=(0,0) ∧ e=(0,0) → K=0) := by
  dsimp only
  let q := q1NodalGreenEntryPrecision N p
  let s := q1NodalGreenEntryScaleBits p
  by_cases hz : (j,l)=(0,0) ∧ e=(0,0)
  · have hK : q1NodalGreenEntryInteger N p j l e=0 := by
      rw [ge_integer_parse]
      rw [if_pos hz]
      norm_num only
      unfold booleanSignedRatio
      norm_num
    simp only [hK,q1NodalGreenScalar,if_pos hz,Int.cast_zero,zero_div,sub_self,abs_zero]
    norm_num
  · let C1 := q1AngleCosineNumerator N j q q q
    let C2 := q1AngleCosineNumerator N l q q q
    let a := q1NodalAliasMu (q1AliasCos N j) (q1AliasCos N l) e
    let b := q1NodalAliasMu ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e
    let τ := (1:ℝ)/(N:ℝ)^2
    let δ := (13:ℝ)/(2:ℝ)^q
    have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
    have hτ : 0<τ := by dsimp [τ]; positivity
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have ha : τ ≤ a := gg_actual_fine_gap N j l e hz
    have he : |b-a| ≤ δ := by
      have h := (ge_mu_v_lipschitz (q1AliasCos N j) (q1AliasCos N l)
        ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) ((13/4:ℝ)/(2:ℝ)^q)
        ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
        ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
        (q1_angle_cosine_bounds N j q q q) (q1_angle_cosine_bounds N l q q q)
        (by positivity) (ge_cos_error N q j) (ge_cos_error N q l) e).1
      have hco : 4*((13/4:ℝ)/(2:ℝ)^q)=δ := by dsimp [δ]; ring
      rwa [hco] at h
    have hp := ge_precision N p
    dsimp only at hp
    have hi := ge_inverse_protection a b τ δ hτ hδ ha he hp.1
    have hb : 0<b := by linarith [hi.1]
    have hκ : q1RitzMeshScale N=τ/4 := by
      unfold q1RitzMeshScale τ
      push_cast
      field_simp
      ring
    let P : ℤ := 3*(2:ℤ)^(2*q)
    let D : ℤ := 8*(N*N:ℤ)*geM q C1 C2 e
    have hpd := ge_quotient_fraction N q C1 C2 e hb
    have hD : 0<D := hpd.1
    have hfrac : (P:ℝ)/(D:ℝ)=(τ/4)/b := by
      exact hpd.2.trans (by rw [hκ])
    have hf := ge_floor_protection s P D (by dsimp [P]; positivity) hD
      (by rw [hfrac]; exact hi.2.2.1)
    dsimp only at hf
    have hK : q1NodalGreenEntryInteger N p j l e=(2:ℤ)^s*P/D := by
      rw [ge_integer_parse]
      rw [if_neg hz]
      simp only [sub_zero,one_mul,add_zero]
      rw [ge_ratio_positive _ _ (by simpa only [D,mul_assoc] using hD)]
      have hn : (2:ℤ)^(2*q+s)*3=(2:ℤ)^s*P := by
        dsimp only [P]
        rw [pow_add]
        ring
      have hd : 8*((N*N:ℤ)*geM q C1 C2 e)=D := by
        dsimp only [D]
        ring
      rw [hn,hd]
    rw [hK]
    refine ⟨hf.1,hf.2.1,?_,by intro h; exact (hz h).elim⟩
    have hscl : q1NodalGreenScalar N j l e=(τ/4)/a := by
      simp only [q1NodalGreenScalar,hz,if_false,hκ]
      rfl
    rw [hscl]
    have hfloor : |(((2:ℤ)^s*P/D:ℤ):ℝ)/(2:ℝ)^s-(τ/4)/b| ≤ 1/(2:ℝ)^s := by
      rw [←hfrac,abs_sub_comm,abs_of_nonneg hf.2.2.1]
      exact hf.2.2.2
    calc
      _ ≤ |(((2:ℤ)^s*P/D:ℤ):ℝ)/(2:ℝ)^s-(τ/4)/b|+
          |(τ/4)/b-(τ/4)/a| := abs_sub_le _ _ _
      _ ≤ 1/(2:ℝ)^s+δ/(2*τ) := add_le_add hfloor hi.2.2.2
      _ ≤ 1/(2:ℝ)^p := by linarith [hp.2]

private theorem ge_low_nat (W m : ℕ) (hm : m ≤ W) (a : Reg (W+1)) (z : ℤ)
    (hz : 0 ≤ z) (hfit : z<(2:ℤ)^m)
    (hv : booleanWordSignedValue W (fun k => a k.castSucc) (a (Fin.last W))=z) :
    ((bitVecEquiv m (fun j => a ⟨(Fin.rev j).val,by have := (Fin.rev j).isLt; omega⟩)).val : ℤ)=z := by
  have habs : (booleanWordLSBValue W (fun k => a k.castSucc) : ℤ)=z := by
    have hh := congrArg abs hv
    rw [abs_of_nonneg hz] at hh
    cases hs : a (Fin.last W)
    · simpa only [booleanWordSignedValue,hs,Bool.false_eq_true,ite_false,
        abs_of_nonneg (Int.natCast_nonneg _)] using hh
    · simpa only [booleanWordSignedValue,hs,ite_true,abs_neg,
        abs_of_nonneg (Int.natCast_nonneg _)] using hh
  have hlt : booleanWordLSBValue W (fun k => a k.castSucc)<2^m := by
    rw [←habs] at hfit
    exact_mod_cast hfit
  have hlo := boolean_signed_word_low_magnitude W m hm a
  rw [Nat.mod_eq_of_lt hlt] at hlo
  have ho : (bitVecEquiv m (fun j => a ⟨(Fin.rev j).val,by have := (Fin.rev j).isLt; omega⟩)).val =
      booleanWordLSBValue m (fun k => booleanSignedWordLow W m hm a k.castSucc) := by
    unfold booleanWordLSBValue
    congr 2
    funext k
    simp only [booleanSignedWordLow,Fin.snoc_castSucc]
  rw [ho,hlo,habs]


private theorem ge_threshold_mean (s : ℕ) (z : ℤ) (hz : 0 ≤ z)
    (hu : (z:ℝ)/(2:ℝ)^s ≤ 1/2) :
    let T := z+(2:ℤ)^s
    0 ≤ T ∧ T<(2:ℤ)^(s+1) ∧
    ((bitVecEquiv (s+1) (q1NodalGreenThresholdWord s z)).val:ℤ)=T ∧
    q1ComparisonValue (s+1) (q1NodalGreenThresholdWord s z)=(z:ℝ)/(2:ℝ)^s := by
  dsimp only
  have hp : (0:ℝ)<(2:ℝ)^s := by positivity
  have hlo : 0 ≤ z+(2:ℤ)^s := by positivity
  have hhalf : (z:ℝ) ≤ (1/2:ℝ)*(2:ℝ)^s := (div_le_iff₀ hp).mp hu
  have hhiR : (z:ℝ)+(2:ℝ)^s<(2:ℝ)^(s+1) := by
    rw [pow_succ]
    nlinarith
  have hhi : z+(2:ℤ)^s<(2:ℤ)^(s+1) := by exact_mod_cast hhiR
  have hn : (z+(2:ℤ)^s).toNat<2^(s+1) := by
    have hc : ((z+(2:ℤ)^s).toNat:ℤ)<((2^(s+1):ℕ):ℤ) := by
      simpa only [Int.toNat_of_nonneg hlo,Nat.cast_pow,Nat.cast_ofNat] using hhi
    exact_mod_cast hc
  have hv : ((bitVecEquiv (s+1) (q1NodalGreenThresholdWord s z)).val:ℤ)=z+(2:ℤ)^s := by
    simp only [q1NodalGreenThresholdWord,Equiv.apply_symm_apply]
    rw [Nat.mod_eq_of_lt hn,Int.toNat_of_nonneg hlo]
  refine ⟨hlo,hhi,hv,?_⟩
  have hvR : ((bitVecEquiv (s+1) (q1NodalGreenThresholdWord s z)).val:ℝ)=
      (z:ℝ)+(2:ℝ)^s := by exact_mod_cast hv
  unfold q1ComparisonValue
  rw [hvR]
  push_cast
  rw [pow_succ]
  field_simp
  ring


private def geWord {M O : ℕ} (P : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun i => booleanDAGValue P.graph x (P.output i)

private theorem ge_threshold_of_value (N p : ℕ) (x : Reg (q1NodalGreenInputWidth N.size))
    (z : ℤ) (hz : 0 ≤ z) (hu : (z:ℝ)/(2:ℝ)^(q1NodalGreenEntryScaleBits p) ≤ 1/2)
    (hv : q1NodalGreenEntryFullValue N p x=z+(2:ℤ)^(q1NodalGreenEntryScaleBits p)) :
    q1NodalGreenEntryResult N p x=q1NodalGreenThresholdWord (q1NodalGreenEntryScaleBits p) z := by
  let s := q1NodalGreenEntryScaleBits p
  let m := q1NodalGreenEntryThresholdBits p
  let W := booleanSignedExprWidth (q1NodalGreenEntryPrecision N p+1)
    (q1NodalGreenEntryExpr (q1NodalGreenEntryPrecision N p) s)
  let a := geWord (q1NodalGreenEntryFullProgram N p) x
  have hm : m ≤ W := by
    dsimp only [m,W,s]
    change p+3 ≤ max
      (booleanSignedExprWidth (q1NodalGreenEntryPrecision N p+1)
        (q1NodalGreenEntryQuotientExpr (q1NodalGreenEntryPrecision N p) (q1NodalGreenEntryScaleBits p)))
      (p+3)+1
    exact (Nat.le_max_right _ _).trans (Nat.le_succ _)
  have ht := ge_threshold_mean s z hz hu
  dsimp only at ht
  have hlo := ge_low_nat W m hm a _ ht.1 ht.2.1 hv
  apply (bitVecEquiv m).injective
  apply Fin.ext
  apply Int.natCast_inj.mp
  unfold q1NodalGreenEntryResult q1NodalGreenEntryProgram
  dsimp only
  change ((bitVecEquiv m (fun j => a ⟨(Fin.rev j).val,by
    have hi : (Fin.rev j).val<W := (Fin.rev j).isLt.trans_le hm
    exact Nat.lt_succ_of_lt hi⟩)).val:ℤ)=_
  exact hlo.trans ht.2.2.1.symm

theorem q1_nodal_green_entry_word :
  ∀ (N : ℕ) [NeZero N] (p : ℕ),
    (∀ x : Reg (q1NodalGreenInputWidth N.size),
      q1NodalGreenEntryFullValue N p x =
        q1NodalGreenEntryIntegerRaw N p x+(2:ℤ)^(q1NodalGreenEntryScaleBits p)) ∧
    (∀ (j l : Fin N) (e : Fin 2 × Fin 2),
      q1NodalGreenEntryResult N p (q1NodalGreenInput N j l e) =
        q1NodalGreenThresholdWord (q1NodalGreenEntryScaleBits p)
          (q1NodalGreenEntryInteger N p j l e)) := by
  intro N _ p
  refine ⟨ge_full_value N p,?_⟩
  intro j l e
  have hc := ge_integer_certificate N p j l e
  dsimp only at hc
  exact ge_threshold_of_value N p _ _ hc.1 hc.2.1 (by
    simpa only [q1NodalGreenEntryInteger] using ge_full_value N p (q1NodalGreenInput N j l e))

theorem q1_nodal_green_entry_signal_error :
  ∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e : Fin 2 × Fin 2),
    let y := q1ComparisonValue (q1NodalGreenEntryThresholdBits p)
      (q1NodalGreenEntryResult N p (q1NodalGreenInput N j l e))
    |y-q1NodalGreenScalar N j l e| ≤ 1/(2:ℝ)^p ∧
    0 ≤ q1NodalGreenScalar N j l e ∧ q1NodalGreenScalar N j l e ≤ 1/4 ∧
    0 ≤ y ∧ y ≤ 1/2 ∧
    ((j,l)=(0,0) ∧ e=(0,0) → y=0) := by
  intro N _ p j l e
  dsimp only
  have hc := ge_integer_certificate N p j l e
  dsimp only at hc
  have hw := (q1_nodal_green_entry_word N p).2 j l e
  rw [hw]
  have hm := (ge_threshold_mean (q1NodalGreenEntryScaleBits p)
    (q1NodalGreenEntryInteger N p j l e) hc.1 hc.2.1).2.2.2
  change q1ComparisonValue (q1NodalGreenEntryThresholdBits p)
    (q1NodalGreenThresholdWord (q1NodalGreenEntryScaleBits p) (q1NodalGreenEntryInteger N p j l e)) = _ at hm
  rw [hm]
  have hr := gg_scalar_range N j l e
  refine ⟨hc.2.2.1,hr.1,hr.2,div_nonneg (by exact_mod_cast hc.1) (by positivity),hc.2.1,?_⟩
  intro hz
  rw [hc.2.2.2 hz]
  norm_num

/-- Literal source values of the actual native cosine/alias prefix. This narrow
readback API exposes no supplied numerical graph or cosine promise. -/
theorem q1_nodal_green_literal_source_values (N : ℕ) [NeZero N]
    (k l : Fin N) (e : Fin 2) (q : ℕ) :
    let x := q1NodalGreenInput N k l (0,e)
    let src := fun j => booleanDAGValue (q1NodalGreenEntryPrefix N N.size q).graph x
      (q1NodalGreenEntryExprSource N N.size q j)
    let v := booleanSignedExprInputValue (q+1) src
    v 0 = q1AngleCosineNumerator N k q q q ∧
    v 1 = q1AngleCosineNumerator N l q q q ∧
    v 3 = if e=1 then 1 else 0 := by
  let x := q1NodalGreenInput N k l (0,e)
  let v := booleanSignedExprInputValue (q+1) (geSource N N.size q x)
  have hv0 : v 0 = q1AngleCosineNumerator N k q q q := by
    have h := ge_source_cos_value N N.size q x (0 : Fin 2)
    change v 0 = _ at h
    rw [ge_valid_frequency] at h
    simpa only [Matrix.cons_val_zero,ge_cos_label] using h
  have hv1 : v 1 = q1AngleCosineNumerator N l q q q := by
    have h := ge_source_cos_value N N.size q x (1 : Fin 2)
    change v 1 = _ at h
    rw [ge_valid_frequency] at h
    simpa only [Matrix.cons_val_one,Matrix.cons_val_zero,ge_cos_label] using h
  have hv3 : v 3 = if e=1 then 1 else 0 := by
    have h := ge_source_small_value N N.size q x (3 : Fin 6) (by decide) (by decide)
    change v 3 = (if q1NodalGreenAlias N.size x 1 then 1 else 0) at h
    rw [ge_valid_alias] at h
    simpa using h
  exact ⟨hv0,hv1,hv3⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
