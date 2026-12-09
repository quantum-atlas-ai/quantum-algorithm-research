import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeEntryData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectEntry
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeFourier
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

/-! Actual new-node real-entry execution, protected signed floor and resources. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram q1FrequencyRitzPrefix q1FrequencyRitzPrefix0
  q1NodalNewNodeEntryFullProgram q1NodalNewNodeEntryProgram
private def neWord {M O : ℕ} (P : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue P.graph x (P.output j)

private theorem ne_append {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value _ _ _ _ _
private theorem ne_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value _ _ _ _ _
private theorem ne_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_prefix _ _ _ _ _
private theorem ne_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
private theorem ne_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)
private theorem ne_input {m n : ℕ} (g : BooleanDAG m n) (x : Reg m) (j : Fin m) :
    booleanDAGValue g x (Fin.castLE (by omega) j)=x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x
      (Fin.castLE (by omega) (Fin.castLE (by omega) j : Fin (m+n))) = _
    rw [ne_snoc_old,ih]

private theorem ne_kernel (w : ℕ) (x : Reg (2*w)) :
    booleanDAGValue (q1CosWordNonzeroKernel w).graph x (q1CosWordNonzeroKernel w).zero=false ∧
      booleanDAGValue (q1CosWordNonzeroKernel w).graph x ((q1CosWordNonzeroKernel w).output 0)=
        decide (0<booleanWordLSBValue w (booleanWordAdderRight w x)) := by
  have h := boolean_word_div_prefix w 0 (by omega) x
  exact ⟨h.1,h.2.1⟩

private theorem ne_prefix_old (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n))
    (j : Fin (q1FrequencyRitzInputWidth n+(q1FrequencyRitzPrefix N n q).nodes)) :
    booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
      (q1NodalDirectEntryOldLift N n q j) =
      booleanDAGValue (q1FrequencyRitzPrefix N n q).graph x j := by
  let p := q1FrequencyRitzPrefix N n q
  let u := booleanDAGAppendWord p.graph
    (booleanRootPair (2*n) (fun _ => p.zero)
      (fun j => ⟨j.val,by have := j.isLt; dsimp [q1FrequencyRitzInputWidth]; omega⟩))
    (q1CosWordNonzeroKernel (2*n))
  change booleanDAGValue (u.graph.snoc (.neg (u.output 0))) x
    (Fin.castLE (by omega : q1FrequencyRitzInputWidth n+u.nodes ≤ q1FrequencyRitzInputWidth n+(u.nodes+1))
      (Fin.castLE (by dsimp [u,p,booleanDAGAppendWord]; omega) j)) = _
  rw [ne_snoc_old]
  exact ne_old _ _ _ _ _

private theorem ne_prefix_zero (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
      (q1NodalDirectEntryPrefix N n q).zero=false := by
  dsimp only [q1NodalDirectEntryPrefix]
  simp only [booleanDAGValue,Fin.lastCases_castSucc]
  rw [ne_append_zero]
  exact (ne_kernel _ _).1

private theorem ne_prefix_size (N n q : ℕ) :
    (q1NodalDirectEntryPrefix N n q).nodes ≤ 2*q1CosWordNodeBound N n q+6*n+2 := by
  have h := (q1_cos_word_resources N n q).2.2.1
  have he : (q1FrequencyRitzPrefix N n q).nodes =
      (q1CosWordProgram N n q).nodes+(q1CosWordProgram N n q).nodes := by
    unfold q1FrequencyRitzPrefix
    dsimp only [booleanDAGAppendWord]
    unfold q1FrequencyRitzPrefix0
    dsimp only [booleanDAGAppendWord]
    omega
  change (q1FrequencyRitzPrefix N n q).nodes+(3*(2*n)+1)+1 ≤ _
  rw [he]
  omega

private def neSource (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) : Reg (7*(q+2)) :=
  fun j => booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
    (q1NodalDirectEntryExprSource N n q j)

private theorem ne_slot (i q : ℕ) (k : Fin (q+2)) :
    (i*(q+2)+k.val)/(q+2)=i ∧ (i*(q+2)+k.val)%(q+2)=k.val := by
  constructor
  · rw [Nat.mul_comm i (q+2),Nat.mul_add_div (by omega : 0<q+2),Nat.div_eq_of_lt k.isLt,add_zero]
  · rw [Nat.mul_comm i (q+2),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt]

private theorem ne_source_cos (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n))
    (i : Fin 2) (k : Fin (q+2)) :
    neSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩ =
      q1CosScalarRawCos n (q+1) (q1FrequencyRitzIntermediateInput N n q x) i k := by
  simp only [neSource,q1NodalDirectEntryExprSource,(ne_slot i.val q k).1,
    (ne_slot i.val q k).2,dif_pos i.isLt]
  rw [ne_prefix_old]
  rfl

private theorem ne_source_cos_value (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n))
    (i : Fin 2) :
    booleanSignedExprInputValue (q+1) (neSource N n q x) ⟨i.val,by have:=i.isLt; omega⟩ =
      q1CosWordExpected N n q (q1FrequencyRitzFrequency n x i) := by
  have hw : (fun k : Fin (q+2) => neSource N n q x
      ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) =
      q1CosScalarRawCos n (q+1) (q1FrequencyRitzIntermediateInput N n q x) i := by
    funext k
    exact ne_source_cos N n q x i k
  change q1DyadicScalarInputValue (q+1)
    (fun k : Fin (q+2) => neSource N n q x
      ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) = _
  rw [hw]
  exact (q1_frequency_ritz_produced_values N n q x).1 i

private theorem ne_prefix_bit (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n)) :
    booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
      ((q1NodalDirectEntryPrefix N n q).output 0) =
      !decide (0<booleanWordLSBValue (2*n) (q1FrequencyRitzRawFrequency n x)) := by
  let p := q1FrequencyRitzPrefix N n q
  let u := booleanDAGAppendWord p.graph
    (booleanRootPair (2*n) (fun _ => p.zero)
      (fun j => ⟨j.val,by have := j.isLt; dsimp [q1FrequencyRitzInputWidth]; omega⟩))
    (q1CosWordNonzeroKernel (2*n))
  change booleanDAGValue (u.graph.snoc (.neg (u.output 0))) x
    (Fin.last (q1FrequencyRitzInputWidth n+u.nodes)) = _
  rw [ne_snoc_last]
  simp only [booleanNodeValue]
  dsimp only [u]
  rw [ne_append]
  have hx : booleanWordAdderRight (2*n) (fun t => booleanDAGValue (q1FrequencyRitzPrefix N n q).graph x
      (booleanRootPair (2*n) (fun _ => (q1FrequencyRitzPrefix N n q).zero)
        (fun j => ⟨j.val,by have := j.isLt; dsimp [q1FrequencyRitzInputWidth]; omega⟩) t)) =
      q1FrequencyRitzRawFrequency n x := by
    funext j
    simp only [booleanWordAdderRight,booleanRootPair]
    simp only [show ¬2*n+j.val<2*n by omega,Nat.add_sub_cancel_left]
    change booleanDAGValue _ x (Fin.castLE (by dsimp [q1FrequencyRitzInputWidth]; omega)
      (⟨j.val,by have := j.isLt; dsimp [q1FrequencyRitzInputWidth]; omega⟩ : Fin (q1FrequencyRitzInputWidth n))) = _
    rw [ne_input]
    rfl
  rw [(ne_kernel _ _).2,hx]

private theorem ne_small_decode (q : ℕ) (b : Bool) :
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

private theorem ne_source_small (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n))
    (i : Fin 7) (hi : 2 ≤ i.val) (k : Fin (q+2)) :
    neSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩ =
      if k.val=0 then
        (if h : i.val<6 then x ⟨2*n+(i.val-2),by dsimp [q1FrequencyRitzInputWidth]; omega⟩
        else booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
          ((q1NodalDirectEntryPrefix N n q).output 0)) else false := by
  have hn : ¬i.val<2 := by omega
  simp only [neSource,q1NodalDirectEntryExprSource,(ne_slot i.val q k).1,
    (ne_slot i.val q k).2,dif_neg hn]
  split_ifs with h hk hk
  · change booleanDAGValue _ x (Fin.castLE (by omega)
      (⟨2*n+(i.val-2),by dsimp [q1FrequencyRitzInputWidth]; omega⟩ : Fin (q1FrequencyRitzInputWidth n))) = _
    rw [ne_input]
  · exact ne_prefix_zero N n q x
  · rfl
  · exact ne_prefix_zero N n q x

private theorem ne_source_small_value (N n q : ℕ) (x : Reg (q1FrequencyRitzInputWidth n))
    (i : Fin 7) (hi : 2 ≤ i.val) :
    booleanSignedExprInputValue (q+1) (neSource N n q x) i =
      if (if h : i.val<6 then x ⟨2*n+(i.val-2),by dsimp [q1FrequencyRitzInputWidth]; omega⟩
        else booleanDAGValue (q1NodalDirectEntryPrefix N n q).graph x
          ((q1NodalDirectEntryPrefix N n q).output 0)) then 1 else 0 := by
  change q1DyadicScalarInputValue (q+1) (fun k : Fin (q+2) =>
    neSource N n q x ⟨i.val*(q+2)+k.val,by have := i.isLt; have := k.isLt; nlinarith⟩) = _
  have h := funext (ne_source_small N n q x i hi)
  rw [h]
  exact ne_small_decode q _


private theorem ne_word_zero_iff (w : ℕ) (a : Reg w) :
    booleanWordLSBValue w a = 0 ↔ ∀ j, a j = false := by
  rw [boolean_word_lsb_value]
  constructor
  · intro h j
    have hj := (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
    cases hb : a j
    · rfl
    · simp [hb] at hj
  · intro h
    simp [h]
private theorem ne_pair_zero_iff (n : ℕ) (a b : Reg n) :
    booleanWordLSBValue (2*n) (booleanWordAdderInput n a b) = 0 ↔
      booleanWordLSBValue n a = 0 ∧ booleanWordLSBValue n b = 0 := by
  rw [ne_word_zero_iff,ne_word_zero_iff,ne_word_zero_iff]
  constructor
  · intro h
    constructor
    · intro j
      have hj := h ⟨j.val,by have := j.isLt; omega⟩
      simpa only [booleanWordAdderInput,dif_pos j.isLt] using hj
    · intro j
      have hn : ¬n+j.val < n := by omega
      have hj := h ⟨n+j.val,by have := j.isLt; omega⟩
      simpa only [booleanWordAdderInput,dif_neg hn,Nat.add_sub_cancel_left] using hj
  · rintro ⟨ha,hb⟩ j
    by_cases hj : j.val < n
    · simp only [booleanWordAdderInput,dif_pos hj]
      exact ha _
    · simp only [booleanWordAdderInput,dif_neg hj]
      exact hb _
private theorem ne_frequency_zero_iff (N : ℕ) [NeZero N] (j l : Fin N) :
    booleanWordLSBValue (2*N.size)
      (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)) = 0 ↔
      (j,l)=(0,0) := by
  rw [ne_pair_zero_iff,boolean_word_encode_exact N.size j.val (Nat.size_le_size (Nat.le_of_lt j.isLt)),
    boolean_word_encode_exact N.size l.val (Nat.size_le_size (Nat.le_of_lt l.isLt))]
  simp only [Prod.mk.injEq,Fin.ext_iff,Fin.val_zero]

private theorem ne_valid_word (N : ℕ) (j l : Fin N) (i k : Fin 2 × Fin 2) (s : Fin 2) :
    q1FrequencyRitzFrequency N.size (q1FrequencyRitzInput N j l i k) s=
      (![booleanWordEncode N.size j.val,booleanWordEncode N.size l.val] : Fin 2 → Reg N.size) s := by
  fin_cases s
  · change q1FrequencyRitzFrequency N.size (q1FrequencyRitzInput N j l i k) 0=booleanWordEncode N.size j.val
    funext t
    have h0 : t.val<2*N.size := by have := t.isLt; omega
    simp only [q1FrequencyRitzFrequency,Fin.val_zero,zero_mul,zero_add,q1FrequencyRitzInput,q1TailInput,
      dif_pos h0,booleanWordAdderInput,dif_pos t.isLt]
  · change q1FrequencyRitzFrequency N.size (q1FrequencyRitzInput N j l i k) 1=booleanWordEncode N.size l.val
    funext t
    have h0 : N.size+t.val<2*N.size := by have := t.isLt; omega
    have h1 : ¬N.size+t.val<N.size := by omega
    simp only [q1FrequencyRitzFrequency,Fin.val_one,one_mul,q1FrequencyRitzInput,q1TailInput,
      dif_pos h0,booleanWordAdderInput,dif_neg h1,Nat.add_sub_cancel_left]

private theorem ne_valid_zero (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) :
    booleanDAGValue (q1NodalDirectEntryPrefix N N.size p).graph
      (q1FrequencyRitzInput N j l e f) ((q1NodalDirectEntryPrefix N N.size p).output 0) =
      decide ((j,l)=(0,0)) := by
  rw [ne_prefix_bit]
  have hx : q1FrequencyRitzRawFrequency N.size (q1FrequencyRitzInput N j l e f) =
      booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val) := by
    funext t
    simp only [q1FrequencyRitzRawFrequency,q1FrequencyRitzInput,q1TailInput,dif_pos t.isLt]
  rw [hx]
  by_cases hz : (j,l)=(0,0)
  · have hv := (ne_frequency_zero_iff N j l).mpr hz
    simp [hv,hz]
  · have hv : 0 < booleanWordLSBValue (2*N.size)
        (booleanWordAdderInput N.size (booleanWordEncode N.size j.val) (booleanWordEncode N.size l.val)) :=
      Nat.pos_of_ne_zero ((ne_frequency_zero_iff N j l).not.mpr hz)
    simp [hv,hz]

private def neValues (N : ℕ) [NeZero N] (q : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) : Fin 7 → ℤ :=
  ![q1AngleCosineNumerator N j q q q,q1AngleCosineNumerator N l q q q,
    if e.1=1 then 1 else 0,if e.2=1 then 1 else 0,
    if f.1=1 then 1 else 0,if f.2=1 then 1 else 0,if (j,l)=(0,0) then 1 else 0]

private theorem ne_valid_values (N : ℕ) [NeZero N] (q : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) :
    booleanSignedExprInputValue (q+1) (neSource N N.size q (q1FrequencyRitzInput N j l e f)) =
      neValues N q j l e f := by
  funext i
  fin_cases i
  · change booleanSignedExprInputValue (q+1) (neSource N N.size q (q1FrequencyRitzInput N j l e f)) (0:Fin 7) = _
    have hc := ne_source_cos_value N N.size q (q1FrequencyRitzInput N j l e f) 0
    norm_num only [Fin.val_zero] at hc
    rw [show (⟨0,by decide⟩ : Fin 7)=0 by rfl] at hc
    rw [hc,ne_valid_word]
    change q1CosWordExpected N N.size q (booleanWordEncode N.size j.val) = _
    rw [←q1_cos_word_value,q1_cos_word_label]
    rfl
  · change booleanSignedExprInputValue (q+1) (neSource N N.size q (q1FrequencyRitzInput N j l e f)) (1:Fin 7) = _
    have hc := ne_source_cos_value N N.size q (q1FrequencyRitzInput N j l e f) 1
    norm_num only [Fin.val_one] at hc
    rw [show (⟨1,by decide⟩ : Fin 7)=1 by rfl] at hc
    rw [hc,ne_valid_word]
    change q1CosWordExpected N N.size q (booleanWordEncode N.size l.val) = _
    rw [←q1_cos_word_value,q1_cos_word_label]
    rfl
  · change booleanSignedExprInputValue (q+1) (neSource N N.size q (q1FrequencyRitzInput N j l e f)) (2:Fin 7) = _
    rw [ne_source_small_value N N.size q _ 2 (by decide)]
    simp [neValues,q1FrequencyRitzInput,q1TailInput,q1FormedEntryBits]
  · change booleanSignedExprInputValue (q+1) (neSource N N.size q (q1FrequencyRitzInput N j l e f)) (3:Fin 7) = _
    rw [ne_source_small_value N N.size q _ 3 (by decide)]
    simp [neValues,q1FrequencyRitzInput,q1TailInput,q1FormedEntryBits]
  · change booleanSignedExprInputValue (q+1) (neSource N N.size q (q1FrequencyRitzInput N j l e f)) (4:Fin 7) = _
    rw [ne_source_small_value N N.size q _ 4 (by decide)]
    simp [neValues,q1FrequencyRitzInput,q1TailInput,q1FormedEntryBits]
  · change booleanSignedExprInputValue (q+1) (neSource N N.size q (q1FrequencyRitzInput N j l e f)) (5:Fin 7) = _
    rw [ne_source_small_value N N.size q _ 5 (by decide)]
    simp [neValues,q1FrequencyRitzInput,q1TailInput,q1FormedEntryBits]
  · change booleanSignedExprInputValue (q+1) (neSource N N.size q (q1FrequencyRitzInput N j l e f)) (6:Fin 7) = _
    rw [ne_source_small_value N N.size q _ 6 (by decide)]
    simp [ne_valid_zero,neValues]


private theorem ne_full_word (N p : ℕ) (x : Reg (q1FrequencyRitzInputWidth N.size)) :
    neWord (q1NodalNewNodeEntryFullProgram N p) x =
      booleanSignedExprResult (q1NodalNewNodeEntryPrecision N p+1)
        (q1NodalNewNodeEntryExpr (q1NodalNewNodeEntryPrecision N p) (q1NodalNewNodeEntryScaleBits p))
        (neSource N N.size (q1NodalNewNodeEntryPrecision N p) x) := by
  funext k
  unfold neWord q1NodalNewNodeEntryFullProgram
  rw [ne_append]
  rfl

private theorem ne_full_value (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) :
    let q := q1NodalNewNodeEntryPrecision N p
    let s := q1NodalNewNodeEntryScaleBits p
    let W := booleanSignedExprWidth (q+1) (q1NodalNewNodeEntryExpr q s)
    let a := neWord (q1NodalNewNodeEntryFullProgram N p) (q1FrequencyRitzInput N j l e f)
    booleanWordSignedValue W (fun k => a k.castSucc) (a (Fin.last W)) =
      q1NodalNewNodeEntryInteger N p j l e f + (2:ℤ)^(s+5) := by
  dsimp only
  rw [ne_full_word]
  change booleanSignedExprValue _ _ _ = _
  rw [boolean_signed_expr_value,ne_valid_values]
  rfl


private def neWB (q s : ℕ) (E : Q1NodalNewNodeExpr) (K : ℕ) : Prop :=
  booleanSignedExprWidth (q+1) E ≤ K*(q+s+1)
private theorem ne_w_input (q s : ℕ) (i : Fin 7) : neWB q s (.input i) 1 := by
  change q+1 ≤ 1*(q+s+1)
  omega
private theorem ne_w_pow (q s k K : ℕ) (h : k+1 ≤ K*(q+s+1)) : neWB q s (.pow2 k) K := h
private theorem ne_w_neg (q s : ℕ) (a : Q1NodalNewNodeExpr) (K : ℕ)
    (h : neWB q s a K) : neWB q s (.neg a) K := h
private theorem ne_w_weaken (q s : ℕ) (a : Q1NodalNewNodeExpr) (K L : ℕ)
    (h : neWB q s a K) (hKL : K ≤ L) : neWB q s a L :=
  h.trans (Nat.mul_le_mul_right (q+s+1) hKL)
private theorem ne_w_add (q s : ℕ) (a b : Q1NodalNewNodeExpr) (K : ℕ)
    (ha : neWB q s a K) (hb : neWB q s b K) : neWB q s (.add a b) (K+1) := by
  change max (booleanSignedExprWidth (q+1) a) (booleanSignedExprWidth (q+1) b)+1 ≤ (K+1)*(q+s+1)
  have h := max_le ha hb
  rw [Nat.add_mul,one_mul]
  omega
private theorem ne_w_mul (q s : ℕ) (a b : Q1NodalNewNodeExpr) (K : ℕ)
    (ha : neWB q s a K) (hb : neWB q s b K) : neWB q s (.mul a b) (2*K) := by
  change 2*max (booleanSignedExprWidth (q+1) a) (booleanSignedExprWidth (q+1) b) ≤ (2*K)*(q+s+1)
  have h := max_le ha hb
  rw [Nat.mul_assoc]
  omega
private theorem ne_w_shift (q s : ℕ) (a : Q1NodalNewNodeExpr) (k K J : ℕ)
    (ha : neWB q s a K) (hk : k ≤ J*(q+s+1)) : neWB q s (.shift a k) (K+J) := by
  change booleanSignedExprWidth (q+1) a+k ≤ (K+J)*(q+s+1)
  rw [Nat.add_mul]
  exact Nat.add_le_add ha hk
private theorem ne_w_ratio (q s : ℕ) (a b : Q1NodalNewNodeExpr) (K : ℕ)
    (ha : neWB q s a K) (hb : neWB q s b K) : neWB q s (.ratio a b) (K+2) := by
  change max (booleanSignedExprWidth (q+1) a) (booleanSignedExprWidth (q+1) b)+2 ≤ (K+2)*(q+s+1)
  have h := max_le ha hb
  rw [Nat.add_mul]
  omega

private theorem ne_w_node0 (q s : ℕ) : neWB q s (.pow2 (0)) 1 := by
  exact ne_w_pow q s _ 1 (by omega)

private theorem ne_w_node1 (q s : ℕ) : neWB q s (.input 6) 1 := by
  exact ne_w_input q s 6

private theorem ne_w_node2 (q s : ℕ) : neWB q s (.neg (.input 6)) 1 := by
  exact ne_w_neg q s _ 1 (ne_w_node1 q s)

private theorem ne_w_node3 (q s : ℕ) : neWB q s (.add (.pow2 (0)) (.neg (.input 6))) 2 := by
  exact ne_w_add q s _ _ 1 (ne_w_node0 q s) (ne_w_node2 q s)

private theorem ne_w_node4 (q s : ℕ) : neWB q s (.pow2 (1)) 2 := by
  exact ne_w_pow q s _ 2 (by omega)

private theorem ne_w_node5 (q s : ℕ) : neWB q s (.add (.pow2 (0)) (.pow2 (1))) 3 := by
  exact ne_w_add q s _ _ 2 (ne_w_weaken q s (.pow2 (0)) 1 2 (ne_w_node0 q s) (by decide)) (ne_w_node4 q s)

private theorem ne_w_node6 (q s : ℕ) : neWB q s (.pow2 (2*q)) 2 := by
  exact ne_w_pow q s _ 2 (by omega)

private theorem ne_w_node7 (q s : ℕ) : neWB q s (.input 0) 1 := by
  exact ne_w_input q s 0

private theorem ne_w_node8 (q s : ℕ) : neWB q s (.mul (.input 0) (.input 0)) 2 := by
  exact ne_w_mul q s _ _ 1 (ne_w_node7 q s) (ne_w_node7 q s)

private theorem ne_w_node9 (q s : ℕ) : neWB q s (.neg (.mul (.input 0) (.input 0))) 2 := by
  exact ne_w_neg q s _ 2 (ne_w_node8 q s)

private theorem ne_w_node10 (q s : ℕ) : neWB q s (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) 3 := by
  exact ne_w_add q s _ _ 2 (ne_w_node6 q s) (ne_w_node9 q s)

private theorem ne_w_node11 (q s : ℕ) : neWB q s (.input 1) 1 := by
  exact ne_w_input q s 1

private theorem ne_w_node12 (q s : ℕ) : neWB q s (.mul (.input 1) (.input 1)) 2 := by
  exact ne_w_mul q s _ _ 1 (ne_w_node11 q s) (ne_w_node11 q s)

private theorem ne_w_node13 (q s : ℕ) : neWB q s (.neg (.mul (.input 1) (.input 1))) 2 := by
  exact ne_w_neg q s _ 2 (ne_w_node12 q s)

private theorem ne_w_node14 (q s : ℕ) : neWB q s (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1)))) 3 := by
  exact ne_w_add q s _ _ 2 (ne_w_node6 q s) (ne_w_node13 q s)

private theorem ne_w_node15 (q s : ℕ) : neWB q s (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) 4 := by
  exact ne_w_add q s _ _ 3 (ne_w_node10 q s) (ne_w_node14 q s)

private theorem ne_w_node16 (q s : ℕ) : neWB q s (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q)) 6 := by
  exact ne_w_shift q s _ _ 4 2 (ne_w_node15 q s) (by omega)

private theorem ne_w_node17 (q s : ℕ) : neWB q s (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) 12 := by
  exact ne_w_mul q s _ _ 6 (ne_w_weaken q s (.add (.pow2 (0)) (.pow2 (1))) 3 6 (ne_w_node5 q s) (by decide)) (ne_w_node16 q s)

private theorem ne_w_node18 (q s : ℕ) : neWB q s (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) 6 := by
  exact ne_w_mul q s _ _ 3 (ne_w_node10 q s) (ne_w_node14 q s)

private theorem ne_w_node19 (q s : ℕ) : neWB q s (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)) 8 := by
  exact ne_w_shift q s _ _ 6 2 (ne_w_node18 q s) (by omega)

private theorem ne_w_node20 (q s : ℕ) : neWB q s (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2))) 8 := by
  exact ne_w_neg q s _ 8 (ne_w_node19 q s)

private theorem ne_w_node21 (q s : ℕ) : neWB q s (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) 13 := by
  exact ne_w_add q s _ _ 12 (ne_w_node17 q s) (ne_w_weaken q s (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2))) 8 12 (ne_w_node20 q s) (by decide))

private theorem ne_w_node22 (q s : ℕ) : neWB q s (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+1)) 14 := by
  exact ne_w_shift q s _ _ 13 1 (ne_w_node21 q s) (by omega)

private theorem ne_w_node23 (q s : ℕ) : neWB q s (.input 4) 1 := by
  exact ne_w_input q s 4

private theorem ne_w_node24 (q s : ℕ) : neWB q s (.input 5) 1 := by
  exact ne_w_input q s 5

private theorem ne_w_node25 (q s : ℕ) : neWB q s (.add (.input 4) (.input 5)) 2 := by
  exact ne_w_add q s _ _ 1 (ne_w_node23 q s) (ne_w_node24 q s)

private theorem ne_w_node26 (q s : ℕ) : neWB q s (.mul (.input 4) (.input 5)) 2 := by
  exact ne_w_mul q s _ _ 1 (ne_w_node23 q s) (ne_w_node24 q s)

private theorem ne_w_node27 (q s : ℕ) : neWB q s (.neg (.mul (.input 4) (.input 5))) 2 := by
  exact ne_w_neg q s _ 2 (ne_w_node26 q s)

private theorem ne_w_node28 (q s : ℕ) : neWB q s (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) 3 := by
  exact ne_w_add q s _ _ 2 (ne_w_node25 q s) (ne_w_node27 q s)

private theorem ne_w_node29 (q s : ℕ) : neWB q s (.input 2) 1 := by
  exact ne_w_input q s 2

private theorem ne_w_node30 (q s : ℕ) : neWB q s (.mul (.input 2) (.input 4)) 2 := by
  exact ne_w_mul q s _ _ 1 (ne_w_node29 q s) (ne_w_node23 q s)

private theorem ne_w_node31 (q s : ℕ) : neWB q s (.shift (.mul (.input 2) (.input 4)) (1)) 3 := by
  exact ne_w_shift q s _ _ 2 1 (ne_w_node30 q s) (by omega)

private theorem ne_w_node32 (q s : ℕ) : neWB q s (.neg (.shift (.mul (.input 2) (.input 4)) (1))) 3 := by
  exact ne_w_neg q s _ 3 (ne_w_node31 q s)

private theorem ne_w_node33 (q s : ℕ) : neWB q s (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) 4 := by
  exact ne_w_add q s _ _ 3 (ne_w_weaken q s (.pow2 (0)) 1 3 (ne_w_node0 q s) (by decide)) (ne_w_node32 q s)

private theorem ne_w_node34 (q s : ℕ) : neWB q s (.input 3) 1 := by
  exact ne_w_input q s 3

private theorem ne_w_node35 (q s : ℕ) : neWB q s (.mul (.input 3) (.input 5)) 2 := by
  exact ne_w_mul q s _ _ 1 (ne_w_node34 q s) (ne_w_node24 q s)

private theorem ne_w_node36 (q s : ℕ) : neWB q s (.shift (.mul (.input 3) (.input 5)) (1)) 3 := by
  exact ne_w_shift q s _ _ 2 1 (ne_w_node35 q s) (by omega)

private theorem ne_w_node37 (q s : ℕ) : neWB q s (.neg (.shift (.mul (.input 3) (.input 5)) (1))) 3 := by
  exact ne_w_neg q s _ 3 (ne_w_node36 q s)

private theorem ne_w_node38 (q s : ℕ) : neWB q s (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1)))) 4 := by
  exact ne_w_add q s _ _ 3 (ne_w_weaken q s (.pow2 (0)) 1 3 (ne_w_node0 q s) (by decide)) (ne_w_node37 q s)

private theorem ne_w_node39 (q s : ℕ) : neWB q s (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1))))) 8 := by
  exact ne_w_mul q s _ _ 4 (ne_w_node33 q s) (ne_w_node38 q s)

private theorem ne_w_node40 (q s : ℕ) : neWB q s (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1)))))) 16 := by
  exact ne_w_mul q s _ _ 8 (ne_w_weaken q s (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) 3 8 (ne_w_node28 q s) (by decide)) (ne_w_node39 q s)

private theorem ne_w_node41 (q s : ℕ) : neWB q s (.mul (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+1)) (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1))))))) 32 := by
  exact ne_w_mul q s _ _ 16 (ne_w_weaken q s (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+1)) 14 16 (ne_w_node22 q s) (by decide)) (ne_w_node40 q s)

private theorem ne_w_node42 (q s : ℕ) : neWB q s (.pow2 (q)) 1 := by
  exact ne_w_pow q s _ 1 (by omega)

private theorem ne_w_node43 (q s : ℕ) : neWB q s (.shift (.input 2) (1)) 2 := by
  exact ne_w_shift q s _ _ 1 1 (ne_w_node29 q s) (by omega)

private theorem ne_w_node44 (q s : ℕ) : neWB q s (.neg (.shift (.input 2) (1))) 2 := by
  exact ne_w_neg q s _ 2 (ne_w_node43 q s)

private theorem ne_w_node45 (q s : ℕ) : neWB q s (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) 3 := by
  exact ne_w_add q s _ _ 2 (ne_w_weaken q s (.pow2 (0)) 1 2 (ne_w_node0 q s) (by decide)) (ne_w_node44 q s)

private theorem ne_w_node46 (q s : ℕ) : neWB q s (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0)) 6 := by
  exact ne_w_mul q s _ _ 3 (ne_w_node45 q s) (ne_w_weaken q s (.input 0) 1 3 (ne_w_node7 q s) (by decide))

private theorem ne_w_node47 (q s : ℕ) : neWB q s (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) 7 := by
  exact ne_w_add q s _ _ 6 (ne_w_weaken q s (.pow2 (q)) 1 6 (ne_w_node42 q s) (by decide)) (ne_w_node46 q s)

private theorem ne_w_node48 (q s : ℕ) : neWB q s (.shift (.input 3) (1)) 2 := by
  exact ne_w_shift q s _ _ 1 1 (ne_w_node34 q s) (by omega)

private theorem ne_w_node49 (q s : ℕ) : neWB q s (.neg (.shift (.input 3) (1))) 2 := by
  exact ne_w_neg q s _ 2 (ne_w_node48 q s)

private theorem ne_w_node50 (q s : ℕ) : neWB q s (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) 3 := by
  exact ne_w_add q s _ _ 2 (ne_w_weaken q s (.pow2 (0)) 1 2 (ne_w_node0 q s) (by decide)) (ne_w_node49 q s)

private theorem ne_w_node51 (q s : ℕ) : neWB q s (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)) 6 := by
  exact ne_w_mul q s _ _ 3 (ne_w_node50 q s) (ne_w_weaken q s (.input 1) 1 3 (ne_w_node11 q s) (by decide))

private theorem ne_w_node52 (q s : ℕ) : neWB q s (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1))) 7 := by
  exact ne_w_add q s _ _ 6 (ne_w_weaken q s (.pow2 (q)) 1 6 (ne_w_node42 q s) (by decide)) (ne_w_node51 q s)

private theorem ne_w_node53 (q s : ℕ) : neWB q s (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) 14 := by
  exact ne_w_mul q s _ _ 7 (ne_w_node47 q s) (ne_w_node52 q s)

private theorem ne_w_node54 (q s : ℕ) : neWB q s (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) 6 := by
  exact ne_w_mul q s _ _ 3 (ne_w_weaken q s (.input 1) 1 3 (ne_w_node11 q s) (by decide)) (ne_w_node10 q s)

private theorem ne_w_node55 (q s : ℕ) : neWB q s (.neg (.input 4)) 1 := by
  exact ne_w_neg q s _ 1 (ne_w_node23 q s)

private theorem ne_w_node56 (q s : ℕ) : neWB q s (.add (.pow2 (0)) (.neg (.input 4))) 2 := by
  exact ne_w_add q s _ _ 1 (ne_w_node0 q s) (ne_w_node55 q s)

private theorem ne_w_node57 (q s : ℕ) : neWB q s (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5)) 4 := by
  exact ne_w_mul q s _ _ 2 (ne_w_node56 q s) (ne_w_weaken q s (.input 5) 1 2 (ne_w_node24 q s) (by decide))

private theorem ne_w_node58 (q s : ℕ) : neWB q s (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) 12 := by
  exact ne_w_mul q s _ _ 6 (ne_w_node54 q s) (ne_w_weaken q s (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5)) 4 6 (ne_w_node57 q s) (by decide))

private theorem ne_w_node59 (q s : ℕ) : neWB q s (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) 6 := by
  exact ne_w_mul q s _ _ 3 (ne_w_weaken q s (.input 0) 1 3 (ne_w_node7 q s) (by decide)) (ne_w_node14 q s)

private theorem ne_w_node60 (q s : ℕ) : neWB q s (.neg (.input 5)) 1 := by
  exact ne_w_neg q s _ 1 (ne_w_node24 q s)

private theorem ne_w_node61 (q s : ℕ) : neWB q s (.add (.pow2 (0)) (.neg (.input 5))) 2 := by
  exact ne_w_add q s _ _ 1 (ne_w_node0 q s) (ne_w_node60 q s)

private theorem ne_w_node62 (q s : ℕ) : neWB q s (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5)))) 4 := by
  exact ne_w_mul q s _ _ 2 (ne_w_weaken q s (.input 4) 1 2 (ne_w_node23 q s) (by decide)) (ne_w_node61 q s)

private theorem ne_w_node63 (q s : ℕ) : neWB q s (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5))))) 12 := by
  exact ne_w_mul q s _ _ 6 (ne_w_node59 q s) (ne_w_weaken q s (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5)))) 4 6 (ne_w_node62 q s) (by decide))

private theorem ne_w_node64 (q s : ℕ) : neWB q s (.add (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5)))))) 13 := by
  exact ne_w_add q s _ _ 12 (ne_w_node58 q s) (ne_w_node63 q s)

private theorem ne_w_node65 (q s : ℕ) : neWB q s (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.add (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5))))))) 28 := by
  exact ne_w_mul q s _ _ 14 (ne_w_node53 q s) (ne_w_weaken q s (.add (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5)))))) 13 14 (ne_w_node64 q s) (by decide))

private theorem ne_w_node66 (q s : ℕ) : neWB q s (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.add (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5)))))))) 56 := by
  exact ne_w_mul q s _ _ 28 (ne_w_weaken q s (.add (.pow2 (0)) (.pow2 (1))) 3 28 (ne_w_node5 q s) (by decide)) (ne_w_node65 q s)

private theorem ne_w_node67 (q s : ℕ) : neWB q s (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.add (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5))))))))) 56 := by
  exact ne_w_neg q s _ 56 (ne_w_node66 q s)

private theorem ne_w_node68 (q s : ℕ) : neWB q s (.add (.mul (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+1)) (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1))))))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.add (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5)))))))))) 57 := by
  exact ne_w_add q s _ _ 56 (ne_w_weaken q s (.mul (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+1)) (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1))))))) 32 56 (ne_w_node41 q s) (by decide)) (ne_w_node67 q s)

private theorem ne_w_node69 (q s : ℕ) : neWB q s (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.add (.mul (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+1)) (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1))))))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.add (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5))))))))))) 114 := by
  exact ne_w_mul q s _ _ 57 (ne_w_weaken q s (.add (.pow2 (0)) (.neg (.input 6))) 2 57 (ne_w_node3 q s) (by decide)) (ne_w_node68 q s)

private theorem ne_w_node70 (q s : ℕ) : neWB q s (.neg (.input 2)) 1 := by
  exact ne_w_neg q s _ 1 (ne_w_node29 q s)

private theorem ne_w_node71 (q s : ℕ) : neWB q s (.add (.pow2 (0)) (.neg (.input 2))) 2 := by
  exact ne_w_add q s _ _ 1 (ne_w_node0 q s) (ne_w_node70 q s)

private theorem ne_w_node72 (q s : ℕ) : neWB q s (.neg (.input 3)) 1 := by
  exact ne_w_neg q s _ 1 (ne_w_node34 q s)

private theorem ne_w_node73 (q s : ℕ) : neWB q s (.add (.pow2 (0)) (.neg (.input 3))) 2 := by
  exact ne_w_add q s _ _ 1 (ne_w_node0 q s) (ne_w_node72 q s)

private theorem ne_w_node74 (q s : ℕ) : neWB q s (.mul (.add (.pow2 (0)) (.neg (.input 2))) (.add (.pow2 (0)) (.neg (.input 3)))) 4 := by
  exact ne_w_mul q s _ _ 2 (ne_w_node71 q s) (ne_w_node73 q s)

private theorem ne_w_node75 (q s : ℕ) : neWB q s (.neg (.mul (.add (.pow2 (0)) (.neg (.input 2))) (.add (.pow2 (0)) (.neg (.input 3))))) 4 := by
  exact ne_w_neg q s _ 4 (ne_w_node74 q s)

private theorem ne_w_node76 (q s : ℕ) : neWB q s (.add (.pow2 (0)) (.neg (.mul (.add (.pow2 (0)) (.neg (.input 2))) (.add (.pow2 (0)) (.neg (.input 3)))))) 5 := by
  exact ne_w_add q s _ _ 4 (ne_w_weaken q s (.pow2 (0)) 1 4 (ne_w_node0 q s) (by decide)) (ne_w_node75 q s)

private theorem ne_w_node77 (q s : ℕ) : neWB q s (.mul (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1)))))) (.add (.pow2 (0)) (.neg (.mul (.add (.pow2 (0)) (.neg (.input 2))) (.add (.pow2 (0)) (.neg (.input 3))))))) 32 := by
  exact ne_w_mul q s _ _ 16 (ne_w_node40 q s) (ne_w_weaken q s (.add (.pow2 (0)) (.neg (.mul (.add (.pow2 (0)) (.neg (.input 2))) (.add (.pow2 (0)) (.neg (.input 3)))))) 5 16 (ne_w_node76 q s) (by decide))

private theorem ne_w_node78 (q s : ℕ) : neWB q s (.mul (.input 6) (.mul (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1)))))) (.add (.pow2 (0)) (.neg (.mul (.add (.pow2 (0)) (.neg (.input 2))) (.add (.pow2 (0)) (.neg (.input 3)))))))) 64 := by
  exact ne_w_mul q s _ _ 32 (ne_w_weaken q s (.input 6) 1 32 (ne_w_node1 q s) (by decide)) (ne_w_node77 q s)

private theorem ne_w_node79 (q s : ℕ) : neWB q s (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.add (.mul (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+1)) (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1))))))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.add (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5))))))))))) (.mul (.input 6) (.mul (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1)))))) (.add (.pow2 (0)) (.neg (.mul (.add (.pow2 (0)) (.neg (.input 2))) (.add (.pow2 (0)) (.neg (.input 3))))))))) 115 := by
  exact ne_w_add q s _ _ 114 (ne_w_node69 q s) (ne_w_weaken q s (.mul (.input 6) (.mul (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1)))))) (.add (.pow2 (0)) (.neg (.mul (.add (.pow2 (0)) (.neg (.input 2))) (.add (.pow2 (0)) (.neg (.input 3)))))))) 64 114 (ne_w_node78 q s) (by decide))

private theorem ne_w_node80 (q s : ℕ) : neWB q s (.shift (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.add (.mul (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+1)) (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1))))))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.add (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5))))))))))) (.mul (.input 6) (.mul (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1)))))) (.add (.pow2 (0)) (.neg (.mul (.add (.pow2 (0)) (.neg (.input 2))) (.add (.pow2 (0)) (.neg (.input 3))))))))) (s)) 116 := by
  exact ne_w_shift q s _ _ 115 1 (ne_w_node79 q s) (by omega)

private theorem ne_w_node81 (q s : ℕ) : neWB q s (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+2)) 15 := by
  exact ne_w_shift q s _ _ 13 2 (ne_w_node21 q s) (by omega)

private theorem ne_w_node82 (q s : ℕ) : neWB q s (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+2))) 30 := by
  exact ne_w_mul q s _ _ 15 (ne_w_weaken q s (.add (.pow2 (0)) (.neg (.input 6))) 2 15 (ne_w_node3 q s) (by decide)) (ne_w_node81 q s)

private theorem ne_w_node83 (q s : ℕ) : neWB q s (.mul (.input 6) (.pow2 (1))) 4 := by
  exact ne_w_mul q s _ _ 2 (ne_w_weaken q s (.input 6) 1 2 (ne_w_node1 q s) (by decide)) (ne_w_node4 q s)

private theorem ne_w_node84 (q s : ℕ) : neWB q s (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+2))) (.mul (.input 6) (.pow2 (1)))) 31 := by
  exact ne_w_add q s _ _ 30 (ne_w_node82 q s) (ne_w_weaken q s (.mul (.input 6) (.pow2 (1))) 4 30 (ne_w_node83 q s) (by decide))

private theorem ne_w_node85 (q s : ℕ) : neWB q s (.ratio (.shift (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.add (.mul (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+1)) (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1))))))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.add (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5))))))))))) (.mul (.input 6) (.mul (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1)))))) (.add (.pow2 (0)) (.neg (.mul (.add (.pow2 (0)) (.neg (.input 2))) (.add (.pow2 (0)) (.neg (.input 3))))))))) (s)) (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+2))) (.mul (.input 6) (.pow2 (1))))) 118 := by
  exact ne_w_ratio q s _ _ 116 (ne_w_node80 q s) (ne_w_weaken q s (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+2))) (.mul (.input 6) (.pow2 (1)))) 31 116 (ne_w_node84 q s) (by decide))

private theorem ne_w_node86 (q s : ℕ) : neWB q s (.pow2 (s+5)) 6 := by
  exact ne_w_pow q s _ 6 (by omega)

private theorem ne_w_node87 (q s : ℕ) : neWB q s (.add (.ratio (.shift (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.add (.mul (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+1)) (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1))))))) (.neg (.mul (.add (.pow2 (0)) (.pow2 (1))) (.mul (.mul (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 2) (1)))) (.input 0))) (.add (.pow2 (q)) (.mul (.add (.pow2 (0)) (.neg (.shift (.input 3) (1)))) (.input 1)))) (.add (.mul (.mul (.input 1) (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0))))) (.mul (.add (.pow2 (0)) (.neg (.input 4))) (.input 5))) (.mul (.mul (.input 0) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (.mul (.input 4) (.add (.pow2 (0)) (.neg (.input 5))))))))))) (.mul (.input 6) (.mul (.mul (.add (.add (.input 4) (.input 5)) (.neg (.mul (.input 4) (.input 5)))) (.mul (.add (.pow2 (0)) (.neg (.shift (.mul (.input 2) (.input 4)) (1)))) (.add (.pow2 (0)) (.neg (.shift (.mul (.input 3) (.input 5)) (1)))))) (.add (.pow2 (0)) (.neg (.mul (.add (.pow2 (0)) (.neg (.input 2))) (.add (.pow2 (0)) (.neg (.input 3))))))))) (s)) (.add (.mul (.add (.pow2 (0)) (.neg (.input 6))) (.shift (.add (.mul (.add (.pow2 (0)) (.pow2 (1))) (.shift (.add (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2*q))) (.neg (.shift (.mul (.add (.pow2 (2*q)) (.neg (.mul (.input 0) (.input 0)))) (.add (.pow2 (2*q)) (.neg (.mul (.input 1) (.input 1))))) (2)))) (q+2))) (.mul (.input 6) (.pow2 (1))))) (.pow2 (s+5))) 119 := by
  exact ne_w_add q s _ _ 118 (ne_w_node85 q s) (ne_w_weaken q s (.pow2 (s+5)) 6 118 (ne_w_node86 q s) (by decide))

private theorem ne_width (q s : ℕ) :
    booleanSignedExprWidth (q+1) (q1NodalNewNodeEntryExpr q s) ≤ 1024*(q+s+1) := by
  have h : neWB q s (q1NodalNewNodeEntryExpr q s) 119 := by
    simpa only [q1NodalNewNodeEntryExpr,q1NodalNewNodeEntryQuotientExpr,
      q1NodalNewNodeExprNumerator,q1NodalNewNodeExprDenominator,q1NodalNewNodeExprSelect,
      q1NodalNewNodeExprP,q1NodalNewNodeExprZeroP,q1NodalNewNodeExprNonconstantRow,
      q1NodalNewNodeExprActive,q1NodalNewNodeExprParitySign,q1NodalNewNodeExprV,
      q1NodalNewNodeExprT,q1NodalNewNodeExprG,q1NodalNewNodeExprA,
      q1NodalNewNodeExprCosSign,q1NodalNewNodeExprThree,q1NodalNewNodeExprOneMinus,
      q1NodalNewNodeExprSub] using ne_w_node87 q s
  exact h.trans (Nat.mul_le_mul_right _ (by decide : 119 ≤ 1024))

theorem q1_nodal_new_node_entry_resources :
  ∀ (N p : ℕ),
  let P := q1NodalNewNodeEntryProgram N p
  let C := q1NodalNewNodeEntryNodeBound N p
  let m := q1NodalNewNodeEntryThresholdBits p
  let gs := booleanDAGSteps P.graph P.output
  let q := q1NodalNewNodeEntryPrecision N p
  let s := q1NodalNewNodeEntryScaleBits p
  let E := q1NodalNewNodeEntryExpr q s
  booleanSignedExprSize E ≤ 512 ∧
    booleanSignedExprWidth (q+1) E ≤ 1024*(q+s+1) ∧
    booleanSignedExprBudget (q+1) E  ≤
      64*booleanSignedExprSize E*(booleanSignedExprWidth (q+1) E+1)^2 ∧
    P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+m ∧
    QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) = gs.length ∧
    q1FrequencyRitzInputWidth N.size+P.nodes+m ≤ q1FrequencyRitzInputWidth N.size+C+m := by
  intro N p
  dsimp only
  let q := q1NodalNewNodeEntryPrecision N p
  let s := q1NodalNewNodeEntryScaleBits p
  let E := q1NodalNewNodeEntryExpr q s
  have he := boolean_signed_expr_resources (q+1) E
  have hn : (q1NodalNewNodeEntryProgram N p).nodes ≤ q1NodalNewNodeEntryNodeBound N p := by
    have hp := ne_prefix_size N N.size q
    unfold q1NodalNewNodeEntryProgram q1NodalNewNodeEntryFullProgram
    change (q1NodalDirectEntryPrefix N N.size q).nodes+
      (booleanSignedExprProgram (q+1) E).nodes ≤ _
    change _ ≤ 2*q1CosWordNodeBound N N.size q+6*N.size+2+booleanSignedExprBudget (q+1) E
    omega
  have hd := boolean_dag_resources (q1NodalNewNodeEntryProgram N p).graph
    (q1NodalNewNodeEntryProgram N p).output
  refine ⟨?_,?_,he.2.1,hn,hd.1,?_,hd.2.2.1,hd.2.2.2,by omega⟩
  · change 210 ≤ 512
    norm_num
  · exact ne_width q s
  · exact hd.2.1.trans (by omega)



private theorem nr_cos_square_gap (N : ℕ) [NeZero N] (k : Fin N) (hk : k ≠ 0) :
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

private theorem nr_signed_bounds (c : ℝ) (e : Fin 2) (hc : -1 ≤ c ∧ c ≤ 1) :
    -1 ≤ q1NodalSignedCos c e ∧ q1NodalSignedCos c e ≤ 1 := by
  unfold q1NodalSignedCos
  split_ifs <;> constructor <;> linarith

private theorem nr_signed_square (c : ℝ) (e : Fin 2) :
    (q1NodalSignedCos c e)^2 = c^2 := by
  unfold q1NodalSignedCos
  split_ifs <;> ring

private theorem nr_mu_gap_generic (x y t : ℝ) (ht : 0 ≤ t)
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

private theorem nr_g_gap_generic (A B t : ℝ)
    (hA : 0 ≤ A ∧ A ≤ 1) (hB : 0 ≤ B ∧ B ≤ 1)
    (hgap : 4*t ≤ A ∨ 4*t ≤ B) :
    t ≤ A+B-(4/3:ℝ)*A*B := by
  have hp1 := mul_nonneg hA.1 (sub_nonneg.mpr hB.2)
  have hp2 := mul_nonneg hB.1 (sub_nonneg.mpr hA.2)
  rcases hgap with hg | hg <;> nlinarith

private theorem nr_actual_gaps (N : ℕ) [NeZero N] (j l : Fin N)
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
    · exact Or.inl (by simpa only [mul_one_div] using nr_cos_square_gap N j h)
    · exact Or.inr (by simpa only [mul_one_div] using nr_cos_square_gap N l h)
  constructor
  · intro e
    exact nr_mu_gap_generic _ _ _ (by positivity)
      (nr_signed_bounds _ e.1 hj) (nr_signed_bounds _ e.2 hl)
      (by simpa only [nr_signed_square] using hg)
  · have hA : 0 ≤ 1-(q1AliasCos N j)^2 ∧ 1-(q1AliasCos N j)^2 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (q1AliasCos N j)]
    have hB : 0 ≤ 1-(q1AliasCos N l)^2 ∧ 1-(q1AliasCos N l)^2 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (q1AliasCos N l)]
    exact nr_g_gap_generic _ _ _ hA hB hg


private theorem ns_mul_error (x₁ x₂ y₁ y₂ M₁ M₂ e₁ e₂ : ℝ)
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

private theorem ns_signed_bounds (c : ℝ) (e : Fin 2) (hc : -1 ≤ c ∧ c ≤ 1) :
    -1 ≤ q1NodalSignedCos c e ∧ q1NodalSignedCos c e ≤ 1 := by
  unfold q1NodalSignedCos
  split_ifs <;> constructor <;> linarith

private theorem ns_signed_error (c c' η : ℝ) (e : Fin 2) (hc : |c'-c| ≤ η) :
    |q1NodalSignedCos c' e-q1NodalSignedCos c e| ≤ η := by
  unfold q1NodalSignedCos
  split_ifs
  · exact hc
  · simpa only [neg_sub_neg,abs_sub_comm] using hc

private theorem ns_mu_v_lipschitz (c d c' d' η : ℝ)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (hc' : -1 ≤ c' ∧ c' ≤ 1) (hd' : -1 ≤ d' ∧ d' ≤ 1)
    (hη : 0 ≤ η) (hec : |c'-c| ≤ η) (hed : |d'-d| ≤ η) (e : Fin 2 × Fin 2) :
    |q1NodalAliasMu c' d' e-q1NodalAliasMu c d e| ≤ 4*η ∧
    |q1NodalAliasV c' d' e-q1NodalAliasV c d e| ≤ η := by
  have hx := ns_signed_bounds c e.1 hc
  have hy := ns_signed_bounds d e.2 hd
  have hx' := ns_signed_bounds c' e.1 hc'
  have hy' := ns_signed_bounds d' e.2 hd'
  have hex := ns_signed_error c c' η e.1 hec
  have hey := ns_signed_error d d' η e.2 hed
  have hp := ns_mul_error _ _ _ _ 1 1 η η (abs_le.mpr hx') (abs_le.mpr hy)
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

private theorem ns_v_bounds (c d : ℝ) (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (e : Fin 2 × Fin 2) : 0 ≤ q1NodalAliasV c d e ∧ q1NodalAliasV c d e ≤ 1 := by
  have hx := ns_signed_bounds c e.1 hc
  have hy := ns_signed_bounds d e.2 hd
  have hxp : 0 ≤ 1+q1NodalSignedCos c e.1 := by linarith
  have hyp : 0 ≤ 1+q1NodalSignedCos d e.2 := by linarith
  have hp := mul_nonneg hxp hyp
  have hp' := mul_le_mul (show 1+q1NodalSignedCos c e.1 ≤ 2 by linarith)
    (show 1+q1NodalSignedCos d e.2 ≤ 2 by linarith) hyp (by norm_num : (0:ℝ) ≤ 2)
  unfold q1NodalAliasV
  constructor <;> nlinarith

private theorem ns_g_ab_lipschitz (A B A' B' η : ℝ)
    (hA : 0 ≤ A ∧ A ≤ 1) (hB' : 0 ≤ B' ∧ B' ≤ 1)
    (hη : 0 ≤ η) (heA : |A'-A| ≤ 2*η) (heB : |B'-B| ≤ 2*η) :
    |(A'+B'-(4/3:ℝ)*A'*B')-(A+B-(4/3:ℝ)*A*B)| ≤ 4*η := by
  have hca : |1-(4/3:ℝ)*A| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have hcb : |1-(4/3:ℝ)*B'| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have h1 : |(A'-A)*(1-(4/3:ℝ)*B')| ≤ 2*η := by
    rw [abs_mul]
    have h := mul_le_mul heA hcb (abs_nonneg _) (by positivity : 0 ≤ 2*η)
    simpa only [mul_one] using h
  have h2 : |(B'-B)*(1-(4/3:ℝ)*A)| ≤ 2*η := by
    rw [abs_mul]
    have h := mul_le_mul heB hca (abs_nonneg _) (by positivity : 0 ≤ 2*η)
    simpa only [mul_one] using h
  have he : (A'+B'-(4/3:ℝ)*A'*B')-(A+B-(4/3:ℝ)*A*B)=
      (A'-A)*(1-(4/3:ℝ)*B')+(B'-B)*(1-(4/3:ℝ)*A) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

private theorem ns_g_lipschitz (c d c' d' η : ℝ)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (hc' : -1 ≤ c' ∧ c' ≤ 1) (hd' : -1 ≤ d' ∧ d' ≤ 1)
    (hη : 0 ≤ η) (hec : |c'-c| ≤ η) (hed : |d'-d| ≤ η) :
    |q1NodalAliasG c' d'-q1NodalAliasG c d| ≤ 4*η := by
  have hAc := ns_mul_error c' c c' c 1 1 η η (abs_le.mpr hc') (abs_le.mpr hc)
    hec hec (by norm_num) hη
  have hBd := ns_mul_error d' d d' d 1 1 η η (abs_le.mpr hd') (abs_le.mpr hd)
    hed hed (by norm_num) hη
  have hA : 0 ≤ 1-c^2 ∧ 1-c^2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg c]
  have hB' : 0 ≤ 1-d'^2 ∧ 1-d'^2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg d']
  apply ns_g_ab_lipschitz _ _ _ _ η hA hB' hη
  · have h := abs_le.mp hAc
    apply abs_le.mpr
    constructor <;> nlinarith
  · have h := abs_le.mp hBd
    apply abs_le.mpr
    constructor <;> nlinarith

private theorem ns_inverse_error (a b τ η : ℝ) (hτ : 0<τ) (hη : 0 ≤ η)
    (ha : τ/2 ≤ a) (hb : τ ≤ b) (he : |a-b| ≤ 4*η) :
    |a⁻¹-b⁻¹| ≤ 8*η/τ^2 := by
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := hτ.trans_le hb
  have hp0 : 0<a*b := mul_pos ha0 hb0
  have hp : τ^2/2 ≤ a*b := by
    have h := mul_le_mul ha hb hτ.le ha0.le
    nlinarith
  have hid : a⁻¹-b⁻¹=(b-a)/(a*b) := by field_simp
  rw [hid,abs_div,abs_mul,abs_of_pos ha0,abs_of_pos hb0,abs_sub_comm]
  apply (div_le_iff₀ hp0).2
  calc
    |a-b| ≤ 4*η := he
    _ = (8*η/τ^2)*(τ^2/2) := by field_simp; ring
    _ ≤ (8*η/τ^2)*(a*b) := mul_le_mul_of_nonneg_left hp (by positivity)

private theorem ni_ediv_grid (s : ℕ) (P D : ℤ) (hD : 0<D) :
    |(((2:ℤ)^s*P/D : ℤ):ℝ)/(2:ℝ)^s-(P:ℝ)/(D:ℝ)| ≤ 1/(2:ℝ)^s := by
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
  have he : ((A/D:ℤ):ℝ)/(2:ℝ)^s-(P:ℝ)/(D:ℝ)=
      -((A%D:ℤ):ℝ)/((2:ℝ)^s*(D:ℝ)) := by
    apply (eq_div_iff (ne_of_gt (mul_pos hS hDR))).2
    field_simp
    nlinarith only [hidR]
  change |((A/D:ℤ):ℝ)/(2:ℝ)^s-(P:ℝ)/(D:ℝ)| ≤ _
  rw [he,abs_div,abs_neg,abs_of_nonneg hr0,abs_of_pos (mul_pos hS hDR)]
  apply (div_le_iff₀ (mul_pos hS hDR)).2
  calc
    ((A%D:ℤ):ℝ) ≤ (D:ℝ) := hr1
    _ = (1/(2:ℝ)^s)*((2:ℝ)^s*(D:ℝ)) := by field_simp


private def niA (q : ℕ) (x : Fin 7 → ℤ) (i : Fin 7) : ℤ := (2:ℤ)^(2*q)-(x i)^2
private def niG (q : ℕ) (x : Fin 7 → ℤ) : ℤ :=
  3*(2:ℤ)^(2*q)*(niA q x 0+niA q x 1)-4*niA q x 0*niA q x 1
private def niV (q : ℕ) (x : Fin 7 → ℤ) : ℤ :=
  ((2:ℤ)^q+(1-2*x 2)*x 0)*((2:ℤ)^q+(1-2*x 3)*x 1)
private def niActive (x : Fin 7 → ℤ) : ℤ := x 4+x 5-x 4*x 5
private def niSign (x : Fin 7 → ℤ) : ℤ := (1-2*x 2*x 4)*(1-2*x 3*x 5)
private def niT (q : ℕ) (x : Fin 7 → ℤ) : ℤ :=
  x 1*niA q x 0*(1-x 4)*x 5+x 0*niA q x 1*x 4*(1-x 5)
private def niP (q : ℕ) (x : Fin 7 → ℤ) : ℤ :=
  2*(2:ℤ)^q*niG q x*niActive x*niSign x-3*niV q x*niT q x
private def niZ (x : Fin 7 → ℤ) : ℤ :=
  niActive x*niSign x*(1-(1-x 2)*(1-x 3))
private def niD (q : ℕ) (x : Fin 7 → ℤ) : ℤ := 4*(2:ℤ)^q*niG q x
private def niInput (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ) : Fin 7 → ℤ :=
  ![C1,C2,if e.1=1 then 1 else 0,if e.2=1 then 1 else 0,
    if f.1=1 then 1 else 0,if f.2=1 then 1 else 0,z]

attribute [local irreducible] booleanSignedRatio

private theorem ni_quotient_parse (q s : ℕ) (x : Fin 7 → ℤ) :
    booleanSignedExprEval x (q1NodalNewNodeEntryQuotientExpr q s)=
      booleanSignedRatio ((2:ℤ)^s*((1-x 6)*niP q x+x 6*niZ x))
        ((1-x 6)*niD q x+2*x 6) := by
  simp only [q1NodalNewNodeEntryQuotientExpr,q1NodalNewNodeExprNumerator,
    q1NodalNewNodeExprDenominator,q1NodalNewNodeExprSelect,q1NodalNewNodeExprOneMinus,
    q1NodalNewNodeExprP,q1NodalNewNodeExprZeroP,q1NodalNewNodeExprG,
    q1NodalNewNodeExprA,q1NodalNewNodeExprT,q1NodalNewNodeExprV,
    q1NodalNewNodeExprCosSign,q1NodalNewNodeExprActive,q1NodalNewNodeExprParitySign,
    q1NodalNewNodeExprNonconstantRow,q1NodalNewNodeExprSub,q1NodalNewNodeExprThree,
    booleanSignedExprEval,pow_zero,pow_one]
  rw [show (2:ℤ)^(q+1)=2*(2:ℤ)^q by ring,
    show (2:ℤ)^(q+2)=4*(2:ℤ)^q by ring]
  congr 1 <;> dsimp only [niP,niZ,niD,niG,niA,niT,niV,niActive,niSign] <;> ring

private theorem ni_ratio_positive (P D : ℤ) (hD : 0<D) :
    booleanSignedRatio P D=P/D := by
  unfold booleanSignedRatio
  rw [if_neg (not_lt.mpr hD.le),Int.natCast_natAbs,abs_of_pos hD]

private theorem ni_nonzero_grid (q s : ℕ) (x : Fin 7 → ℤ) (hz : x 6=0)
    (hD : 0<niD q x) :
    |((booleanSignedExprEval x (q1NodalNewNodeEntryQuotientExpr q s):ℤ):ℝ)/(2:ℝ)^s-
      (niP q x:ℝ)/(niD q x:ℝ)| ≤ 1/(2:ℝ)^s := by
  rw [ni_quotient_parse]
  simp only [hz,sub_zero,one_mul,zero_mul,mul_zero,add_zero]
  rw [ni_ratio_positive _ _ hD]
  exact ni_ediv_grid s (niP q x) (niD q x) hD

private theorem ni_zero_grid (q s : ℕ) (x : Fin 7 → ℤ) (hz : x 6=1) (hs : 1 ≤ s) :
    ((booleanSignedExprEval x (q1NodalNewNodeEntryQuotientExpr q s):ℤ):ℝ)/(2:ℝ)^s=
      (niZ x:ℝ)/2 := by
  rw [ni_quotient_parse]
  simp only [hz,sub_self,zero_mul,one_mul,zero_add,mul_one]
  rw [ni_ratio_positive _ _ (by norm_num : (0:ℤ)<2)]
  have hp : (2:ℤ)^s=2*(2:ℤ)^(s-1) := by
    rw [show s=1+(s-1) by omega,pow_add]
    norm_num
  have hd : (2:ℤ)^s*niZ x/2=(2:ℤ)^(s-1)*niZ x := by
    rw [hp,mul_assoc,Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ)≠0)]
  rw [hd]
  have hpR : (2:ℝ)^s=2*(2:ℝ)^(s-1) := by exact_mod_cast hp
  push_cast
  rw [hpR]
  field_simp

private def nrActive (f : Fin 2 × Fin 2) : ℝ :=
  (if f.1=1 then 1 else 0)+(if f.2=1 then 1 else 0)-
    (if f.1=1 then 1 else 0)*(if f.2=1 then 1 else 0)
private def nrSign (e f : Fin 2 × Fin 2) : ℝ :=
  (1-2*(if e.1=1 then 1 else 0)*(if f.1=1 then 1 else 0))*
    (1-2*(if e.2=1 then 1 else 0)*(if f.2=1 then 1 else 0))
private def nrT (c d : ℝ) (f : Fin 2 × Fin 2) : ℝ :=
  d*(1-c^2)*(1-(if f.1=1 then 1 else 0))*(if f.2=1 then 1 else 0)+
    c*(1-d^2)*(if f.1=1 then 1 else 0)*(1-(if f.2=1 then 1 else 0))
private noncomputable def nrReal (c d : ℝ) (e f : Fin 2 × Fin 2) : ℝ :=
  nrActive f*nrSign e f/2-q1NodalAliasV c d e*nrT c d f/q1NodalAliasG c d

private theorem nr_original_nonzero (N : ℕ) [NeZero N] (k : Fin N × Fin N)
    (hk : k≠(0,0)) (e f : Fin 2 × Fin 2) :
    q1NodalNewNodePaddedRationalLiftBlock N k e f=
      nrReal (q1AliasCos N k.1) (q1AliasCos N k.2) e f := by
  rcases e with ⟨e1,e2⟩
  rcases f with ⟨f1,f2⟩
  fin_cases e1 <;> fin_cases e2 <;> fin_cases f1 <;> fin_cases f2 <;>
    norm_num [q1NodalNewNodePaddedRationalLiftBlock,q1NodalNewNodeRationalLiftBlock,hk,
      nrReal,nrActive,nrSign,nrT,q1NodalNewNodeParitySign,q1DetailIndex,
      q1NodalNewNodeCouplingNumerator,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

private theorem nr_original_zero (N : ℕ) [NeZero N] (e f : Fin 2 × Fin 2)
    (C1 C2 : ℤ) :
    (niZ (niInput C1 C2 e f 1):ℝ)/2=
      q1NodalNewNodePaddedRationalLiftBlock N (0,0) e f := by
  have h2 : niInput C1 C2 e f 1 2=(if e.1=1 then 1 else 0) := rfl
  have h3 : niInput C1 C2 e f 1 3=(if e.2=1 then 1 else 0) := rfl
  have h4 : niInput C1 C2 e f 1 4=(if f.1=1 then 1 else 0) := rfl
  have h5 : niInput C1 C2 e f 1 5=(if f.2=1 then 1 else 0) := rfl
  unfold niZ niActive niSign
  rw [h2,h3,h4,h5]
  rcases e with ⟨e1,e2⟩
  rcases f with ⟨f1,f2⟩
  fin_cases e1 <;> fin_cases e2 <;> fin_cases f1 <;> fin_cases f2 <;>
    norm_num [q1NodalNewNodePaddedRationalLiftBlock,q1NodalNewNodeRationalLiftBlock,
      q1NodalNewNodeParitySign,q1DetailIndex,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

private theorem ni_signed_fraction (C : ℤ) (a : ℝ) (e : Fin 2) :
    q1NodalSignedCos ((C:ℝ)/a) e=
      (((1-2*(if e=1 then 1 else 0:ℤ))*C:ℤ):ℝ)/a := by
  fin_cases e
  · norm_num [q1NodalSignedCos]
  · norm_num [q1NodalSignedCos]
    ring
private theorem ni_pow_two_q (q : ℕ) :
    (2:ℝ)^(2*q)=((2:ℝ)^q)^2 := by rw [Nat.mul_comm 2 q,pow_mul]

private theorem ni_G_cast (q : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ) :
    (niG q (niInput C1 C2 e f z):ℝ)=
      3*((2:ℝ)^q)^4*q1NodalAliasG ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) := by
  unfold niG niA niInput q1NodalAliasG
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  push_cast
  simp only [ni_pow_two_q]
  field_simp

private theorem ni_V_cast (q : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ) :
    (niV q (niInput C1 C2 e f z):ℝ)=
      4*((2:ℝ)^q)^2*q1NodalAliasV ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e := by
  unfold niV niInput q1NodalAliasV
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,ni_signed_fraction]
  push_cast
  field_simp

private theorem ni_T_cast (q : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ) :
    (niT q (niInput C1 C2 e f z):ℝ)=
      ((2:ℝ)^q)^3*nrT ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) f := by
  unfold niT niA niInput nrT
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_four]
  have h5 : (![C1,C2,if e.1=1 then 1 else 0,if e.2=1 then 1 else 0,
    if f.1=1 then 1 else 0,if f.2=1 then 1 else 0,z] : Fin 7 → ℤ) 5=
      (if f.2=1 then 1 else 0) := rfl
  rw [h5]
  push_cast
  simp only [ni_pow_two_q]
  rcases f with ⟨f1,f2⟩
  fin_cases f1 <;> fin_cases f2 <;> norm_num <;> field_simp

private theorem ni_flags_cast (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ) :
    (niActive (niInput C1 C2 e f z):ℝ)=nrActive f ∧
      (niSign (niInput C1 C2 e f z):ℝ)=nrSign e f := by
  have h2 : niInput C1 C2 e f z 2=(if e.1=1 then 1 else 0) := rfl
  have h3 : niInput C1 C2 e f z 3=(if e.2=1 then 1 else 0) := rfl
  have h4 : niInput C1 C2 e f z 4=(if f.1=1 then 1 else 0) := rfl
  have h5 : niInput C1 C2 e f z 5=(if f.2=1 then 1 else 0) := rfl
  unfold niActive niSign nrActive nrSign
  rw [h2,h3,h4,h5]
  rcases e with ⟨e1,e2⟩
  rcases f with ⟨f1,f2⟩
  fin_cases e1 <;> fin_cases e2 <;> fin_cases f1 <;> fin_cases f2 <;> norm_num

private theorem ni_common_fraction (q : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ)
    (hg : 0<q1NodalAliasG ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q)) :
    (niP q (niInput C1 C2 e f z):ℝ)/(niD q (niInput C1 C2 e f z):ℝ)=
      nrReal ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e f := by
  unfold niP niD
  push_cast
  rw [ni_G_cast,ni_V_cast,ni_T_cast,(ni_flags_cast C1 C2 e f z).1,
    (ni_flags_cast C1 C2 e f z).2]
  unfold nrReal
  field_simp
  ring

private theorem ne_precision (N : ℕ) [NeZero N] (p : ℕ) :
    let q := q1NodalNewNodeEntryPrecision N p
    let s := q1NodalNewNodeEntryScaleBits p
    let η := (13/4:ℝ)/(2:ℝ)^q
    4*η ≤ (1/(N:ℝ)^2)/2 ∧
      32*η/(1/(N:ℝ)^2)^2+1/(2:ℝ)^s ≤ 1/(2:ℝ)^(p+4) := by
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
  have hN4 : (N:ℝ)^4 ≤ A^4 := pow_le_pow_left₀ (by positivity) hA 4
  have hN24 : (N:ℝ)^2 ≤ A^4 := by
    have h : (N:ℝ)^2 ≤ (N:ℝ)^4 := pow_le_pow_right₀ hN (by decide : 2 ≤ 4)
    exact h.trans hN4
  have hq : (2:ℝ)^(q1NodalNewNodeEntryPrecision N p)=P*A^4*65536 := by
    simp only [q1NodalNewNodeEntryPrecision,show 4*N.size=N.size*4 by omega,pow_add,pow_mul]
    norm_num
    rfl
  have hs : (2:ℝ)^(q1NodalNewNodeEntryScaleBits p)=P*256 := by
    simp only [q1NodalNewNodeEntryScaleBits,pow_add]
    norm_num
    rfl
  have hp : (2:ℝ)^(p+4)=P*16 := by norm_num [pow_add,P]
  rw [hq,hs,hp]
  constructor
  · have he : 4*((13/4:ℝ)/(P*A^4*65536))=13/(P*A^4*65536) := by ring
    rw [he,div_div]
    apply (div_le_div_iff₀ (by positivity : 0<P*A^4*65536)
      (by positivity : 0<(N:ℝ)^2*2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ A^4)]
  · have he : 32*((13/4:ℝ)/(P*A^4*65536))/(1/(N:ℝ)^2)^2+1/(P*256) =
        (104*(N:ℝ)^4+(256:ℝ)*A^4)/(65536*P*A^4) := by
      field_simp
      ring
    rw [he]
    apply (div_le_div_iff₀ (by positivity : 0<(65536:ℝ)*P*A^4) (by positivity : 0<P*16)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hN4 hP0.le]



private theorem eb_ratio_bound (c₁ c₂ : ℝ)
    (h₁ : -1 ≤ c₁ ∧ c₁ ≤ 1) (h₂ : -1 ≤ c₂ ∧ c₂ ≤ 1) :
    |c₂*(1-c₁^2)/q1NodalAliasG c₁ c₂| ≤ 3 ∧
    |c₁*(1-c₂^2)/q1NodalAliasG c₁ c₂| ≤ 3 := by
  let A := 1-c₁^2
  let B := 1-c₂^2
  let G := q1NodalAliasG c₁ c₂
  have hA : 0 ≤ A ∧ A ≤ 1 := by dsimp [A]; constructor <;> nlinarith [sq_nonneg c₁]
  have hB : 0 ≤ B ∧ B ≤ 1 := by dsimp [B]; constructor <;> nlinarith [sq_nonneg c₂]
  have hG : A+B ≤ 3*G := by
    dsimp [G,q1NodalAliasG,A,B]
    have h0 := mul_nonneg hA.1 (sub_nonneg.mpr hB.2)
    have h1 := mul_nonneg hB.1 (sub_nonneg.mpr hA.2)
    dsimp [A,B] at h0 h1
    nlinarith
  have hgn : 0 ≤ G := by linarith [hA.1,hB.1]
  have hc₁ : |c₁| ≤ 1 := abs_le.mpr h₁
  have hc₂ : |c₂| ≤ 1 := abs_le.mpr h₂
  have hnum₁ : |c₂*A| ≤ A := by
    rw [abs_mul,abs_of_nonneg hA.1]
    nlinarith
  have hnum₂ : |c₁*B| ≤ B := by
    rw [abs_mul,abs_of_nonneg hB.1]
    nlinarith
  change |c₂*A/G| ≤ 3 ∧ |c₁*B/G| ≤ 3
  by_cases hg : G=0
  · simp [hg]
  · have hgp : 0<G := lt_of_le_of_ne hgn (Ne.symm hg)
    rw [abs_div,abs_of_pos hgp,abs_div,abs_of_pos hgp]
    constructor
    · apply (div_le_iff₀ hgp).mpr
      linarith [hB.1]
    · apply (div_le_iff₀ hgp).mpr
      linarith [hA.1]

private theorem eb_signed_bounds (c : ℝ) (hc : -1 ≤ c ∧ c ≤ 1) (e : Fin 2) :
    -1 ≤ q1NodalSignedCos c e ∧ q1NodalSignedCos c e ≤ 1 := by
  unfold q1NodalSignedCos
  split_ifs <;> constructor <;> linarith

private theorem eb_v_bounds (c d : ℝ) (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (e : Fin 2 × Fin 2) : 0 ≤ q1NodalAliasV c d e ∧ q1NodalAliasV c d e ≤ 1 := by
  have hx := eb_signed_bounds c hc e.1
  have hy := eb_signed_bounds d hd e.2
  have hp := mul_le_mul (by linarith : 1+q1NodalSignedCos c e.1 ≤ 2)
    (by linarith : 1+q1NodalSignedCos d e.2 ≤ 2)
    (by linarith : 0 ≤ 1+q1NodalSignedCos d e.2) (by norm_num : (0:ℝ) ≤ 2)
  unfold q1NodalAliasV
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  · nlinarith

private theorem eb_sign (e : Fin 2 × Fin 2) (d : Fin 3) :
    |q1NodalNewNodeParitySign e d/2|=(1/2:ℝ) := by
  simp [q1NodalNewNodeParitySign,abs_div,abs_pow]

private theorem eb_rational (N : ℕ) [NeZero N] (k : Fin N × Fin N)
    (e : Fin 2 × Fin 2) (d : Fin 3) :
    |q1NodalNewNodeRationalLiftBlock N k e d| ≤ (7/2:ℝ) := by
  by_cases hk : k=(0,0)
  · simp only [q1NodalNewNodeRationalLiftBlock,hk,ite_true]
    split_ifs
    · norm_num
    · rw [eb_sign]
      norm_num
  · let c := q1AliasCos N k.1
    let t := q1AliasCos N k.2
    have hc : -1 ≤ c ∧ c ≤ 1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have ht : -1 ≤ t ∧ t ≤ 1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have hv := eb_v_bounds c t hc ht e
    have hr : |q1NodalNewNodeCouplingNumerator c t d/q1NodalAliasG c t| ≤ 3 := by
      have hb := eb_ratio_bound c t hc ht
      fin_cases d
      · change |t*(1-c^2)/q1NodalAliasG c t| ≤ 3
        exact hb.1
      · change |c*(1-t^2)/q1NodalAliasG c t| ≤ 3
        exact hb.2
      · norm_num [q1NodalNewNodeCouplingNumerator]
    have hcor : |q1NodalAliasV c t e*q1NodalNewNodeCouplingNumerator c t d/q1NodalAliasG c t| ≤ 3 := by
      rw [show q1NodalAliasV c t e*q1NodalNewNodeCouplingNumerator c t d/q1NodalAliasG c t=
        q1NodalAliasV c t e*(q1NodalNewNodeCouplingNumerator c t d/q1NodalAliasG c t) by ring,
        abs_mul,abs_of_nonneg hv.1]
      simpa only [one_mul] using mul_le_mul hv.2 hr (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simp only [q1NodalNewNodeRationalLiftBlock,hk,ite_false]
    change |q1NodalNewNodeParitySign e d/2-
      q1NodalAliasV c t e*q1NodalNewNodeCouplingNumerator c t d/q1NodalAliasG c t| ≤ _
    have hs := abs_sub (q1NodalNewNodeParitySign e d/2)
      (q1NodalAliasV c t e*q1NodalNewNodeCouplingNumerator c t d/q1NodalAliasG c t)
    rw [eb_sign] at hs
    linarith

private theorem ne_original_bound (N : ℕ) [NeZero N] (k : Fin N × Fin N)
    (e f : Fin 2 × Fin 2) : |q1NodalNewNodePaddedRationalLiftBlock N k e f| ≤ 7 := by
  unfold q1NodalNewNodePaddedRationalLiftBlock
  split_ifs
  · exact (eb_rational N k e 0).trans (by norm_num)
  · exact (eb_rational N k e 1).trans (by norm_num)
  · exact (eb_rational N k e 2).trans (by norm_num)
  · norm_num


private theorem tm_mul_error (x₁ x₂ y₁ y₂ M₁ M₂ e₁ e₂ : ℝ)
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

private def ntNumeratorT (c d β γ : ℝ) : ℝ := β*d*(1-c^2)+γ*c*(1-d^2)

private theorem nt_bounds_stability (c d c' d' β γ η : ℝ)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (hc' : -1 ≤ c' ∧ c' ≤ 1) (hd' : -1 ≤ d' ∧ d' ≤ 1)
    (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1) (hη : 0 ≤ η)
    (hec : |c'-c| ≤ η) (hed : |d'-d| ≤ η) :
    |ntNumeratorT c d β γ| ≤ 2 ∧
    |ntNumeratorT c' d' β γ-ntNumeratorT c d β γ| ≤ 6*η := by
  have hA : 0 ≤ 1-c^2 ∧ 1-c^2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg c]
  have hB : 0 ≤ 1-d^2 ∧ 1-d^2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg d]
  have hca : |1-c^2| ≤ 1 := by rw [abs_of_nonneg hA.1]; exact hA.2
  have hdb : |1-d^2| ≤ 1 := by rw [abs_of_nonneg hB.1]; exact hB.2
  have hCs := tm_mul_error c' c c' c 1 1 η η (abs_le.mpr hc') (abs_le.mpr hc)
    hec hec (by norm_num) hη
  have hDs := tm_mul_error d' d d' d 1 1 η η (abs_le.mpr hd') (abs_le.mpr hd)
    hed hed (by norm_num) hη
  have heA : |(1-c'^2)-(1-c^2)| ≤ 2*η := by
    rw [show (1-c'^2)-(1-c^2)=-(c'*c'-c*c) by ring,abs_neg]
    simpa only [one_mul,←two_mul] using hCs
  have heB : |(1-d'^2)-(1-d^2)| ≤ 2*η := by
    rw [show (1-d'^2)-(1-d^2)=-(d'*d'-d*d) by ring,abs_neg]
    simpa only [one_mul,←two_mul] using hDs
  have hu : |d'*(1-c'^2)-d*(1-c^2)| ≤ 3*η := by
    have h := tm_mul_error d' d (1-c'^2) (1-c^2) 1 1 η (2*η)
      (abs_le.mpr hd') hca hed heA (by norm_num) hη
    nlinarith
  have hv : |c'*(1-d'^2)-c*(1-d^2)| ≤ 3*η := by
    have h := tm_mul_error c' c (1-d'^2) (1-d^2) 1 1 η (2*η)
      (abs_le.mpr hc') hdb hec heB (by norm_num) hη
    nlinarith
  have hub : |d*(1-c^2)| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (abs_le.mpr hd) hca (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hvb : |c*(1-d^2)| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (abs_le.mpr hc) hdb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hβb : |β*(d*(1-c^2))| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hβ hub (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hγb : |γ*(c*(1-d^2))| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hγ hvb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hβe : |β*(d'*(1-c'^2)-d*(1-c^2))| ≤ 3*η := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hβ hu (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hγe : |γ*(c'*(1-d'^2)-c*(1-d^2))| ≤ 3*η := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hγ hv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  constructor
  · have he : ntNumeratorT c d β γ=β*(d*(1-c^2))+γ*(c*(1-d^2)) := by
      unfold ntNumeratorT
      ring
    rw [he]
    linarith [abs_add_le (β*(d*(1-c^2))) (γ*(c*(1-d^2)))]
  · have he : ntNumeratorT c' d' β γ-ntNumeratorT c d β γ=
        β*(d'*(1-c'^2)-d*(1-c^2))+γ*(c'*(1-d'^2)-c*(1-d^2)) := by
      unfold ntNumeratorT
      ring
    rw [he]
    linarith [abs_add_le (β*(d'*(1-c'^2)-d*(1-c^2))) (γ*(c'*(1-d'^2)-c*(1-d^2)))]


private theorem nr_T_bounds_stability (c d c' d' η : ℝ) (f : Fin 2 × Fin 2)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (hc' : -1 ≤ c' ∧ c' ≤ 1) (hd' : -1 ≤ d' ∧ d' ≤ 1)
    (hη : 0 ≤ η) (hec : |c'-c| ≤ η) (hed : |d'-d| ≤ η) :
    |nrT c d f| ≤ 2 ∧ |nrT c' d' f-nrT c d f| ≤ 6*η := by
  let β : ℝ := (1-(if f.1=1 then 1 else 0))*(if f.2=1 then 1 else 0)
  let γ : ℝ := (if f.1=1 then 1 else 0)*(1-(if f.2=1 then 1 else 0))
  have hβ : |β| ≤ 1 := by
    rcases f with ⟨f1,f2⟩
    fin_cases f1 <;> fin_cases f2 <;> norm_num [β]
  have hγ : |γ| ≤ 1 := by
    rcases f with ⟨f1,f2⟩
    fin_cases f1 <;> fin_cases f2 <;> norm_num [γ]
  have ht (x y : ℝ) : nrT x y f=ntNumeratorT x y β γ := by
    dsimp only [nrT,ntNumeratorT,β,γ]
    ring
  rw [ht,ht]
  exact nt_bounds_stability c d c' d' β γ η hc hd hc' hd' hβ hγ hη hec hed

private theorem nr_stability (c d c' d' η τ : ℝ) (e f : Fin 2 × Fin 2)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (hc' : -1 ≤ c' ∧ c' ≤ 1) (hd' : -1 ≤ d' ∧ d' ≤ 1)
    (hη : 0 ≤ η) (hτ : 0<τ) (hτ1 : τ ≤ 1)
    (hec : |c'-c| ≤ η) (hed : |d'-d| ≤ η)
    (hg : τ ≤ q1NodalAliasG c d) (hsmall : 4*η ≤ τ/2) :
    τ/2 ≤ q1NodalAliasG c' d' ∧
      |nrReal c' d' e f-nrReal c d e f| ≤ 32*η/τ^2 := by
  let g := q1NodalAliasG c d
  let g' := q1NodalAliasG c' d'
  let w := q1NodalAliasV c d e*nrT c d f
  let w' := q1NodalAliasV c' d' e*nrT c' d' f
  have heg := ns_g_lipschitz c d c' d' η hc hd hc' hd' hη hec hed
  have hgp : τ/2 ≤ g' := by
    have h := (abs_le.mp heg).1
    change τ ≤ g at hg
    change -(4*η) ≤ g'-g at h
    linarith
  have hg0 : 0<g := hτ.trans_le hg
  have hg'0 : 0<g' := by linarith
  have hT := nr_T_bounds_stability c d c' d' η f hc hd hc' hd' hη hec hed
  have hv := ns_v_bounds c d hc hd e
  have hv' := ns_v_bounds c' d' hc' hd' e
  have hev := (ns_mu_v_lipschitz c d c' d' η hc hd hc' hd' hη hec hed e).2
  have hvabs : |q1NodalAliasV c d e| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1],hv.2⟩
  have hv'abs : |q1NodalAliasV c' d' e| ≤ 1 := abs_le.mpr ⟨by linarith [hv'.1],hv'.2⟩
  have hw : |w| ≤ 2 := by
    dsimp only [w]
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hvabs hT.1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hew : |w'-w| ≤ 8*η := by
    have h := ns_mul_error _ _ _ _ 1 2 η (6*η) hv'abs hT.1 hev hT.2 (by norm_num) hη
    dsimp only [w,w']
    nlinarith
  have hi := ns_inverse_error g' g τ η hτ hη hgp hg heg
  have h1 : |(w'-w)/g'| ≤ 16*η/τ := by
    rw [abs_div,abs_of_pos hg'0]
    calc
      |w'-w|/g' ≤ 8*η/g' := div_le_div_of_nonneg_right hew hg'0.le
      _ ≤ 8*η/(τ/2) := div_le_div_of_nonneg_left (by positivity) (by linarith) hgp
      _ = 16*η/τ := by ring
  have h2 : |w*(g'⁻¹-g⁻¹)| ≤ 16*η/τ^2 := by
    rw [abs_mul]
    have h := mul_le_mul hw hi (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    calc
      _ ≤ 2*(8*η/τ^2) := h
      _ = 16*η/τ^2 := by ring
  refine ⟨hgp,?_⟩
  have hid : nrReal c' d' e f-nrReal c d e f= -((w'-w)/g'+w*(g'⁻¹-g⁻¹)) := by
    dsimp only [nrReal,w,w',g,g']
    field_simp
    ring
  rw [hid,abs_neg]
  have hs : 16*η/τ ≤ 16*η/τ^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg τ])
  calc
    _ ≤ |(w'-w)/g'|+|w*(g'⁻¹-g⁻¹)| := abs_add_le _ _
    _ ≤ 16*η/τ+16*η/τ^2 := add_le_add h1 h2
    _ ≤ 16*η/τ^2+16*η/τ^2 := add_le_add hs le_rfl
    _ = 32*η/τ^2 := by ring

private theorem ni_D_pos (q : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2) (z : ℤ)
    (hg : 0<q1NodalAliasG ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q)) :
    0<niD q (niInput C1 C2 e f z) := by
  have h : (0:ℝ)<(niD q (niInput C1 C2 e f z):ℝ) := by
    unfold niD
    push_cast
    rw [ni_G_cast]
    positivity
  exact_mod_cast h

private theorem ni_nonzero_target (q s : ℕ) (C1 C2 : ℤ) (e f : Fin 2 × Fin 2)
    (hg : 0<q1NodalAliasG ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q)) :
    |((booleanSignedExprEval (niInput C1 C2 e f 0)
      (q1NodalNewNodeEntryQuotientExpr q s):ℤ):ℝ)/(2:ℝ)^s-
      nrReal ((C1:ℝ)/(2:ℝ)^q) ((C2:ℝ)/(2:ℝ)^q) e f| ≤ 1/(2:ℝ)^s := by
  rw [←ni_common_fraction q C1 C2 e f 0 hg]
  exact ni_nonzero_grid q s _ rfl (ni_D_pos q C1 C2 e f 0 hg)

private theorem ne_cos_error (N : ℕ) [NeZero N] (q : ℕ) (k : Fin N) :
    |(q1AngleCosineNumerator N k q q q : ℝ)/(2:ℝ)^q-q1AliasCos N k| ≤
      (13/4:ℝ)/(2:ℝ)^q := by
  have h := q1_angle_cosine_error N k q q q
  have he : 2/(2:ℝ)^q+1/(2:ℝ)^q+1/(2:ℝ)^(q+2)=(13/4:ℝ)/(2:ℝ)^q := by
    rw [pow_add]
    norm_num
    ring
  rwa [he] at h


private theorem ni_actual_integer_nonzero (N : ℕ) [NeZero N] (p : ℕ)
    (j l : Fin N) (e f : Fin 2 × Fin 2) (hz : (j,l)≠(0,0))
    (hg : 0<q1NodalAliasG
      ((q1AngleCosineNumerator N j (q1NodalNewNodeEntryPrecision N p)
        (q1NodalNewNodeEntryPrecision N p) (q1NodalNewNodeEntryPrecision N p):ℝ)/
        (2:ℝ)^(q1NodalNewNodeEntryPrecision N p))
      ((q1AngleCosineNumerator N l (q1NodalNewNodeEntryPrecision N p)
        (q1NodalNewNodeEntryPrecision N p) (q1NodalNewNodeEntryPrecision N p):ℝ)/
        (2:ℝ)^(q1NodalNewNodeEntryPrecision N p))) :
    let q := q1NodalNewNodeEntryPrecision N p
    let s := q1NodalNewNodeEntryScaleBits p
    |(q1NodalNewNodeEntryInteger N p j l e f:ℝ)/(2:ℝ)^s-
      nrReal ((q1AngleCosineNumerator N j q q q:ℝ)/(2:ℝ)^q)
        ((q1AngleCosineNumerator N l q q q:ℝ)/(2:ℝ)^q) e f| ≤ 1/(2:ℝ)^s := by
  dsimp only
  unfold q1NodalNewNodeEntryInteger
  rw [if_neg hz]
  exact ni_nonzero_target _ _ _ _ e f hg

private theorem ni_actual_integer_zero (N : ℕ) [NeZero N] (p : ℕ)
    (j l : Fin N) (e f : Fin 2 × Fin 2) (hz : (j,l)=(0,0)) :
    (q1NodalNewNodeEntryInteger N p j l e f:ℝ)/(2:ℝ)^(q1NodalNewNodeEntryScaleBits p)=
      q1NodalNewNodePaddedRationalLiftBlock N (j,l) e f := by
  unfold q1NodalNewNodeEntryInteger
  rw [if_pos hz]
  rw [ni_zero_grid _ _ _ rfl (by dsimp [q1NodalNewNodeEntryScaleBits]; omega)]
  rw [hz]
  exact nr_original_zero N e f _ _

private theorem ne_integer_error (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) :
    |(q1NodalNewNodeEntryInteger N p j l e f:ℝ)/(2:ℝ)^(q1NodalNewNodeEntryScaleBits p)-
      q1NodalNewNodePaddedRationalLiftBlock N (j,l) e f| ≤ 1/(2:ℝ)^(p+4) := by
  by_cases hz : (j,l)=(0,0)
  · rw [ni_actual_integer_zero N p j l e f hz,sub_self,abs_zero]
    positivity
  · let q := q1NodalNewNodeEntryPrecision N p
    let η := (13/4:ℝ)/(2:ℝ)^q
    let τ := 1/(N:ℝ)^2
    let c := q1AliasCos N j
    let d := q1AliasCos N l
    let c' := (q1AngleCosineNumerator N j q q q:ℝ)/(2:ℝ)^q
    let d' := (q1AngleCosineNumerator N l q q q:ℝ)/(2:ℝ)^q
    have hc : -1 ≤ c ∧ c ≤ 1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have hd : -1 ≤ d ∧ d ≤ 1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have hc' : -1 ≤ c' ∧ c' ≤ 1 := q1_angle_cosine_bounds N j q q q
    have hd' : -1 ≤ d' ∧ d' ≤ 1 := q1_angle_cosine_bounds N l q q q
    have hη : 0 ≤ η := by positivity
    have hτ : 0<τ := by
      have hN0 : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
      exact one_div_pos.mpr (sq_pos_of_pos hN0)
    have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    have hτ1 : τ ≤ 1 := by
      dsimp only [τ]
      exact (div_le_one (by positivity : (0:ℝ)<(N:ℝ)^2)).mpr (by nlinarith)
    have hsmall : 4*η ≤ τ/2 := (ne_precision N p).1
    have hec : |c'-c| ≤ η := ne_cos_error N q j
    have hed : |d'-d| ≤ η := ne_cos_error N q l
    have hgap := (nr_actual_gaps N j l hz).2
    have hstab := nr_stability c d c' d' η τ e f hc hd hc' hd' hη hτ hτ1 hec hed hgap hsmall
    have hg : 0<q1NodalAliasG c' d' := by linarith [hstab.1]
    have hdiv := ni_actual_integer_nonzero N p j l e f hz hg
    dsimp only at hdiv
    rw [nr_original_nonzero N (j,l) hz e f]
    calc
      _ ≤ |(q1NodalNewNodeEntryInteger N p j l e f:ℝ)/(2:ℝ)^(q1NodalNewNodeEntryScaleBits p)-nrReal c' d' e f|+
          |nrReal c' d' e f-nrReal c d e f| := abs_sub_le _ _ _
      _ ≤ 1/(2:ℝ)^(q1NodalNewNodeEntryScaleBits p)+32*η/τ^2 := add_le_add hdiv hstab.2
      _ ≤ 1/(2:ℝ)^(p+4) := by
        have hbudget : 32*η/τ^2+1/(2:ℝ)^(q1NodalNewNodeEntryScaleBits p) ≤ 1/(2:ℝ)^(p+4) := (ne_precision N p).2
        simpa only [add_comm] using hbudget

private theorem ne_integer_range (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2) :
    -(18*(2:ℤ)^(q1NodalNewNodeEntryScaleBits p)) ≤ q1NodalNewNodeEntryInteger N p j l e f ∧
      q1NodalNewNodeEntryInteger N p j l e f ≤ 18*(2:ℤ)^(q1NodalNewNodeEntryScaleBits p) := by
  have he := ne_integer_error N p j l e f
  have hb := ne_original_bound N (j,l) e f
  have hε : (1:ℝ)/(2:ℝ)^(p+4) ≤ 1 := by
    exact (div_le_one (by positivity : (0:ℝ)<(2:ℝ)^(p+4))).mpr
      (one_le_pow₀ (by norm_num))
  have hq : |(q1NodalNewNodeEntryInteger N p j l e f:ℝ)/(2:ℝ)^(q1NodalNewNodeEntryScaleBits p)| ≤ 13 := by
    calc
      _ ≤ |(q1NodalNewNodeEntryInteger N p j l e f:ℝ)/(2:ℝ)^(q1NodalNewNodeEntryScaleBits p)-q1NodalNewNodePaddedRationalLiftBlock N (j,l) e f|+
          |q1NodalNewNodePaddedRationalLiftBlock N (j,l) e f| := by
        have h := abs_add_le ((q1NodalNewNodeEntryInteger N p j l e f:ℝ)/
          (2:ℝ)^(q1NodalNewNodeEntryScaleBits p)-q1NodalNewNodePaddedRationalLiftBlock N (j,l) e f) (q1NodalNewNodePaddedRationalLiftBlock N (j,l) e f)
        simpa only [sub_add_cancel] using h
      _ ≤ 13 := by linarith
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<(2:ℝ)^(q1NodalNewNodeEntryScaleBits p))] at hq
  have hr := (div_le_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^(q1NodalNewNodeEntryScaleBits p))).mp hq
  have h18 : |(q1NodalNewNodeEntryInteger N p j l e f:ℝ)| ≤ 18*(2:ℝ)^(q1NodalNewNodeEntryScaleBits p) := by
    nlinarith [show (0:ℝ) ≤ (2:ℝ)^(q1NodalNewNodeEntryScaleBits p) by positivity]
  have hz := abs_le.mp h18
  constructor
  · exact_mod_cast hz.1
  · exact_mod_cast hz.2

private theorem ne_low_nat (W m : ℕ) (hm : m ≤ W) (a : Reg (W+1)) (z : ℤ)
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


private theorem ne_out_width (q s : ℕ) :
    s+6 ≤ booleanSignedExprWidth (q+1) (q1NodalNewNodeEntryExpr q s) := by
  change s+6 ≤ max (booleanSignedExprWidth (q+1) (q1NodalNewNodeEntryQuotientExpr q s)) (s+6)+1
  exact (Nat.le_max_right _ _).trans (Nat.le_succ _)



attribute [local irreducible] booleanSignedExprWidth q1NodalNewNodeEntryExpr
  q1NodalNewNodeEntryQuotientExpr q1SignedThresholdScan

private theorem ne_threshold_of_value (N p : ℕ) (x : Reg (q1FrequencyRitzInputWidth N.size))
    (z : ℤ)
    (hz : -(18*(2:ℤ)^(q1NodalNewNodeEntryScaleBits p)) ≤ z ∧
      z ≤ 18*(2:ℤ)^(q1NodalNewNodeEntryScaleBits p))
    (hv : let q := q1NodalNewNodeEntryPrecision N p
      let s := q1NodalNewNodeEntryScaleBits p
      let W := booleanSignedExprWidth (q+1) (q1NodalNewNodeEntryExpr q s)
      let a := neWord (q1NodalNewNodeEntryFullProgram N p) x
      booleanWordSignedValue W (fun k => a k.castSucc) (a (Fin.last W)) =
        z+(2:ℤ)^(s+5)) :
    q1NodalNewNodeEntryResult N p x = q1SignedThresholdWord (q1NodalNewNodeEntryScaleBits p) z := by
  let s := q1NodalNewNodeEntryScaleBits p
  let m := q1NodalNewNodeEntryThresholdBits p
  let W := booleanSignedExprWidth (q1NodalNewNodeEntryPrecision N p+1) (q1NodalNewNodeEntryExpr
    (q1NodalNewNodeEntryPrecision N p) s)
  let a := neWord (q1NodalNewNodeEntryFullProgram N p) x
  have hm : m ≤ W := by
    simpa only [m,W,s,q1NodalNewNodeEntryThresholdBits,q1NodalNewNodeEntryScaleBits,
      Nat.add_assoc] using ne_out_width (q1NodalNewNodeEntryPrecision N p) (p+8)

  have ht := q1_signed_threshold_word s z hz
  dsimp only at ht
  have hval : booleanWordSignedValue W (fun k => a k.castSucc) (a (Fin.last W)) =
      (q1SignedThresholdScan s z).threshold := by
    rw [q1_signed_threshold_value]
    change booleanWordSignedValue W (fun k => a k.castSucc) (a (Fin.last W)) = z+(2:ℤ)^(s+5) at hv
    have hp : (2:ℤ)^(s+5) = 32*(2:ℤ)^s := by ring
    rw [hp] at hv
    exact hv
  have hfit : (q1SignedThresholdScan s z).threshold < (2:ℤ)^m := ht.2.1
  have hlo := ne_low_nat W m hm a _ ht.1 hfit hval
  apply (bitVecEquiv m).injective
  apply Fin.ext
  apply Int.natCast_inj.mp
  unfold q1NodalNewNodeEntryResult q1NodalNewNodeEntryProgram
  dsimp only
  change ((bitVecEquiv m (fun j => a ⟨(Fin.rev j).val,by
    have hi : (Fin.rev j).val<W := (Fin.rev j).isLt.trans_le hm
    exact Nat.lt_succ_of_lt hi⟩)).val : ℤ) = _
  exact hlo.trans ht.2.2.symm


/-- The actual graph produces the canonical signed threshold on every valid label. -/
theorem q1_nodal_new_node_entry_word :
  ∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2),
  let s := q1NodalNewNodeEntryScaleBits p
  let R := q1NodalNewNodeEntryInteger N p j l e f
  (-(18*(2 : ℤ)^s) ≤ R ∧ R ≤ 18*(2 : ℤ)^s) ∧
    q1NodalNewNodeEntryResult N p (q1FrequencyRitzInput N j l e f) =
      q1SignedThresholdWord s R := by
  intro N _ p j l e f
  dsimp only
  have hr := ne_integer_range N p j l e f
  exact ⟨hr,ne_threshold_of_value N p (q1FrequencyRitzInput N j l e f) _ hr
    (ne_full_value N p j l e f)⟩


/-- The same actual comparison signal approximates the original padded real J block. -/
theorem q1_nodal_new_node_entry_signal_error :
  ∀ (N : ℕ) [NeZero N] (p : ℕ) (j l : Fin N) (e f : Fin 2 × Fin 2),
  ‖(32 : ℂ) * (q1ComparisonValue (q1NodalNewNodeEntryThresholdBits p)
      (q1NodalNewNodeEntryResult N p (q1FrequencyRitzInput N j l e f)) : ℂ) -
      (q1NodalNewNodePaddedRationalLiftBlock N (j,l) e f : ℂ)‖  ≤
    1/(2 : ℝ)^(p+4) := by
  intro N _ p j l e f
  let s := q1NodalNewNodeEntryScaleBits p
  let R := q1NodalNewNodeEntryInteger N p j l e f
  have hw := q1_nodal_new_node_entry_word N p j l e f
  dsimp only at hw
  rw [hw.2]
  change ‖(32:ℂ)*(q1ComparisonValue (s+6) (q1SignedThresholdWord s R):ℂ)-
    (q1NodalNewNodePaddedRationalLiftBlock N (j,l) e f:ℂ)‖ ≤ _
  rw [(q1_signed_threshold_mean s R hw.1).1]
  have he : (32:ℂ)*(((R:ℝ)/(32*(2:ℝ)^s):ℝ):ℂ)=(((R:ℝ)/(2:ℝ)^s:ℝ):ℂ) := by
    push_cast
    field_simp
  rw [he,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact ne_integer_error N p j l e f

end QuantumAlgorithmResearch.RitzQuantumAccess
