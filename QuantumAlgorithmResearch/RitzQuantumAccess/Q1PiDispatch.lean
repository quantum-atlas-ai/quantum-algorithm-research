import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PiDispatchData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AngleWord
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedAddition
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

/-! Genuine bitlength selection of the exact finite pi fraction, with explicit circuit resource bounds. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1PiDispatchProgram q1PiDispatchPrefix q1PiDispatchStep q1AnglePiProgram
  q1AngleWordProgram q1AngleWordMul booleanWordMuxDAG gaussianIntegerPi

private theorem pd_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]

private theorem pd_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)

private theorem pd_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih

private theorem pd_base_zero (n : ℕ) (x : Reg n) :
    booleanDAGValue (q1AngleWordBase n) x (q1AngleWordZero n)=false := by
  change booleanDAGValue (((.nil : BooleanDAG n 0).snoc (.constant false)).snoc (.constant true)) x
    (Fin.castLE (by omega) (Fin.last n)) = false
  rw [pd_snoc_old]
  change Fin.lastCases false x (Fin.last n)=false
  exact Fin.lastCases_last (motive := fun _ => Bool) (last := false) (cast := x)

private theorem pd_base_one (n : ℕ) (x : Reg n) :
    booleanDAGValue (q1AngleWordBase n) x (q1AngleWordOne n)=true := by
  change booleanDAGValue (((.nil : BooleanDAG n 0).snoc (.constant false)).snoc (.constant true)) x (Fin.last (n+1)) = true
  rw [pd_snoc_last]
  rfl

private def pdCut (w : ℕ) (x : Reg (w+1)) (i : ℕ) (hi : i≤w) : Reg i :=
  fun j => x ⟨j.val,by have := j.isLt; omega⟩
private def pdLength (w : ℕ) (x : Reg (w+1)) : (i : ℕ) → i≤w → ℕ
  | 0, _ => 0
  | i+1, hi => if x ⟨i,by omega⟩ then i+1 else pdLength w x i (by omega)
private theorem pd_cut_snoc (w : ℕ) (x : Reg (w+1)) (i : ℕ) (hi : i+1≤w) :
    pdCut w x (i+1) hi=(Fin.snoc (pdCut w x i (by omega)) (x ⟨i,by omega⟩) : Reg (i+1)) := by
  funext j
  refine Fin.lastCases ?_ (fun t => ?_) j
  · simp only [Fin.snoc_last,pdCut,Fin.val_last]
  · simp only [Fin.snoc_castSucc,pdCut,Fin.val_castSucc]
private theorem pd_lsb_snoc (i : ℕ) (x : Reg i) (t : Bool) :
    booleanWordLSBValue (i+1) (Fin.snoc x t)=booleanWordLSBValue i x+(if t then 1 else 0)*2^i := by
  simp only [boolean_word_lsb_value,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.val_castSucc,
    Fin.snoc_last,Fin.val_last]
private theorem pd_lsb_lt (i : ℕ) (x : Reg i) : booleanWordLSBValue i x < 2^i :=
  (bitVecEquiv i (fun j => x (Fin.rev j))).isLt
private theorem pd_length_size (w : ℕ) (x : Reg (w+1)) :
    ∀ i (hi : i≤w), pdLength w x i hi=(booleanWordLSBValue i (pdCut w x i hi)).size := by
  intro i
  induction i with
  | zero => intro hi; simp [pdLength,boolean_word_lsb_value]
  | succ i ih =>
    intro hi
    rw [pd_cut_snoc,pd_lsb_snoc]
    dsimp only [pdLength]
    have hlow := pd_lsb_lt i (pdCut w x i (by omega))
    cases hx : x (⟨i,by omega⟩ : Fin (w+1))
    · simp only [Bool.false_eq_true,if_false,zero_mul,add_zero]
      exact ih (by omega)
    · simp only [if_true,one_mul]
      have hsmall : (booleanWordLSBValue i (pdCut w x i (by omega))+2^i).size ≤ i+1 := by
        apply Nat.size_le.mpr
        rw [pow_succ]
        omega
      have hlarge : i < (booleanWordLSBValue i (pdCut w x i (by omega))+2^i).size := by
        by_contra h
        have hc := Nat.size_le.mp (Nat.le_of_not_gt h)
        omega
      omega
private theorem pd_length_le (w : ℕ) (x : Reg (w+1)) (i : ℕ) (hi : i≤w) :
    pdLength w x i hi ≤ i := by
  rw [pd_length_size]
  exact Nat.size_le.mpr (pd_lsb_lt i (pdCut w x i hi))
private theorem pd_length_input (w : ℕ) (x : Reg (w+1)) :
    pdLength w x w (Nat.le_refl w)=(q1DyadicScalarInputValue w x).natAbs.size := by
  rw [pd_length_size]
  have he : pdCut w x w (Nat.le_refl w)=(fun j : Fin w => x j.castSucc) := rfl
  rw [he]
  congr 1
  dsimp only [q1DyadicScalarInputValue,booleanWordSignedValue]
  split_ifs <;> simp

private def pdWord {M O : ℕ} (P : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue P.graph x (P.output j)
private theorem pd_choose {α : Type*} (z t : α) (f : α → Bool) (hz : f z=false) (ht : f t=true) (v : Bool) :
    f (if v then t else z)=v := by
  cases v <;> simp only [Bool.false_eq_true,if_false,if_true,hz,ht]
private theorem pd_step_constants (w b i : ℕ) (hi : i<w) (S : Q1PiDispatchState w b) (x : Reg (w+1))
    (hz : booleanDAGValue S.word.graph x S.word.zero=false) (ht : booleanDAGValue S.word.graph x S.one=true) :
    booleanDAGValue (q1PiDispatchStep w b i hi S).word.graph x (q1PiDispatchStep w b i hi S).word.zero=false ∧
      booleanDAGValue (q1PiDispatchStep w b i hi S).word.graph x (q1PiDispatchStep w b i hi S).one=true := by
  unfold q1PiDispatchStep
  dsimp only
  exact ⟨(boolean_dag_splice_prefix _ _ _ x S.word.zero).trans hz,
    (boolean_dag_splice_prefix _ _ _ x S.one).trans ht⟩
private theorem pd_constants (w b : ℕ) (x : Reg (w+1)) :
    ∀ i (hi : i≤w),
      booleanDAGValue (q1PiDispatchPrefix w b i hi).word.graph x (q1PiDispatchPrefix w b i hi).word.zero=false ∧
        booleanDAGValue (q1PiDispatchPrefix w b i hi).word.graph x (q1PiDispatchPrefix w b i hi).one=true := by
  intro i
  induction i with
  | zero =>
    intro hi
    have he : q1PiDispatchPrefix w b 0 hi=q1PiDispatchStart w b := by
      delta q1PiDispatchPrefix
      rfl
    rw [he]
    simpa only [q1PiDispatchStart] using ⟨pd_base_zero (w+1) x,pd_base_one (w+1) x⟩
  | succ i ih =>
    intro hi
    have hc := ih (by omega)
    have he : q1PiDispatchPrefix w b (i+1) hi=
        q1PiDispatchStep w b i (by omega) (q1PiDispatchPrefix w b i (by omega)) := by
      delta q1PiDispatchPrefix
      rfl
    rw [he]
    exact pd_step_constants w b i (by omega) (q1PiDispatchPrefix w b i (by omega)) x hc.1 hc.2
private theorem pd_source (w b i : ℕ) (hi : i<w) (S : Q1PiDispatchState w b) (x : Reg (w+1))
    (hz : booleanDAGValue S.word.graph x S.word.zero=false) (ht : booleanDAGValue S.word.graph x S.one=true) :
    (fun j => booleanDAGValue S.word.graph x (q1PiDispatchStepSource w b i hi S j)) =
      booleanWordMuxInput (2*(q1PiDispatchWidth w b+1))
        (q1PiDispatchEncode (q1PiDispatchWidth w b) (b+i+3)) (pdWord S.word x) (x ⟨i,by omega⟩) := by
  let O := 2*(q1PiDispatchWidth w b+1)
  funext j
  refine Fin.lastCases ?_ (fun t => ?_) j
  · have h0 : ¬2*O<O := by omega
    have h1 : ¬2*O<2*O := by omega
    dsimp only [O] at h0 h1
    simp only [q1PiDispatchStepSource,Fin.val_last,dif_neg h0,dif_neg h1,booleanWordMuxInput,Fin.snoc_last]
    exact pd_input S.word.graph x ⟨i,by omega⟩
  · rw [booleanWordMuxInput,Fin.snoc_castSucc]
    have ht' := t.isLt
    by_cases hj : t.val<O
    · dsimp only [O] at hj
      simp only [q1PiDispatchStepSource,Fin.val_castSucc,dif_pos hj,booleanWordAdderInput]
      exact pd_choose S.word.zero S.one (booleanDAGValue S.word.graph x) hz ht _
    · dsimp only [O] at hj
      simp only [q1PiDispatchStepSource,Fin.val_castSucc,dif_neg hj,dif_pos ht',booleanWordAdderInput]
      rfl
private theorem pd_step_word (w b i : ℕ) (hi : i<w) (S : Q1PiDispatchState w b) (x : Reg (w+1))
    (hz : booleanDAGValue S.word.graph x S.word.zero=false) (ht : booleanDAGValue S.word.graph x S.one=true) :
    pdWord (q1PiDispatchStep w b i hi S).word x =
      if x ⟨i,by omega⟩ then q1PiDispatchEncode (q1PiDispatchWidth w b) (b+i+3) else pdWord S.word x := by
  funext j
  unfold pdWord q1PiDispatchStep
  dsimp only
  rw [boolean_dag_splice_value,pd_source w b i hi S x hz ht]
  change booleanWordMuxResult (2*(q1PiDispatchWidth w b+1)) _ _ _ j = _
  rw [boolean_word_mux_value]
  rfl
private theorem pd_start_word (w b : ℕ) (x : Reg (w+1)) :
    pdWord (q1PiDispatchStart w b).word x=q1PiDispatchEncode (q1PiDispatchWidth w b) (b+2) := by
  funext j
  unfold pdWord q1PiDispatchStart
  dsimp only
  exact pd_choose _ _ _ (pd_base_zero (w+1) x) (pd_base_one (w+1) x) _
private theorem pd_prefix_word (w b : ℕ) (x : Reg (w+1)) :
    ∀ i (hi : i≤w), pdWord (q1PiDispatchPrefix w b i hi).word x =
      q1PiDispatchEncode (q1PiDispatchWidth w b) (b+pdLength w x i hi+2) := by
  intro i
  induction i with
  | zero =>
    intro hi
    simpa only [q1PiDispatchPrefix,pdLength,add_zero] using pd_start_word w b x
  | succ i ih =>
    intro hi
    have hc := pd_constants w b x i (by omega)
    simp only [q1PiDispatchPrefix]
    rw [pd_step_word _ _ _ _ _ _ hc.1 hc.2,ih]
    dsimp only [pdLength]
    cases hb : x (⟨i,by omega⟩ : Fin (w+1)) <;> simp only [Bool.false_eq_true,if_false,if_true]
    apply congrArg (q1PiDispatchEncode (q1PiDispatchWidth w b))
    omega

private theorem pd_fit (w b i : ℕ) (hi : i≤w) :
    (gaussianIntegerPi (b+i+2)).numerator.natAbs.size ≤ q1PiDispatchWidth w b ∧
      (gaussianIntegerPi (b+i+2)).denominator.size ≤ q1PiDispatchWidth w b := by
  have hm : i ∈ Finset.range (w+1) := by simp only [Finset.mem_range]; omega
  have hs : max (gaussianIntegerPi (b+i+2)).numerator.natAbs.size (gaussianIntegerPi (b+i+2)).denominator.size ≤
      (Finset.range (w+1)).sup (fun j => max (gaussianIntegerPi (b+j+2)).numerator.natAbs.size
        (gaussianIntegerPi (b+j+2)).denominator.size) := Finset.le_sup (f := fun j : ℕ => max (gaussianIntegerPi (b+j+2)).numerator.natAbs.size
      (gaussianIntegerPi (b+j+2)).denominator.size) hm
  unfold q1PiDispatchWidth
  exact ⟨(Nat.le_max_left _ _).trans (hs.trans (Nat.le_succ _)),
    (Nat.le_max_right _ _).trans (hs.trans (Nat.le_succ _))⟩
private theorem pd_width (w b : ℕ) : q1PiDispatchWidth w b ≤ 16*(b+w+10)^2+1 := by
  unfold q1PiDispatchWidth
  apply Nat.add_le_add_right _ 1
  apply Finset.sup_le
  intro i hi
  have hiw : i≤w := by have := Finset.mem_range.mp hi; omega
  have hpi := gaussian_integer_pi_bits (b+i+2)
  have hp : 16*((b+i+2)+8)^2 ≤ 16*(b+w+10)^2 :=
    Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)
  exact max_le (hpi.1.trans (hpi.2.2.2.trans hp)) (hpi.2.1.trans (hpi.2.2.2.trans hp))
private def pdSigned (U : ℕ) (x : Reg (U+1)) : ℤ :=
  booleanWordSignedValue U (fun j => x j.castSucc) (x (Fin.last U))
private theorem pd_encode_left (U k : ℕ) :
    (fun j : Fin (U+1) => q1PiDispatchEncode U k ⟨j.val,by have := j.isLt; omega⟩) =
      (Fin.snoc (booleanWordEncode U (gaussianIntegerPi k).numerator.natAbs)
        (decide ((gaussianIntegerPi k).numerator<0)) : Reg (U+1)) := by
  funext j
  simp only [q1PiDispatchEncode,booleanWordAdderInput,dif_pos j.isLt]
private theorem pd_encode_right (U k : ℕ) :
    (fun j : Fin (U+1) => q1PiDispatchEncode U k ⟨U+1+j.val,by have := j.isLt; omega⟩) =
      (Fin.snoc (booleanWordEncode U (gaussianIntegerPi k).denominator) false : Reg (U+1)) := by
  funext j
  have hn : ¬U+1+j.val<U+1 := by omega
  simp only [q1PiDispatchEncode,booleanWordAdderInput,dif_neg hn,Nat.add_sub_cancel_left]
private theorem pd_decode_encoded (U k : ℕ)
    (hn : (gaussianIntegerPi k).numerator.natAbs.size ≤ U) (hd : (gaussianIntegerPi k).denominator.size ≤ U)
    (s : Fin 2) : q1PiDispatchDecode U (q1PiDispatchEncode U k) s=
      (![(gaussianIntegerPi k).numerator,((gaussianIntegerPi k).denominator : ℤ)] : Fin 2 → ℤ) s := by
  fin_cases s
  · simp only [q1PiDispatchDecode,zero_mul,zero_add]
    change pdSigned U (fun j => q1PiDispatchEncode U k ⟨j.val,by have := j.isLt; omega⟩)=_
    rw [pd_encode_left]
    change pdSigned U (Fin.snoc (booleanWordEncode U (gaussianIntegerPi k).numerator.natAbs)
      (decide ((gaussianIntegerPi k).numerator<0)))=(gaussianIntegerPi k).numerator
    simpa only [pdSigned,Fin.snoc_castSucc,Fin.snoc_last] using
      boolean_signed_word_encode_exact U _ hn
  · simp only [q1PiDispatchDecode,one_mul]
    change pdSigned U (fun j => q1PiDispatchEncode U k ⟨U+1+j.val,by have := j.isLt; omega⟩)=_
    rw [pd_encode_right]
    change pdSigned U (Fin.snoc (booleanWordEncode U (gaussianIntegerPi k).denominator) false)=
      ((gaussianIntegerPi k).denominator : ℤ)
    simpa only [pdSigned,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue,
      Bool.false_eq_true,ite_false] using
      congrArg (fun z : ℕ => (z:ℤ)) (boolean_word_encode_exact U _ hd)

theorem q1_pi_dispatch_value (w b : ℕ) (x : Reg (w+1)) :
    let U := q1PiDispatchWidth w b
    let k := b+(q1DyadicScalarInputValue w x).natAbs.size+2
    q1PiDispatchResult w b x=q1PiDispatchEncode U k ∧
      ∀ s : Fin 2, q1PiDispatchDecode U (q1PiDispatchResult w b x) s=
        (![(gaussianIntegerPi k).numerator,((gaussianIntegerPi k).denominator : ℤ)] : Fin 2 → ℤ) s := by
  dsimp only
  have hs : (q1DyadicScalarInputValue w x).natAbs.size ≤ w := by
    rw [←pd_length_input]
    exact pd_length_le w x w (Nat.le_refl w)
  have hv : q1PiDispatchResult w b x = q1PiDispatchEncode (q1PiDispatchWidth w b)
      (b+(q1DyadicScalarInputValue w x).natAbs.size+2) := by
    have h := pd_prefix_word w b x w (Nat.le_refl w)
    rw [pd_length_input] at h
    unfold q1PiDispatchResult q1PiDispatchProgram
    exact h
  refine ⟨hv,?_⟩
  intro s
  rw [hv]
  exact pd_decode_encoded _ _ (pd_fit w b _ hs).1 (pd_fit w b _ hs).2 s

theorem q1_pi_dispatch_zero (w b : ℕ) (x : Reg (w+1)) :
    let P := q1PiDispatchProgram w b
    booleanDAGValue P.graph x P.zero=false := by
  unfold q1PiDispatchProgram
  exact (pd_constants w b x w (Nat.le_refl w)).1

private theorem pd_nodes_exact (w b : ℕ) :
    ∀ i (hi : i≤w), (q1PiDispatchPrefix w b i hi).word.nodes = 2+3*(2*(q1PiDispatchWidth w b+1))*i := by
  intro i
  induction i with
  | zero => intro hi; simp only [q1PiDispatchPrefix,q1PiDispatchStart,Nat.mul_zero,Nat.add_zero]
  | succ i ih =>
    intro hi
    simp only [q1PiDispatchPrefix,q1PiDispatchStep]
    rw [ih,Nat.mul_succ (3*(2*(q1PiDispatchWidth w b+1))) i]
    omega
private theorem pd_nodes (w b : ℕ) : (q1PiDispatchProgram w b).nodes ≤ q1PiDispatchNodeBound w b := by
  unfold q1PiDispatchProgram
  rw [pd_nodes_exact]
  have hu := pd_width w b
  dsimp only [q1PiDispatchNodeBound]
  nlinarith only [Nat.mul_le_mul_left (6*w) (Nat.add_le_add_right hu 1)]

theorem q1_pi_dispatch_resources (w b : ℕ) :
    let U := q1PiDispatchWidth w b
    let C := q1PiDispatchNodeBound w b
    let P := q1PiDispatchProgram w b
    let gs := booleanDAGSteps P.graph P.output
    U ≤ 16*(b+w+10)^2+1 ∧ P.nodes ≤ C ∧ reflectionLegal gs ∧
      gs.length ≤ 30*C+2*(16*(b+w+10)^2+2) ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧ w+1+P.nodes+2*(U+1) ≤ w+1+C+2*(16*(b+w+10)^2+2) := by
  have hu := pd_width w b
  have hn := pd_nodes w b
  have h := boolean_dag_resources (q1PiDispatchProgram w b).graph (q1PiDispatchProgram w b).output
  refine ⟨hu,hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,?_⟩
  omega

theorem q1_pi_dispatch_basis (w b : ℕ) (x : Reg (w+1)) (y : Reg (2*(q1PiDispatchWidth w b+1))) :
    let O := 2*(q1PiDispatchWidth w b+1)
    let P := q1PiDispatchProgram w b
    Run (1 : Matrix (Reg (w+1+P.nodes+O)) (Reg (w+1+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) P.nodes O x (fun j => y j ^^ q1PiDispatchResult w b x j)) := boolean_dag_basis _ _ _ _

theorem q1_pi_dispatch_coherent (w b : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (w+1) × Reg (2*(q1PiDispatchWidth w b+1)))) :
    let O := 2*(q1PiDispatchWidth w b+1)
    let P := q1PiDispatchProgram w b
    Run (1 : Matrix (Reg (w+1+P.nodes+O)) (Reg (w+1+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed (w+1) P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) P.nodes O xy.1 (fun j => xy.2 j ^^ q1PiDispatchResult w b xy.1 j)) := boolean_dag_coherent _ _ _

private theorem pd_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _

private theorem pd_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _

private theorem pd_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  boolean_dag_splice_value _ _ _ _ _

private theorem pd_angle_word (N n a p b : ℕ) (x : Reg n) :
    (fun j => booleanDAGValue (q1AnglePiProgram N n a p b).graph x (q1AnglePiAngle N n a p b j)) =
      q1AngleWordResult N n a p x := by
  funext j
  unfold q1AnglePiAngle q1AnglePiProgram
  exact pd_append_old _ _ _ x ((q1AngleWordProgram N n a p).output j)
private theorem pd_combined_word (N n a p b : ℕ) (x : Reg n) :
    q1AnglePiResult N n a p b x =
      q1PiDispatchResult (q1AngleWordDivWidth N n a p+2) b (q1AngleWordResult N n a p x) := by
  funext j
  unfold q1AnglePiResult q1AnglePiProgram
  rw [pd_append_value]
  rfl

theorem q1_angle_pi_value (N n a p b : ℕ) (x : Reg n) :
    let w := q1AngleWordDivWidth N n a p+2
    let U := q1PiDispatchWidth w b
    let P := q1AnglePiProgram N n a p b
    let k := b+(q1AngleScan (gaussianIntegerPi p) N (booleanWordLSBValue n x) a).quotient.natAbs.size+2
    (fun j => booleanDAGValue P.graph x (q1AnglePiAngle N n a p b j))=q1AngleWordResult N n a p x ∧
      q1AnglePiResult N n a p b x=q1PiDispatchEncode U k ∧
      ∀ s : Fin 2, q1PiDispatchDecode U (q1AnglePiResult N n a p b x) s=
        (![(gaussianIntegerPi k).numerator,((gaussianIntegerPi k).denominator : ℤ)] : Fin 2 → ℤ) s := by
  dsimp only
  let w := q1AngleWordDivWidth N n a p+2
  have hp := q1_pi_dispatch_value w b (q1AngleWordResult N n a p x)
  dsimp only at hp
  have hy : q1DyadicScalarInputValue w (q1AngleWordResult N n a p x) =
      (q1AngleScan (gaussianIntegerPi p) N (booleanWordLSBValue n x) a).quotient := q1_angle_word_value N n a p x
  rw [hy] at hp
  refine ⟨pd_angle_word N n a p b x,(pd_combined_word N n a p b x).trans hp.1,?_⟩
  intro s
  rw [pd_combined_word]
  exact hp.2 s

theorem q1_angle_pi_zero (N n a p b : ℕ) (x : Reg n) :
    let P := q1AnglePiProgram N n a p b
    booleanDAGValue P.graph x P.zero=false := by
  unfold q1AnglePiProgram
  dsimp only
  rw [pd_append_zero]
  exact q1_pi_dispatch_zero (q1AngleWordDivWidth N n a p+2) b (q1AngleWordResult N n a p x)

theorem q1_angle_pi_resources (N n a p b : ℕ) :
    let w := q1AngleWordDivWidth N n a p+2
    let H := q1AnglePiHeightBound N n a p
    let U := q1PiDispatchWidth w b
    let C := q1AnglePiNodeBound N n a p b
    let P := q1AnglePiProgram N n a p b
    let gs := booleanDAGSteps P.graph P.output
    w ≤ H ∧ U ≤ 16*(b+H+10)^2+1 ∧ P.nodes ≤ C ∧ reflectionLegal gs ∧
      gs.length ≤ 30*C+2*(16*(b+H+10)^2+2) ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧ n+P.nodes+2*(U+1) ≤ n+C+2*(16*(b+H+10)^2+2) := by
  let w := q1AngleWordDivWidth N n a p+2
  let H := q1AnglePiHeightBound N n a p
  have ha := q1_angle_word_resources N n a p
  have hp := q1_pi_dispatch_resources w b
  have hw : w ≤ H := by
    have hu := ha.1
    dsimp only [w,H,q1AngleWordDivWidth,q1AnglePiHeightBound]
    omega
  have hpow := Nat.pow_le_pow_left (show b+w+10 ≤ b+H+10 by omega) 2
  have h16 := Nat.mul_le_mul_left 16 hpow
  have hu : q1PiDispatchWidth w b ≤ 16*(b+H+10)^2+1 := hp.1.trans (Nat.add_le_add_right h16 1)
  have hC : q1PiDispatchNodeBound w b ≤ q1PiDispatchNodeBound H b := by
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hw) (Nat.add_le_add_right h16 2)) 2
  have hn : (q1AnglePiProgram N n a p b).nodes ≤ q1AnglePiNodeBound N n a p b := by
    unfold q1AnglePiProgram q1AnglePiNodeBound
    exact Nat.add_le_add ha.2.1 (hp.2.1.trans hC)
  have hu' : q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b ≤
      16*(b+q1AnglePiHeightBound N n a p+10)^2+1 := hu
  have h := boolean_dag_resources (q1AnglePiProgram N n a p b).graph (q1AnglePiProgram N n a p b).output
  refine ⟨hw,hu,hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,?_⟩
  omega

theorem q1_angle_pi_basis (N n a p b : ℕ) (x : Reg n)
    (y : Reg (2*(q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b+1))) :
    let O := 2*(q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b+1)
    let P := q1AnglePiProgram N n a p b
    Run (1 : Matrix (Reg (n+P.nodes+O)) (Reg (n+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x (fun j => y j ^^ q1AnglePiResult N n a p b x j)) := boolean_dag_basis _ _ _ _

theorem q1_angle_pi_coherent (N n a p b : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*(q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b+1)))) :
    let O := 2*(q1PiDispatchWidth (q1AngleWordDivWidth N n a p+2) b+1)
    let P := q1AnglePiProgram N n a p b
    Run (1 : Matrix (Reg (n+P.nodes+O)) (Reg (n+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed n P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O xy.1 (fun j => xy.2 j ^^ q1AnglePiResult N n a p b xy.1 j)) := boolean_dag_coherent _ _ _

end QuantumAlgorithmResearch.RitzQuantumAccess
