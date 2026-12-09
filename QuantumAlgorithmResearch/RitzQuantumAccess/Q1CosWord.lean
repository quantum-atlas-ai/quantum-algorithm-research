import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWordData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BoundedAngleWord
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FixedExpWord
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PrecisionClipWord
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

/-! Direct frequency-to-cosine circuit semantics and complete local resources. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram q1CosWordExp q1CosWordFinish
  q1CosWordNonzero q1CosWordControl q1BoundedAngleWordProgram q1FixedExpWordProgram
  q1PrecisionClipWordProgram booleanWordMuxDAG

private def cwDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun k => a k.castSucc) (a (Fin.last w))
private def cwWord {M O : ℕ} (p : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue p.graph x (p.output j)
private theorem cw_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem cw_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _


private theorem cw_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]


private theorem cw_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)

private theorem cw_snoc_value {m n : ℕ} (g : BooleanDAG m n)
    (node : BooleanNode (m+n)) (x : Reg m) (j : Fin (m+(n+1))) :
    booleanDAGValue (g.snoc node) x j =
      if hj : j.val < m+n then booleanDAGValue g x ⟨j.val,hj⟩
      else booleanNodeValue node (booleanDAGValue g x) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [booleanDAGValue]
  · simp [booleanDAGValue]

private theorem cw_input_value {m n : ℕ} (g : BooleanDAG m n)
    (x : Reg m) (j : Fin m) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    rw [cw_snoc_value]
    have hj : j.val < m+n := by have := j.isLt; omega
    simpa only [Fin.val_castLE,dif_pos hj,Fin.castLE] using ih

private theorem cw_nz_old (w i : ℕ) (hi : i+1 ≤ w) (x : Reg (2*w))
    (j : ℕ) (hj : j < 2*w+(3*i+1)) :
    booleanDAGValue (booleanWordNonzeroPrefix w (i+1) hi) x ⟨j,by omega⟩ =
      booleanDAGValue (booleanWordNonzeroPrefix w i (by omega)) x ⟨j,hj⟩ := by
  simp (disch := omega) [booleanWordNonzeroPrefix,Nat.mul_succ,Nat.add_assoc,cw_snoc_value]
  split_ifs <;> first | rfl | omega

private theorem cw_nz_input (w i : ℕ) (hi : i ≤ w) (x : Reg (2*w))
    (j : ℕ) (hj : j < 2*w) :
    booleanDAGValue (booleanWordNonzeroPrefix w i hi) x ⟨j,by omega⟩ = x ⟨j,hj⟩ :=
  cw_input_value _ x ⟨j,hj⟩

private def cwNZ (w i : ℕ) (hi : i ≤ w) (x : Reg (2*w)) : Bool :=
  booleanDAGValue (booleanWordNonzeroPrefix w i hi) x ⟨2*w+3*i,by omega⟩

private theorem cw_nz_zero_wire (w i : ℕ) (hi : i ≤ w) (x : Reg (2*w)) :
    booleanDAGValue (booleanWordNonzeroPrefix w i hi) x ⟨2*w,by omega⟩ = false := by
  induction i with
  | zero => simp [booleanWordNonzeroPrefix,cw_snoc_value,booleanNodeValue]
  | succ i ih =>
    rw [cw_nz_old w i hi x (2*w) (by omega)]
    exact ih (by omega)

private theorem cw_nz_step (w i : ℕ) (hi : i+1 ≤ w) (x : Reg (2*w)) :
    cwNZ w (i+1) hi x =
      ((cwNZ w i (by omega) x ^^ x ⟨w+i,by omega⟩) ^^
        (cwNZ w i (by omega) x && x ⟨w+i,by omega⟩)) := by
  simp (disch := omega) [cwNZ,booleanWordNonzeroPrefix,Nat.mul_succ,Nat.add_assoc,
    cw_snoc_value,booleanNodeValue,cw_nz_input]
  split_ifs <;> first | rfl | omega

private theorem cw_or_positive (s p : ℕ) (hp : 0 < p) (b : Bool) :
    ((decide (0 < s) ^^ b) ^^ (decide (0 < s) && b)) =
      decide (0 < s+(if b then 1 else 0)*p) := by
  cases b with
  | false => simp
  | true =>
    have hpos : 0 < s+p := by omega
    simp only [if_true,one_mul,Bool.xor_true,Bool.and_true,decide_eq_true hpos]
    cases (decide (0 < s)) <;> rfl

private theorem cw_nz_value (w i : ℕ) (hi : i ≤ w) (x : Reg (2*w)) :
    cwNZ w i hi x = decide (0 < ∑ j : Fin i,
      (if x ⟨w+j.val,by have := j.isLt; omega⟩ then 1 else 0)*(2 : ℕ)^j.val) := by
  induction i with
  | zero => simp [cwNZ,booleanWordNonzeroPrefix,cw_snoc_value,booleanNodeValue]
  | succ i ih =>
    rw [cw_nz_step,ih (by omega),Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    exact cw_or_positive _ (2^i) (by positivity) _


private theorem cw_root_map {α : Type*} (w : ℕ) (a b : Fin w → α) (f : α → Bool) :
    (fun j => f (booleanRootPair w a b j))=booleanWordAdderInput w (fun j => f (a j)) (fun j => f (b j)) := by
  funext j
  dsimp only [booleanRootPair,booleanWordAdderInput]
  split_ifs <;> rfl
private theorem cw_snoc_map {α : Type*} (n : ℕ) (a : Fin n → α) (z : α) (f : α → Bool) :
    (fun j => f ((Fin.snoc a z : Fin (n+1) → α) j))=(Fin.snoc (fun j => f (a j)) (f z) : Reg (n+1)) := by
  funext j
  refine Fin.lastCases ?_ (fun _ => ?_) j
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]
private def cwExpInput (N n q : ℕ) (x : Reg n) : Reg (2*(q1CosWordAngleWidth N n q+1)) :=
  fun j => booleanDAGValue (q1BoundedAngleWordProgram N n q).graph x (q1CosWordExpSource N n q j)
private theorem cw_exp_input (N n q : ℕ) (x : Reg n) :
    cwExpInput N n q x=booleanWordAdderInput (q1CosWordAngleWidth N n q+1)
      (fun _ => false) (q1BoundedAngleWordResult N n q x) := by
  unfold cwExpInput q1CosWordExpSource
  rw [cw_root_map]
  simp only [q1_bounded_angle_word_zero]
  rfl
private theorem cw_pair_complex (w : ℕ) (a b : Reg (w+1)) :
    q1TaylorLoopInput w (booleanWordAdderInput (w+1) a b)=(cwDecode w a,cwDecode w b) := by
  have h0 : (fun j : Fin (w+1) => booleanWordAdderInput (w+1) a b
      ⟨0*(w+1)+j.val,by have := j.isLt; omega⟩)=a := by
    funext j
    simp only [zero_mul,zero_add,booleanWordAdderInput,dif_pos j.isLt]
  have h1 : (fun j : Fin (w+1) => booleanWordAdderInput (w+1) a b
      ⟨1*(w+1)+j.val,by have := j.isLt; omega⟩)=b := by
    funext j
    have hn : ¬w+1+j.val<w+1 := by omega
    simp only [one_mul,booleanWordAdderInput,dif_neg hn,Nat.add_sub_cancel_left]
  apply Prod.ext
  · change cwDecode w (fun j : Fin (w+1) => booleanWordAdderInput (w+1) a b
      ⟨0*(w+1)+j.val,by have := j.isLt; omega⟩)=cwDecode w a
    rw [h0]
  · change cwDecode w (fun j : Fin (w+1) => booleanWordAdderInput (w+1) a b
      ⟨1*(w+1)+j.val,by have := j.isLt; omega⟩)=cwDecode w b
    rw [h1]
private theorem cw_exp_complex (N n q : ℕ) (x : Reg n) :
    q1TaylorLoopInput (q1CosWordAngleWidth N n q) (cwExpInput N n q x)=
      (0,q1BoundedAngleWordValue N n q x) := by
  rw [cw_exp_input,cw_pair_complex]
  have hz : cwDecode (q1CosWordAngleWidth N n q) (fun _ => false)=0 := by
    simp only [cwDecode,booleanWordSignedValue,Bool.false_eq_true,ite_false]
    rw [boolean_word_lsb_value]
    simp
  rw [hz]
  rfl
private theorem cw_exp_word (N n q : ℕ) (x : Reg n) :
    cwWord (q1CosWordExp N n q) x=q1FixedExpWordResult (q1CosWordAngleWidth N n q) (q+3) (q+3) (cwExpInput N n q x) := by
  funext j
  unfold cwWord q1CosWordExp
  exact cw_append_value _ _ _ _ _
private theorem cw_exp_zero (N n q : ℕ) (x : Reg n) :
    booleanDAGValue (q1CosWordExp N n q).graph x (q1CosWordExp N n q).zero=false := by
  unfold q1CosWordExp
  exact (cw_append_old _ _ _ x _).trans (q1_bounded_angle_word_zero N n q x)
private theorem cw_exp_value (N n q : ℕ) (x : Reg n) :
    cwDecode (q1CosWordExpWidth N n q) (cwWord (q1CosWordExp N n q) x)=
      (gaussianIntegerDyadicExp (q+3)
        (0,(8:ℤ)*(q1AngleScan (gaussianIntegerPi q) N (booleanWordLSBValue n x) q).quotient) 8 (q+3)).1 := by
  rw [cw_exp_word]
  change q1FixedExpWordValue _ _ _ _=_
  rw [q1_fixed_exp_word_value,cw_exp_complex,q1_bounded_angle_word_value]
private theorem cw_finish_word (N n q : ℕ) (x : Reg n) :
    cwWord (q1CosWordFinish N n q) x=
      q1PrecisionClipWordResult (q1CosWordExpWidth N n q) q (cwWord (q1CosWordExp N n q) x) := by
  funext j
  unfold cwWord q1CosWordFinish
  exact cw_append_value _ _ _ _ _
private theorem cw_finish_zero (N n q : ℕ) (x : Reg n) :
    booleanDAGValue (q1CosWordFinish N n q).graph x (q1CosWordFinish N n q).zero=false := by
  unfold q1CosWordFinish
  exact (cw_append_old _ _ _ x _).trans (cw_exp_zero N n q x)
private theorem cw_finish_value (N n q : ℕ) (x : Reg n) :
    cwDecode (q+1) (cwWord (q1CosWordFinish N n q) x)=
      gaussianClampScalar q (gaussianShiftScalar (q+3) q
        (gaussianIntegerDyadicExp (q+3)
          (0,(8:ℤ)*(q1AngleScan (gaussianIntegerPi q) N (booleanWordLSBValue n x) q).quotient) 8 (q+3)).1) := by
  rw [cw_finish_word]
  change q1PrecisionClipWordValue _ _ _=_
  rw [q1_precision_clip_word_value]
  change gaussianClampScalar q (gaussianShiftScalar (q+3) q
    (cwDecode (q1CosWordExpWidth N n q) (cwWord (q1CosWordExp N n q) x)))=_
  rw [cw_exp_value]
private theorem cw_nonzero_zero (N n q : ℕ) (x : Reg n) :
    booleanDAGValue (q1CosWordNonzero N n q).graph x (q1CosWordNonzero N n q).zero=false := by
  unfold q1CosWordNonzero
  exact (cw_append_old _ _ _ x _).trans (cw_finish_zero N n q x)
private theorem cw_nonzero_value (N n q : ℕ) (x : Reg n) :
    cwWord (q1CosWordNonzero N n q) x 0=decide (0<booleanWordLSBValue n x) := by
  unfold cwWord q1CosWordNonzero
  rw [cw_append_value]
  change cwNZ n n (le_refl n) (fun j => booleanDAGValue (q1CosWordFinish N n q).graph x (q1CosWordNonzeroSource N n q j))=_
  rw [cw_nz_value,boolean_word_lsb_value]
  apply congrArg (fun z : ℕ => decide (0<z))
  apply Finset.sum_congr rfl
  intro j _
  have hb : booleanDAGValue (q1CosWordFinish N n q).graph x
      (q1CosWordNonzeroSource N n q ⟨n+j.val,by have := j.isLt; omega⟩)=x j := by
    unfold q1CosWordNonzeroSource booleanRootPair
    rw [dif_neg (by dsimp only [Fin.val_mk]; have := j.isLt; omega)]
    simp only [Nat.add_sub_cancel_left]
    exact cw_input_value _ _ j
  rw [hb]
private theorem cw_control_old (N n q : ℕ) (x : Reg n) (j : Fin (n+(q1CosWordNonzero N n q).nodes)) :
    booleanDAGValue (q1CosWordControl N n q).graph x
      (Fin.castLE (by unfold q1CosWordControl; dsimp only; omega) j)=
        booleanDAGValue (q1CosWordNonzero N n q).graph x j := by
  unfold q1CosWordControl
  exact (cw_snoc_old _ _ x _).trans (cw_snoc_old _ _ x _)
private theorem cw_control_zero (N n q : ℕ) (x : Reg n) :
    booleanDAGValue (q1CosWordControl N n q).graph x (q1CosWordControl N n q).zero=false := by
  unfold q1CosWordControl
  exact (cw_snoc_old _ _ x _).trans ((cw_snoc_old _ _ x _).trans (cw_nonzero_zero N n q x))
private theorem cw_control_one (N n q : ℕ) (x : Reg n) :
    cwWord (q1CosWordControl N n q) x 1=true := by
  unfold cwWord q1CosWordControl
  exact cw_snoc_last _ _ _
private theorem cw_control_flag (N n q : ℕ) (x : Reg n) :
    cwWord (q1CosWordControl N n q) x 0=decide (booleanWordLSBValue n x=0) := by
  have h : cwWord (q1CosWordControl N n q) x 0= !(cwWord (q1CosWordNonzero N n q) x 0) := by
    unfold cwWord q1CosWordControl
    exact (cw_snoc_old _ _ x _).trans (cw_snoc_last _ _ _)
  rw [h,cw_nonzero_value]
  by_cases hz : booleanWordLSBValue n x=0
  · simp [hz]
  · simp [hz,Nat.pos_of_ne_zero hz]
private theorem cw_old_finish (N n q : ℕ) (x : Reg n) (k : Fin (q+2)) :
    booleanDAGValue (q1CosWordControl N n q).graph x (q1CosWordOldFinish N n q k)=
      cwWord (q1CosWordFinish N n q) x k := by
  have h := cw_control_old N n q x
    (Fin.castLE (by unfold q1CosWordNonzero; dsimp only [booleanDAGAppendWord]; omega)
      ((q1CosWordFinish N n q).output k))
  refine h.trans ?_
  unfold q1CosWordNonzero
  exact cw_append_old _ _ _ x _
private theorem cw_literal (N n q : ℕ) (x : Reg n) :
    (fun k => booleanDAGValue (q1CosWordControl N n q).graph x (q1CosWordLiteral N n q k))=
      Fin.snoc (booleanWordEncode (q+1) (2^q)) false := by
  unfold q1CosWordLiteral
  rw [cw_snoc_map]
  simp only [cw_control_zero]
  congr 1
  funext k
  split_ifs with hk
  · simpa only [cwWord,hk] using cw_control_one N n q x
  · have hb : booleanWordEncode (q+1) (2^q) k=false := Bool.eq_false_iff.mpr hk
    simpa only [hb] using cw_control_zero N n q x
private theorem cw_mux_source (N n q : ℕ) (x : Reg n) :
    (fun j => booleanDAGValue (q1CosWordControl N n q).graph x (q1CosWordMuxSource N n q j))=
      booleanWordMuxInput (q+2) (Fin.snoc (booleanWordEncode (q+1) (2^q)) false)
        (cwWord (q1CosWordFinish N n q) x) (decide (booleanWordLSBValue n x=0)) := by
  unfold q1CosWordMuxSource
  rw [cw_snoc_map,cw_root_map]
  rw [cw_literal]
  have ho : (fun k => booleanDAGValue (q1CosWordControl N n q).graph x (q1CosWordOldFinish N n q k))=
      cwWord (q1CosWordFinish N n q) x := by
    funext k
    exact cw_old_finish N n q x k
  rw [ho]
  exact congrArg (fun b : Bool => (Fin.snoc
    (booleanWordAdderInput (q+2) (Fin.snoc (booleanWordEncode (q+1) (2^q)) false)
      (cwWord (q1CosWordFinish N n q) x)) b : Reg (2*(q+2)+1))) (cw_control_flag N n q x)
private theorem cw_result (N n q : ℕ) (x : Reg n) :
    q1CosWordResult N n q x=if booleanWordLSBValue n x=0 then
      Fin.snoc (booleanWordEncode (q+1) (2^q)) false else cwWord (q1CosWordFinish N n q) x := by
  have h : q1CosWordResult N n q x=booleanWordMuxResult (q+2)
      (Fin.snoc (booleanWordEncode (q+1) (2^q)) false) (cwWord (q1CosWordFinish N n q) x)
      (decide (booleanWordLSBValue n x=0)) := by
    funext k
    unfold q1CosWordResult q1CosWordProgram
    rw [boolean_dag_splice_value]
    rw [cw_mux_source]
    rfl
  rw [h,boolean_word_mux_value]
  by_cases hz : booleanWordLSBValue n x=0 <;> simp [hz]

theorem q1_cos_word_value (N n q : ℕ) (x : Reg n) :
    q1CosWordValue N n q x=q1CosWordExpected N n q x := by
  change cwDecode (q+1) (q1CosWordResult N n q x)=_
  rw [cw_result]
  unfold q1CosWordExpected
  split_ifs with hz
  · simp only [cwDecode,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue]
    rw [boolean_word_encode_exact (q+1) (2^q) (by simp [Nat.size_pow])]
    norm_cast
  · exact cw_finish_value N n q x

theorem q1_cos_word_zero (N n q : ℕ) (x : Reg n) :
    let P := q1CosWordProgram N n q
    booleanDAGValue P.graph x P.zero=false := by
  unfold q1CosWordProgram
  exact (boolean_dag_splice_prefix _ _ _ x _).trans (cw_control_zero N n q x)

private theorem cw_exp_bounds (N n q : ℕ) :
    q1FixedExpLoopWidth (q1CosWordAngleWidth N n q) (q+3) (q+3) ≤ q1CosWordTaylorBound N n q ∧
      q1CosWordExpWidth N n q ≤ q1CosWordExpBound N n q ∧
      (q1FixedExpWordProgram (q1CosWordAngleWidth N n q) (q+3) (q+3)).nodes ≤ q1CosWordExpNodeBound N n q := by
  let w := q1CosWordAngleWidth N n q
  let H := q1CosWordHeightBound N n q
  let W := q1FixedExpLoopWidth w (q+3) (q+3)
  let T := q1CosWordTaylorBound N n q
  let E := q1CosWordExpBound N n q
  let V := q1FixedExpWidthBound w (q+3) (q+3)
  have hw : w ≤ H := (q1_bounded_angle_word_resources N n q).1
  have hx := q1_fixed_exp_word_resources w (q+3) (q+3)
  have hW : W=(q+78)*(2*w+q+11+(q+78).size)+1 := by
    have he := hx.1
    rw [show q+3+75=q+78 by omega,show 2*w+(q+3)+8=2*w+q+11 by omega] at he
    exact he
  have hWT : W ≤ T := by
    rw [hW]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (q+78) (by dsimp only [H] at hw; omega)) 1
  have hVE : V ≤ E := by
    dsimp only [V,q1FixedExpWidthBound,E,q1CosWordExpBound]
    change 32*W+(q+3)+33 ≤ 32*T+q+36
    omega
  have hu : q1CosWordExpWidth N n q ≤ E := hx.2.1.trans hVE
  have hs : q1FixedExpTerms (q+3)=q+77 := by
    unfold q1FixedExpTerms gaussianExpTerms
    norm_num only [show gaussianExpScale 8=5 by decide]
  have hc : q1FixedExpNodeBound w (q+3) (q+3) ≤ q1CosWordExpNodeBound N n q := by
    unfold q1FixedExpNodeBound q1TaylorLoopNodeBound q1CosWordExpNodeBound
    change 2+q1FixedExpTerms (q+3)*(2048*(2*W+5)^2+3)+146112*(V+1)^2 ≤
      2+(q+77)*(2048*(2*T+5)^2+3)+146112*(E+1)^2
    rw [hs]
    have hl := Nat.mul_le_mul_left (q+77) (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left (by omega : 2*W+5 ≤ 2*T+5) 2)) 3)
    have hr := Nat.mul_le_mul_left 146112 (Nat.pow_le_pow_left (by omega : V+1 ≤ E+1) 2)
    omega
  exact ⟨hWT,hu,hx.2.2.1.trans hc⟩

theorem q1_cos_word_resources (N n q : ℕ) :
    let C := q1CosWordNodeBound N n q
    let P := q1CosWordProgram N n q
    let gs := booleanDAGSteps P.graph P.output
    q1CosWordAngleWidth N n q ≤ q1CosWordHeightBound N n q ∧
      q1CosWordExpWidth N n q ≤ q1CosWordExpBound N n q ∧ P.nodes ≤ C ∧
      reflectionLegal gs ∧ gs.length ≤ 30*C+q+2 ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧ n+P.nodes+(q+2) ≤ n+C+q+2 := by
  have ha := q1_bounded_angle_word_resources N n q
  have he := cw_exp_bounds N n q
  have hc := (q1_precision_clip_word_resources (q1CosWordExpWidth N n q) q).1
  have hclip : (q1PrecisionClipWordProgram (q1CosWordExpWidth N n q) q).nodes ≤
      32*(q1CosWordExpBound N n q+q+8)^2 := hc.trans
    (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by have := he.2.1; omega) 2))
  have hn : (q1CosWordProgram N n q).nodes ≤ q1CosWordNodeBound N n q := by
    have hexact : (q1CosWordProgram N n q).nodes=
        (q1BoundedAngleWordProgram N n q).nodes+
        (q1FixedExpWordProgram (q1CosWordAngleWidth N n q) (q+3) (q+3)).nodes+
        (q1PrecisionClipWordProgram (q1CosWordExpWidth N n q) q).nodes+(3*n+1)+2+3*(q+2) := by
      unfold q1CosWordProgram q1CosWordControl q1CosWordNonzero q1CosWordFinish q1CosWordExp
      rfl
    rw [hexact]
    unfold q1CosWordNodeBound
    have hangle := ha.2.1
    have hexp := he.2.2
    omega
  have h := boolean_dag_resources (q1CosWordProgram N n q).graph (q1CosWordProgram N n q).output
  exact ⟨ha.1,he.2.1,hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,by omega⟩

theorem q1_cos_word_basis (N n q : ℕ) (x : Reg n) (y : Reg (q+2)) :
    let O := q+2
    let P := q1CosWordProgram N n q
    Run (1 : Matrix (Reg (n+P.nodes+O)) (Reg (n+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O x (fun k => y k ^^ q1CosWordResult N n q x k)) := boolean_dag_basis _ _ _ _

theorem q1_cos_word_coherent (N n q : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (q+2))) :
    let O := q+2
    let P := q1CosWordProgram N n q
    Run (1 : Matrix (Reg (n+P.nodes+O)) (Reg (n+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed n P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput n P.nodes O xy.1 (fun k => xy.2 k ^^ q1CosWordResult N n q xy.1 k)) := boolean_dag_coherent _ _ _

theorem q1_cos_word_label (N : ℕ) [NeZero N] (k : Fin N) (q : ℕ) :
    q1CosWordValue N N.size q (booleanWordEncode N.size k.val)=q1AngleCosineNumerator N k q q q := by
  have hk : k.val.size ≤ N.size := by exact Nat.size_le_size (Nat.le_of_lt k.isLt)
  have hx := boolean_word_encode_exact N.size k.val hk
  have ha : (8:ℤ)*(q1AngleScan (gaussianIntegerPi q) N k.val q).quotient=
      gaussianReducedAngle q (q1AngleScan (gaussianIntegerPi q) N k.val q).quotient q := by
    have h := q1_bounded_angle_word_label N k q
    rw [q1_bounded_angle_word_value,hx] at h
    exact h
  rw [q1_cos_word_value]
  unfold q1CosWordExpected q1AngleCosineNumerator
  rw [hx]
  by_cases hz : k=0
  · subst k
    simp
  · have hval : k.val ≠ 0 := by
      intro h
      apply hz
      exact Fin.ext h
    rw [if_neg hval,if_neg hz,ha]
    rfl

end QuantumAlgorithmResearch.RitzQuantumAccess
