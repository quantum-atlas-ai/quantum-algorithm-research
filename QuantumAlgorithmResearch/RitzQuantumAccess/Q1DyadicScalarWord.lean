import QuantumAlgorithmResearch.RitzQuantumAccess.Q1DyadicScalarWordData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpression
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RootWord
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerParameter
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchur
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerR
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
# Actual total dyadic T/R/S production from one signed word

The denominator magnitude is used independently of its sign. The root input,
clipped subtraction and positive divisor are all produced inside this graph.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] booleanWordMulProgram booleanWordSignedDivProgram booleanRootPrefix
  q1DyadicScalarWordProgram q1DyadicTNumerator q1DyadicRNumerator q1DyadicSNumerator

private def spDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))

private theorem sp_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem sp_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _


private theorem sp_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]


private theorem sp_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)

private theorem sp_pair_map {α : Type*} (w : ℕ) (a b : Fin (w+1) → α) (f : α → Bool) :
    (fun j => f (booleanSignedPairSelect w a b j)) =
      booleanWordSignedMulInput w (fun j => f (a j.castSucc)) (fun j => f (b j.castSucc))
        (f (a (Fin.last w))) (f (b (Fin.last w))) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · have hn : ¬2*w+1 < w := by omega
    simp [booleanSignedPairSelect,booleanWordSignedMulInput,hn]
  · rw [booleanWordSignedMulInput,Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun t => ?_) k
    · have hn : ¬2*w < w := by omega
      simp [booleanSignedPairSelect,hn]
    · rw [Fin.snoc_castSucc]
      by_cases ht : t.val < w
      · simp [booleanSignedPairSelect,booleanWordAdderInput,ht]
      · simp [booleanSignedPairSelect,booleanWordAdderInput,ht,t.isLt]


private theorem sp_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih
private theorem sp_binary_zero {M a b o : ℕ} (p : BooleanDAGWord M (a+1))
    (q : BooleanDAGWord M (b+1)) (h : BooleanDAGWord (2*max a b+2) (o+1)) (x : Reg M)
    (hp : booleanDAGValue p.graph x p.zero=false) :
    booleanDAGValue (booleanSignedProgramBinary p q h).graph x (booleanSignedProgramBinary p q h).zero=false := by
  dsimp only [booleanSignedProgramBinary]
  exact (sp_append_old _ _ _ x (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) p.zero)).trans
    ((sp_append_old _ _ _ x p.zero).trans hp)

private def spWord {M O : ℕ} (p : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue p.graph x (p.output j)
private theorem sp_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  boolean_dag_splice_value _ _ _ _ _
private theorem sp_pair_fun {α : Type*} (w : ℕ) (a b : Fin (w+1) → α) (f : α → Bool) :
    (fun j => f (booleanSignedPairSelect w a b j)) =
      booleanSignedPairSelect w (fun j => f (a j)) (fun j => f (b j)) := by
  funext j
  dsimp only [booleanSignedPairSelect]
  split_ifs <;> rfl
private theorem sp_pad_map {α : Type*} (w v : ℕ) (hw : w ≤ v) (z : α)
    (a : Fin (w+1) → α) (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordPadTo w v hw z a j)) =
      booleanSignedWordPadTo w v hw false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz
private theorem sp_pad_value (w v : ℕ) (hw : w ≤ v) (a : Reg (w+1)) :
    spDecode v (booleanSignedWordPadTo w v hw false a) = spDecode w a := by
  rcases Nat.exists_eq_add_of_le hw with ⟨e,rfl⟩
  have he : booleanSignedWordPadTo w (w+e) (by omega) false a = booleanSignedWordPad w e false a := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value w e a
private theorem sp_binary_word {M a b o : ℕ} (p : BooleanDAGWord M (a+1))
    (q : BooleanDAGWord M (b+1)) (h : BooleanDAGWord (2*max a b+2) (o+1)) (x : Reg M)
    (hq : booleanDAGValue q.graph x q.zero=false) :
    let W := max a b
    let A := booleanSignedWordPadTo a W (Nat.le_max_left _ _) false (spWord p x)
    let B := booleanSignedWordPadTo b W (Nat.le_max_right _ _) false (spWord q x)
    spWord (booleanSignedProgramBinary p q h) x =
      fun j => booleanDAGValue h.graph (booleanSignedPairSelect W A B) (h.output j) := by
  dsimp only
  let t := booleanDAGAppendWord p.graph (fun j => ⟨j.val,by have := j.isLt; omega⟩) q
  let A : Fin (a+1) → Fin (M+t.nodes) := fun j =>
    Fin.castLE (by change M+p.nodes ≤ M+(p.nodes+q.nodes); omega) (p.output j)
  let A' := booleanSignedWordPadTo a (max a b) (Nat.le_max_left _ _) t.zero A
  let B' := booleanSignedWordPadTo b (max a b) (Nat.le_max_right _ _) t.zero t.output
  have hi : (fun j => booleanDAGValue p.graph x (⟨j.val,by have := j.isLt; omega⟩ : Fin (M+p.nodes))) = x :=
    funext (fun j => sp_input p.graph x j)
  have ht : spWord t x = spWord q x := by
    funext j
    change booleanDAGValue (booleanDAGAppendWord p.graph _ q).graph x ((booleanDAGAppendWord p.graph _ q).output j)=_
    rw [sp_append_value,hi]
    rfl
  have hz : booleanDAGValue t.graph x t.zero=false := by
    change booleanDAGValue (booleanDAGAppendWord p.graph _ q).graph x (booleanDAGAppendWord p.graph _ q).zero=false
    rw [sp_append_zero,hi]
    exact hq
  have hA : (fun j => booleanDAGValue t.graph x (A j))=spWord p x :=
    funext (fun j => sp_append_old _ _ _ _ (p.output j))
  have hpa : (fun j => booleanDAGValue t.graph x (A' j)) =
      booleanSignedWordPadTo a (max a b) (Nat.le_max_left _ _) false (spWord p x) := by
    rw [show A'=booleanSignedWordPadTo a (max a b) (Nat.le_max_left _ _) t.zero A from rfl,sp_pad_map _ _ _ _ _ _ hz,hA]
  have hpb : (fun j => booleanDAGValue t.graph x (B' j)) =
      booleanSignedWordPadTo b (max a b) (Nat.le_max_right _ _) false (spWord q x) := by
    rw [show B'=booleanSignedWordPadTo b (max a b) (Nat.le_max_right _ _) t.zero t.output from rfl,sp_pad_map _ _ _ _ _ _ hz]
    exact congrArg (booleanSignedWordPadTo b (max a b) (Nat.le_max_right _ _) false) ht
  have hr : (fun j => booleanDAGValue t.graph x (booleanSignedPairSelect (max a b) A' B' j)) =
      booleanSignedPairSelect (max a b)
        (booleanSignedWordPadTo a (max a b) (Nat.le_max_left _ _) false (spWord p x))
        (booleanSignedWordPadTo b (max a b) (Nat.le_max_right _ _) false (spWord q x)) := by
    rw [sp_pair_fun,hpa,hpb]
  change (fun j => booleanDAGValue (booleanDAGAppendWord t.graph (booleanSignedPairSelect (max a b) A' B') h).graph x
    ((booleanDAGAppendWord t.graph (booleanSignedPairSelect (max a b) A' B') h).output j)) = _
  funext j
  rw [sp_append_value,hr]


private def spExprInput (w : ℕ) (x : Reg (w+1)) : Reg (1*(w+1)) := fun j =>
  x ⟨j.val,by have := j.isLt; omega⟩
private theorem sp_expr_word (w : ℕ) (e : BooleanSignedExpr 1) (x : Reg (w+1)) :
    spWord (q1ScalarExprProgram w e) x=booleanSignedExprResult w e (spExprInput w x) := by
  funext j
  change booleanDAGValue (booleanDAGAppendWord (.nil : BooleanDAG (w+1) 0)
    (fun j => ⟨j.val,by have := j.isLt; omega⟩) (booleanSignedExprProgram w e)).graph x
    ((booleanDAGAppendWord (.nil : BooleanDAG (w+1) 0)
      (fun j => ⟨j.val,by have := j.isLt; omega⟩) (booleanSignedExprProgram w e)).output j)=_
  rw [sp_append_value]
  rfl
private theorem sp_expr_zero (w : ℕ) (e : BooleanSignedExpr 1) (x : Reg (w+1)) :
    booleanDAGValue (q1ScalarExprProgram w e).graph x (q1ScalarExprProgram w e).zero=false := by
  unfold q1ScalarExprProgram
  rw [sp_append_zero]
  exact boolean_signed_expr_zero w e (spExprInput w x)
private theorem sp_expr_input (w : ℕ) (x : Reg (w+1)) :
    booleanSignedExprInputValue w (spExprInput w x)=(fun _ : Fin 1 => q1DyadicScalarInputValue w x) := by
  funext j
  fin_cases j
  simp only [booleanSignedExprInputValue,spExprInput,q1DyadicScalarInputValue,zero_mul,zero_add]
private theorem sp_expr_value (w : ℕ) (e : BooleanSignedExpr 1) (x : Reg (w+1)) :
    spDecode (booleanSignedExprWidth w e) (spWord (q1ScalarExprProgram w e) x)=
      booleanSignedExprEval (fun _ : Fin 1 => q1DyadicScalarInputValue w x) e := by
  rw [sp_expr_word]
  exact (boolean_signed_expr_value w e (spExprInput w x)).trans
    (congrArg (fun z => booleanSignedExprEval z e) (sp_expr_input w x))
private theorem sp_decode_abs (w : ℕ) (a : Reg (w+1)) :
    (spDecode w a).natAbs=booleanWordLSBValue w (fun j => a j.castSucc) := by
  dsimp only [spDecode,booleanWordSignedValue]
  split_ifs <;> simp
private theorem sp_abs_div_word (w : ℕ) (a b : Reg w) (sa sb : Bool) :
    spWord (q1ScalarMagnitudeDivProgram w) (booleanWordSignedMulInput w a b sa sb)=
      booleanWordSignedDivResult w a b sa := by
  funext j
  unfold spWord q1ScalarMagnitudeDivProgram
  rw [sp_append_value]
  have hi : (fun j : Fin (2*w+1) => booleanDAGValue (.nil : BooleanDAG (2*w+2) 0)
      (booleanWordSignedMulInput w a b sa sb) j.castSucc)=booleanWordSignedDivInput w a b sa := by
    funext t
    simp only [booleanDAGValue,booleanWordSignedMulInput,Fin.snoc_castSucc,booleanWordSignedDivInput]
  rw [hi]
  rfl
private theorem sp_abs_binary_value {M a b : ℕ} (p : BooleanDAGWord M (a+1))
    (q : BooleanDAGWord M (b+1)) (x : Reg M) (hq : booleanDAGValue q.graph x q.zero=false) :
    spDecode (max a b+2) (spWord (booleanSignedProgramBinary p q (q1ScalarMagnitudeDivProgram (max a b))) x)=
      spDecode a (spWord p x)/((spDecode b (spWord q x)).natAbs:ℤ) := by
  rw [sp_binary_word _ _ _ _ hq]
  let W := max a b
  let A := booleanSignedWordPadTo a W (Nat.le_max_left _ _) false (spWord p x)
  let B := booleanSignedWordPadTo b W (Nat.le_max_right _ _) false (spWord q x)
  have he := sp_pair_map W A B id
  change booleanSignedPairSelect W A B=booleanWordSignedMulInput W (fun j => A j.castSucc) (fun j => B j.castSucc)
    (A (Fin.last W)) (B (Fin.last W)) at he
  rw [he]
  change spDecode (W+2) (spWord (q1ScalarMagnitudeDivProgram W)
    (booleanWordSignedMulInput W (fun j => A j.castSucc) (fun j => B j.castSucc) (A (Fin.last W)) (B (Fin.last W))))=_
  rw [sp_abs_div_word]
  change booleanWordSignedDivValue W (fun j => A j.castSucc) (fun j => B j.castSucc) (A (Fin.last W))=_
  rw [boolean_word_signed_div_value]
  change spDecode W A/(booleanWordLSBValue W (fun j => B j.castSucc):ℤ)=_
  rw [←sp_decode_abs W B,sp_pad_value,sp_pad_value]

private theorem sp_t_zero (w b d : ℕ) (x : Reg (w+1)) :
    booleanDAGValue (q1ScalarTProgram w b d).graph x (q1ScalarTProgram w b d).zero=false :=
  sp_binary_zero _ _ _ _ (sp_expr_zero w (q1ScalarTNumExpr b d) x)
private theorem sp_t_value (w b d : ℕ) (x : Reg (w+1)) :
    spDecode (q1ScalarTWidth w b d) (spWord (q1ScalarTProgram w b d) x)=q1DyadicTNumerator (q1DyadicScalarInputValue w x) b d := by
  have h := sp_abs_binary_value (q1ScalarExprProgram w (q1ScalarTNumExpr b d))
    (q1ScalarExprProgram w (q1ScalarTDenExpr b)) x (sp_expr_zero w (q1ScalarTDenExpr b) x)
  rw [sp_expr_value,sp_expr_value] at h
  change spDecode (q1ScalarTWidth w b d) (spWord (q1ScalarTProgram w b d) x)=_ at h
  rw [h,q1_dyadic_t_value]
  congr 1
private theorem sp_s_zero (w b d : ℕ) (x : Reg (w+1)) :
    booleanDAGValue (q1ScalarSProgram w b d).graph x (q1ScalarSProgram w b d).zero=false :=
  sp_binary_zero _ _ _ _ (sp_expr_zero w (q1ScalarSNumExpr b d) x)
private theorem sp_s_value (w b d : ℕ) (x : Reg (w+1)) :
    spDecode (q1ScalarSWidth w b d) (spWord (q1ScalarSProgram w b d) x)=q1DyadicSNumerator (q1DyadicScalarInputValue w x) b d := by
  have h := sp_abs_binary_value (q1ScalarExprProgram w (q1ScalarSNumExpr b d))
    (q1ScalarExprProgram w (q1ScalarSDenExpr b)) x (sp_expr_zero w (q1ScalarSDenExpr b) x)
  rw [sp_expr_value,sp_expr_value] at h
  change spDecode (q1ScalarSWidth w b d) (spWord (q1ScalarSProgram w b d) x)=_ at h
  rw [h,q1_dyadic_s_value]
  congr 1

private theorem sp_unsigned_pair {α : Type*} (w : ℕ) (a b : Fin w → α) (f : α → Bool) :
    (fun j => f (booleanRootPair w a b j))=booleanWordAdderInput w (fun j => f (a j)) (fun j => f (b j)) := by
  funext j
  dsimp only [booleanRootPair,booleanWordAdderInput]
  split_ifs <;> rfl
private theorem sp_snoc_map {α : Type*} (n : ℕ) (a : Fin n → α) (z : α) (f : α → Bool) :
    (fun j => f ((Fin.snoc a z : Fin (n+1) → α) j))=(Fin.snoc (fun j => f (a j)) (f z) : Reg (n+1)) := by
  funext j
  refine Fin.lastCases ?_ (fun _ => ?_) j
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]
private theorem sp_root_start_base (w : ℕ) (x : Reg (w+1)) (i : Fin 2) :
    booleanDAGValue (q1ScalarRootStart w).graph x ⟨w+1+i.val,by change w+1+i.val < w+1+2; have := i.isLt; omega⟩=decide (i=1) := by
  fin_cases i
  · change booleanDAGValue (((.nil : BooleanDAG (w+1) 0).snoc (.constant false)).snoc (.constant true)) x
      (Fin.castSucc (Fin.last (w+1)))=false
    simp only [booleanDAGValue,Fin.lastCases_castSucc,Fin.lastCases_last,booleanNodeValue]
  · change booleanDAGValue (((.nil : BooleanDAG (w+1) 0).snoc (.constant false)).snoc (.constant true)) x
      (Fin.last (w+2))=true
    exact sp_snoc_last _ _ _
private theorem sp_root_square_base (w : ℕ) (x : Reg (w+1)) (i : Fin 2) :
    booleanDAGValue (q1ScalarRootSquare w).graph x ⟨w+1+i.val,by
      change w+1+i.val < w+1+(2+(booleanWordMulProgram w).nodes); have := i.isLt; omega⟩=decide (i=1) := by
  exact (sp_append_old _ _ _ x (⟨w+1+i.val,by have := i.isLt; omega⟩ : Fin (w+1+2))).trans
    (sp_root_start_base w x i)
private theorem sp_root_compare_base (w b : ℕ) (x : Reg (w+1)) (i : Fin 2) :
    booleanDAGValue (q1ScalarRootCompare w b).graph x ⟨w+1+i.val,by
      let L := q1ScalarRootWidth w b
      change w+1+i.val < w+1+(2+(booleanWordMulProgram w).nodes+(7*L+1+3*L+1))
      have := i.isLt; omega⟩=decide (i=1) := by
  exact (sp_append_old _ _ _ x (⟨w+1+i.val,by
    change w+1+i.val < w+1+(2+(booleanWordMulProgram w).nodes); have := i.isLt; omega⟩ :
      Fin (w+1+(q1ScalarRootSquare w).nodes))).trans (sp_root_square_base w x i)
private theorem sp_root_inputs_base (w b : ℕ) (x : Reg (w+1)) (i : Fin 2) :
    booleanDAGValue (q1ScalarRootInputs w b).graph x ⟨w+1+i.val,by
      let L := q1ScalarRootWidth w b
      change w+1+i.val < w+1+(2+(booleanWordMulProgram w).nodes+(7*L+1+3*L+1)+3*L)
      have := i.isLt; omega⟩=decide (i=1) := by
  exact (boolean_dag_splice_prefix (q1ScalarRootCompare w b).graph (q1ScalarRootMaskSource w b)
    (booleanWordMuxDAG (q1ScalarRootWidth w b)) x (⟨w+1+i.val,by
      let L := q1ScalarRootWidth w b
      change w+1+i.val < w+1+(2+(booleanWordMulProgram w).nodes+(7*L+1+3*L+1))
      have := i.isLt; omega⟩ : Fin (w+1+(q1ScalarRootCompare w b).nodes))).trans (sp_root_compare_base w b x i)
private theorem sp_root_runner_base (w b k : ℕ) (x : Reg (w+1)) (i : Fin 2) :
    booleanDAGValue (q1ScalarRootRunner w b k).graph x ⟨w+1+i.val,by
      let L := q1ScalarRootWidth w b
      change w+1+i.val < w+1+(2+(booleanWordMulProgram w).nodes+(7*L+1+3*L+1)+3*L+(booleanRootProgram L k).nodes)
      have := i.isLt; omega⟩=decide (i=1) := by
  exact (sp_append_old _ _ _ x (⟨w+1+i.val,by
    let L := q1ScalarRootWidth w b
    change w+1+i.val < w+1+(2+(booleanWordMulProgram w).nodes+(7*L+1+3*L+1)+3*L)
    have := i.isLt; omega⟩ : Fin (w+1+(q1ScalarRootInputs w b).nodes))).trans (sp_root_inputs_base w b x i)

private def spMag (w : ℕ) (x : Reg (w+1)) : Reg w := fun j => x j.castSucc
private def spUPad (w v : ℕ) (a : Reg w) : Reg v := fun j =>
  if hj : j.val < w then a ⟨j.val,hj⟩ else false
private theorem sp_upad_value (w v : ℕ) (hv : w ≤ v) (a : Reg w) :
    booleanWordLSBValue v (spUPad w v a)=booleanWordLSBValue w a := by
  rcases Nat.exists_eq_add_of_le hv with ⟨e,rfl⟩
  rw [boolean_word_lsb_value,Fin.sum_univ_add,boolean_word_lsb_value]
  have hleft : (∑ j : Fin w,
      (if spUPad w (w+e) a (Fin.castAdd e j) then 1 else 0)*2^(Fin.castAdd e j).val) =
      ∑ j : Fin w, (if a j then 1 else 0)*2^j.val := by
    apply Finset.sum_congr rfl
    intro j _
    simp [spUPad,j.isLt]
  have hright : (∑ j : Fin e,
      (if spUPad w (w+e) a (Fin.natAdd w j) then 1 else 0)*2^(Fin.natAdd w j).val)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hn : ¬w+j.val < w := by omega
    simp [spUPad,hn]
  rw [hleft,hright,add_zero]
private theorem sp_root_square_word (w : ℕ) (x : Reg (w+1)) :
    spWord (q1ScalarRootSquare w) x=booleanWordMulResult w (spMag w x) (spMag w x) := by
  funext j
  change booleanDAGValue (booleanDAGAppendWord (q1ScalarRootStart w).graph _ (booleanRootMul w)).graph x
    ((booleanDAGAppendWord (q1ScalarRootStart w).graph _ (booleanRootMul w)).output j)=_
  rw [sp_append_value,sp_unsigned_pair]
  have hi : (fun j : Fin w => booleanDAGValue (q1ScalarRootStart w).graph x
      (⟨j.val,by have := j.isLt; omega⟩ : Fin (w+1+(q1ScalarRootStart w).nodes)))=spMag w x :=
    funext (fun j => sp_input _ x ⟨j.val,by have := j.isLt; omega⟩)
  rw [hi]
  rfl
private def spDWord (w b : ℕ) : Reg (q1ScalarRootWidth w b) := fun j => decide (j.val=2*b+2)
private theorem sp_root_D_word (w b : ℕ) (x : Reg (w+1)) :
    (fun j => booleanDAGValue (q1ScalarRootSquare w).graph x (q1ScalarRootDSelect w b j))=spDWord w b := by
  funext j
  by_cases hj : j.val=2*b+2
  · simpa [q1ScalarRootDSelect,spDWord,hj,Fin.coe_ofNat_eq_mod,Nat.add_assoc] using
      sp_root_square_base w x 1
  · simpa [q1ScalarRootDSelect,spDWord,hj,Fin.coe_ofNat_eq_mod,Nat.add_assoc] using
      sp_root_square_base w x 0
private theorem sp_root_square_pad (w b : ℕ) (x : Reg (w+1)) :
    (fun j => booleanDAGValue (q1ScalarRootSquare w).graph x (q1ScalarRootSquarePad w b j))=
      spUPad (2*w) (q1ScalarRootWidth w b) (spWord (q1ScalarRootSquare w) x) := by
  funext j
  dsimp only [q1ScalarRootSquarePad,spUPad]
  split_ifs
  · rfl
  · exact sp_root_square_base w x 0
private theorem sp_power_word (L t : ℕ) (ht : t < L) :
    booleanWordLSBValue L (fun j => decide (j.val=t))=2^t := by
  rw [boolean_word_lsb_value]
  let q : Fin L := ⟨t,ht⟩
  calc
    _ = ∑ j : Fin L, if j=q then 2^j.val else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j.val=t
      · have he : j=q := Fin.ext h
        simp [he,q]
      · have he : j ≠ q := fun he => h (congrArg Fin.val he)
        simp [h,he]
    _ = 2^t := by simp [q]
private theorem sp_D_value (w b : ℕ) : booleanWordLSBValue (q1ScalarRootWidth w b) (spDWord w b)=4*2^(2*b) := by
  have hlt : 2*b+2 < q1ScalarRootWidth w b := by
    have h : 2*b+3 ≤ q1ScalarRootWidth w b := Nat.le_max_right _ _
    omega
  rw [show spDWord w b=(fun j => decide (j.val=2*b+2)) from rfl,sp_power_word _ _ hlt,pow_add]
  norm_num
  ring
private theorem sp_square_nat (w : ℕ) (x : Reg (w+1)) :
    (q1DyadicScalarInputValue w x*q1DyadicScalarInputValue w x).toNat=
      booleanWordLSBValue w (spMag w x)*booleanWordLSBValue w (spMag w x) := by
  rw [←Int.natAbs_mul_self,Int.toNat_natCast]
  change (spDecode w x).natAbs*(spDecode w x).natAbs=_
  rw [sp_decode_abs]
  rfl
private theorem sp_root_compare_word (w b : ℕ) (x : Reg (w+1)) :
    spWord (q1ScalarRootCompare w b) x=booleanWordCondSubResult (q1ScalarRootWidth w b) (spDWord w b)
      (spUPad (2*w) (q1ScalarRootWidth w b) (spWord (q1ScalarRootSquare w) x)) := by
  funext j
  change booleanDAGValue (booleanDAGAppendWord (q1ScalarRootSquare w).graph _
      (q1ScalarCondSubProgram (q1ScalarRootWidth w b))).graph x
    ((booleanDAGAppendWord (q1ScalarRootSquare w).graph _
      (q1ScalarCondSubProgram (q1ScalarRootWidth w b))).output j)=_
  rw [sp_append_value,sp_unsigned_pair,sp_root_D_word,sp_root_square_pad]
  rfl

private def spCmpDiff (w b : ℕ) (x : Reg (w+1)) : Reg (q1ScalarRootWidth w b) :=
  fun j => spWord (q1ScalarRootCompare w b) x j.castSucc
private def spCmpFlag (w b : ℕ) (x : Reg (w+1)) : Bool :=
  spWord (q1ScalarRootCompare w b) x (Fin.last (q1ScalarRootWidth w b))
private theorem sp_mask_source (w b : ℕ) (x : Reg (w+1)) :
    (fun j => booleanDAGValue (q1ScalarRootCompare w b).graph x (q1ScalarRootMaskSource w b j))=
      booleanWordMuxInput (q1ScalarRootWidth w b) (spCmpDiff w b x) (fun _ => false) (spCmpFlag w b x) := by
  unfold q1ScalarRootMaskSource
  rw [sp_snoc_map,sp_unsigned_pair]
  have hz : (fun _ : Fin (q1ScalarRootWidth w b) => booleanDAGValue (q1ScalarRootCompare w b).graph x
      (⟨w+1,by
        let L := q1ScalarRootWidth w b
        change w+1 < w+1+(2+(booleanWordMulProgram w).nodes+(7*L+1+3*L+1)); omega⟩ :
          Fin (w+1+(q1ScalarRootCompare w b).nodes)))=(fun _ => false) :=
    funext (fun _ => sp_root_compare_base w b x 0)
  rw [hz]
  rfl
private theorem sp_root_input_left (w b : ℕ) (x : Reg (w+1)) :
    booleanWordAdderLeft (q1ScalarRootWidth w b) (spWord (q1ScalarRootInputs w b) x)=
      booleanWordMuxResult (q1ScalarRootWidth w b) (spCmpDiff w b x) (fun _ => false) (spCmpFlag w b x) := by
  funext j
  change booleanDAGValue (q1ScalarRootInputs w b).graph x
    ((q1ScalarRootInputs w b).output ⟨j.val,by have := j.isLt; omega⟩)=_
  simp only [q1ScalarRootInputs,dif_pos j.isLt]
  rw [boolean_dag_splice_value,sp_mask_source]
  rfl
private theorem sp_root_input_right (w b : ℕ) (x : Reg (w+1)) :
    booleanWordAdderRight (q1ScalarRootWidth w b) (spWord (q1ScalarRootInputs w b) x)=spDWord w b := by
  funext j
  have hn : ¬q1ScalarRootWidth w b+j.val < q1ScalarRootWidth w b := by omega
  change booleanDAGValue (q1ScalarRootInputs w b).graph x
    ((q1ScalarRootInputs w b).output ⟨q1ScalarRootWidth w b+j.val,by have := j.isLt; omega⟩)=_
  simp only [q1ScalarRootInputs,dif_neg hn,Nat.add_sub_cancel_left]
  by_cases hj : j.val=2*b+2
  · simpa [q1ScalarRootInputs,spDWord,hj,Fin.coe_ofNat_eq_mod,Nat.add_assoc] using
      sp_root_inputs_base w b x 1
  · simpa [q1ScalarRootInputs,spDWord,hj,Fin.coe_ofNat_eq_mod,Nat.add_assoc] using
      sp_root_inputs_base w b x 0
private theorem sp_cmp_values (w b : ℕ) (x : Reg (w+1)) :
    let z := q1DyadicScalarInputValue w x
    let D := 4*2^(2*b)
    let Q := (z*z).toNat
    spCmpFlag w b x=decide (Q ≤ D) ∧
      booleanWordLSBValue (q1ScalarRootWidth w b) (spCmpDiff w b x)=(if Q ≤ D then D-Q else D) := by
  dsimp only
  let L := q1ScalarRootWidth w b
  let a := spDWord w b
  let b' := spUPad (2*w) L (spWord (q1ScalarRootSquare w) x)
  have hc := boolean_word_cond_sub_value L a b'
  have hs : booleanWordLSBValue L b'=(q1DyadicScalarInputValue w x*q1DyadicScalarInputValue w x).toNat := by
    have hp : 2*w ≤ L := Nat.le_max_left _ _
    rw [sp_upad_value _ _ hp,sp_root_square_word,boolean_word_mul_value]
    exact (sp_square_nat w x).symm
  have hd : booleanWordLSBValue L a=4*2^(2*b) := sp_D_value w b
  dsimp only at hc
  rw [hs,hd] at hc
  dsimp only [spCmpFlag]
  rw [sp_root_compare_word]
  have hdiff : spCmpDiff w b x=(fun j => booleanWordCondSubResult L a b' j.castSucc) :=
    funext (fun j => congrFun (sp_root_compare_word w b x) j.castSucc)
  rw [hdiff]
  exact hc
private theorem sp_root_A_value (w b : ℕ) (x : Reg (w+1)) :
    booleanWordLSBValue (q1ScalarRootWidth w b)
      (booleanWordAdderLeft (q1ScalarRootWidth w b) (spWord (q1ScalarRootInputs w b) x))=
      4*2^(2*b)-(q1DyadicScalarInputValue w x*q1DyadicScalarInputValue w x).toNat := by
  have hc := sp_cmp_values w b x
  dsimp only at hc
  rw [sp_root_input_left,boolean_word_mux_value,hc.1]
  by_cases h : (q1DyadicScalarInputValue w x*q1DyadicScalarInputValue w x).toNat ≤ 4*2^(2*b)
  · simpa only [h,decide_true,ite_true] using hc.2
  · have hn : 4*2^(2*b) ≤ (q1DyadicScalarInputValue w x*q1DyadicScalarInputValue w x).toNat := by omega
    simp [h,Nat.sub_eq_zero_of_le hn,boolean_word_lsb_value]
private theorem sp_root_D_value (w b : ℕ) (x : Reg (w+1)) :
    booleanWordLSBValue (q1ScalarRootWidth w b)
      (booleanWordAdderRight (q1ScalarRootWidth w b) (spWord (q1ScalarRootInputs w b) x))=4*2^(2*b) := by
  rw [sp_root_input_right,sp_D_value]
private theorem sp_root_runner_word (w b k : ℕ) (x : Reg (w+1)) :
    spWord (q1ScalarRootRunner w b k) x=booleanRootResult (q1ScalarRootWidth w b) k
      (spWord (q1ScalarRootInputs w b) x) := by
  funext j
  change booleanDAGValue (booleanDAGAppendWord (q1ScalarRootInputs w b).graph (q1ScalarRootInputs w b).output
      (booleanRootProgram (q1ScalarRootWidth w b) k)).graph x
    ((booleanDAGAppendWord (q1ScalarRootInputs w b).graph (q1ScalarRootInputs w b).output
      (booleanRootProgram (q1ScalarRootWidth w b) k)).output j)=_
  rw [sp_append_value]
  rfl
private theorem sp_root_runner_value (w b k : ℕ) (x : Reg (w+1)) :
    booleanWordLSBValue k (spWord (q1ScalarRootRunner w b k) x)=
      (q1RootScan (4*2^(2*b)-(q1DyadicScalarInputValue w x*q1DyadicScalarInputValue w x).toNat)
        (4*2^(2*b)) k).lower := by
  rw [sp_root_runner_word,q1_root_word_value,sp_root_A_value,sp_root_D_value]

private def spRootM (w b k : ℕ) (x : Reg (w+1)) : ℕ :=
  (q1RootScan (4*2^(2*b)-(q1DyadicScalarInputValue w x*q1DyadicScalarInputValue w x).toNat) (4*2^(2*b)) k).lower
private theorem sp_add_source (w b k : ℕ) (x : Reg (w+1)) :
    (fun j => booleanDAGValue (q1ScalarRootRunner w b k).graph x (q1ScalarRootAddSource w b k j))=
      booleanWordAdderInput (k+1) (spUPad k (k+1) (spWord (q1ScalarRootRunner w b k) x))
        (Fin.cons true (fun _ : Fin k => false)) := by
  unfold q1ScalarRootAddSource
  rw [sp_unsigned_pair]
  have hl : (fun j : Fin (k+1) => booleanDAGValue (q1ScalarRootRunner w b k).graph x
      (if hj : j.val < k then (q1ScalarRootRunner w b k).output ⟨j.val,hj⟩ else q1ScalarRootBaseZero w b k))=
      spUPad k (k+1) (spWord (q1ScalarRootRunner w b k) x) := by
    funext j
    dsimp only [spUPad]
    split_ifs
    · rfl
    · exact sp_root_runner_base w b k x 0
  have hr : (fun j : Fin (k+1) => booleanDAGValue (q1ScalarRootRunner w b k).graph x
      (if j.val=0 then q1ScalarRootBaseOne w b k else q1ScalarRootBaseZero w b k))=
      (Fin.cons true (fun _ : Fin k => false) : Reg (k+1)) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact sp_root_runner_base w b k x 1
    · have hn : ¬j.succ.val=0 := by simp
      simp only [if_neg hn,Fin.cons_succ]
      exact sp_root_runner_base w b k x 0
  rw [hl,hr]
private def spSumSelect (w b k : ℕ) : Fin (k+2) → Fin (w+1+(q1ScalarRDenProgram w b k).nodes) :=
  fun j => booleanSpliceSource (q1ScalarRootAddSource w b k) (booleanWordAdderSelect (k+1) j)
private def spSumWord (w b k : ℕ) (x : Reg (w+1)) : Reg (k+2) :=
  fun j => booleanDAGValue (q1ScalarRDenProgram w b k).graph x (spSumSelect w b k j)
private theorem sp_sum_word (w b k : ℕ) (x : Reg (w+1)) :
    spSumWord w b k x=booleanWordAdderResult (k+1)
      (spUPad k (k+1) (spWord (q1ScalarRootRunner w b k) x)) (Fin.cons true (fun _ : Fin k => false)) := by
  funext j
  change booleanDAGValue (booleanDAGSplice (q1ScalarRootRunner w b k).graph (q1ScalarRootAddSource w b k)
      (booleanWordAdderDAG (k+1))) x
    (booleanSpliceSource (q1ScalarRootAddSource w b k) (booleanWordAdderSelect (k+1) j))=_
  rw [boolean_dag_splice_value,sp_add_source]
  rfl
private theorem sp_sum_value (w b k : ℕ) (x : Reg (w+1)) :
    booleanWordLSBValue (k+2) (spSumWord w b k x)=spRootM w b k x+1 := by
  rw [sp_sum_word,boolean_word_adder_value,sp_upad_value _ _ (by omega)]
  have h1 : booleanWordLSBValue (k+1) (Fin.cons true (fun _ : Fin k => false))=1 := by
    simp [boolean_word_lsb_value,Fin.sum_univ_succ]
  rw [h1,sp_root_runner_value]
  rfl
private theorem sp_rden_zero (w b k : ℕ) (x : Reg (w+1)) :
    booleanDAGValue (q1ScalarRDenProgram w b k).graph x (q1ScalarRDenProgram w b k).zero=false := by
  exact (boolean_dag_splice_prefix (q1ScalarRootRunner w b k).graph (q1ScalarRootAddSource w b k)
    (booleanWordAdderDAG (k+1)) x (q1ScalarRootBaseZero w b k)).trans (sp_root_runner_base w b k x 0)
private theorem sp_shift_map {α : Type*} (w q : ℕ) (z : α) (a : Fin (w+1) → α)
    (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordShift w q z a j))=booleanSignedWordShift w q false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordShift]
  split_ifs <;> first | rfl | exact hz
private theorem sp_rden_word (w b k : ℕ) (x : Reg (w+1)) :
    spWord (q1ScalarRDenProgram w b k) x=booleanSignedWordShift (k+2) (b+1) false
      (Fin.snoc (spSumWord w b k x) false) := by
  change (fun j => booleanDAGValue (q1ScalarRDenProgram w b k).graph x
      (booleanSignedWordShift (k+2) (b+1) (q1ScalarRDenProgram w b k).zero
        (Fin.snoc (spSumSelect w b k) (q1ScalarRDenProgram w b k).zero) j))=_
  rw [sp_shift_map _ _ _ _ _ (sp_rden_zero w b k x),sp_snoc_map,sp_rden_zero]
  rfl
private theorem sp_rden_value (w b k : ℕ) (x : Reg (w+1)) :
    spDecode (q1ScalarRDenWidth b k) (spWord (q1ScalarRDenProgram w b k) x)=
      ((2*2^b*(spRootM w b k x+1):ℕ):ℤ) := by
  rw [sp_rden_word]
  change spDecode (k+2+(b+1)) (booleanSignedWordShift (k+2) (b+1) false (Fin.snoc (spSumWord w b k x) false))=_
  have hs := boolean_signed_word_shift_value (k+2) (b+1) (Fin.snoc (spSumWord w b k x) false)
  change spDecode (k+2+(b+1)) (booleanSignedWordShift (k+2) (b+1) false (Fin.snoc (spSumWord w b k x) false))=
    (2:ℤ)^(b+1)*spDecode (k+2) (Fin.snoc (spSumWord w b k x) false) at hs
  rw [hs]
  simp only [spDecode,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue,Bool.false_eq_true,if_false]
  rw [sp_sum_value]
  push_cast
  rw [pow_succ]
  ring
private theorem sp_r_zero (w b k d : ℕ) (x : Reg (w+1)) :
    booleanDAGValue (q1ScalarRProgram w b k d).graph x (q1ScalarRProgram w b k d).zero=false :=
  sp_binary_zero _ _ _ _ (sp_expr_zero w (q1ScalarRNumExpr k d) x)
private theorem sp_r_value (w b k d : ℕ) (x : Reg (w+1)) :
    spDecode (q1ScalarRWidth w b k d) (spWord (q1ScalarRProgram w b k d) x)=q1DyadicRNumerator (q1DyadicScalarInputValue w x) b k d := by
  have h := sp_abs_binary_value (q1ScalarExprProgram w (q1ScalarRNumExpr k d)) (q1ScalarRDenProgram w b k) x
    (sp_rden_zero w b k x)
  rw [sp_expr_value,sp_rden_value,Int.natAbs_natCast] at h
  change spDecode (q1ScalarRWidth w b k d) (spWord (q1ScalarRProgram w b k d) x)=_ at h
  rw [h,q1_dyadic_r_value]
  congr 1
  norm_num [q1ScalarRNumExpr,q1ScalarC3,booleanSignedExprEval,pow_add]
  ring

private theorem sp_padword_value {M a : ℕ} (v : ℕ) (hv : a ≤ v) (p : BooleanDAGWord M (a+1))
    (x : Reg M) (hp : booleanDAGValue p.graph x p.zero=false) :
    spDecode v (spWord (q1ScalarPadWord v hv p) x)=spDecode a (spWord p x) := by
  have he : spWord (q1ScalarPadWord v hv p) x=booleanSignedWordPadTo a v hv false (spWord p x) :=
    sp_pad_map _ _ _ _ _ _ hp
  rw [he,sp_pad_value]
private theorem sp_append_orig_word {M a b : ℕ} (p : BooleanDAGWord M a) (q : BooleanDAGWord M b) (x : Reg M) :
    spWord (booleanDAGAppendWord p.graph (fun j => ⟨j.val,by have := j.isLt; omega⟩) q) x=spWord q x := by
  funext j
  change booleanDAGValue (booleanDAGAppendWord p.graph _ q).graph x ((booleanDAGAppendWord p.graph _ q).output j)=_
  rw [sp_append_value]
  have hi : (fun t : Fin M => booleanDAGValue p.graph x (⟨t.val,by have := t.isLt; omega⟩ : Fin (M+p.nodes)))=x :=
    funext (fun t => sp_input p.graph x t)
  rw [hi]
  rfl
private theorem sp_pack3_word {M v : ℕ} (p q r : BooleanDAGWord M (v+1)) (x : Reg M) (s : Fin 3) :
    (fun j : Fin (v+1) => spWord (q1ScalarPack3 p q r) x
      ⟨s.val*(v+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩)=
      (![spWord p x,spWord q x,spWord r x] : Fin 3 → Reg (v+1)) s := by
  let t := booleanDAGAppendWord p.graph (fun j => ⟨j.val,by have := j.isLt; omega⟩) q
  fin_cases s
  · funext j
    have hj := j.isLt
    simp only [zero_mul,zero_add,q1ScalarPack3,spWord,dif_pos hj]
    exact (sp_append_old _ _ _ x (Fin.castLE (by change M+p.nodes ≤ M+(p.nodes+q.nodes); omega) (p.output j))).trans
      (sp_append_old _ _ _ x (p.output j))
  · funext j
    have hn : ¬v+1+j.val < v+1 := by omega
    have hy : v+1+j.val < 2*(v+1) := by have := j.isLt; omega
    simp only [one_mul,q1ScalarPack3,spWord,dif_neg hn,dif_pos hy,Nat.add_sub_cancel_left]
    exact (sp_append_old _ _ _ x (t.output j)).trans (congrFun (sp_append_orig_word p q x) j)
  · funext j
    have hn : ¬2*(v+1)+j.val < v+1 := by omega
    have hy : ¬2*(v+1)+j.val < 2*(v+1) := by omega
    simp only [q1ScalarPack3,spWord,dif_neg hn,dif_neg hy,Nat.add_sub_cancel_left]
    exact congrFun (sp_append_orig_word t r x) j

private theorem sp_pack3_zero {M v : ℕ} (p q r : BooleanDAGWord M (v+1)) (x : Reg M)
    (hp : booleanDAGValue p.graph x p.zero=false) :
    booleanDAGValue (q1ScalarPack3 p q r).graph x (q1ScalarPack3 p q r).zero=false := by
  dsimp only [q1ScalarPack3]
  exact (sp_append_old _ _ _ x (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) p.zero)).trans
    ((sp_append_old _ _ _ x p.zero).trans hp)

theorem q1_dyadic_scalar_word_zero (w b k d : ℕ) (x : Reg (w+1)) :
    let p := q1DyadicScalarWordProgram w b k d
    booleanDAGValue p.graph x p.zero=false := by
  unfold q1DyadicScalarWordProgram
  exact sp_pack3_zero _ _ _ _ (sp_t_zero w b d x)

theorem q1_dyadic_scalar_word_value (w b k d : ℕ) (x : Reg (w+1)) :
    let z := q1DyadicScalarInputValue w x
    ∀ s : Fin 3, q1DyadicScalarWordValue w b k d x s=
      (![q1DyadicTNumerator z b d,q1DyadicRNumerator z b k d,q1DyadicSNumerator z b d] : Fin 3 → ℤ) s := by
  dsimp only
  intro t
  let U := q1DyadicScalarWordWidth w b k d
  have hp : q1DyadicScalarWord w b k d x t=
      (![spWord (q1DyadicScalarT w b k d) x,spWord (q1DyadicScalarR w b k d) x,
        spWord (q1DyadicScalarS w b k d) x] : Fin 3 → Reg (U+1)) t := by
    unfold q1DyadicScalarWord q1DyadicScalarWordResult q1DyadicScalarWordProgram
    exact sp_pack3_word _ _ _ _ _
  change spDecode U (q1DyadicScalarWord w b k d x t)=_
  rw [hp]
  have hT : q1ScalarTWidth w b d ≤ U := (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
  have hR : q1ScalarRWidth w b k d ≤ U := (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  have hS : q1ScalarSWidth w b d ≤ U := Nat.le_max_right _ _
  fin_cases t
  · exact (sp_padword_value U hT (q1ScalarTProgram w b d) x (sp_t_zero w b d x)).trans (sp_t_value w b d x)
  · exact (sp_padword_value U hR (q1ScalarRProgram w b k d) x (sp_r_zero w b k d x)).trans (sp_r_value w b k d x)
  · exact (sp_padword_value U hS (q1ScalarSProgram w b d) x (sp_s_zero w b d x)).trans (sp_s_value w b d x)

attribute [local irreducible] q1ScalarExprProgram booleanSignedExprProgram booleanRootProgram

private theorem sp_width (w b k d : ℕ) : q1DyadicScalarWordWidth w b k d ≤ 32*(w+b+k+d+1) := by
  simp only [q1DyadicScalarWordWidth,q1ScalarTWidth,q1ScalarRWidth,q1ScalarSWidth,q1ScalarRDenWidth,
    q1ScalarTNumExpr,q1ScalarTDenExpr,q1ScalarSNumExpr,q1ScalarSDenExpr,q1ScalarRNumExpr,
    q1ScalarC3,q1ScalarC12,q1ScalarSquareExpr,booleanSignedExprWidth,Nat.max_self]
  omega
private theorem sp_expr_nodes (w : ℕ) (e : BooleanSignedExpr 1) (s : ℕ) (hs : 1 ≤ s)
    (hw : booleanSignedExprWidth w e ≤ 32*s) :
    (q1ScalarExprProgram w e).nodes ≤ 64*booleanSignedExprSize e*(33*s)^2 := by
  have h := boolean_signed_expr_resources w e
  have hn := h.1.trans h.2.1
  have hpow := Nat.pow_le_pow_left (show booleanSignedExprWidth w e+1 ≤ 33*s by omega) 2
  unfold q1ScalarExprProgram
  change 0+(booleanSignedExprProgram w e).nodes ≤ _
  simpa only [zero_add] using hn.trans (Nat.mul_le_mul_left (64*booleanSignedExprSize e) hpow)
private theorem sp_div_nodes (W s : ℕ) (hW : W ≤ 32*s) :
    (booleanWordSignedDivProgram W).nodes ≤ 20*(32*s)^2+17*(32*s)+10 := by
  have h := (boolean_word_signed_div_resources W).1
  have hp := Nat.pow_le_pow_left hW 2
  nlinarith
private theorem sp_nodes (w b k d : ℕ) : (q1DyadicScalarWordProgram w b k d).nodes ≤ 4194304*(w+b+k+d+1)^3 := by
  let s := w+b+k+d+1
  let L := q1ScalarRootWidth w b
  let WT := max (booleanSignedExprWidth w (q1ScalarTNumExpr b d)) (booleanSignedExprWidth w (q1ScalarTDenExpr b))
  let WS := max (booleanSignedExprWidth w (q1ScalarSNumExpr b d)) (booleanSignedExprWidth w (q1ScalarSDenExpr b))
  let WR := max (booleanSignedExprWidth w (q1ScalarRNumExpr k d)) (q1ScalarRDenWidth b k)
  have hs : 1 ≤ s := by dsimp only [s]; omega
  have hU : q1DyadicScalarWordWidth w b k d ≤ 32*s := sp_width w b k d
  have hT : q1ScalarTWidth w b d ≤ 32*s := ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)).trans hU
  have hS : q1ScalarSWidth w b d ≤ 32*s := (Nat.le_max_right _ _).trans hU
  have hR : q1ScalarRWidth w b k d ≤ 32*s := ((Nat.le_max_right _ _).trans (Nat.le_max_left _ _)).trans hU
  have ht : WT ≤ 32*s := by change WT+2 ≤ 32*s at hT; omega
  have htS : WS ≤ 32*s := by change WS+2 ≤ 32*s at hS; omega
  have htR : WR ≤ 32*s := by change WR+2 ≤ 32*s at hR; omega
  have hTN := sp_expr_nodes w (q1ScalarTNumExpr b d) s hs ((Nat.le_max_left _ _).trans ht)
  have hTD := sp_expr_nodes w (q1ScalarTDenExpr b) s hs ((Nat.le_max_right _ _).trans ht)
  have hSN := sp_expr_nodes w (q1ScalarSNumExpr b d) s hs ((Nat.le_max_left _ _).trans htS)
  have hSD := sp_expr_nodes w (q1ScalarSDenExpr b) s hs ((Nat.le_max_right _ _).trans htS)
  have hRN := sp_expr_nodes w (q1ScalarRNumExpr k d) s hs ((Nat.le_max_left _ _).trans htR)
  change (q1ScalarExprProgram w (q1ScalarTNumExpr b d)).nodes ≤ 64*11*(33*s)^2 at hTN
  change (q1ScalarExprProgram w (q1ScalarTDenExpr b)).nodes ≤ 64*6*(33*s)^2 at hTD
  change (q1ScalarExprProgram w (q1ScalarSNumExpr b d)).nodes ≤ 64*11*(33*s)^2 at hSN
  change (q1ScalarExprProgram w (q1ScalarSDenExpr b)).nodes ≤ 64*7*(33*s)^2 at hSD
  change (q1ScalarExprProgram w (q1ScalarRNumExpr k d)).nodes ≤ 64*6*(33*s)^2 at hRN
  have hDT := sp_div_nodes WT s ht
  have hDS := sp_div_nodes WS s htS
  have hDR := sp_div_nodes WR s htR
  have hL : L ≤ 3*s := by change max (2*w) (2*b+3) ≤ 3*s; apply max_le <;> dsimp only [s] <;> omega
  have hk : k ≤ s := by dsimp only [s]; omega
  have hLk : L+k+1 ≤ 4*s := by
    have hk1 : k+1 ≤ s := by dsimp only [s]; omega
    omega
  have hRoot := (boolean_root_resources L k).1
  have hrP := Nat.mul_le_mul_left (128*k) (Nat.pow_le_pow_left hLk 2)
  have hrK := Nat.mul_le_mul_right ((4*s)^2) (Nat.mul_le_mul_left 128 hk)
  have hRoot' : (booleanRootProgram L k).nodes ≤ 2+2048*s^3 := by nlinarith only [hRoot,hrP,hrK]
  have hMul := (boolean_word_mul_resources w).1
  have hw : w ≤ s := by dsimp only [s]; omega
  have hw2 := Nat.pow_le_pow_left hw 2
  have hMul' : (booleanWordMulProgram w).nodes ≤ 11*s^2+s+1 := by nlinarith only [hMul,hw,hw2]
  have h12 : s ≤ s^2 := by nlinarith only [Nat.mul_le_mul_left s hs]
  have h23 : s^2 ≤ s^3 := by nlinarith only [Nat.mul_le_mul_left (s^2) hs]
  have h13 : s ≤ s^3 := h12.trans h23
  have h03 : 1 ≤ s^3 := hs.trans h13
  unfold q1DyadicScalarWordProgram
  change (q1ScalarExprProgram w (q1ScalarTNumExpr b d)).nodes+(q1ScalarExprProgram w (q1ScalarTDenExpr b)).nodes+
      (0+(booleanWordSignedDivProgram WT).nodes)+
    ((q1ScalarExprProgram w (q1ScalarRNumExpr k d)).nodes+
      (2+(booleanWordMulProgram w).nodes+(7*L+1+3*L+1)+3*L+(booleanRootProgram L k).nodes+(5*(k+1)+1))+
      (0+(booleanWordSignedDivProgram WR).nodes))+
    ((q1ScalarExprProgram w (q1ScalarSNumExpr b d)).nodes+(q1ScalarExprProgram w (q1ScalarSDenExpr b)).nodes+
      (0+(booleanWordSignedDivProgram WS).nodes)) ≤ 4194304*s^3
  nlinarith only [hTN,hTD,hSN,hSD,hRN,hDT,hDS,hDR,hRoot',hMul',hL,hk,h23,h13,h03]

theorem q1_dyadic_scalar_word_resources (w b k d : ℕ) :
    let s := w+b+k+d+1
    let U := q1DyadicScalarWordWidth w b k d
    let C := 4194304*s^3
    let p := q1DyadicScalarWordProgram w b k d
    let gs := booleanDAGSteps p.graph p.output
    U ≤ 32*s ∧ p.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+3*(32*s+1) ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      w+1+p.nodes+3*(U+1) ≤ w+1+C+3*(32*s+1) := by
  let s := w+b+k+d+1
  let U := q1DyadicScalarWordWidth w b k d
  let C := 4194304*s^3
  let p := q1DyadicScalarWordProgram w b k d
  have hw := sp_width w b k d
  have hn := sp_nodes w b k d
  change U ≤ 32*s at hw
  change p.nodes ≤ C at hn
  have hg := boolean_dag_resources p.graph p.output
  refine ⟨hw,hn,hg.1,?_,hg.2.2.1,hg.2.2.2,?_⟩
  · change (booleanDAGSteps p.graph p.output).length ≤ 30*C+3*(32*s+1)
    have hl := hg.2.1
    change (booleanDAGSteps p.graph p.output).length ≤ 30*p.nodes+3*(U+1) at hl
    omega
  · change w+1+p.nodes+3*(U+1) ≤ w+1+C+3*(32*s+1)
    omega

theorem q1_dyadic_scalar_word_basis (w b k d : ℕ) (x : Reg (w+1))
    (y : Reg (3*(q1DyadicScalarWordWidth w b k d+1))) :
    let O := 3*(q1DyadicScalarWordWidth w b k d+1)
    let p := q1DyadicScalarWordProgram w b k d
    Run (1 : Matrix (Reg (w+1+p.nodes+O)) (Reg (w+1+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) p.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) p.nodes O x (fun j => y j ^^ q1DyadicScalarWordResult w b k d x j)) := by
  exact boolean_dag_basis (q1DyadicScalarWordProgram w b k d).graph (q1DyadicScalarWordProgram w b k d).output x y

theorem q1_dyadic_scalar_word_coherent (w b k d : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (w+1) × Reg (3*(q1DyadicScalarWordWidth w b k d+1)))) :
    let O := 3*(q1DyadicScalarWordWidth w b k d+1)
    let p := q1DyadicScalarWordProgram w b k d
    Run (1 : Matrix (Reg (w+1+p.nodes+O)) (Reg (w+1+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed (w+1) p.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (w+1) p.nodes O xy.1 (fun j => xy.2 j ^^ q1DyadicScalarWordResult w b k d xy.1 j))
 := by
  exact boolean_dag_coherent (q1DyadicScalarWordProgram w b k d).graph (q1DyadicScalarWordProgram w b k d).output ψ

end QuantumAlgorithmResearch.RitzQuantumAccess
