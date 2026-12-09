import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SchurInverseWordData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpression
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurMatrix
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurAdjugate
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurInverse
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

/-! Actual finite Schur inverse words from six original signed words. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1SchurInverseWordProgram q1SchurInverseWordWidth
  q1SchurInverseExpr q1SchurMatrixExpr q1AdjugateExpr q1DeterminantExpr q1SchurDenominatorExpr
  q1IntegerSchurMatrixScan q1IntegerAdjugateScan q1IntegerSchurInverseScan

private theorem wi_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem wi_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _


private theorem wi_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]


private theorem wi_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih

private theorem wi_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)

private theorem wi_prefix_zero (w q d : ℕ) (x : Reg (6*(w+1))) :
    (t : ℕ) → (ht : t ≤ 9) →
      booleanDAGValue (q1SchurInverseWordsPrefix w q d t ht).graph x
        (q1SchurInverseWordsPrefix w q d t ht).zero=false
  | 0, _ => by
    change booleanDAGValue ((.nil : BooleanDAG (6*(w+1)) 0).snoc (.constant false)) x (Fin.last (6*(w+1)))=false
    exact wi_snoc_last _ _ _
  | t+1, ht => by
    dsimp only [q1SchurInverseWordsPrefix]
    exact (wi_append_old _ _ _ x _).trans (wi_prefix_zero w q d x t (by omega))

theorem q1_schur_inverse_word_zero (w q d : ℕ) (x : Reg (6*(w+1))) :
    let p := q1SchurInverseWordProgram w q d
    booleanDAGValue p.graph x p.zero=false := by
  unfold q1SchurInverseWordProgram
  exact wi_prefix_zero w q d x 9 (Nat.le_refl 9)

theorem q1_schur_inverse_word_basis (w q d : ℕ) (x : Reg (6*(w+1)))
    (y : Reg (9*(q1SchurInverseWordWidth w q d+1))) :
    let M := 6*(w+1)
    let O := 9*(q1SchurInverseWordWidth w q d+1)
    let p := q1SchurInverseWordProgram w q d
    Run (1 : Matrix (Reg (M+p.nodes+O)) (Reg (M+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O x (fun j => y j ^^ q1SchurInverseWordResult w q d x j)) :=
  boolean_dag_basis _ _ _ _

theorem q1_schur_inverse_word_coherent (w q d : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (6*(w+1)) × Reg (9*(q1SchurInverseWordWidth w q d+1)))) :
    let M := 6*(w+1)
    let O := 9*(q1SchurInverseWordWidth w q d+1)
    let p := q1SchurInverseWordProgram w q d
    Run (1 : Matrix (Reg (M+p.nodes+O)) (Reg (M+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed M p.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O xy.1
        (fun j => xy.2 j ^^ q1SchurInverseWordResult w q d xy.1 j)) :=
  boolean_dag_coherent _ _ _

private theorem wi_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  boolean_dag_splice_value _ _ _ _ _
private theorem wi_new_word {w K : ℕ} (g : BooleanDAG (6*(w+1)) K) (e : BooleanSignedExpr 6)
    (x : Reg (6*(w+1))) :
    let u := booleanDAGAppendWord g (fun j => ⟨j.val,by have := j.isLt; omega⟩) (booleanSignedExprProgram w e)
    (fun j => booleanDAGValue u.graph x (u.output j))=booleanSignedExprResult w e x := by
  have hi : (fun j => booleanDAGValue g x (⟨j.val,by have := j.isLt; omega⟩ : Fin (6*(w+1)+K)))=x :=
    funext (fun j => wi_input g x j)
  funext j
  rw [wi_append_value,hi]
  rfl
private theorem wi_new_zero {w K : ℕ} (g : BooleanDAG (6*(w+1)) K) (e : BooleanSignedExpr 6)
    (x : Reg (6*(w+1))) :
    let u := booleanDAGAppendWord g (fun j => ⟨j.val,by have := j.isLt; omega⟩) (booleanSignedExprProgram w e)
    booleanDAGValue u.graph x u.zero=false := by
  have hi : (fun j => booleanDAGValue g x (⟨j.val,by have := j.isLt; omega⟩ : Fin (6*(w+1)+K)))=x :=
    funext (fun j => wi_input g x j)
  dsimp only
  rw [wi_append_zero,hi]
  exact boolean_signed_expr_zero w e x
private theorem wi_pad_map {α : Type*} (w v : ℕ) (hw : w ≤ v) (z : α)
    (a : Fin (w+1) → α) (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordPadTo w v hw z a j)) =
      booleanSignedWordPadTo w v hw false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz
private theorem wi_expr_width_le (w q d : ℕ) (s : Fin 9) :
    booleanSignedExprWidth w (q1SchurInverseExpr q d s) ≤ q1SchurInverseWordWidth w q d := by
  unfold q1SchurInverseWordWidth
  exact Finset.le_sup (f := fun k : Fin 9 => booleanSignedExprWidth w (q1SchurInverseExpr q d k)) (Finset.mem_univ s)
private theorem wi_prefix_word (w q d : ℕ) (x : Reg (6*(w+1))) :
    (t : ℕ) → (ht : t ≤ 9) → (s : Fin 9) → (hs : s.val < t) →
    (j : Fin (q1SchurInverseWordWidth w q d+1)) →
      booleanDAGValue (q1SchurInverseWordsPrefix w q d t ht).graph x
        ((q1SchurInverseWordsPrefix w q d t ht).output
          ⟨s.val*(q1SchurInverseWordWidth w q d+1)+j.val,by
            have := j.isLt
            have hm := Nat.mul_le_mul_right (q1SchurInverseWordWidth w q d+1) (Nat.succ_le_of_lt hs)
            nlinarith⟩) =
      booleanSignedWordPadTo (booleanSignedExprWidth w (q1SchurInverseExpr q d s))
        (q1SchurInverseWordWidth w q d) (wi_expr_width_le w q d s) false
        (booleanSignedExprResult w (q1SchurInverseExpr q d s) x) j
  | 0, _, s, hs, _ => by omega
  | t+1, ht, s, hs, j => by
    let U := q1SchurInverseWordWidth w q d
    by_cases hs' : s.val < t
    · have hidx : s.val*(U+1)+j.val < t*(U+1) := by
        have hj : j.val < U+1 := j.isLt
        have hm := Nat.mul_le_mul_right (U+1) (Nat.succ_le_of_lt hs')
        nlinarith
      dsimp only [q1SchurInverseWordsPrefix]
      rw [dif_pos hidx]
      exact (wi_append_old _ _ _ x _).trans (wi_prefix_word w q d x t (by omega) s hs' j)
    · have he : s=(⟨t,Nat.lt_of_succ_le ht⟩ : Fin 9) := by
        apply Fin.ext
        change s.val=t
        omega
      subst s
      have hidx : ¬t*(U+1)+j.val < t*(U+1) := by omega
      dsimp only [q1SchurInverseWordsPrefix]
      rw [dif_neg hidx]
      simp only [Nat.add_sub_cancel_left]
      let p := q1SchurInverseWordsPrefix w q d t (by omega)
      let e := q1SchurInverseExpr q d ⟨t,by omega⟩
      let u := booleanDAGAppendWord p.graph (fun j => ⟨j.val,by have := j.isLt; omega⟩) (booleanSignedExprProgram w e)
      change booleanDAGValue u.graph x (booleanSignedWordPadTo (booleanSignedExprWidth w e) U (wi_expr_width_le w q d ⟨t,by omega⟩) u.zero u.output j) = _
      have hm := wi_pad_map (booleanSignedExprWidth w e) U (wi_expr_width_le w q d ⟨t,by omega⟩)
        u.zero u.output (booleanDAGValue u.graph x) (wi_new_zero p.graph e x)
      exact congrFun (hm.trans (congrArg
        (booleanSignedWordPadTo (booleanSignedExprWidth w e) U (wi_expr_width_le w q d ⟨t,by omega⟩) false)
        (wi_new_word p.graph e x))) j

private def wi_eval_matrix {r : ℕ} (z : Fin r → ℤ) (M : Matrix (Fin 3) (Fin 3) (BooleanSignedExpr r)) :
    Matrix (Fin 3) (Fin 3) ℤ := fun i j => booleanSignedExprEval z (M i j)
private theorem wi_adj_eval {r : ℕ} (z : Fin r → ℤ) (M : Matrix (Fin 3) (Fin 3) (BooleanSignedExpr r)) (i j : Fin 3) :
    booleanSignedExprEval z (q1AdjugateExpr M i j) = (q1IntegerAdjugateScan (wi_eval_matrix z M)).adjugate i j := by
  have h := (q1_integer_adjugate_value (wi_eval_matrix z M)).2.2.1
  rw [h]
  unfold q1AdjugateExpr
  fin_cases i <;> fin_cases j <;> simp [booleanSignedExprEval,wi_eval_matrix,sub_eq_add_neg]
private theorem wi_det_eval {r : ℕ} (z : Fin r → ℤ) (M : Matrix (Fin 3) (Fin 3) (BooleanSignedExpr r)) :
    booleanSignedExprEval z (q1DeterminantExpr M) = (q1IntegerAdjugateScan (wi_eval_matrix z M)).determinant := by
  have h := (q1_integer_adjugate_value (wi_eval_matrix z M)).1
  rw [h]
  unfold q1DeterminantExpr q1AdjugateExpr
  simp [booleanSignedExprEval,wi_eval_matrix,sub_eq_add_neg]
private theorem wi_den_eval (q : ℕ) (z : Fin 6 → ℤ) :
    booleanSignedExprEval z (q1SchurDenominatorExpr q) =
      (q1IntegerSchurMatrixScan (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) q).denominator := by
  have h := (q1_integer_schur_matrix_value (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) q).1
  rw [h]
  unfold q1SchurDenominatorExpr
  simp only [booleanSignedExprEval]
  rw [Nat.mul_comm 3 q,pow_mul]
private theorem wi_matrix_eval (q : ℕ) (z : Fin 6 → ℤ) :
    wi_eval_matrix z (q1SchurMatrixExpr q) =
      (q1IntegerSchurMatrixScan (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) q).entries := by
  have h := (q1_integer_schur_matrix_value (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) q).2
  have hp : (2:ℤ)^(2*q)=((2:ℤ)^q)^2 := by rw [Nat.mul_comm 2 q,pow_mul]
  rw [h]
  unfold q1SchurMatrixExpr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wi_eval_matrix,booleanSignedExprEval] <;> (try rw [hp]) <;> ring
private theorem wi_inverse_eval (q d : ℕ) (z : Fin 6 → ℤ) (s : Fin 9) :
    let R := q1IntegerSchurMatrixScan (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) q
    let i : Fin 3 := ⟨s.val/3,by have := s.isLt; omega⟩
    let j : Fin 3 := ⟨s.val%3,Nat.mod_lt _ (by omega)⟩
    booleanSignedExprEval z (q1SchurInverseExpr q d s) =
      (q1IntegerSchurInverseScan R.denominator R.entries d).entries i j := by
  dsimp only
  let R := q1IntegerSchurMatrixScan (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) q
  let i : Fin 3 := ⟨s.val/3,by have := s.isLt; omega⟩
  let j : Fin 3 := ⟨s.val%3,Nat.mod_lt _ (by omega)⟩
  unfold q1SchurInverseExpr
  simp only [booleanSignedExprEval]
  rw [wi_den_eval,wi_adj_eval,wi_det_eval,wi_matrix_eval]
  have h := (q1_integer_schur_inverse_value R.denominator R.entries d).2 i j
  rw [h]
  unfold booleanSignedRatio
  by_cases hn : (q1IntegerAdjugateScan R.entries).determinant<0
  · rw [if_pos hn,if_neg (not_le_of_gt hn)]
    congr 1
    ring
  · rw [if_neg hn,if_pos (le_of_not_gt hn)]

private def wiDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))
private theorem wi_pad_value (w v : ℕ) (hw : w ≤ v) (a : Reg (w+1)) :
    wiDecode v (booleanSignedWordPadTo w v hw false a)=wiDecode w a := by
  rcases Nat.exists_eq_add_of_le hw with ⟨e,rfl⟩
  have he : booleanSignedWordPadTo w (w+e) (by omega) false a=booleanSignedWordPad w e false a := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value w e a
private theorem wi_word_eval (w q d : ℕ) (x : Reg (6*(w+1))) (i j : Fin 3) :
    q1SchurInverseWordValue w q d x i j =
      booleanSignedExprEval (booleanSignedExprInputValue w x) (q1SchurInverseExpr q d (q1SchurInverseEntrySlot i j)) := by
  let U := q1SchurInverseWordWidth w q d
  let s := q1SchurInverseEntrySlot i j
  have he : (fun k : Fin (U+1) => q1SchurInverseWordResult w q d x
      ⟨s.val*(U+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩) =
      booleanSignedWordPadTo (booleanSignedExprWidth w (q1SchurInverseExpr q d s)) U (wi_expr_width_le w q d s) false
        (booleanSignedExprResult w (q1SchurInverseExpr q d s) x) := by
    funext k
    unfold q1SchurInverseWordResult q1SchurInverseWordProgram
    exact wi_prefix_word w q d x 9 (Nat.le_refl 9) s s.isLt k
  change wiDecode U (fun k => q1SchurInverseWordResult w q d x
    ⟨s.val*(U+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩)=_
  rw [he,wi_pad_value]
  exact boolean_signed_expr_value w (q1SchurInverseExpr q d s) x

theorem q1_schur_inverse_word_value (w q d : ℕ) (x : Reg (6*(w+1))) :
    let z := booleanSignedExprInputValue w x
    let R := q1IntegerSchurMatrixScan (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) q
    ∀ i j, q1SchurInverseWordValue w q d x i j =
      (q1IntegerSchurInverseScan R.denominator R.entries d).entries i j := by
  dsimp only
  intro i j
  rw [wi_word_eval]
  have he := wi_inverse_eval q d (booleanSignedExprInputValue w x) (q1SchurInverseEntrySlot i j)
  have hd : (3*i.val+j.val)/3=i.val := by
    rw [Nat.mul_add_div (by decide),Nat.div_eq_of_lt j.isLt,add_zero]
  have hm : (3*i.val+j.val)%3=j.val := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  simpa only [q1SchurInverseEntrySlot,hd,hm] using he

private theorem wi_add_width {r : ℕ} (w : ℕ) (a b : BooleanSignedExpr r) (R : ℕ)
    (ha : booleanSignedExprWidth w a ≤ R) (hb : booleanSignedExprWidth w b ≤ R) :
    booleanSignedExprWidth w (.add a b) ≤ R+1 := Nat.add_le_add_right (max_le ha hb) 1
private theorem wi_mul_width {r : ℕ} (w : ℕ) (a b : BooleanSignedExpr r) (R : ℕ)
    (ha : booleanSignedExprWidth w a ≤ R) (hb : booleanSignedExprWidth w b ≤ R) :
    booleanSignedExprWidth w (.mul a b) ≤ 2*R := Nat.mul_le_mul_left 2 (max_le ha hb)
private theorem wi_matrix_width (w q : ℕ) (i j : Fin 3) :
    booleanSignedExprWidth w (q1SchurMatrixExpr q i j) ≤ 8*w+4*q+3 := by
  unfold q1SchurMatrixExpr
  fin_cases i <;> fin_cases j <;> simp [booleanSignedExprWidth] <;> omega
private theorem wi_adj_width {r : ℕ} (w : ℕ) (M : Matrix (Fin 3) (Fin 3) (BooleanSignedExpr r))
    (R : ℕ) (hM : ∀ i j, booleanSignedExprWidth w (M i j) ≤ R) (i j : Fin 3) :
    booleanSignedExprWidth w (q1AdjugateExpr M i j) ≤ 2*R+1 := by
  unfold q1AdjugateExpr
  fin_cases i <;> fin_cases j
  all_goals
    apply wi_add_width
    · apply wi_mul_width <;> apply hM
    · apply wi_mul_width <;> apply hM
private theorem wi_det_width {r : ℕ} (w : ℕ) (M : Matrix (Fin 3) (Fin 3) (BooleanSignedExpr r))
    (R : ℕ) (hM : ∀ i j, booleanSignedExprWidth w (M i j) ≤ R) :
    booleanSignedExprWidth w (q1DeterminantExpr M) ≤ 4*R+4 := by
  have ht (k : Fin 3) : booleanSignedExprWidth w (.mul (M 0 k) (q1AdjugateExpr M k 0)) ≤ 4*R+2 := by
    have hm : booleanSignedExprWidth w (M 0 k) ≤ 2*R+1 := (hM 0 k).trans (by omega)
    have ha := wi_adj_width w M R hM k 0
    have h := wi_mul_width w (M 0 k) (q1AdjugateExpr M k 0) (2*R+1) hm ha
    omega
  have h01 := wi_add_width w (.mul (M 0 0) (q1AdjugateExpr M 0 0))
    (.mul (M 0 1) (q1AdjugateExpr M 1 0)) (4*R+2) (ht 0) (ht 1)
  have h2 : booleanSignedExprWidth w (.mul (M 0 2) (q1AdjugateExpr M 2 0)) ≤ 4*R+3 := (ht 2).trans (by omega)
  unfold q1DeterminantExpr
  exact wi_add_width w _ _ (4*R+3) h01 h2
private theorem wi_den_width (w q : ℕ) :
    booleanSignedExprWidth w (q1SchurDenominatorExpr q)=w+1+3*q := by
  unfold q1SchurDenominatorExpr
  simp [booleanSignedExprWidth]
private theorem wi_inverse_width (w q d : ℕ) (s : Fin 9) :
    booleanSignedExprWidth w (q1SchurInverseExpr q d s) ≤ 32*(w+q+d+1) := by
  let R := 8*w+4*q+3
  let T := 16*(w+q+d)+15
  let M := q1SchurMatrixExpr q
  let i : Fin 3 := ⟨s.val/3,by have := s.isLt; omega⟩
  let j : Fin 3 := ⟨s.val%3,Nat.mod_lt _ (by omega)⟩
  have hM : ∀ i j, booleanSignedExprWidth w (M i j) ≤ R := wi_matrix_width w q
  have ha := wi_adj_width w M R hM i j
  have hd := wi_det_width w M R hM
  have hh : booleanSignedExprWidth w (.shift (q1SchurDenominatorExpr q) d) ≤ T := by
    simp only [booleanSignedExprWidth,wi_den_width]
    dsimp only [T]
    omega
  have ha' : booleanSignedExprWidth w (q1AdjugateExpr M i j) ≤ T := by
    dsimp only [R,T] at ha ⊢
    omega
  have hn := wi_mul_width w (.shift (q1SchurDenominatorExpr q) d) (q1AdjugateExpr M i j) T hh ha'
  have hd' : booleanSignedExprWidth w (q1DeterminantExpr M) ≤ 2*T := by
    dsimp only [R,T] at hd ⊢
    omega
  have hm := max_le hn hd'
  unfold q1SchurInverseExpr
  change max (booleanSignedExprWidth w (.mul (.shift (q1SchurDenominatorExpr q) d) (q1AdjugateExpr M i j)))
    (booleanSignedExprWidth w (q1DeterminantExpr M))+2 ≤ _
  dsimp only [T] at hm
  omega
private theorem wi_width (w q d : ℕ) : q1SchurInverseWordWidth w q d ≤ 32*(w+q+d+1) := by
  unfold q1SchurInverseWordWidth
  exact Finset.sup_le (fun s _ => wi_inverse_width w q d s)

private theorem wi_matrix_size (q : ℕ) (i j : Fin 3) :
    booleanSignedExprSize (q1SchurMatrixExpr q i j) = (!![16,8,8;8,16,8;8,8,24] : Matrix (Fin 3) (Fin 3) ℕ) i j := by
  unfold q1SchurMatrixExpr
  fin_cases i <;> fin_cases j <;> rfl
private theorem wi_adj_size (q : ℕ) (i j : Fin 3) :
    booleanSignedExprSize (q1AdjugateExpr (q1SchurMatrixExpr q) i j) =
      (!![60,52,44;52,60,44;44,44,52] : Matrix (Fin 3) (Fin 3) ℕ) i j := by
  unfold q1AdjugateExpr
  fin_cases i <;> fin_cases j <;> simp [booleanSignedExprSize,wi_matrix_size]
private theorem wi_den_size (q : ℕ) : booleanSignedExprSize (q1SchurDenominatorExpr q)=4 := by
  unfold q1SchurDenominatorExpr
  rfl
private theorem wi_det_size (q : ℕ) : booleanSignedExprSize (q1DeterminantExpr (q1SchurMatrixExpr q))=193 := by
  unfold q1DeterminantExpr
  simp [booleanSignedExprSize,wi_matrix_size,wi_adj_size]
private theorem wi_inverse_size (q d : ℕ) (s : Fin 9) :
    booleanSignedExprSize (q1SchurInverseExpr q d s) = (![260,252,244,252,260,244,244,244,252] : Fin 9 → ℕ) s := by
  unfold q1SchurInverseExpr
  fin_cases s <;> simp [booleanSignedExprSize,wi_den_size,wi_adj_size,wi_det_size]
private theorem wi_expr_size (q d : ℕ) : q1SchurInverseExprSize q d=2252 := by
  simp [q1SchurInverseExprSize,wi_inverse_size,Fin.sum_univ_succ]

private def wi_size_prefix (q d : ℕ) : (t : ℕ) → t ≤ 9 → ℕ
  | 0, _ => 0
  | t+1, ht => wi_size_prefix q d t (by omega)+booleanSignedExprSize (q1SchurInverseExpr q d ⟨t,by omega⟩)

private theorem wi_size_nine (q d : ℕ) : wi_size_prefix q d 9 (Nat.le_refl 9)=2252 := by
  simp [wi_size_prefix,wi_inverse_size]

private theorem wi_prefix_nodes (w q d : ℕ) : (t : ℕ) → (ht : t ≤ 9) →
    (q1SchurInverseWordsPrefix w q d t ht).nodes ≤
      1+64*wi_size_prefix q d t ht*(q1SchurInverseWordWidth w q d+1)^2
  | 0, _ => by change 1 ≤ 1+64*0*_; simp
  | t+1, ht => by
    let p := q1SchurInverseWordsPrefix w q d t (by omega)
    let s : Fin 9 := ⟨t,by omega⟩
    let e := q1SchurInverseExpr q d s
    let U := q1SchurInverseWordWidth w q d
    have ih := wi_prefix_nodes w q d t (by omega)
    have hn := (boolean_signed_expr_resources w e).1
    have hb := (boolean_signed_expr_resources w e).2.1
    have hm := Nat.mul_le_mul_left (64*booleanSignedExprSize e)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (wi_expr_width_le w q d s) 1) 2)
    have he := hn.trans (hb.trans hm)
    change p.nodes+(booleanSignedExprProgram w e).nodes ≤
      1+64*(wi_size_prefix q d t (by omega)+booleanSignedExprSize e)*(U+1)^2
    change p.nodes ≤ 1+64*wi_size_prefix q d t (by omega)*(U+1)^2 at ih
    change (booleanSignedExprProgram w e).nodes ≤ 64*booleanSignedExprSize e*(U+1)^2 at he
    nlinarith
private theorem wi_nodes (w q d : ℕ) :
    (q1SchurInverseWordProgram w q d).nodes ≤ 144128*(q1SchurInverseWordWidth w q d+1)^2+1 := by
  have h := wi_prefix_nodes w q d 9 (Nat.le_refl 9)
  rw [wi_size_nine] at h
  unfold q1SchurInverseWordProgram
  nlinarith

theorem q1_schur_inverse_word_resources (w q d : ℕ) :
    let U := q1SchurInverseWordWidth w q d
    let C := 144128*(32*(w+q+d+1)+1)^2+1
    let p := q1SchurInverseWordProgram w q d
    let gs := booleanDAGSteps p.graph p.output
    U ≤ 32*(w+q+d+1) ∧ q1SchurInverseExprSize q d=2252 ∧
      p.nodes ≤ 144128*(U+1)^2+1 ∧ reflectionLegal gs ∧
      gs.length ≤ 30*C+9*(32*(w+q+d+1)+1) ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧
      6*(w+1)+p.nodes+9*(U+1) ≤ 6*(w+1)+C+9*(32*(w+q+d+1)+1) := by
  have hu := wi_width w q d
  have hn := wi_nodes w q d
  have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 144128
    (Nat.pow_le_pow_left (Nat.add_le_add_right hu 1) 2)) 1
  have hc := hn.trans hm
  have h := boolean_dag_resources (q1SchurInverseWordProgram w q d).graph (q1SchurInverseWordProgram w q d).output
  exact ⟨hu,wi_expr_size q d,hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,by omega⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
