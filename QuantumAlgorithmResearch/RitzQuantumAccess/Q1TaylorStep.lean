import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TaylorStepData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpression
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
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

/-! Exact raw-word semantics and paid circuit resources for a Taylor step. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] q1TaylorStepProgram q1TaylorStepCoreProgram

private theorem ts_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem ts_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _


private theorem ts_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]


private theorem ts_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih

private theorem ts_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)

private theorem ts_append_zero {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x (booleanDAGAppendWord g r h).zero =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) h.zero :=
  boolean_dag_splice_value _ _ _ _ _
private theorem ts_new_word {E K : ℕ} (g : BooleanDAG (8*(E+1)) K) (e : BooleanSignedExpr 8)
    (x : Reg (8*(E+1))) :
    let u := booleanDAGAppendWord g (fun j => ⟨j.val,by have := j.isLt; omega⟩) (booleanSignedExprProgram E e)
    (fun j => booleanDAGValue u.graph x (u.output j))=booleanSignedExprResult E e x := by
  have hi : (fun j => booleanDAGValue g x (⟨j.val,by have := j.isLt; omega⟩ : Fin (8*(E+1)+K)))=x :=
    funext (fun j => ts_input g x j)
  funext j
  rw [ts_append_value,hi]
  rfl
private theorem ts_new_zero {E K : ℕ} (g : BooleanDAG (8*(E+1)) K) (e : BooleanSignedExpr 8)
    (x : Reg (8*(E+1))) :
    let u := booleanDAGAppendWord g (fun j => ⟨j.val,by have := j.isLt; omega⟩) (booleanSignedExprProgram E e)
    booleanDAGValue u.graph x u.zero=false := by
  have hi : (fun j => booleanDAGValue g x (⟨j.val,by have := j.isLt; omega⟩ : Fin (8*(E+1)+K)))=x :=
    funext (fun j => ts_input g x j)
  dsimp only
  rw [ts_append_zero,hi]
  exact boolean_signed_expr_zero E e x
private theorem ts_pad_map {α : Type*} (E v : ℕ) (hw : E ≤ v) (z : α)
    (a : Fin (E+1) → α) (f : α → Bool) (hz : f z=false) :
    (fun j => f (booleanSignedWordPadTo E v hw z a j)) =
      booleanSignedWordPadTo E v hw false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz
private theorem ts_expr_width (E : ℕ) (s : Fin 5) :
    booleanSignedExprWidth E (q1TaylorStepExpr s) ≤ 2*E+2 := by
  fin_cases s <;> simp [q1TaylorStepExpr,booleanSignedExprWidth] <;> omega
private theorem ts_prefix_word (E : ℕ) (x : Reg (8*(E+1))) :
    (t : ℕ) → (ht : t ≤ 5) → (s : Fin 5) → (hs : s.val < t) →
    (j : Fin ((2*E+2)+1)) →
      booleanDAGValue (q1TaylorStepCorePrefix E t ht).graph x
        ((q1TaylorStepCorePrefix E t ht).output
          ⟨s.val*((2*E+2)+1)+j.val,by
            have := j.isLt
            have hm := Nat.mul_le_mul_right ((2*E+2)+1) (Nat.succ_le_of_lt hs)
            nlinarith⟩) =
      booleanSignedWordPadTo (booleanSignedExprWidth E (q1TaylorStepExpr s))
        ((2*E+2)) (ts_expr_width E s) false
        (booleanSignedExprResult E (q1TaylorStepExpr s) x) j
  | 0, _, s, hs, _ => by omega
  | t+1, ht, s, hs, j => by
    let U := (2*E+2)
    by_cases hs' : s.val < t
    · have hidx : s.val*(U+1)+j.val < t*(U+1) := by
        have hj : j.val < U+1 := j.isLt
        have hm := Nat.mul_le_mul_right (U+1) (Nat.succ_le_of_lt hs')
        nlinarith
      dsimp only [q1TaylorStepCorePrefix]
      rw [dif_pos hidx]
      exact (ts_append_old _ _ _ x _).trans (ts_prefix_word E x t (by omega) s hs' j)
    · have he : s=(⟨t,Nat.lt_of_succ_le ht⟩ : Fin 5) := by
        apply Fin.ext
        change s.val=t
        omega
      subst s
      have hidx : ¬t*(U+1)+j.val < t*(U+1) := by omega
      dsimp only [q1TaylorStepCorePrefix]
      rw [dif_neg hidx]
      simp only [Nat.add_sub_cancel_left]
      let p := q1TaylorStepCorePrefix E t (by omega)
      let e := q1TaylorStepExpr ⟨t,by omega⟩
      let u := booleanDAGAppendWord p.graph (fun j => ⟨j.val,by have := j.isLt; omega⟩) (booleanSignedExprProgram E e)
      change booleanDAGValue u.graph x (booleanSignedWordPadTo (booleanSignedExprWidth E e) U (ts_expr_width E ⟨t,by omega⟩) u.zero u.output j) = _
      have hm := ts_pad_map (booleanSignedExprWidth E e) U (ts_expr_width E ⟨t,by omega⟩)
        u.zero u.output (booleanDAGValue u.graph x) (ts_new_zero p.graph e x)
      exact congrFun (hm.trans (congrArg
        (booleanSignedWordPadTo (booleanSignedExprWidth E e) U (ts_expr_width E ⟨t,by omega⟩) false)
        (ts_new_word p.graph e x))) j

private def tsDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))
private theorem ts_pad_value (w v : ℕ) (hw : w ≤ v) (a : Reg (w+1)) :
    tsDecode v (booleanSignedWordPadTo w v hw false a)=tsDecode w a := by
  rcases Nat.exists_eq_add_of_le hw with ⟨e,rfl⟩
  have he : booleanSignedWordPadTo w (w+e) (by omega) false a=booleanSignedWordPad w e false a := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value w e a
private def tsCoreWord (E : ℕ) (x : Reg (8*(E+1))) (s : Fin 5) : Reg (2*E+3) :=
  let P := q1TaylorStepCoreProgram E
  fun j => booleanDAGValue P.graph x (P.output ⟨s.val*(2*E+3)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩)
private theorem ts_core_value (E : ℕ) (x : Reg (8*(E+1))) (s : Fin 5) :
    tsDecode (2*E+2) (tsCoreWord E x s)=booleanSignedExprEval (booleanSignedExprInputValue E x) (q1TaylorStepExpr s) := by
  have he : tsCoreWord E x s=booleanSignedWordPadTo (booleanSignedExprWidth E (q1TaylorStepExpr s))
      (2*E+2) (ts_expr_width E s) false (booleanSignedExprResult E (q1TaylorStepExpr s) x) := by
    funext j
    unfold tsCoreWord q1TaylorStepCoreProgram
    exact ts_prefix_word E x 5 (by omega) s s.isLt j
  rw [he,ts_pad_value]
  exact boolean_signed_expr_value E (q1TaylorStepExpr s) x

private theorem ts_start_zero (w : ℕ) (x : Reg (7*(w+1))) :
    booleanDAGValue (q1TaylorStepStart w).graph x (⟨7*(w+1),by change 7*(w+1)<7*(w+1)+2; omega⟩)=false := by
  change booleanDAGValue (((.nil : BooleanDAG (7*(w+1)) 0).snoc (.constant false)).snoc (.constant true)) x
    (Fin.castSucc (Fin.last (7*(w+1))))=false
  exact (ts_snoc_old _ _ _ _).trans (ts_snoc_last _ _ _)
private theorem ts_start_one (w : ℕ) (x : Reg (7*(w+1))) :
    booleanDAGValue (q1TaylorStepStart w).graph x (⟨7*(w+1)+1,by change 7*(w+1)+1<7*(w+1)+2; omega⟩)=true := by
  change booleanDAGValue (((.nil : BooleanDAG (7*(w+1)) 0).snoc (.constant false)).snoc (.constant true)) x
    (Fin.last (7*(w+1)+1))=true
  exact ts_snoc_last _ _ _
private theorem ts_slot_div (E s : ℕ) (k : Fin (E+1)) : (s*(E+1)+k.val)/(E+1)=s := by
  rw [Nat.mul_comm s,Nat.mul_add_div (by omega),Nat.div_eq_of_lt k.isLt,add_zero]
private theorem ts_slot_mod (E s : ℕ) (k : Fin (E+1)) : (s*(E+1)+k.val)%(E+1)=k.val := by
  rw [Nat.mul_comm s,Nat.mul_add_mod,Nat.mod_eq_of_lt k.isLt]
private def tsSourceImage (w D j : ℕ) (x : Reg (7*(w+1))) : Reg (8*(q1TaylorStepOperandWidth w D j+1)) :=
  fun k => booleanDAGValue (q1TaylorStepStart w).graph x (q1TaylorStepSource w D j k)
private def tsRawWord (w : ℕ) (x : Reg (7*(w+1))) (s : Fin 7) : Reg (w+1) :=
  fun k => x ⟨s.val*(w+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩
private theorem ts_source_raw (w D j : ℕ) (x : Reg (7*(w+1))) (s : Fin 7) :
    (fun k : Fin (q1TaylorStepOperandWidth w D j+1) => tsSourceImage w D j x
      ⟨s.val*(q1TaylorStepOperandWidth w D j+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩) =
    booleanSignedWordPadTo w (q1TaylorStepOperandWidth w D j) (by dsimp [q1TaylorStepOperandWidth]; omega)
      false (tsRawWord w x s) := by
  let E := q1TaylorStepOperandWidth w D j
  let z : Fin (7*(w+1)+2) := ⟨7*(w+1),by omega⟩
  let A : Fin (w+1) → Fin (7*(w+1)+2) := fun k => ⟨s.val*(w+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩
  have hz := ts_start_zero w x
  have ha : (fun k => booleanDAGValue (q1TaylorStepStart w).graph x (A k))=tsRawWord w x s := by
    funext k
    exact ts_input (q1TaylorStepStart w).graph x ⟨s.val*(w+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩
  have h := (ts_pad_map w E (by dsimp [E,q1TaylorStepOperandWidth]; omega) z A
    (booleanDAGValue (q1TaylorStepStart w).graph x) hz).trans
    (congrArg (booleanSignedWordPadTo w E (by dsimp [E,q1TaylorStepOperandWidth]; omega) false) ha)
  funext k
  dsimp only [tsSourceImage,q1TaylorStepSource]
  simp only [ts_slot_div,ts_slot_mod,dif_pos s.isLt]
  exact congrFun h k
private theorem ts_source_scale (w D j : ℕ) (x : Reg (7*(w+1))) :
    (fun k : Fin (q1TaylorStepOperandWidth w D j+1) => tsSourceImage w D j x
      ⟨7*(q1TaylorStepOperandWidth w D j+1)+k.val,by have := k.isLt; omega⟩) =
    Fin.snoc (booleanWordEncode (q1TaylorStepOperandWidth w D j) (q1TaylorStepScale D j)) false := by
  let E := q1TaylorStepOperandWidth w D j
  funext k
  dsimp only [tsSourceImage,q1TaylorStepSource]
  simp only [ts_slot_div,ts_slot_mod,dif_neg (by omega : ¬7<7)]
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp only [Fin.val_last,lt_self_iff_false,Fin.snoc_last]
    exact ts_start_zero w x
  · simp only [Fin.val_castSucc,dif_pos l.isLt,Fin.snoc_castSucc]
    change booleanDAGValue (q1TaylorStepStart w).graph x
      (if booleanWordEncode E (q1TaylorStepScale D j) l then (⟨7*(w+1)+1,by change 7*(w+1)+1<7*(w+1)+2; omega⟩)
       else ⟨7*(w+1),by change 7*(w+1)<7*(w+1)+2; omega⟩) = booleanWordEncode E (q1TaylorStepScale D j) l
    cases hb : booleanWordEncode E (q1TaylorStepScale D j) l
    · simp only [Bool.false_eq_true,ite_false]
      exact ts_start_zero w x
    · simp only [ite_true]
      exact ts_start_one w x
private theorem ts_source_decode (w D j : ℕ) (x : Reg (7*(w+1))) (s : Fin 8) :
    booleanSignedExprInputValue (q1TaylorStepOperandWidth w D j) (tsSourceImage w D j x) s=
      if hs : s.val<7 then q1TaylorStepInputValue w x ⟨s.val,hs⟩ else (q1TaylorStepScale D j:ℤ) := by
  let E := q1TaylorStepOperandWidth w D j
  by_cases hs : s.val<7
  · rw [dif_pos hs]
    change tsDecode E (fun k => tsSourceImage w D j x ⟨s.val*(E+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩)=_
    rw [ts_source_raw w D j x ⟨s.val,hs⟩,ts_pad_value]
    rfl
  · rw [dif_neg hs]
    have he : s=7 := by apply Fin.ext; have := s.isLt; change s.val=7; omega
    subst s
    change tsDecode E (fun k => tsSourceImage w D j x ⟨7*(E+1)+k.val,by have := k.isLt; omega⟩)=_
    rw [ts_source_scale]
    simp only [tsDecode,E,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue,Bool.false_eq_true,ite_false]
    rw [boolean_word_encode_exact E _ (by dsimp [E,q1TaylorStepOperandWidth]; omega)]
theorem q1_taylor_step_value (w D j : ℕ) (x : Reg (7*(w+1))) (s : Fin 5) :
    q1TaylorStepValue w D j x s=q1TaylorStepExpected D j (q1TaylorStepInputValue w x) s := by
  let E := q1TaylorStepOperandWidth w D j
  have he : (fun k : Fin (q1TaylorStepWidth w D j+1) => q1TaylorStepResult w D j x
      ⟨s.val*(q1TaylorStepWidth w D j+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩) =
      tsCoreWord E (tsSourceImage w D j x) s := by
    funext k
    unfold q1TaylorStepResult q1TaylorStepProgram tsCoreWord
    exact ts_append_value _ _ _ _ _
  unfold q1TaylorStepValue
  change tsDecode (q1TaylorStepWidth w D j) (fun k => q1TaylorStepResult w D j x
    ⟨s.val*(q1TaylorStepWidth w D j+1)+k.val,by have := s.isLt; have := k.isLt; nlinarith⟩)=_
  rw [he]
  change tsDecode (2*E+2) (tsCoreWord E (tsSourceImage w D j x) s)=_
  rw [ts_core_value]
  fin_cases s <;> simp [E,q1TaylorStepExpr,booleanSignedExprEval,ts_source_decode,q1TaylorStepExpected,sub_eq_add_neg]

theorem q1_taylor_step_zero (w D j : ℕ) (x : Reg (7*(w+1))) :
    let P := q1TaylorStepProgram w D j
    booleanDAGValue P.graph x P.zero=false := by
  unfold q1TaylorStepProgram
  exact (ts_append_old _ _ _ x _).trans (ts_start_zero w x)

private def tsSizePrefix : (t : ℕ) → t≤5 → ℕ
  | 0,_ => 0
  | t+1,ht => tsSizePrefix t (by omega)+booleanSignedExprSize (q1TaylorStepExpr ⟨t,by omega⟩)
private theorem ts_size_five : tsSizePrefix 5 (by omega)=28 := by
  simp [tsSizePrefix,q1TaylorStepExpr,booleanSignedExprSize]
private theorem ts_prefix_nodes (E : ℕ) : (t : ℕ) → (ht : t≤5) →
    (q1TaylorStepCorePrefix E t ht).nodes ≤ 1+64*tsSizePrefix t ht*(2*E+3)^2
  | 0,_ => by change 1≤1+64*0*_; simp
  | t+1,ht => by
    let p := q1TaylorStepCorePrefix E t (by omega)
    let e := q1TaylorStepExpr ⟨t,by omega⟩
    have ih := ts_prefix_nodes E t (by omega)
    have hn := (boolean_signed_expr_resources E e).1
    have hb := (boolean_signed_expr_resources E e).2.1
    have hm := Nat.mul_le_mul_left (64*booleanSignedExprSize e)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (ts_expr_width E ⟨t,by omega⟩) 1) 2)
    have he := hn.trans (hb.trans hm)
    change p.nodes+(booleanSignedExprProgram E e).nodes ≤
      1+64*(tsSizePrefix t (by omega)+booleanSignedExprSize e)*(2*E+3)^2
    change p.nodes ≤ 1+64*tsSizePrefix t (by omega)*(2*E+3)^2 at ih
    change (booleanSignedExprProgram E e).nodes ≤ 64*booleanSignedExprSize e*(2*E+3)^2 at he
    nlinarith
theorem q1_taylor_step_resources (w D j : ℕ) :
    let E := q1TaylorStepOperandWidth w D j
    let U := q1TaylorStepWidth w D j
    let C := q1TaylorStepNodeBound w D j
    let P := q1TaylorStepProgram w D j
    let gs := booleanDAGSteps P.graph P.output
    E ≤ w+(q1TaylorStepScale D j).size+1 ∧ U ≤ 2*(w+(q1TaylorStepScale D j).size+1)+2 ∧
      P.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+5*(U+1) ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      7*(w+1)+P.nodes+5*(U+1) ≤ 7*(w+1)+C+5*(U+1) := by
  have hE : q1TaylorStepOperandWidth w D j ≤ w+(q1TaylorStepScale D j).size+1 := by
    dsimp only [q1TaylorStepOperandWidth]
    omega
  have hU : q1TaylorStepWidth w D j ≤ 2*(w+(q1TaylorStepScale D j).size+1)+2 := by
    dsimp only [q1TaylorStepWidth]
    omega
  have hn : (q1TaylorStepProgram w D j).nodes ≤ q1TaylorStepNodeBound w D j := by
    have h := ts_prefix_nodes (q1TaylorStepOperandWidth w D j) 5 (by omega)
    rw [ts_size_five] at h
    unfold q1TaylorStepProgram q1TaylorStepCoreProgram
    change 2+(q1TaylorStepCorePrefix (q1TaylorStepOperandWidth w D j) 5 (by omega)).nodes ≤ _
    dsimp only [q1TaylorStepNodeBound,q1TaylorStepWidth]
    nlinarith
  have h := boolean_dag_resources (q1TaylorStepProgram w D j).graph (q1TaylorStepProgram w D j).output
  exact ⟨hE,hU,hn,h.1,by have := h.2.1; omega,h.2.2.1,h.2.2.2,by omega⟩

theorem q1_taylor_step_basis (w D j : ℕ) (x : Reg (7*(w+1))) (y : Reg (5*(q1TaylorStepWidth w D j+1))) :
    let M := 7*(w+1)
    let O := 5*(q1TaylorStepWidth w D j+1)
    let P := q1TaylorStepProgram w D j
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O x (fun k => y k ^^ q1TaylorStepResult w D j x k)) := boolean_dag_basis _ _ _ _

theorem q1_taylor_step_coherent (w D j : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (7*(w+1)) × Reg (5*(q1TaylorStepWidth w D j+1)))) :
    let M := 7*(w+1)
    let O := 5*(q1TaylorStepWidth w D j+1)
    let P := q1TaylorStepProgram w D j
    Run (1 : Matrix (Reg (M+P.nodes+O)) (Reg (M+P.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps P.graph P.output)) (booleanDAGEmbed M P.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M P.nodes O xy.1 (fun k => xy.2 k ^^ q1TaylorStepResult w D j xy.1 k)) := boolean_dag_coherent _ _ _

private theorem ts_run_input (w : ℕ) (x : GaussianDyadicScalar) (D j : ℕ)
    (hs : ∀ s : Fin 7, ((![x.1,x.2,(gaussianExpIntegerRun x D j).power.1,(gaussianExpIntegerRun x D j).power.2,
      (gaussianExpIntegerRun x D j).numerator.1,(gaussianExpIntegerRun x D j).numerator.2,
      ((gaussianExpIntegerRun x D j).denominator:ℤ)] : Fin 7 → ℤ) s).natAbs.size ≤ w) (s : Fin 7) :
    q1TaylorStepInputValue w (q1TaylorStepRunInput w x D j) s=
      (![x.1,x.2,(gaussianExpIntegerRun x D j).power.1,(gaussianExpIntegerRun x D j).power.2,
      (gaussianExpIntegerRun x D j).numerator.1,(gaussianExpIntegerRun x D j).numerator.2,
      ((gaussianExpIntegerRun x D j).denominator:ℤ)] : Fin 7 → ℤ) s := by
  let v : Fin 7 → ℤ := ![x.1,x.2,(gaussianExpIntegerRun x D j).power.1,(gaussianExpIntegerRun x D j).power.2,
      (gaussianExpIntegerRun x D j).numerator.1,(gaussianExpIntegerRun x D j).numerator.2,
      ((gaussianExpIntegerRun x D j).denominator:ℤ)]
  have he : tsRawWord w (q1TaylorStepRunInput w x D j) s=
      Fin.snoc (booleanWordEncode w (v s).natAbs) (decide (v s<0)) := by
    funext k
    dsimp only [tsRawWord,q1TaylorStepRunInput]
    simp only [ts_slot_div,ts_slot_mod]
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp only [Fin.val_last,lt_self_iff_false,Fin.snoc_last,dite_false]
      rfl
    · simp only [Fin.val_castSucc,dif_pos l.isLt,Fin.snoc_castSucc]
      rfl
  change tsDecode w (tsRawWord w (q1TaylorStepRunInput w x D j) s)=_
  rw [he]
  simpa only [tsDecode,Fin.snoc_castSucc,Fin.snoc_last] using boolean_signed_word_encode_exact w (v s) (hs s)

theorem q1_taylor_step_run (x : GaussianDyadicScalar) (D n j : ℕ) (hj : j<n) (s : Fin 5) :
    let W := gaussianExpLoopBits x D n
    q1TaylorStepValue W D j (q1TaylorStepRunInput W x D j) s=q1TaylorStepRunExpected x D j s := by
  dsimp only
  let W := gaussianExpLoopBits x D n
  let r := gaussianExpIntegerRun x D j
  let v : Fin 7 → ℤ := ![x.1,x.2,r.power.1,r.power.2,r.numerator.1,r.numerator.2,(r.denominator:ℤ)]
  have hb := (gaussian_exp_integer_work_bits x D n).1 j (by omega)
  have hC : x.1.natAbs.size+x.2.natAbs.size+D.size+(n+1).size+2 ≤ W := by
    dsimp only [W,gaussianExpLoopBits]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hv : ∀ i : Fin 7, (v i).natAbs.size ≤ W := by
    intro i
    fin_cases i
    · change x.1.natAbs.size≤W; omega
    · change x.2.natAbs.size≤W; omega
    · exact hb.1.1
    · exact hb.1.2
    · exact hb.2.1.1
    · exact hb.2.1.2
    · change (r.denominator : ℤ).natAbs.size ≤ W
      simpa only [Int.natAbs_natCast] using hb.2.2
  have hi : q1TaylorStepInputValue W (q1TaylorStepRunInput W x D j)=v := by
    funext i
    exact ts_run_input W x D j hv i
  rw [q1_taylor_step_value,hi]
  fin_cases s <;> simp [q1TaylorStepExpected,q1TaylorStepRunExpected,q1TaylorStepScale,
    gaussianExpIntegerRun,gaussianIntegerMul,gaussianIntegerScale,gaussianScalarAdd,v,r]

end QuantumAlgorithmResearch.RitzQuantumAccess
