import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiftTableData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRitzLift
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotient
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

/-!
# Actual shared scalar words produce the Ritz lift table

All arithmetic values are decoded from the original input bits. Negative zero
can remain in physical intermediate signs; the final node workspace is clean.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

private abbrev ltM (w : ℕ) := 4*(w+1)
private def ltDecode (w : ℕ) (a : Reg (w+1)) : ℤ :=
  booleanWordSignedValue w (fun j => a j.castSucc) (a (Fin.last w))
private theorem lt_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _
private theorem lt_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _

private theorem lt_snoc_old {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) (j : Fin (M+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) = booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue,Fin.lastCases_castSucc]

private theorem lt_old (w q : ℕ) (x : Reg (ltM w)) (j : Fin (ltM w+(q1LiftProduct1 w).nodes)) :
    booleanDAGValue (q1LiftTableProgram w q).graph x
      (Fin.castLE (by change ltM w+(q1LiftProduct1 w).nodes ≤ ltM w+((q1LiftProduct1 w).nodes+1+1); omega) j) =
      booleanDAGValue (q1LiftProduct1 w).graph x j := by
  exact (lt_snoc_old _ _ _ _).trans (lt_snoc_old _ _ _ _)

private theorem lt_pair_map {α : Type*} (w : ℕ) (a b : Fin (w+1) → α) (f : α → Bool) :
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

private theorem lt_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih
private theorem lt_raw {w n : ℕ} (g : BooleanDAG (ltM w) n) (x : Reg (ltM w)) (s : Fin 4) (j : Fin (w+1)) :
    booleanDAGValue g x (q1LiftRaw w n s j) = x (q1LiftRaw w 0 s j) :=
  lt_input g x (q1LiftRaw w 0 s j)

private def ltS (w : ℕ) (x : Reg (ltM w)) : Reg (w+2) :=
  fun j => booleanDAGValue (q1LiftSum w).graph x ((q1LiftSum w).output j)
private def ltA (w : ℕ) (x : Reg (ltM w)) : Reg (2*w+1) :=
  fun j => booleanDAGValue (q1LiftProduct0 w).graph x ((q1LiftProduct0 w).output j)
private def ltB (w : ℕ) (x : Reg (ltM w)) : Reg (2*w+1) :=
  fun j => booleanDAGValue (q1LiftProduct1 w).graph x ((q1LiftProduct1 w).output j)

private theorem lt_sum_word (w : ℕ) (x : Reg (ltM w)) :
    ltS w x = booleanWordSignedAddResult w
      (fun j => x (q1LiftRaw w 0 0 j.castSucc)) (fun j => x (q1LiftRaw w 0 1 j.castSucc))
      (x (q1LiftRaw w 0 0 (Fin.last w))) (x (q1LiftRaw w 0 1 (Fin.last w))) := by
  funext j
  rw [ltS,q1LiftSum,lt_append_value,lt_pair_map]
  rfl
private theorem lt_prod0_word (w : ℕ) (x : Reg (ltM w)) :
    ltA w x = booleanWordSignedMulResult w
      (fun j => x (q1LiftRaw w 0 1 j.castSucc)) (fun j => x (q1LiftRaw w 0 3 j.castSucc))
      (x (q1LiftRaw w 0 1 (Fin.last w))) (x (q1LiftRaw w 0 3 (Fin.last w))) := by
  funext j
  rw [ltA,q1LiftProduct0,lt_append_value,lt_pair_map]
  simp only [lt_raw]
  rfl
private theorem lt_prod1_word (w : ℕ) (x : Reg (ltM w)) :
    ltB w x = booleanWordSignedMulResult w
      (fun j => x (q1LiftRaw w 0 0 j.castSucc)) (fun j => x (q1LiftRaw w 0 2 j.castSucc))
      (x (q1LiftRaw w 0 0 (Fin.last w))) (x (q1LiftRaw w 0 2 (Fin.last w))) := by
  funext j
  rw [ltB,q1LiftProduct1,lt_append_value,lt_pair_map]
  simp only [lt_raw]
  rfl

private theorem lt_sum_value (w : ℕ) (x : Reg (ltM w)) :
    ltDecode (w+1) (ltS w x) = q1LiftInputValue w x 0+q1LiftInputValue w x 1 := by
  rw [lt_sum_word]
  exact boolean_word_signed_add_value _ _ _ _ _
private theorem lt_prod0_value (w : ℕ) (x : Reg (ltM w)) :
    ltDecode (2*w) (ltA w x) = q1LiftInputValue w x 1*q1LiftInputValue w x 3 := by
  rw [lt_prod0_word]
  exact boolean_word_signed_mul_value _ _ _ _ _
private theorem lt_prod1_value (w : ℕ) (x : Reg (ltM w)) :
    ltDecode (2*w) (ltB w x) = q1LiftInputValue w x 0*q1LiftInputValue w x 2 := by
  rw [lt_prod1_word]
  exact boolean_word_signed_mul_value _ _ _ _ _

private theorem lt_sum_zero (w : ℕ) (x : Reg (ltM w)) :
    booleanDAGValue (q1LiftSum w).graph x (q1LiftSum w).zero = false := by
  change booleanDAGValue (booleanDAGAppendWord (.nil : BooleanDAG (ltM w) 0)
    (booleanSignedPairSelect w (q1LiftRaw w 0 0) (q1LiftRaw w 0 1))
    (booleanWordSignedAddProgram w)).graph x
    (booleanDAGAppendWord (.nil : BooleanDAG (ltM w) 0)
      (booleanSignedPairSelect w (q1LiftRaw w 0 0) (q1LiftRaw w 0 1))
      (booleanWordSignedAddProgram w)).zero = false
  rw [show booleanDAGValue (booleanDAGAppendWord (.nil : BooleanDAG (ltM w) 0)
    (booleanSignedPairSelect w (q1LiftRaw w 0 0) (q1LiftRaw w 0 1))
    (booleanWordSignedAddProgram w)).graph x
    (booleanDAGAppendWord (.nil : BooleanDAG (ltM w) 0)
      (booleanSignedPairSelect w (q1LiftRaw w 0 0) (q1LiftRaw w 0 1))
      (booleanWordSignedAddProgram w)).zero =
    booleanDAGValue (booleanWordSignedAddProgram w).graph
      (fun j => booleanDAGValue (.nil : BooleanDAG (ltM w) 0) x
        (booleanSignedPairSelect w (q1LiftRaw w 0 0) (q1LiftRaw w 0 1) j))
      (booleanWordSignedAddProgram w).zero from boolean_dag_splice_value _ _ _ _ _]
  rw [lt_pair_map]
  exact (boolean_word_signed_add_magnitude _ _ _ _ _).1

private theorem lt_sum_final (w q : ℕ) (x : Reg (ltM w)) (j : Fin (ltM w+(q1LiftSum w).nodes)) :
    booleanDAGValue (q1LiftTableProgram w q).graph x
      (Fin.castLE (by change ltM w+(q1LiftSum w).nodes ≤ ltM w+((q1LiftSum w).nodes+
        (booleanWordSignedMulProgram w).nodes+(booleanWordSignedMulProgram w).nodes+1+1); omega) j) =
      booleanDAGValue (q1LiftSum w).graph x j := by
  let j₀ : Fin (ltM w+(q1LiftProduct0 w).nodes) := Fin.castLE
    (by change ltM w+(q1LiftSum w).nodes ≤ ltM w+((q1LiftSum w).nodes+(booleanWordSignedMulProgram w).nodes); omega) j
  let j₁ : Fin (ltM w+(q1LiftProduct1 w).nodes) := Fin.castLE
    (by change ltM w+(q1LiftProduct0 w).nodes ≤ ltM w+((q1LiftProduct0 w).nodes+(booleanWordSignedMulProgram w).nodes); omega) j₀
  exact (lt_old w q x j₁).trans ((lt_append_old _ _ _ x j₀).trans (lt_append_old _ _ _ x j))

private theorem lt_prod0_final (w q : ℕ) (x : Reg (ltM w)) (j : Fin (ltM w+(q1LiftProduct0 w).nodes)) :
    booleanDAGValue (q1LiftTableProgram w q).graph x
      (Fin.castLE (by change ltM w+(q1LiftProduct0 w).nodes ≤ ltM w+((q1LiftProduct0 w).nodes+
        (booleanWordSignedMulProgram w).nodes+1+1); omega) j) =
      booleanDAGValue (q1LiftProduct0 w).graph x j := by
  exact (lt_old w q x _).trans (lt_append_old _ _ _ x j)

private theorem lt_snoc_last {M n : ℕ} (g : BooleanDAG M n) (node : BooleanNode (M+n))
    (x : Reg M) :
    booleanDAGValue (g.snoc node) x (Fin.last (M+n)) = booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := M+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x)) (cast := booleanDAGValue g x)

private theorem lt_neg0 (w q : ℕ) (x : Reg (ltM w)) :
    booleanDAGValue (q1LiftTableProgram w q).graph x
      ⟨ltM w+(q1LiftProduct1 w).nodes,by change _ < ltM w+((q1LiftProduct1 w).nodes+1+1); omega⟩ =
      !(ltA w x (Fin.last (2*w))) := by
  let a : Fin (ltM w+(q1LiftProduct1 w).nodes) := Fin.castLE
    (by change ltM w+(q1LiftProduct0 w).nodes ≤ ltM w+((q1LiftProduct0 w).nodes+
      (booleanWordSignedMulProgram w).nodes); omega) ((q1LiftProduct0 w).output (Fin.last (2*w)))
  trans booleanDAGValue ((q1LiftProduct1 w).graph.snoc (.neg a)) x (Fin.last (ltM w+(q1LiftProduct1 w).nodes))
  · let g := (q1LiftProduct1 w).graph.snoc (.neg a)
    let b : Fin (ltM w+((q1LiftProduct1 w).nodes+1)) :=
      Fin.castLE (by change 4*(w+1)+(q1LiftProduct1 w).nodes ≤ 4*(w+1)+((q1LiftProduct1 w).nodes+1); omega) ((q1LiftProduct1 w).output (Fin.last (2*w)))
    exact lt_snoc_old g (.neg b) x (Fin.last (ltM w+(q1LiftProduct1 w).nodes))
  · rw [lt_snoc_last]
    exact congrArg Bool.not (lt_append_old (q1LiftProduct0 w).graph
      (booleanSignedPairSelect w (q1LiftRaw w (q1LiftProduct0 w).nodes 0)
        (q1LiftRaw w (q1LiftProduct0 w).nodes 2))
      (booleanWordSignedMulProgram w) x ((q1LiftProduct0 w).output (Fin.last (2*w))))
private theorem lt_neg1 (w q : ℕ) (x : Reg (ltM w)) :
    booleanDAGValue (q1LiftTableProgram w q).graph x
      ⟨ltM w+(q1LiftProduct1 w).nodes+1,by change _ < ltM w+((q1LiftProduct1 w).nodes+1+1); omega⟩ =
      !(ltB w x (Fin.last (2*w))) := by
  let a : Fin (ltM w+(q1LiftProduct1 w).nodes) := Fin.castLE
    (by change ltM w+(q1LiftProduct0 w).nodes ≤ ltM w+((q1LiftProduct0 w).nodes+
      (booleanWordSignedMulProgram w).nodes); omega) ((q1LiftProduct0 w).output (Fin.last (2*w)))
  let g := (q1LiftProduct1 w).graph.snoc (.neg a)
  trans Bool.not (booleanDAGValue g x
    (Fin.castLE (by omega) ((q1LiftProduct1 w).output (Fin.last (2*w)))))
  · exact lt_snoc_last _ _ _
  · rw [lt_snoc_old]
    rfl

theorem q1_lift_table_zero (w q : ℕ) (x : Reg (4*(w+1))) :
    booleanDAGValue (q1LiftTableProgram w q).graph x (q1LiftTableProgram w q).zero = false :=
  (lt_sum_final w q x (q1LiftSum w).zero).trans (lt_sum_zero w x)

private theorem lt_pad_map {α : Type*} (w v : ℕ) (hw : w ≤ v) (z : α)
    (a : Fin (w+1) → α) (f : α → Bool) (hz : f z = false) :
    (fun j => f (booleanSignedWordPadTo w v hw z a j)) =
      booleanSignedWordPadTo w v hw false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz
private theorem lt_shift_map {α : Type*} (w s : ℕ) (z : α)
    (a : Fin (w+1) → α) (f : α → Bool) (hz : f z = false) :
    (fun j => f (booleanSignedWordShift w s z a j)) =
      booleanSignedWordShift w s false (fun j => f (a j)) := by
  funext j
  dsimp only [booleanSignedWordShift]
  split_ifs <;> first | rfl | exact hz

private theorem lt_pad_value (w v : ℕ) (hw : w ≤ v) (a : Reg (w+1)) :
    ltDecode v (booleanSignedWordPadTo w v hw false a) = ltDecode w a := by
  rcases Nat.exists_eq_add_of_le hw with ⟨e,rfl⟩
  have he : booleanSignedWordPadTo w (w+e) (by omega) false a =
      booleanSignedWordPad w e false a := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value w e a

private def ltSP (w q : ℕ) : Fin (w+2) → Fin (ltM w+(q1LiftTableProgram w q).nodes) := fun j =>
  Fin.castLE (by change ltM w+(q1LiftSum w).nodes ≤ ltM w+((q1LiftSum w).nodes+
    (booleanWordSignedMulProgram w).nodes+(booleanWordSignedMulProgram w).nodes+1+1); omega) ((q1LiftSum w).output j)
private def ltAP (w q : ℕ) : Fin (2*w+1) → Fin (ltM w+(q1LiftTableProgram w q).nodes) := fun j =>
  if hj : j.val < 2*w then Fin.castLE (by change ltM w+(q1LiftProduct0 w).nodes ≤ ltM w+((q1LiftProduct0 w).nodes+(booleanWordSignedMulProgram w).nodes+1+1); omega)
      ((q1LiftProduct0 w).output (Fin.castSucc ⟨j.val,hj⟩))
  else ⟨ltM w+(q1LiftProduct1 w).nodes,by change _ < ltM w+((q1LiftProduct1 w).nodes+1+1); omega⟩
private def ltBP (w q : ℕ) : Fin (2*w+1) → Fin (ltM w+(q1LiftTableProgram w q).nodes) := fun j =>
  if hj : j.val < 2*w then Fin.castLE (by change ltM w+(q1LiftProduct1 w).nodes ≤ ltM w+((q1LiftProduct1 w).nodes+1+1); omega) ((q1LiftProduct1 w).output (Fin.castSucc ⟨j.val,hj⟩))
  else ⟨ltM w+(q1LiftProduct1 w).nodes+1,by change _ < ltM w+((q1LiftProduct1 w).nodes+1+1); omega⟩
private def ltNeg (w : ℕ) (a : Reg (w+1)) : Reg (w+1) :=
  Fin.snoc (fun j => a j.castSucc) (!(a (Fin.last w)))
private theorem lt_sp_word (w q : ℕ) (x : Reg (ltM w)) :
    (fun j => booleanDAGValue (q1LiftTableProgram w q).graph x (ltSP w q j)) = ltS w x := by
  funext j
  exact lt_sum_final w q x ((q1LiftSum w).output j)
private theorem lt_ap_word (w q : ℕ) (x : Reg (ltM w)) :
    (fun j => booleanDAGValue (q1LiftTableProgram w q).graph x (ltAP w q j)) = ltNeg (2*w) (ltA w x) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa only [ltAP,Fin.val_last,Nat.lt_irrefl,dite_false,ltNeg,Fin.snoc_last] using lt_neg0 w q x
  · simp only [ltAP,Fin.val_castSucc,dif_pos j.isLt,ltNeg,Fin.snoc_castSucc]
    exact lt_prod0_final w q x ((q1LiftProduct0 w).output j.castSucc)
private theorem lt_bp_word (w q : ℕ) (x : Reg (ltM w)) :
    (fun j => booleanDAGValue (q1LiftTableProgram w q).graph x (ltBP w q j)) = ltNeg (2*w) (ltB w x) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa only [ltBP,Fin.val_last,Nat.lt_irrefl,dite_false,ltNeg,Fin.snoc_last] using lt_neg1 w q x
  · simp only [ltBP,Fin.val_castSucc,dif_pos j.isLt,ltNeg,Fin.snoc_castSucc]
    exact lt_old w q x ((q1LiftProduct1 w).output j.castSucc)

private def ltK (w q : ℕ) (x : Reg (ltM w)) : Reg (q1LiftTableWidth w q+1) :=
  booleanSignedWordPadTo (w+1+q) (q1LiftTableWidth w q) (by dsimp [q1LiftTableWidth]; omega) false
    (booleanSignedWordShift (w+1) q false (ltS w x))
private def ltC0 (w q : ℕ) (x : Reg (ltM w)) : Reg (q1LiftTableWidth w q+1) :=
  booleanSignedWordPadTo (2*w) (q1LiftTableWidth w q) (by dsimp [q1LiftTableWidth]; omega) false (ltNeg (2*w) (ltA w x))
private def ltC1 (w q : ℕ) (x : Reg (ltM w)) : Reg (q1LiftTableWidth w q+1) :=
  booleanSignedWordPadTo (2*w) (q1LiftTableWidth w q) (by dsimp [q1LiftTableWidth]; omega) false (ltNeg (2*w) (ltB w x))
private def ltWord (w q : ℕ) (x : Reg (ltM w)) (s : Fin 13) : Reg (q1LiftTableWidth w q+1) :=
  if s.val=0 then ltC0 w q x else if s.val=1 then ltC1 w q x
  else if s.val=3 ∨ s.val=7 ∨ s.val=11 ∨ s.val=12 then ltK w q x else fun _ => false

private theorem lt_word (w q : ℕ) (x : Reg (ltM w)) (s : Fin 13) (t : Fin (q1LiftTableWidth w q+1)) :
    q1LiftTableResult w q x ⟨s.val*(q1LiftTableWidth w q+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩ =
      ltWord w q x s t := by
  let U := q1LiftTableWidth w q
  let f := booleanDAGValue (q1LiftTableProgram w q).graph x
  let Z := (q1LiftTableProgram w q).zero
  have hz : f Z = false := q1_lift_table_zero w q x
  have hK : (fun j => f (booleanSignedWordPadTo (w+1+q) U (by dsimp [U,q1LiftTableWidth]; omega) Z
      (booleanSignedWordShift (w+1) q Z (ltSP w q)) j)) = ltK w q x := by
    rw [lt_pad_map _ _ _ _ _ _ hz,lt_shift_map _ _ _ _ _ hz,lt_sp_word]
    rfl
  have hA : (fun j => f (booleanSignedWordPadTo (2*w) U (by dsimp [U,q1LiftTableWidth]; omega) Z (ltAP w q) j)) =
      ltC0 w q x := by
    rw [lt_pad_map _ _ _ _ _ _ hz,lt_ap_word]
    rfl
  have hB : (fun j => f (booleanSignedWordPadTo (2*w) U (by dsimp [U,q1LiftTableWidth]; omega) Z (ltBP w q) j)) =
      ltC1 w q x := by
    rw [lt_pad_map _ _ _ _ _ _ hz,lt_bp_word]
    rfl
  have hd : (s.val*(U+1)+t.val)/(U+1)=s.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_div (by omega),Nat.div_eq_of_lt t.isLt,Nat.add_zero]
  have hm : (s.val*(U+1)+t.val)%(U+1)=t.val := by
    rw [Nat.mul_comm s.val,Nat.mul_add_mod,Nat.mod_eq_of_lt t.isLt]
  change f (if (s.val*(U+1)+t.val)/(U+1)=0 then
    booleanSignedWordPadTo (2*w) U _ Z (ltAP w q) ⟨(s.val*(U+1)+t.val)%(U+1),_⟩
    else if (s.val*(U+1)+t.val)/(U+1)=1 then
      booleanSignedWordPadTo (2*w) U _ Z (ltBP w q) ⟨(s.val*(U+1)+t.val)%(U+1),_⟩
    else if (s.val*(U+1)+t.val)/(U+1)=3 ∨ (s.val*(U+1)+t.val)/(U+1)=7 ∨
        (s.val*(U+1)+t.val)/(U+1)=11 ∨ (s.val*(U+1)+t.val)/(U+1)=12 then
      booleanSignedWordPadTo (w+1+q) U _ Z (booleanSignedWordShift (w+1) q Z (ltSP w q))
        ⟨(s.val*(U+1)+t.val)%(U+1),_⟩ else Z) = _
  simp only [hd,hm]
  dsimp only [ltWord]
  split_ifs
  · exact congrFun hA t
  · exact congrFun hB t
  · exact congrFun hK t
  · exact hz

private theorem lt_neg_value (w : ℕ) (a : Reg (w+1)) : ltDecode w (ltNeg w a) = -ltDecode w a := by
  simp only [ltDecode,ltNeg,Fin.snoc_castSucc,Fin.snoc_last,booleanWordSignedValue]
  cases a (Fin.last w) <;> simp
private theorem lt_K_value (w q : ℕ) (x : Reg (ltM w)) :
    ltDecode (q1LiftTableWidth w q) (ltK w q x) =
      (2:ℤ)^q*(q1LiftInputValue w x 0+q1LiftInputValue w x 1) := by
  rw [ltK,lt_pad_value]
  have h := boolean_signed_word_shift_value (w+1) q (ltS w x)
  change ltDecode (w+1+q) (booleanSignedWordShift (w+1) q false (ltS w x)) =
    (2:ℤ)^q*ltDecode (w+1) (ltS w x) at h
  rw [h,lt_sum_value]
private theorem lt_C0_value (w q : ℕ) (x : Reg (ltM w)) :
    ltDecode (q1LiftTableWidth w q) (ltC0 w q x) = -(q1LiftInputValue w x 1*q1LiftInputValue w x 3) := by
  rw [ltC0,lt_pad_value,lt_neg_value,lt_prod0_value]
private theorem lt_C1_value (w q : ℕ) (x : Reg (ltM w)) :
    ltDecode (q1LiftTableWidth w q) (ltC1 w q x) = -(q1LiftInputValue w x 0*q1LiftInputValue w x 2) := by
  rw [ltC1,lt_pad_value,lt_neg_value,lt_prod1_value]

private theorem lt_table_value (w q : ℕ) (x : Reg (ltM w)) (s : Fin 13) :
    q1LiftTableValue w q x s =
      if s.val=0 then -(q1LiftInputValue w x 1*q1LiftInputValue w x 3)
      else if s.val=1 then -(q1LiftInputValue w x 0*q1LiftInputValue w x 2)
      else if s.val=3 ∨ s.val=7 ∨ s.val=11 ∨ s.val=12 then
        (2:ℤ)^q*(q1LiftInputValue w x 0+q1LiftInputValue w x 1) else 0 := by
  change ltDecode (q1LiftTableWidth w q) (fun t => q1LiftTableResult w q x
    ⟨s.val*(q1LiftTableWidth w q+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩) = _
  rw [show (fun t => q1LiftTableResult w q x
    ⟨s.val*(q1LiftTableWidth w q+1)+t.val,by have := s.isLt; have := t.isLt; nlinarith⟩) = ltWord w q x s
    from funext (lt_word w q x s)]
  unfold ltWord
  split_ifs
  · exact lt_C0_value w q x
  · exact lt_C1_value w q x
  · exact lt_K_value w q x
  · simp [ltDecode,booleanWordSignedValue,boolean_word_lsb_value]

theorem q1_lift_table_value (w q : ℕ) (x : Reg (4*(w+1))) :
    let L := q1IntegerRitzLiftScan (q1LiftInputValue w x 0) (q1LiftInputValue w x 1)
      (q1LiftInputValue w x 2) (q1LiftInputValue w x 3) q
    (∀ i k, q1LiftTableValue w q x (q1LiftEntrySlot i k) = L.entries i k) ∧
      q1LiftTableValue w q x 12 = L.denominator := by
  dsimp only
  have hL := q1_integer_ritz_lift_value (q1LiftInputValue w x 0) (q1LiftInputValue w x 1)
    (q1LiftInputValue w x 2) (q1LiftInputValue w x 3) q
  dsimp only at hL
  constructor
  · rintro ⟨i,j⟩ k
    rw [lt_table_value,hL.2]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [q1LiftEntrySlot,q1DetailIndex]
  · rw [lt_table_value,hL.1]
    norm_num

theorem q1_lift_table_resources (w q : ℕ) :
    let U := q1LiftTableWidth w q
    let p := q1LiftTableProgram w q
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ 22*w^2+33*w+18 ∧ reflectionLegal gs ∧
      gs.length ≤ 660*w^2+990*w+13*U+553 ∧
      QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
      4*(w+1)+p.nodes+13*(U+1) ≤ 22*w^2+37*w+13*U+35 := by
  let U := q1LiftTableWidth w q
  let p := q1LiftTableProgram w q
  have hs := (boolean_word_signed_add_resources w).1
  have hm := (boolean_word_signed_mul_resources w).1
  have hn : p.nodes ≤ 22*w^2+33*w+18 := by
    change 0+(booleanWordSignedAddProgram w).nodes+(booleanWordSignedMulProgram w).nodes+
      (booleanWordSignedMulProgram w).nodes+1+1 ≤ _
    omega
  obtain ⟨hl,hg,hq,hc⟩ := boolean_dag_resources p.graph p.output
  refine ⟨hn,hl,?_,hq,hc,?_⟩
  · change (booleanDAGSteps p.graph p.output).length ≤ 660*w^2+990*w+13*U+553
    omega
  · change 4*(w+1)+p.nodes+13*(U+1) ≤ 22*w^2+37*w+13*U+35
    omega

theorem q1_lift_table_basis (w q : ℕ) (x : Reg (4*(w+1)))
    (y : Reg (13*(q1LiftTableWidth w q+1))) :
    let M := 4*(w+1)
    let O := 13*(q1LiftTableWidth w q+1)
    let p := q1LiftTableProgram w q
    Run (1 : Matrix (Reg (M+p.nodes+O)) (Reg (M+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O x (fun j => y j ^^ q1LiftTableResult w q x j)) := boolean_dag_basis (q1LiftTableProgram w q).graph (q1LiftTableProgram w q).output x y

theorem q1_lift_table_coherent (w q : ℕ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg (4*(w+1)) × Reg (13*(q1LiftTableWidth w q+1)))) :
    let M := 4*(w+1)
    let O := 13*(q1LiftTableWidth w q+1)
    let p := q1LiftTableProgram w q
    Run (1 : Matrix (Reg (M+p.nodes+O)) (Reg (M+p.nodes+O)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed M p.nodes O ψ) =
      ∑ xy, ψ xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput M p.nodes O xy.1
        (fun j => xy.2 j ^^ q1LiftTableResult w q xy.1 j)) := boolean_dag_coherent (q1LiftTableProgram w q).graph (q1LiftTableProgram w q).output ψ

end QuantumAlgorithmResearch.RitzQuantumAccess
