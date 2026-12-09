/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRootData
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplier
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGConditionalSubtract

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
open Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

namespace QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] booleanWordMulProgram

/-- Appending a Boolean DAG word evaluates its outputs on the selected values of the original
graph. -/
private theorem rt_append_value {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin o) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x ((booleanDAGAppendWord g r h).output j) =
      booleanDAGValue h.graph (fun t => booleanDAGValue g x (r t)) (h.output j) :=
  boolean_dag_splice_value _ _ _ _ _

/-- Appending a Boolean DAG word preserves the values of all original vertices. -/
private theorem rt_append_old {M K m o : ℕ} (g : BooleanDAG M K)
    (r : Fin m → Fin (M+K)) (h : BooleanDAGWord m o) (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (booleanDAGAppendWord g r h).graph x
      (Fin.castLE (by dsimp [booleanDAGAppendWord]; omega) j) = booleanDAGValue g x j :=
  boolean_dag_splice_prefix _ _ _ _ _

/-- Evaluating an input vertex of a Boolean DAG returns the corresponding input bit. -/
private theorem rt_input {M n : ℕ} (g : BooleanDAG M n) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x
        (Fin.castSucc (Fin.castLE (Nat.le_add_right M n) j)) = x j
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using! ih

/-- The root squaring stage preserves the values of original vertices. -/
private theorem rt_square_old (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (j : Fin (2*w+p.nodes)) :
    booleanDAGValue (booleanRootSquare w i p).graph x
      (Fin.castLE (by change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes); omega) j) =
      booleanDAGValue p.graph x j := rt_append_old _ _ _ _ _

/-- The root product stage preserves the values of original vertices. -/
private theorem rt_product_old (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (j : Fin (2*w+p.nodes)) :
    booleanDAGValue (booleanRootProduct w i p).graph x
      (Fin.castLE (by
        change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes+
          (booleanWordMulProgram (booleanRootProductWidth w i)).nodes)
        omega) j) = booleanDAGValue p.graph x j := by
  have h := rt_append_old (booleanRootSquare w i p).graph
    (booleanRootPair (booleanRootProductWidth w i) (booleanRootSquarePad w i p) (booleanRootDivisorPad w i p))
    (booleanRootMul (booleanRootProductWidth w i)) x
    (Fin.castLE (by change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes); omega) j)
  exact h.trans (rt_square_old w i p x j)

/-- A root extraction round preserves the values of original vertices. -/
private theorem rt_round_old (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (j : Fin (2*w+p.nodes)) :
    booleanDAGValue (booleanRootRound w i p).graph x
      (Fin.castLE (by
        change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes+
          (booleanWordMulProgram (booleanRootProductWidth w i)).nodes+
          (7*booleanRootCompareWidth w i+1+3*booleanRootCompareWidth w i+1))
        omega) j) = booleanDAGValue p.graph x j := by
  have h := boolean_dag_splice_prefix (booleanRootProduct w i p).graph (booleanRootCompareSource w i p)
    (booleanWordCondSubDAG (booleanRootCompareWidth w i)) x
    (Fin.castLE (by
      change 2*w+p.nodes ≤ 2*w+(p.nodes+(booleanWordMulProgram (i+1)).nodes+
        (booleanWordMulProgram (booleanRootProductWidth w i)).nodes)
      omega) j)
  exact h.trans (rt_product_old w i p x j)

/-- The zero and one vertices of every root prefix evaluate to false and true, respectively. -/
theorem boolean_root_constants (w k : ℕ) (x : Reg (2*w)) :
    let p := booleanRootPrefix w k
    booleanDAGValue p.graph x p.zero=false ∧ booleanDAGValue p.graph x p.one=true := by
  induction k with
  | zero =>
    change booleanDAGValue (((.nil : BooleanDAG (2*w) 0).snoc (.constant false)).snoc (.constant true)) x
        (Fin.castSucc (Fin.last (2*w)))=false ∧
      booleanDAGValue (((.nil : BooleanDAG (2*w) 0).snoc (.constant false)).snoc (.constant true)) x
        (Fin.last (2*w+1))=true
    simp only [booleanDAGValue,Fin.lastCases_castSucc,Fin.lastCases_last,booleanNodeValue]
    simp
  | succ k ih =>
    change booleanDAGValue (booleanRootRound w k (booleanRootPrefix w k)).graph x
      (booleanRootRound w k (booleanRootPrefix w k)).zero=false ∧
      booleanDAGValue (booleanRootRound w k (booleanRootPrefix w k)).graph x
        (booleanRootRound w k (booleanRootPrefix w k)).one=true
    exact ⟨(rt_round_old w k (booleanRootPrefix w k) x (booleanRootPrefix w k).zero).trans ih.1,
      (rt_round_old w k (booleanRootPrefix w k) x (booleanRootPrefix w k).one).trans ih.2⟩

private def rtWord {w i : ℕ} (p : BooleanDAGRootState w i) (x : Reg (2*w)) : Reg i :=
  fun j => booleanDAGValue p.graph x (p.output j)
private def rtSqWord {w i : ℕ} (p : BooleanDAGRootState w i) (x : Reg (2*w)) : Reg (2*(i+1)) :=
  fun j => booleanDAGValue (booleanRootSquare w i p).graph x ((booleanRootSquare w i p).output j)
private def rtProdWord {w i : ℕ} (p : BooleanDAGRootState w i) (x : Reg (2*w)) : Reg (2*booleanRootProductWidth w i) :=
  fun j => booleanDAGValue (booleanRootProduct w i p).graph x ((booleanRootProduct w i p).output j)

/-- Mapping a Boolean valuation over `booleanRootPair` gives the paired adder input. -/
private theorem rt_pair_map {α : Type*} (V : α → Bool) (w : ℕ) (a b : Fin w → α) :
    (fun j => V (booleanRootPair w a b j))=booleanWordAdderInput w (fun j => V (a j)) (fun j => V (b j)) := by
  funext j
  dsimp only [booleanRootPair,booleanWordAdderInput]
  split_ifs <;> rfl

/-- When the one vertex is true, the root candidate word prepends a true bit to the current root
word. -/
private theorem rt_candidate_word (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (h1 : booleanDAGValue p.graph x p.one=true) :
    (fun j => booleanDAGValue p.graph x (booleanRootCandidate w i p j))=Fin.cons true (rtWord p x) := by
  funext j
  refine Fin.cases ?_ (fun _ => rfl) j
  simpa only [booleanRootCandidate,Fin.cons_zero] using! h1

/-- Prepending a least significant bit doubles the old word value and adds the value of that
bit. -/
private theorem rt_cons_value (w : ℕ) (bit : Bool) (a : Reg w) :
    booleanWordLSBValue (w+1) (Fin.cons bit a) = (if bit then 1 else 0)+2*booleanWordLSBValue w a := by
  simp only [boolean_word_lsb_value,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
private def rtPad (w v : ℕ) (a : Reg w) : Reg v := fun j =>
  if hj : j.val < w then a ⟨j.val,hj⟩ else false

/-- Zero padding a word to a larger width preserves its unsigned value. -/
private theorem rt_pad_value (w v : ℕ) (hv : w ≤ v) (a : Reg w) :
    booleanWordLSBValue v (rtPad w v a)=booleanWordLSBValue w a := by
  rcases Nat.exists_eq_add_of_le hv with ⟨e,rfl⟩
  rw [boolean_word_lsb_value,Fin.sum_univ_add,boolean_word_lsb_value]
  have hleft : (∑ j : Fin w,
      (if rtPad w (w+e) a (Fin.castAdd e j) then 1 else 0)*2^(Fin.castAdd e j).val) =
      ∑ j : Fin w, (if a j then 1 else 0)*2^j.val := by
    apply Finset.sum_congr rfl
    intro j _
    simp [rtPad,j.isLt]
  have hright : (∑ j : Fin e,
      (if rtPad w (w+e) a (Fin.natAdd w j) then 1 else 0)*2^(Fin.natAdd w j).val) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hn : ¬w+j.val < w := by omega
    simp [rtPad,hn]
  rw [hleft,hright,add_zero]
private def rtShift (w t v : ℕ) (a : Reg w) : Reg v := fun j =>
  if hj : t ≤ j.val ∧ j.val < t+w then a ⟨j.val-t,by omega⟩ else false

/-- Shifting a word by `t` bits into width `t+w` multiplies its value by the corresponding power
of two. -/
private theorem rt_shift_base (w t : ℕ) (a : Reg w) :
    booleanWordLSBValue (t+w) (rtShift w t (t+w) a)=2^t*booleanWordLSBValue w a := by
  rw [boolean_word_lsb_value,Fin.sum_univ_add,boolean_word_lsb_value]
  have hlo : (∑ j : Fin t,
      (if rtShift w t (t+w) a (Fin.castAdd w j) then 1 else 0)*2^(Fin.castAdd w j).val)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hn : ¬t ≤ j.val := by have := j.isLt; omega
    simp [rtShift,hn]
  have hhi : (∑ j : Fin w,
      (if rtShift w t (t+w) a (Fin.natAdd t j) then 1 else 0)*2^(Fin.natAdd t j).val)=
      2^t*∑ j : Fin w, (if a j then 1 else 0)*2^j.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [rtShift,Fin.val_natAdd,Nat.le_add_right,Nat.add_lt_add_iff_left,j.isLt,and_self,
      dif_pos, Nat.add_sub_cancel_left,pow_add]
    ring
  rw [hlo,hhi,zero_add]

/-- Shifting a word into any sufficiently large width multiplies its value by the corresponding
power of two. -/
private theorem rt_shift_value (w t v : ℕ) (hv : t+w ≤ v) (a : Reg w) :
    booleanWordLSBValue v (rtShift w t v a)=2^t*booleanWordLSBValue w a := by
  have he : rtShift w t v a=rtPad (t+w) v (rtShift w t (t+w) a) := by
    funext j
    dsimp only [rtShift,rtPad]
    split_ifs <;> first | rfl | omega
  rw [he,rt_pad_value _ _ hv]
  exact rt_shift_base w t a

/-- When the one vertex is true, the square word is the multiplication result of the root
candidate with itself. -/
private theorem rt_square_word (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (h1 : booleanDAGValue p.graph x p.one=true) :
    rtSqWord p x=booleanWordMulResult (i+1) (Fin.cons true (rtWord p x)) (Fin.cons true (rtWord p x)) := by
  funext j
  change booleanDAGValue (booleanDAGAppendWord p.graph
    (booleanRootPair (i+1) (booleanRootCandidate w i p) (booleanRootCandidate w i p)) (booleanRootMul (i+1))).graph x
    ((booleanDAGAppendWord p.graph
      (booleanRootPair (i+1) (booleanRootCandidate w i p) (booleanRootCandidate w i p)) (booleanRootMul (i+1))).output j) = _
  rw [rt_append_value,rt_pair_map,rt_candidate_word w i p x h1]
  rfl

/-- The square word represents the square of twice the current root value plus one, provided the
one vertex is true. -/
private theorem rt_square_value (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (h1 : booleanDAGValue p.graph x p.one=true) :
    booleanWordLSBValue (2*(i+1)) (rtSqWord p x)=(2*booleanWordLSBValue i (rtWord p x)+1)^2 := by
  rw [rt_square_word w i p x h1,boolean_word_mul_value,rt_cons_value]
  simp only [ite_true]
  ring

/-- When the zero vertex is false, the square stage produces the zero padded square word. -/
private theorem rt_square_pad_word (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (hz : booleanDAGValue p.graph x p.zero=false) :
    (fun j => booleanDAGValue (booleanRootSquare w i p).graph x (booleanRootSquarePad w i p j))=
      rtPad (2*(i+1)) (booleanRootProductWidth w i) (rtSqWord p x) := by
  funext j
  dsimp only [booleanRootSquarePad,rtPad]
  split_ifs
  · rfl
  · exact (rt_square_old w i p x p.zero).trans hz

/-- When the zero vertex is false, the padded divisor word is the zero padded right input word. -/
private theorem rt_divisor_pad_word (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (hz : booleanDAGValue p.graph x p.zero=false) :
    (fun j => booleanDAGValue (booleanRootSquare w i p).graph x (booleanRootDivisorPad w i p j))=
      rtPad w (booleanRootProductWidth w i) (booleanWordAdderRight w x) := by
  funext j
  dsimp only [booleanRootDivisorPad,rtPad]
  split_ifs with hj
  · exact rt_input (booleanRootSquare w i p).graph x ⟨w+j.val,by omega⟩
  · exact (rt_square_old w i p x p.zero).trans hz

/-- When the zero vertex is false, the product word multiplies the padded square word and padded
divisor word. -/
private theorem rt_product_word (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (hz : booleanDAGValue p.graph x p.zero=false) :
    rtProdWord p x=booleanWordMulResult (booleanRootProductWidth w i)
      (rtPad (2*(i+1)) (booleanRootProductWidth w i) (rtSqWord p x))
      (rtPad w (booleanRootProductWidth w i) (booleanWordAdderRight w x)) := by
  funext j
  change booleanDAGValue (booleanDAGAppendWord (booleanRootSquare w i p).graph
    (booleanRootPair (booleanRootProductWidth w i) (booleanRootSquarePad w i p) (booleanRootDivisorPad w i p))
    (booleanRootMul (booleanRootProductWidth w i))).graph x
    ((booleanDAGAppendWord (booleanRootSquare w i p).graph
      (booleanRootPair (booleanRootProductWidth w i) (booleanRootSquarePad w i p) (booleanRootDivisorPad w i p))
      (booleanRootMul (booleanRootProductWidth w i))).output j) = _
  rw [rt_append_value,rt_pair_map,rt_square_pad_word w i p x hz,rt_divisor_pad_word w i p x hz]
  rfl

/-- With correct constant vertices, the product word represents the squared root candidate
multiplied by the divisor. -/
private theorem rt_product_value (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (hz : booleanDAGValue p.graph x p.zero=false) (h1 : booleanDAGValue p.graph x p.one=true) :
    booleanWordLSBValue (2*booleanRootProductWidth w i) (rtProdWord p x)=
      (2*booleanWordLSBValue i (rtWord p x)+1)^2*booleanWordLSBValue w (booleanWordAdderRight w x) := by
  have hs : 2*(i+1) ≤ booleanRootProductWidth w i := Nat.le_max_left _ _
  have hd : w ≤ booleanRootProductWidth w i := Nat.le_max_right _ _
  rw [rt_product_word w i p x hz,boolean_word_mul_value,
    rt_pad_value _ _ hs,rt_pad_value _ _ hd,
    rt_square_value w i p x h1]

/-- When the zero vertex is false, the padded product vertices evaluate to the zero padded
product word. -/
private theorem rt_product_pad_word (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (hz : booleanDAGValue p.graph x p.zero=false) :
    (fun j => booleanDAGValue (booleanRootProduct w i p).graph x (booleanRootProductPad w i p j))=
      rtPad (2*booleanRootProductWidth w i) (booleanRootCompareWidth w i) (rtProdWord p x) := by
  funext j
  dsimp only [booleanRootProductPad,rtPad]
  split_ifs
  · rfl
  · exact (rt_product_old w i p x p.zero).trans hz

/-- When the zero vertex is false, the target vertices evaluate to the left input shifted by
twice the candidate width. -/
private theorem rt_target_pad_word (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (hz : booleanDAGValue p.graph x p.zero=false) :
    (fun j => booleanDAGValue (booleanRootProduct w i p).graph x (booleanRootTargetPad w i p j))=
      rtShift w (2*(i+1)) (booleanRootCompareWidth w i) (booleanWordAdderLeft w x) := by
  funext j
  dsimp only [booleanRootTargetPad,rtShift]
  split_ifs with hj
  · exact rt_input (booleanRootProduct w i p).graph x ⟨j.val-2*(i+1),by omega⟩
  · exact (rt_product_old w i p x p.zero).trans hz

/-- With correct constant vertices, the root round flag decides whether the squared candidate
times the divisor is at most the scaled target. -/
private theorem rt_round_flag (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (hz : booleanDAGValue p.graph x p.zero=false) (h1 : booleanDAGValue p.graph x p.one=true) :
    booleanDAGValue (booleanRootRound w i p).graph x ((booleanRootRound w i p).output 0)=
      decide ((2*booleanWordLSBValue i (rtWord p x)+1)^2*booleanWordLSBValue w (booleanWordAdderRight w x) ≤
        booleanWordLSBValue w (booleanWordAdderLeft w x)*2^(2*(i+1))) := by
  let c := booleanRootCompareWidth w i
  let a := rtShift w (2*(i+1)) c (booleanWordAdderLeft w x)
  let b := rtPad (2*booleanRootProductWidth w i) c (rtProdWord p x)
  have he : booleanDAGValue (booleanRootRound w i p).graph x ((booleanRootRound w i p).output 0)=
      booleanWordCondSubResult c a b (Fin.last c) := by
    change booleanDAGValue (booleanDAGSplice (booleanRootProduct w i p).graph (booleanRootCompareSource w i p)
        (booleanWordCondSubDAG c)) x
      (booleanSpliceSource (booleanRootCompareSource w i p) (booleanWordCondSubSelect c (Fin.last c))) = _
    rw [boolean_dag_splice_value]
    change booleanDAGValue (booleanWordCondSubDAG c)
      (fun j => booleanDAGValue (booleanRootProduct w i p).graph x
        (booleanRootPair c (booleanRootTargetPad w i p) (booleanRootProductPad w i p) j))
      (booleanWordCondSubSelect c (Fin.last c)) = _
    rw [rt_pair_map,rt_target_pad_word w i p x hz,rt_product_pad_word w i p x hz]
    rfl
  rw [he,(boolean_word_cond_sub_value c a b).1]
  dsimp only [a,b]
  have ht : 2*(i+1)+w ≤ c := by
    have hv : w+2*(i+1) ≤ c := Nat.le_max_right _ _
    omega
  have hp : 2*booleanRootProductWidth w i ≤ c := Nat.le_max_left _ _
  rw [rt_shift_value _ _ _ ht,rt_pad_value _ _ hp,rt_product_value w i p x hz h1,
    Nat.mul_comm ((2:ℕ)^(2*(i+1))) (booleanWordLSBValue w (booleanWordAdderLeft w x))]

/-- With correct constant vertices, a root round prepends its comparison result to the current
root word. -/
private theorem rt_round_word (w i : ℕ) (p : BooleanDAGRootState w i) (x : Reg (2*w))
    (hz : booleanDAGValue p.graph x p.zero=false) (h1 : booleanDAGValue p.graph x p.one=true) :
    rtWord (booleanRootRound w i p) x=Fin.cons
      (decide ((2*booleanWordLSBValue i (rtWord p x)+1)^2*booleanWordLSBValue w (booleanWordAdderRight w x) ≤
        booleanWordLSBValue w (booleanWordAdderLeft w x)*2^(2*(i+1)))) (rtWord p x) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact rt_round_flag w i p x hz h1
  · exact rt_round_old w i p x (p.output j)

/-- The Boolean root circuit result represents `booleanRootApprox` of the two unsigned input
values. -/
theorem boolean_root_value (w k : ℕ) (x : Reg (2*w)) :
    booleanWordLSBValue k (booleanRootResult w k x) =
      booleanRootApprox (booleanWordLSBValue w (booleanWordAdderLeft w x))
        (booleanWordLSBValue w (booleanWordAdderRight w x)) k := by
  change booleanWordLSBValue k (rtWord (booleanRootPrefix w k) x)=_
  induction k with
  | zero => simp [boolean_word_lsb_value,booleanRootApprox]
  | succ k ih =>
    have hc := boolean_root_constants w k x
    change booleanWordLSBValue (k+1) (rtWord (booleanRootRound w k (booleanRootPrefix w k)) x)=_
    rw [rt_round_word w k (booleanRootPrefix w k) x hc.1 hc.2,rt_cons_value]
    simp only [ih,booleanRootApprox]
    split_ifs <;> simp_all [Nat.add_comm]
    omega

/-- A root round adds at most `128*(w+i+2)^2` nodes. -/
private theorem rt_round_nodes (w i : ℕ) (p : BooleanDAGRootState w i) :
    (booleanRootRound w i p).nodes ≤ p.nodes+128*(w+i+2)^2 := by
  let T := w+i+2
  let u := booleanRootProductWidth w i
  let c := booleanRootCompareWidth w i
  have hu : u ≤ 2*T := by change max (2*(i+1)) w ≤ 2*T; apply max_le <;> dsimp only [T] <;> omega
  have hc : c ≤ 4*T := by
    change max (2*u) (w+2*(i+1)) ≤ 4*T; apply max_le <;> dsimp only [T] at * <;> omega
  have hi : i+1 ≤ T := by dsimp only [T]; omega
  have hs := (boolean_word_mul_resources (i+1)).1
  have hp := (boolean_word_mul_resources u).1
  have hi2 := Nat.pow_le_pow_left hi 2
  have hu2 := Nat.pow_le_pow_left hu 2
  have hT : 1 ≤ T := by dsimp only [T]; omega
  have hTT : T ≤ T^2 := by nlinarith [Nat.mul_le_mul_left T hT]
  have hTT1 : 1 ≤ T^2 := by nlinarith
  change p.nodes+(booleanWordMulProgram (i+1)).nodes+(booleanWordMulProgram u).nodes+(7*c+1+3*c+1) ≤
    p.nodes+128*T^2
  nlinarith

/-- The root program has at most `2+128*k*(w+k+1)^2` nodes. -/
private theorem rt_nodes (w k : ℕ) : (booleanRootProgram w k).nodes ≤ 2+128*k*(w+k+1)^2 := by
  change (booleanRootPrefix w k).nodes ≤ _
  induction k with
  | zero => simp [booleanRootPrefix,booleanRootStart]
  | succ k ih =>
    have hr := rt_round_nodes w k (booleanRootPrefix w k)
    have hp := Nat.mul_le_mul_left (128*k) (Nat.pow_le_pow_left (show w+k+1 ≤ w+(k+1)+1 by omega) 2)
    change (booleanRootRound w k (booleanRootPrefix w k)).nodes ≤ _
    nlinarith

/-- Bounds the root program node, gate, and register counts and proves legality and zero oracle
queries for its reflection compilation. -/
theorem boolean_root_resources (w k : ℕ) :
    let C := 2+128*k*(w+k+1)^2
    let p := booleanRootProgram w k
    let gs := booleanDAGSteps p.graph p.output
    p.nodes ≤ C ∧ reflectionLegal gs ∧ gs.length ≤ 30*C+k ∧ QueryCount (reflectionCompile gs)=0 ∧
      GateCount (reflectionCompile gs)=gs.length ∧ 2*w+p.nodes+k ≤ 2*w+C+k := by
  let C := 2+128*k*(w+k+1)^2
  let p := booleanRootProgram w k
  have hn := rt_nodes w k
  change p.nodes ≤ C at hn
  have h := boolean_dag_resources p.graph p.output
  refine ⟨hn,h.1,?_,h.2.2.1,h.2.2.2,?_⟩
  · change (booleanDAGSteps p.graph p.output).length ≤ 30*C+k
    exact h.2.1.trans (by omega)
  · change 2*w+p.nodes+k ≤ 2*w+C+k
    omega

/-- On basis states, the compiled root program XORs the root result into the output register. -/
theorem boolean_root_basis (w k : ℕ) (x : Reg (2*w)) (y : Reg k) :
    let p := booleanRootProgram w k
    Run (1 : Matrix (Reg (2*w+p.nodes+k)) (Reg (2*w+p.nodes+k)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (Ket (booleanDAGInput (2*w) p.nodes k x y)) =
      Ket (booleanDAGInput (2*w) p.nodes k x (fun j => y j ^^ booleanRootResult w k x j)) := by
  exact boolean_dag_basis (booleanRootProgram w k).graph (booleanRootProgram w k).output x y

/-- On arbitrary embedded states, the compiled root program coherently XORs the root result into
the output register. -/
theorem boolean_root_coherent (w k : ℕ) (ψ : QState (Reg (2*w) × Reg k)) :
    let p := booleanRootProgram w k
    Run (1 : Matrix (Reg (2*w+p.nodes+k)) (Reg (2*w+p.nodes+k)) ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output)) (booleanDAGEmbed (2*w) p.nodes k ψ) =
      ∑ xy, ψ xy • Ket (booleanDAGInput (2*w) p.nodes k xy.1 (fun j => xy.2 j ^^ booleanRootResult w k xy.1 j)) := by
  exact boolean_dag_coherent (booleanRootProgram w k).graph (booleanRootProgram w k).output ψ

end QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
