import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketStepData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWord
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGSignedExpression
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGDivider
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Midpoint and native cosine readback: original bits -> actual midpoint ->
actual native cosine integer. No supplied intermediate arithmetic values. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
open Qatlib Matrix
open scoped BigOperators
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram booleanSignedExprProgram

def word {M O : ℕ} (p : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue p.graph x (p.output j)

def decode (v : ℕ) (a : Reg (v+1)) : ℤ :=
  booleanWordSignedValue v (fun j => a j.castSucc) (a (Fin.last v))

theorem appendKeep_old {M O m o : ℕ} (p : BooleanDAGWord M O)
    (r : Fin m → Fin (M+p.nodes)) (h : BooleanDAGWord m o)
    (x : Reg M) (j : Fin O) :
    word (appendKeep p r h) x ⟨j.val,by have := j.isLt; omega⟩ = word p x j := by
  dsimp only [word,appendKeep]
  rw [dif_pos j.isLt]
  exact boolean_dag_splice_prefix _ _ _ _ _

theorem appendKeep_new {M O m o : ℕ} (p : BooleanDAGWord M O)
    (r : Fin m → Fin (M+p.nodes)) (h : BooleanDAGWord m o)
    (x : Reg M) (j : Fin o) :
    word (appendKeep p r h) x ⟨O+j.val,by have := j.isLt; omega⟩ =
      word h (fun t => booleanDAGValue p.graph x (r t)) j := by
  dsimp only [word,appendKeep]
  rw [dif_neg (by omega)]
  simpa only [Nat.add_sub_cancel_left,booleanDAGAppendWord,Fin.eta] using
    (boolean_dag_splice_value p.graph r h.graph x (h.output j))

theorem appendKeep_zero {M O m o : ℕ} (p : BooleanDAGWord M O)
    (r : Fin m → Fin (M+p.nodes)) (h : BooleanDAGWord m o) (x : Reg M) :
    booleanDAGValue (appendKeep p r h).graph x (appendKeep p r h).zero =
      booleanDAGValue p.graph x p.zero := by
  exact boolean_dag_splice_prefix _ _ _ _ _

theorem initial_word (w b : ℕ) (x : Reg (inputWidth w b)) (j : Fin (inputWidth w b)) :
    word (initial w b) x j=x j := by
  change booleanDAGValue (.snoc .nil (.constant false)) x j.castSucc=x j
  simp [booleanDAGValue]

theorem initial_zero (w b : ℕ) (x : Reg (inputWidth w b)) :
    booleanDAGValue (initial w b).graph x (initial w b).zero=false := by
  change booleanDAGValue (.snoc .nil (.constant false)) x (Fin.last (inputWidth w b))=false
  simp [booleanDAGValue,booleanNodeValue]

theorem sum_zero (w b : ℕ) (x : Reg (inputWidth w b)) :
    booleanDAGValue (sum w b).graph x (sum w b).zero=false := by
  unfold sum
  rw [appendKeep_zero]
  exact initial_zero w b x

def lowerInput (w b : ℕ) (x : Reg (inputWidth w b)) : Reg b :=
  fun j => x ⟨2*(w+1)+j.val,by have := j.isLt; unfold inputWidth; omega⟩

def upperInput (w b : ℕ) (x : Reg (inputWidth w b)) : Reg b :=
  fun j => x ⟨2*(w+1)+b+j.val,by have := j.isLt; unfold inputWidth; omega⟩

def sumBits (w b : ℕ) (x : Reg (inputWidth w b)) : Reg (b+1) :=
  fun j => word (sum w b) x ⟨inputWidth w b+j.val,by have := j.isLt; omega⟩

theorem sumBits_word (w b : ℕ) (x : Reg (inputWidth w b)) :
    sumBits w b x = booleanWordAdderResult b (lowerInput w b x) (upperInput w b x) := by
  funext j
  unfold sumBits sum
  rw [appendKeep_new]
  unfold word adderWord booleanWordAdderResult
  congr 2
  funext t
  have hp : (initial w b).output
      ⟨2*(w+1)+t.val,by have := t.isLt; unfold inputWidth; omega⟩ =
      (⟨2*(w+1)+t.val,by have := t.isLt; unfold inputWidth; omega⟩ :
        Fin (inputWidth w b+(initial w b).nodes)) := rfl
  change word (initial w b) x
    ⟨2*(w+1)+t.val,by have := t.isLt; unfold inputWidth; omega⟩ = _
  rw [initial_word]
  unfold booleanWordAdderInput lowerInput upperInput
  split_ifs with ht
  · rfl
  · congr 1
    apply Fin.ext
    change 2*(w+1)+t.val = 2*(w+1)+b+(t.val-b)
    omega

theorem sumBits_value (w b : ℕ) (x : Reg (inputWidth w b)) :
    booleanWordLSBValue (b+1) (sumBits w b x) =
      booleanWordLSBValue b (lowerInput w b x)+booleanWordLSBValue b (upperInput w b x) := by
  rw [sumBits_word]
  exact boolean_word_adder_value _ _ _

theorem lsb_cons (b : ℕ) (a : Reg (b+1)) :
    booleanWordLSBValue (b+1) a =
      (if a 0 then 1 else 0)+2*booleanWordLSBValue b (fun j => a j.succ) := by
  rw [boolean_word_lsb_value,Fin.sum_univ_succ,boolean_word_lsb_value,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.val_succ,pow_succ]
  ring

theorem lsb_drop (b : ℕ) (a : Reg (b+1)) :
    booleanWordLSBValue b (fun j => a j.succ)=booleanWordLSBValue (b+1) a/2 := by
  have h := lsb_cons b a
  cases ha : a 0 <;> simp only [ha,Bool.false_eq_true,ite_false,ite_true] at h <;> omega

theorem lsb_snoc_false (b : ℕ) (a : Reg b) :
    booleanWordLSBValue (b+1) (Fin.snoc a false)=booleanWordLSBValue b a := by
  rw [boolean_word_lsb_value,Fin.sum_univ_castSucc,boolean_word_lsb_value]
  simp

theorem lsb_injective (b : ℕ) : Function.Injective (booleanWordLSBValue b) := by
  intro a c h
  have he : bitVecEquiv b (fun j => a (Fin.rev j)) =
      bitVecEquiv b (fun j => c (Fin.rev j)) := Fin.ext h
  have hf := (bitVecEquiv b).injective he
  funext j
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev j)

def midpointBits (w b : ℕ) (x : Reg (inputWidth w b)) : Reg b :=
  fun j => sumBits w b x j.succ

def midpointIndex (w b : ℕ) (x : Reg (inputWidth w b)) : Fin (2^b) :=
  bitVecEquiv b (fun j => midpointBits w b x (Fin.rev j))

theorem midpoint_value (w b : ℕ) (x : Reg (inputWidth w b)) :
    (midpointIndex w b x).val =
      (booleanWordLSBValue b (lowerInput w b x)+booleanWordLSBValue b (upperInput w b x))/2 := by
  change booleanWordLSBValue b (midpointBits w b x)=_
  unfold midpointBits
  rw [lsb_drop,sumBits_value]

def actualCosineInput (w b qe : ℕ) (x : Reg (inputWidth w b)) : Reg (2^b).size :=
  fun j => booleanDAGValue (sum w b).graph x (cosineSource w b qe j)

theorem actualCosineInput_bits (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    actualCosineInput w b qe x =
      (fun j : Fin (2^b).size => if hj : j.val<b then
        midpointBits w b x ⟨j.val,hj⟩ else false) := by
  funext j
  unfold actualCosineInput cosineSource
  split_ifs with hj
  · rfl
  · exact sum_zero w b x

theorem actualCosineInput_literal (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    actualCosineInput w b qe x =
      booleanWordEncode (2^b).size (midpointIndex w b x).val := by
  apply lsb_injective
  rw [boolean_word_encode_value]
  have hm := (midpointIndex w b x).isLt
  have hwide : (midpointIndex w b x).val<2^((2^b).size) := by
    rw [Nat.size_pow,pow_succ]
    omega
  rw [Nat.mod_eq_of_lt hwide]
  have he : actualCosineInput w b qe x =
      (fun j : Fin (2^b).size => if hj : j.val<b then
        midpointBits w b x ⟨j.val,hj⟩ else false) := actualCosineInput_bits w b qe x
  rw [he]
  rw [Nat.size_pow]
  have hs : (fun j : Fin (b+1) => if hj : j.val<b then
        midpointBits w b x ⟨j.val,hj⟩ else false) = Fin.snoc (midpointBits w b x) false := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp
    · simp [k.isLt]
  rw [hs,lsb_snoc_false]
  rfl

def actualCosineBits (w b qe : ℕ) (x : Reg (inputWidth w b)) : Reg (qe+2) :=
  fun j => word (withCosine w b qe) x
    ⟨inputWidth w b+(b+1)+j.val,by have := j.isLt; omega⟩

theorem actualCosineBits_word (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    actualCosineBits w b qe x =
      q1CosWordResult (2^b) (2^b).size qe (actualCosineInput w b qe x) := by
  funext j
  unfold actualCosineBits withCosine
  rw [appendKeep_new]
  rfl

theorem actualCosine_value (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    decode (qe+1) (actualCosineBits w b qe x) =
      q1AngleCosineNumerator (2^b) (midpointIndex w b x) qe qe qe := by
  rw [actualCosineBits_word,actualCosineInput_literal]
  exact q1_cos_word_label (2^b) (midpointIndex w b x) qe

/-! Public narrow arithmetic bridges used by the remaining expression/keep proof. -/
theorem padTo_value (a v : ℕ) (hav : a≤v) (x : Reg (a+1)) :
    decode v (booleanSignedWordPadTo a v hav false x)=decode a x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hav
  have he : booleanSignedWordPadTo a (a+d) (by omega) false x =
      booleanSignedWordPad a d false x := by
    funext j
    dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
    split_ifs <;> first | rfl | omega
  rw [he]
  exact boolean_signed_word_pad_value a d x

theorem nonzeroKernel_value (v : ℕ) (x : Reg (2*v)) :
    word (q1CosWordNonzeroKernel v) x 0 =
      decide (0<booleanWordLSBValue v (booleanWordAdderRight v x)) := by
  exact (boolean_word_div_prefix v 0 (by omega) x).2.1

theorem negative_zero_safe (v : ℕ) (a : Reg (v+1)) :
    (!(a (Fin.last v) && decide (0<booleanWordLSBValue v (fun j => a j.castSucc)))) =
      decide (0≤decode v a) := by
  unfold decode booleanWordSignedValue
  cases hs : a (Fin.last v) <;>
    by_cases hz : booleanWordLSBValue v (fun j => a j.castSucc)=0 <;>
    simp [hz,Nat.pos_iff_ne_zero]

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
