import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketStepValue
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual actual expression-source inputs and exact actual
cross-product difference. This consumes part one's literal midpoint theorem. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram booleanSignedExprProgram

def originalWeightBits (w b : ℕ) (x : Reg (inputWidth w b)) (s : Fin 2) : Reg (w+1) :=
  fun j => x ⟨s.val*(w+1)+j.val,by
    have := s.isLt
    have := j.isLt
    unfold inputWidth
    nlinarith⟩

def originalWeight (w b : ℕ) (x : Reg (inputWidth w b)) (s : Fin 2) : ℤ :=
  decode w (originalWeightBits w b x s)

theorem withCosine_original (w b qe : ℕ) (x : Reg (inputWidth w b))
    (j : Fin (inputWidth w b)) :
    word (withCosine w b qe) x ⟨j.val,by have := j.isLt; omega⟩=x j := by
  calc
    _ = word (sum w b) x ⟨j.val,by have := j.isLt; omega⟩ := by
      exact appendKeep_old (sum w b) (cosineSource w b qe)
        (q1CosWordProgram (2^b) (2^b).size qe) x
        ⟨j.val,by have := j.isLt; omega⟩
    _ = word (initial w b) x j := by
      unfold sum
      exact appendKeep_old _ _ _ x j
    _ = x j := initial_word w b x j

theorem withCosine_zero (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    booleanDAGValue (withCosine w b qe).graph x (withCosine w b qe).zero=false := by
  unfold withCosine
  rw [appendKeep_zero,sum_zero]

def actualExpressionInput (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    Reg (3*(arithmeticWidth w qe+1)) :=
  fun j => booleanDAGValue (withCosine w b qe).graph x (expressionSource w b qe j)

/-- Padding commutes with evaluation on the actual selectors, including sign.
This lemma uses the actual false-node theorem rather than a provided zero bit. -/
theorem eval_padTo {M K a v : ℕ} (g : BooleanDAG M K) (x : Reg M)
    (hav : a≤v) (z : Fin (M+K)) (hz : booleanDAGValue g x z=false)
    (r : Fin (a+1) → Fin (M+K)) :
    (fun j => booleanDAGValue g x (booleanSignedWordPadTo a v hav z r j)) =
      booleanSignedWordPadTo a v hav false (fun j => booleanDAGValue g x (r j)) := by
  funext j
  dsimp only [booleanSignedWordPadTo,booleanSignedWordPad]
  split_ifs <;> first | rfl | exact hz

theorem actualExpressionInput_value (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    let v := booleanSignedExprInputValue (arithmeticWidth w qe) (actualExpressionInput w b qe x)
    v 0=originalWeight w b x 0 ∧ v 1=originalWeight w b x 1 ∧
      v 2=q1AngleCosineNumerator (2^b) (midpointIndex w b x) qe qe qe := by
  let p := withCosine w b qe
  let v := arithmeticWidth w qe
  have hz := withCosine_zero w b qe x
  have hweight (s : Fin 2) :
      (fun j => booleanDAGValue p.graph x (weightWord w b qe s j)) =
        originalWeightBits w b x s := by
    funext j
    unfold weightWord originalWeightBits
    change word (withCosine w b qe) x _ = _
    exact withCosine_original w b qe x
      ⟨s.val*(w+1)+j.val,by
        have := s.isLt
        have := j.isLt
        unfold inputWidth
        nlinarith⟩
  have hcos : (fun j => booleanDAGValue p.graph x (cosineWord w b qe j)) =
      actualCosineBits w b qe x := rfl
  have hpad0 := eval_padTo (v:=v) p.graph x
    (show w≤v from Nat.le_max_left _ _) p.zero hz (weightWord w b qe 0)
  have hpad1 := eval_padTo (v:=v) p.graph x
    (show w≤v from Nat.le_max_left _ _) p.zero hz (weightWord w b qe 1)
  have hpad2 := eval_padTo (v:=v) p.graph x
    (show qe+1≤v from Nat.le_max_right _ _) p.zero hz (cosineWord w b qe)
  rw [hweight] at hpad0 hpad1
  rw [hcos] at hpad2
  have h0 : (fun j : Fin (v+1) => actualExpressionInput w b qe x
      ⟨j.val,by have := j.isLt; omega⟩) =
      booleanSignedWordPadTo w v (Nat.le_max_left _ _) false (originalWeightBits w b x 0) := by
    calc
      _ = (fun j : Fin (v+1) => booleanDAGValue p.graph x
          (booleanSignedWordPadTo w v (Nat.le_max_left _ _) p.zero
            (weightWord w b qe 0) j)) := by
        funext j
        dsimp only [actualExpressionInput,expressionSource]
        rw [dif_pos j.isLt]
      _ = _ := hpad0
  have h1 : (fun j : Fin (v+1) => actualExpressionInput w b qe x
      ⟨v+1+j.val,by have := j.isLt; omega⟩) =
      booleanSignedWordPadTo w v (Nat.le_max_left _ _) false (originalWeightBits w b x 1) := by
    calc
      _ = (fun j : Fin (v+1) => booleanDAGValue p.graph x
          (booleanSignedWordPadTo w v (Nat.le_max_left _ _) p.zero
            (weightWord w b qe 1) j)) := by
        funext j
        dsimp only [actualExpressionInput,expressionSource]
        rw [dif_neg (by have := j.isLt; omega),dif_pos (by have := j.isLt; omega)]
        congr 1
        congr 1
        apply Fin.ext
        change v+1+j.val-(v+1)=j.val
        omega
      _ = _ := hpad1
  have h2 : (fun j : Fin (v+1) => actualExpressionInput w b qe x
      ⟨2*(v+1)+j.val,by have := j.isLt; omega⟩) =
      booleanSignedWordPadTo (qe+1) v (Nat.le_max_right _ _) false (actualCosineBits w b qe x) := by
    calc
      _ = (fun j : Fin (v+1) => booleanDAGValue p.graph x
          (booleanSignedWordPadTo (qe+1) v (Nat.le_max_right _ _) p.zero
            (cosineWord w b qe) j)) := by
        funext j
        dsimp only [actualExpressionInput,expressionSource]
        rw [dif_neg (by have := j.isLt; omega),dif_neg (by have := j.isLt; omega)]
        congr 1
        congr 1
        apply Fin.ext
        change 2*(v+1)+j.val-2*(v+1)=j.val
        omega
      _ = _ := hpad2
  have hd0 : decode v (fun j => actualExpressionInput w b qe x
      ⟨j.val,by have := j.isLt; omega⟩)=originalWeight w b x 0 := by
    rw [h0,padTo_value]
    rfl
  have hd1 : decode v (fun j => actualExpressionInput w b qe x
      ⟨v+1+j.val,by have := j.isLt; omega⟩)=originalWeight w b x 1 := by
    rw [h1,padTo_value]
    rfl
  have hd2 : decode v (fun j => actualExpressionInput w b qe x
      ⟨2*(v+1)+j.val,by have := j.isLt; omega⟩)=
      q1AngleCosineNumerator (2^b) (midpointIndex w b x) qe qe qe := by
    rw [h2,padTo_value,actualCosine_value]
  refine ⟨?_,?_,?_⟩
  · simpa [booleanSignedExprInputValue,decode] using hd0
  · simpa [booleanSignedExprInputValue,decode] using hd1
  · simpa [booleanSignedExprInputValue,decode] using hd2

def actualDifferenceBits (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    Reg (expressionWidth w qe+1) :=
  fun j => word (withDifference w b qe) x
    ⟨beforeDifference w b qe+j.val,by have := j.isLt; unfold beforeDifference; omega⟩

theorem actualDifferenceBits_word (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    actualDifferenceBits w b qe x =
      booleanSignedExprResult (arithmeticWidth w qe) (differenceExpr qe) (actualExpressionInput w b qe x) := by
  funext j
  unfold actualDifferenceBits beforeDifference withDifference
  rw [appendKeep_new]
  rfl

/-- All weights and A are read from original input / actual native midpoint
cosine, so no caller-supplied midpoint, cosine or comparison is a premise. -/
theorem actualDifference_value (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    let w0 := originalWeight w b x 0
    let w2 := originalWeight w b x 1
    let A := q1AngleCosineNumerator (2^b) (midpointIndex w b x) qe qe qe
    decode (expressionWidth w qe) (actualDifferenceBits w b qe x) =
      A^2*(2*w0+w2)-(2:ℤ)^(2*qe)*(2*w0) := by
  have hv := actualExpressionInput_value w b qe x
  rw [actualDifferenceBits_word]
  change booleanSignedExprValue (arithmeticWidth w qe) (differenceExpr qe)
    (actualExpressionInput w b qe x)=_
  rw [boolean_signed_expr_value]
  simp only [differenceExpr,booleanSignedExprEval,hv.1,hv.2.1,hv.2.2]
  ring

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
