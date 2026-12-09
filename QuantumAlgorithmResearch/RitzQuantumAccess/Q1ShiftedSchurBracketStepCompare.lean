import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketStepExpression
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual actual OR reduction and negative-zero-safe
comparison, with the actual literal cosine from parts one/two. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram booleanSignedExprProgram

def actualNonzero (w b qe : ℕ) (x : Reg (inputWidth w b)) : Bool :=
  word (withNonzero w b qe) x
    ⟨beforeDifference w b qe+(expressionWidth w qe+1),by omega⟩

theorem actualNonzero_value (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    actualNonzero w b qe x =
      decide (0<booleanWordLSBValue (expressionWidth w qe)
        (fun j => actualDifferenceBits w b qe x j.castSucc)) := by
  have hread := appendKeep_new (withDifference w b qe) (nonzeroSource w b qe)
    (q1CosWordNonzeroKernel (expressionWidth w qe)) x (0 : Fin 1)
  have hread' : actualNonzero w b qe x =
      word (q1CosWordNonzeroKernel (expressionWidth w qe))
        (fun t => booleanDAGValue (withDifference w b qe).graph x (nonzeroSource w b qe t)) 0 := by
    simpa only [actualNonzero,withNonzero,beforeDifference,Fin.val_zero,Nat.add_zero] using hread
  rw [hread',nonzeroKernel_value]
  apply congrArg (fun z : Reg (expressionWidth w qe) => decide (0<booleanWordLSBValue (expressionWidth w qe) z))
  funext j
  unfold booleanWordAdderRight nonzeroSource actualDifferenceBits
  have hj := j.isLt
  simp only [show ¬expressionWidth w qe+j.val<expressionWidth w qe from by omega,
    Nat.add_sub_cancel_left]
  rfl

theorem nonnegativeKernel_word (x : Reg 2) :
    word nonnegativeKernel x 0 = !(x 0 && x 1) := by
  rfl

def actualKeep (w b qe : ℕ) (x : Reg (inputWidth w b)) : Bool :=
  word (withKeep w b qe) x ⟨beforeMux w b qe-1,by unfold beforeMux; omega⟩

theorem actualKeep_decoded (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    actualKeep w b qe x =
      decide (0≤decode (expressionWidth w qe) (actualDifferenceBits w b qe x)) := by
  let V := expressionWidth w qe
  let B := beforeDifference w b qe
  have hindex : beforeMux w b qe-1=B+(V+1)+1 := by unfold beforeMux B V; omega
  unfold actualKeep
  have hi : (⟨beforeMux w b qe-1,by unfold beforeMux; omega⟩ :
      Fin (beforeDifference w b qe+(expressionWidth w qe+1)+1+1)) =
      ⟨B+(V+1)+1,by omega⟩ := Fin.ext hindex
  rw [hi]
  let r : Fin 2 → Fin (inputWidth w b+(withNonzero w b qe).nodes) := fun j =>
    if j.val=0 then (withNonzero w b qe).output ⟨B+V,by omega⟩
    else (withNonzero w b qe).output ⟨B+(V+1),by omega⟩
  have hread := appendKeep_new (withNonzero w b qe) r nonnegativeKernel x (0 : Fin 1)
  have hread' : word (withKeep w b qe) x ⟨B+(V+1)+1,by omega⟩ =
      word nonnegativeKernel
        (fun t => booleanDAGValue (withNonzero w b qe).graph x (r t)) 0 := by
    simpa only [withKeep,r,B,V,Fin.val_zero,Nat.add_zero] using hread
  rw [hread',nonnegativeKernel_word]
  have hsign : booleanDAGValue (withNonzero w b qe).graph x
      ((withNonzero w b qe).output ⟨B+V,by omega⟩) =
        actualDifferenceBits w b qe x (Fin.last V) := by
    change word (withNonzero w b qe) x ⟨B+V,by omega⟩ = _
    unfold withNonzero
    exact appendKeep_old (withDifference w b qe) (nonzeroSource w b qe)
      (q1CosWordNonzeroKernel (expressionWidth w qe)) x
      ⟨B+V,by dsimp only [B,V,beforeDifference]; omega⟩
  have hnz : booleanDAGValue (withNonzero w b qe).graph x
      ((withNonzero w b qe).output ⟨B+(V+1),by omega⟩) = actualNonzero w b qe x := rfl
  dsimp only [r,Fin.val_zero,Fin.val_one,ite_true,ite_false,reduceCtorEq]
  change (!(booleanDAGValue (withNonzero w b qe).graph x
      ((withNonzero w b qe).output ⟨B+V,by omega⟩) &&
    booleanDAGValue (withNonzero w b qe).graph x
      ((withNonzero w b qe).output ⟨B+(V+1),by omega⟩))) = _
  rw [hsign,hnz,actualNonzero_value]
  exact negative_zero_safe V (actualDifferenceBits w b qe x)

/-- The actual keep bit compares the actual midpoint native-cosine cross
product and the actual original signed weights. No intermediate promises. -/
theorem actualKeep_value (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    let w0 := originalWeight w b x 0
    let w2 := originalWeight w b x 1
    let A := q1AngleCosineNumerator (2^b) (midpointIndex w b x) qe qe qe
    actualKeep w b qe x = decide ((2:ℤ)^(2*qe)*(2*w0)≤A^2*(2*w0+w2)) := by
  dsimp only
  rw [actualKeep_decoded,actualDifference_value]
  simp only [sub_nonneg]

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
