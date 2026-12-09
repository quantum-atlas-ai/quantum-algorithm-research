import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurBracketStepCompare
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual same actual muxes, final same-frame mathematical
step readback. The closed comparison theorem has no intermediate promises. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
open Matrix
set_option autoImplicit false
attribute [local irreducible] q1CosWordProgram booleanSignedExprProgram

theorem withKeep_prior (w b qe : ℕ) (x : Reg (inputWidth w b))
    (j : Fin (beforeDifference w b qe)) :
    word (withKeep w b qe) x ⟨j.val,by have := j.isLt; simp only [beforeDifference] at *; omega⟩ =
      word (withCosine w b qe) x j := by
  calc
    _ = word (withNonzero w b qe) x
        ⟨j.val,by have := j.isLt; omega⟩ := by
      unfold withKeep
      exact appendKeep_old _ _ _ x ⟨j.val,by have := j.isLt; omega⟩
    _ = word (withDifference w b qe) x
        ⟨j.val,by have := j.isLt; simp only [beforeDifference] at *; omega⟩ := by
      unfold withNonzero
      exact appendKeep_old _ _ _ x ⟨j.val,by have := j.isLt; omega⟩
    _ = word (withCosine w b qe) x j := by
      unfold withDifference
      exact appendKeep_old _ _ _ x j

theorem withKeep_original (w b qe : ℕ) (x : Reg (inputWidth w b))
    (j : Fin (inputWidth w b)) :
    word (withKeep w b qe) x ⟨j.val,by have := j.isLt; simp only [beforeDifference] at *; omega⟩=x j := by
  calc
    _ = word (withCosine w b qe) x
        ⟨j.val,by have := j.isLt; omega⟩ :=
      withKeep_prior w b qe x ⟨j.val,by have := j.isLt; simp only [beforeDifference] at *; omega⟩
    _ = x j := withCosine_original w b qe x j

theorem withKeep_midpoint (w b qe : ℕ) (x : Reg (inputWidth w b)) (j : Fin b) :
    word (withKeep w b qe) x
      ⟨inputWidth w b+j.val+1,by have := j.isLt; simp only [beforeDifference] at *; omega⟩ =
      midpointBits w b x j := by
  calc
    _ = word (withCosine w b qe) x
        ⟨inputWidth w b+j.val+1,by have := j.isLt; omega⟩ :=
      withKeep_prior w b qe x
        ⟨inputWidth w b+j.val+1,by have := j.isLt; simp only [beforeDifference] at *; omega⟩
    _ = word (sum w b) x
        ⟨inputWidth w b+j.val+1,by have := j.isLt; omega⟩ := by
      unfold withCosine
      exact appendKeep_old _ _ _ x ⟨inputWidth w b+j.val+1,by have := j.isLt; omega⟩
    _ = midpointBits w b x j := rfl

theorem muxWord_word (b : ℕ) (a c : Reg b) (s : Bool) :
    word (muxWord b) (booleanWordMuxInput b a c s)=if s then a else c := by
  have hinput (x : Reg (2*b+1)) :
      (fun j : Fin (2*b+1) => booleanDAGValue
        (.snoc .nil (.constant false)) x
        (⟨j.val,by have := j.isLt; omega⟩ : Fin (2*b+1+1))) = x := by
    funext j
    change booleanDAGValue (.snoc .nil (.constant false)) x j.castSucc=x j
    simp [booleanDAGValue]
  have hword : word (muxWord b) (booleanWordMuxInput b a c s)=booleanWordMuxResult b a c s := by
    funext j
    unfold word muxWord
    rw [boolean_dag_splice_value]
    rw [hinput]
    rfl
  rw [hword,boolean_word_mux_value]

def actualLowerSource (w b qe : ℕ) (x : Reg (inputWidth w b)) : Reg (2*b+1) :=
  fun j => booleanDAGValue (withKeep w b qe).graph x (lowerSource w b qe j)

theorem actualLowerSource_value (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    actualLowerSource w b qe x = booleanWordMuxInput b (midpointBits w b x)
      (lowerInput w b x) (actualKeep w b qe x) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · dsimp only [actualLowerSource,lowerSource]
    simp only [Fin.val_last,dif_neg (show ¬2*b<b from by omega),
      dif_neg (show ¬2*b<2*b from by omega)]
    change actualKeep w b qe x = booleanWordMuxInput b (midpointBits w b x)
      (lowerInput w b x) (actualKeep w b qe x) (Fin.last (2*b))
    simp only [booleanWordMuxInput,Fin.snoc_last]
  · have hkLt := k.isLt
    rw [booleanWordMuxInput,Fin.snoc_castSucc]
    dsimp only [booleanWordAdderInput,actualLowerSource,lowerSource,Fin.val_castSucc]
    by_cases hk : k.val<b
    · simp only [dif_pos hk]
      change word (withKeep w b qe) x _ = midpointBits w b x ⟨k.val,hk⟩
      exact withKeep_midpoint w b qe x ⟨k.val,hk⟩
    · simp only [dif_neg hk,dif_pos hkLt]
      change word (withKeep w b qe) x _ =
        x ⟨2*(w+1)+(k.val-b),by dsimp only [inputWidth]; omega⟩
      exact withKeep_original w b qe x
        ⟨2*(w+1)+(k.val-b),by dsimp only [inputWidth]; omega⟩

theorem withLower_prior (w b qe : ℕ) (x : Reg (inputWidth w b))
    (j : Fin (beforeMux w b qe)) :
    word (withLower w b qe) x ⟨j.val,by have := j.isLt; omega⟩=word (withKeep w b qe) x j := by
  unfold withLower
  exact appendKeep_old _ _ _ x j

def actualUpperSource (w b qe : ℕ) (x : Reg (inputWidth w b)) : Reg (2*b+1) :=
  fun j => booleanDAGValue (withLower w b qe).graph x (upperSource w b qe j)

theorem actualUpperSource_value (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    actualUpperSource w b qe x = booleanWordMuxInput b (upperInput w b x)
      (midpointBits w b x) (actualKeep w b qe x) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · dsimp only [actualUpperSource,upperSource]
    simp only [Fin.val_last,dif_neg (show ¬2*b<b from by omega),
      dif_neg (show ¬2*b<2*b from by omega)]
    change word (withLower w b qe) x
      ⟨beforeMux w b qe-1,by dsimp only [beforeMux]; omega⟩ = _
    rw [withLower_prior w b qe x
      ⟨beforeMux w b qe-1,by dsimp only [beforeMux]; omega⟩]
    change actualKeep w b qe x = booleanWordMuxInput b (upperInput w b x)
      (midpointBits w b x) (actualKeep w b qe x) (Fin.last (2*b))
    simp only [booleanWordMuxInput,Fin.snoc_last]
  · have hkLt := k.isLt
    rw [booleanWordMuxInput,Fin.snoc_castSucc]
    dsimp only [booleanWordAdderInput,actualUpperSource,upperSource,Fin.val_castSucc]
    by_cases hk : k.val<b
    · simp only [dif_pos hk]
      change word (withLower w b qe) x _ =
        x ⟨2*(w+1)+b+k.val,by dsimp only [inputWidth]; omega⟩
      calc
        _ = word (withKeep w b qe) x
            ⟨2*(w+1)+b+k.val,by dsimp only [beforeMux,beforeDifference,inputWidth]; omega⟩ :=
          withLower_prior w b qe x
            ⟨2*(w+1)+b+k.val,by dsimp only [beforeMux,beforeDifference,inputWidth]; omega⟩
        _ = _ := withKeep_original w b qe x
            ⟨2*(w+1)+b+k.val,by dsimp only [inputWidth]; omega⟩
    · simp only [dif_neg hk,dif_pos hkLt]
      change word (withLower w b qe) x _ = midpointBits w b x ⟨k.val-b,by omega⟩
      calc
        _ = word (withKeep w b qe) x
            ⟨inputWidth w b+(k.val-b)+1,by dsimp only [beforeMux,beforeDifference]; omega⟩ :=
          withLower_prior w b qe x
            ⟨inputWidth w b+(k.val-b)+1,by dsimp only [beforeMux,beforeDifference]; omega⟩
        _ = _ := withKeep_midpoint w b qe x ⟨k.val-b,by omega⟩

/-- Final original signed weight output bits are exactly preserved. -/
theorem result_weight (w b qe : ℕ) (x : Reg (inputWidth w b))
    (j : Fin (2*(w+1))) :
    result w b qe x ⟨j.val,by have := j.isLt; unfold inputWidth; omega⟩ =
      x ⟨j.val,by have := j.isLt; unfold inputWidth; omega⟩ := by
  dsimp only [result,program]
  rw [dif_pos j.isLt]
  change word (withUpper w b qe) x _ = _
  calc
    _ = word (withLower w b qe) x
        ⟨j.val,by have := j.isLt; dsimp only [beforeMux,beforeDifference,inputWidth]; omega⟩ := by
      unfold withUpper
      exact appendKeep_old _ _ _ x
        ⟨j.val,by have := j.isLt; dsimp only [beforeMux,beforeDifference,inputWidth]; omega⟩
    _ = word (withKeep w b qe) x
        ⟨j.val,by have := j.isLt; dsimp only [beforeMux,beforeDifference,inputWidth]; omega⟩ :=
      withLower_prior w b qe x
        ⟨j.val,by have := j.isLt; dsimp only [beforeMux,beforeDifference,inputWidth]; omega⟩
    _ = _ := withKeep_original w b qe x
        ⟨j.val,by have := j.isLt; dsimp only [inputWidth]; omega⟩

theorem result_lower (w b qe : ℕ) (x : Reg (inputWidth w b)) (j : Fin b) :
    result w b qe x ⟨2*(w+1)+j.val,by have := j.isLt; unfold inputWidth; omega⟩ =
      if actualKeep w b qe x then midpointBits w b x j else lowerInput w b x j := by
  dsimp only [result,program]
  rw [dif_neg (by omega)]
  simp only [Nat.add_sub_cancel_left]
  change word (withUpper w b qe) x ⟨beforeMux w b qe+j.val,by have := j.isLt; omega⟩ = _
  calc
    _ = word (withLower w b qe) x ⟨beforeMux w b qe+j.val,by have := j.isLt; omega⟩ := by
      unfold withUpper
      exact appendKeep_old _ _ _ x ⟨beforeMux w b qe+j.val,by have := j.isLt; omega⟩
    _ = word (muxWord b) (actualLowerSource w b qe x) j := by
      unfold withLower
      exact appendKeep_new _ _ _ x j
    _ = _ := by
      rw [actualLowerSource_value,muxWord_word]
      split_ifs <;> rfl

theorem result_upper (w b qe : ℕ) (x : Reg (inputWidth w b)) (j : Fin b) :
    result w b qe x ⟨2*(w+1)+b+j.val,by have := j.isLt; unfold inputWidth; omega⟩ =
      if actualKeep w b qe x then upperInput w b x j else midpointBits w b x j := by
  dsimp only [result,program]
  rw [dif_neg (by omega)]
  have he : 2*(w+1)+b+j.val-2*(w+1)=b+j.val := by omega
  simp only [he]
  have hi : beforeMux w b qe+(b+j.val)=beforeMux w b qe+b+j.val := by omega
  simp only [hi]
  change word (withUpper w b qe) x ⟨beforeMux w b qe+b+j.val,by have := j.isLt; omega⟩ = _
  calc
    _ = word (muxWord b) (actualUpperSource w b qe x) j := by
      unfold withUpper
      exact appendKeep_new _ _ _ x j
    _ = _ := by
      rw [actualUpperSource_value,muxWord_word]
      split_ifs <;> rfl

/-- Final mathematical bracket step for the SAME actual BooleanDAG. The
midpoint is computed from original lo/hi, A is its actual cosine recipe, and
all three physical output blocks are identified without supplied values. -/
theorem result_step (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    let w0 := originalWeight w b x 0
    let w2 := originalWeight w b x 1
    let A := q1AngleCosineNumerator (2^b) (midpointIndex w b x) qe qe qe
    let keep := decide ((2:ℤ)^(2*qe)*(2*w0)≤A^2*(2*w0+w2))
    (∀ j : Fin (2*(w+1)), result w b qe x
      ⟨j.val,by have := j.isLt; unfold inputWidth; omega⟩ =
      x ⟨j.val,by have := j.isLt; unfold inputWidth; omega⟩) ∧
    (∀ j : Fin b, result w b qe x
      ⟨2*(w+1)+j.val,by have := j.isLt; unfold inputWidth; omega⟩ =
      if keep then midpointBits w b x j else lowerInput w b x j) ∧
    (∀ j : Fin b, result w b qe x
      ⟨2*(w+1)+b+j.val,by have := j.isLt; unfold inputWidth; omega⟩ =
      if keep then upperInput w b x j else midpointBits w b x j) := by
  have hk := actualKeep_value w b qe x
  refine ⟨result_weight w b qe x,?_,?_⟩
  · intro j
    rw [result_lower,hk]
  · intro j
    rw [result_upper,hk]

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
