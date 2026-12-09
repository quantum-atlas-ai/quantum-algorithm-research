import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSearchInitialization
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NoisyBisectionMath
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Uncompiled temp candidate. Actual decoded brackets consume the SAME native
step readback. The branch function below is the original integer cosine recipe,
not a provided comparison oracle. Modulo makes it total on Nat; actual midpoint
range removes the modulo in the one-step theorem. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
open Matrix
set_option autoImplicit false
attribute [local irreducible] program q1CosWordProgram booleanSignedExprProgram

def decodedBracket (w b : ℕ) (x : Reg (inputWidth w b)) : NoisyBisectionMath.Bracket :=
  ⟨booleanWordLSBValue b (lowerInput w b x),booleanWordLSBValue b (upperInput w b x)⟩

def nativeSample (b qe j : ℕ) : ℤ :=
  q1AngleCosineNumerator (2^b) ⟨j % 2^b,Nat.mod_lt _ (by positivity)⟩ qe qe qe

def nativeKeep (b qe : ℕ) (w0 w2 : ℤ) (j : ℕ) : Bool :=
  decide ((2:ℤ)^(2*qe)*(2*w0)≤(nativeSample b qe j)^2*(2*w0+w2))

theorem nativeSample_fin (b qe : ℕ) (j : Fin (2^b)) :
    nativeSample b qe j.val=q1AngleCosineNumerator (2^b) j qe qe qe := by
  unfold nativeSample
  have he : (⟨j.val % 2^b,Nat.mod_lt _ (by positivity)⟩ : Fin (2^b))=j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [he]

theorem decoded_midpoint (w b : ℕ) (x : Reg (inputWidth w b)) :
    NoisyBisectionMath.midpoint (decodedBracket w b x)=(midpointIndex w b x).val := by
  exact (midpoint_value w b x).symm

/-- This is the actual keep bit used by the actual graph, expressed only in
original weight values and the mathematical midpoint of decoded original bits. -/
theorem nativeKeep_actual (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    nativeKeep b qe (originalWeight w b x 0) (originalWeight w b x 1)
      (NoisyBisectionMath.midpoint (decodedBracket w b x))=actualKeep w b qe x := by
  rw [decoded_midpoint]
  unfold nativeKeep
  rw [nativeSample_fin b qe (midpointIndex w b x)]
  exact (actualKeep_value w b qe x).symm

theorem lower_result_bits (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    lowerInput w b (result w b qe x)=
      if actualKeep w b qe x then midpointBits w b x else lowerInput w b x := by
  funext j
  change result w b qe x _ = _
  rw [result_lower w b qe x j]
  split_ifs <;> rfl

theorem upper_result_bits (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    upperInput w b (result w b qe x)=
      if actualKeep w b qe x then upperInput w b x else midpointBits w b x := by
  funext j
  change result w b qe x _ = _
  rw [result_upper w b qe x j]
  split_ifs <;> rfl

theorem lower_result_value (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    booleanWordLSBValue b (lowerInput w b (result w b qe x)) =
      if actualKeep w b qe x then (midpointIndex w b x).val else
        booleanWordLSBValue b (lowerInput w b x) := by
  rw [lower_result_bits]
  split_ifs <;> rfl

theorem upper_result_value (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    booleanWordLSBValue b (upperInput w b (result w b qe x)) =
      if actualKeep w b qe x then booleanWordLSBValue b (upperInput w b x) else
        (midpointIndex w b x).val := by
  rw [upper_result_bits]
  split_ifs <;> rfl

/-- Exact native one-step semantics for arbitrary raw input words. In
particular there is no assumption supplying a correct midpoint/cosine/keep. -/
theorem decoded_result_step (w b qe : ℕ) (x : Reg (inputWidth w b)) :
    decodedBracket w b (result w b qe x)=
      NoisyBisectionMath.step
        (nativeKeep b qe (originalWeight w b x 0) (originalWeight w b x 1))
        (decodedBracket w b x) := by
  have hlo := lower_result_value w b qe x
  have hhi := upper_result_value w b qe x
  have hmid := decoded_midpoint w b x
  unfold NoisyBisectionMath.step
  rw [nativeKeep_actual]
  cases hk : actualKeep w b qe x with
  | false =>
    change NoisyBisectionMath.Bracket.mk _ _=NoisyBisectionMath.Bracket.mk _ _
    apply congrArg₂ NoisyBisectionMath.Bracket.mk
    · simpa only [hk,Bool.false_eq_true,ite_false,decodedBracket] using hlo
    · simpa only [hk,Bool.false_eq_true,ite_false,hmid] using hhi
  | true =>
    change NoisyBisectionMath.Bracket.mk _ _=NoisyBisectionMath.Bracket.mk _ _
    apply congrArg₂ NoisyBisectionMath.Bracket.mk
    · simpa only [hk,ite_true,hmid] using hlo
    · simpa only [hk,ite_true,decodedBracket] using hhi

theorem result_originalWeight (w b qe : ℕ) (x : Reg (inputWidth w b)) (s : Fin 2) :
    originalWeight w b (result w b qe x) s=originalWeight w b x s := by
  apply congrArg (decode w)
  funext j
  dsimp only [originalWeightBits]
  exact result_weight w b qe x
    ⟨s.val*(w+1)+j.val,by have := s.isLt; have := j.isLt; nlinarith⟩

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurBracketStep
