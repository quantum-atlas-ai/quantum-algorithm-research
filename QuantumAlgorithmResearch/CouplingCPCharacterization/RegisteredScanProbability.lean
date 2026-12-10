import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanChooser
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredFrame
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The probability encoded by the actual scan-return bits. The zero-parent
guard and finite word bounds supply the fraction without an output certificate.
This scalar identification does not assert a normalized preparation column. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanProbability

set_option autoImplicit false
set_option maxHeartbeats 500000
open RegisteredScanMass
open scoped BigOperators

private theorem zero_value (w : ℕ) : booleanWordLSBValue w (fun _ => false)=0 := by
  simp [boolean_word_lsb_value]

/-- The exact rational parameter passed by the actual guarded returned word. -/
theorem returned_probability (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p)) :
    RegisteredFrame.probability (massWidth c p) (RegisteredScanChooser.returnedRaw c p stage x)=
      if parentMass c p stage x=0 then 0 else
        (rightMass c p stage x : ℚ)/(parentMass c p stage x : ℚ) := by
  have hl : booleanWordAdderLeft (massWidth c p) (RegisteredScanChooser.returnedRaw c p stage x)=
      RegisteredScanChooser.numerator c p stage x := by
    funext j
    simp [RegisteredScanChooser.returnedRaw,booleanWordAdderLeft,booleanWordAdderInput,j.isLt]
  have hr : booleanWordAdderRight (massWidth c p) (RegisteredScanChooser.returnedRaw c p stage x)=
      RegisteredScanChooser.denominator c p stage x := by
    funext j
    simp [RegisteredScanChooser.returnedRaw,booleanWordAdderRight,booleanWordAdderInput]
  rw [RegisteredFrame.probability,hl,hr]
  by_cases hp : parentMass c p stage x=0
  · simp [RegisteredScanChooser.numerator,hp,zero_value]
  · simp only [RegisteredScanChooser.numerator,RegisteredScanChooser.denominator,if_pos hp,if_neg hp]
    rw [boolean_word_encode_value,boolean_word_encode_value,
      Nat.mod_eq_of_lt (right_lt_pow c p stage x),Nat.mod_eq_of_lt (parent_lt_pow c p stage x)]

/-- The real-valued form used by numerical and square-root comparisons. -/
theorem returned_probability_real (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p)) :
    (RegisteredFrame.probability (massWidth c p) (RegisteredScanChooser.returnedRaw c p stage x) : ℝ)=
      if parentMass c p stage x=0 then 0 else
        (rightMass c p stage x : ℝ)/(parentMass c p stage x : ℝ) := by
  rw [returned_probability]
  by_cases hp : parentMass c p stage x=0
  · simp [hp]
  · simp only [if_neg hp,Rat.cast_div,Rat.cast_natCast]

/-- The same scalar belongs to the constructed graph's actual output array. -/
theorem chosen_probability (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p)) :
    RegisteredFrame.probability (massWidth c p) ((RegisteredScanChooser.choose c p stage).value x)=
      if parentMass c p stage x=0 then 0 else
        (rightMass c p stage x : ℚ)/(parentMass c p stage x : ℚ) := by
  rw [RegisteredScanChooser.choose_value,returned_probability]

/-- Zero-width leaves give the guarded zero probability at every positive height. -/
theorem zero_width_probability (p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth 0 p)) :
    RegisteredFrame.probability (massWidth 0 p) (RegisteredScanChooser.returnedRaw 0 p stage x)=0 := by
  have ht : leafTotal 0 p x=0 := by
    have h := leafTotal_le 0 p x
    simp only [pow_zero,Nat.sub_self,Nat.mul_zero] at h
    exact Nat.eq_zero_of_le_zero h
  have hp : parentMass 0 p stage x=0 := by
    have h := parent_le_total 0 p stage x
    omega
  rw [returned_probability,if_pos hp]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanProbability
