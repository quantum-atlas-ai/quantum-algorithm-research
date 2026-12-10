import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDepth
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanProbability
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrefix
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! The normalized fallback of the scan's ideal product at zero total mass.
The initial target and all stored prefix bits are zero. Every ideal stage and
transfer fixes that same ket, including the no-prefix two-leaf case. This is
not an identity claim for the actual paid word or for its full input space. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanZero
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass
open scoped Classical

theorem parent_zero_of_total_zero (c p : ℕ) (stage : Fin (p+1))
    (x : Reg (bankWidth c p)) (hT : leafTotal c p x=0) :
    parentMass c p stage x=0 := by
  have hp := parent_le_total c p stage x
  omega

theorem probability_zero (c p : ℕ) (stage : Fin (p+1))
    (x : Reg (bankWidth c p)) (hT : leafTotal c p x=0) :
    RegisteredFrame.probability (massWidth c p) (RegisteredScanChooser.returnedRaw c p stage x)=0 := by
  rw [RegisteredScanProbability.returned_probability,
    if_pos (parent_zero_of_total_zero c p stage x hT)]

/-- Only the two-target matrix selected by this zero-mass bank is identity. -/
theorem idealRotation_zero (c p : ℕ) (stage : Fin (p+1))
    (x : Reg (bankWidth c p)) (hT : leafTotal c p x=0) :
    RegisteredFrame.idealRotation (massWidth c p) (RegisteredScanChooser.returnedRaw c p stage x)=
      (1 : Matrix Bool Bool ℂ) := by
  simp only [RegisteredFrame.idealRotation,probability_zero c p stage x hT]
  simp [Dyadic.signedRoot,Dyadic.realRotation]

theorem rotation_fixed (c p : ℕ) (stage : Fin (p+1))
    (x : Reg (bankWidth c p)) (hT : leafTotal c p x=0) (t : Bool) :
    RegisteredScanIdeal.rotation c p stage *ᵥ Qatlib.Foundations.PureStateMath.Ket (t,x)=Qatlib.Foundations.PureStateMath.Ket (t,x) := by
  simp only [RegisteredScanIdeal.rotation_ket,idealRotation_zero c p stage x hT]
  cases t <;> simp

theorem action_fixed (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p))
    (hx : x (prefixSlot c p i)=false) :
    RegisteredScanTransfer.actionMatrix c p i *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=Qatlib.Foundations.PureStateMath.Ket (false,x) := by
  have hu : Function.update x (prefixSlot c p i) false=x := by
    apply Function.update_eq_self_iff.mpr
    exact hx.symm
  rw [RegisteredScanTransfer.actionMatrix_ket]
  simp [RegisteredScanTransfer.action,hx,hu]

theorem localIdeal_fixed (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p))
    (hT : leafTotal c p x=0) (hx : x (prefixSlot c p i)=false) :
    RegisteredScanDepth.localIdeal c p i *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=Qatlib.Foundations.PureStateMath.Ket (false,x) := by
  rw [RegisteredScanDepth.localIdeal,← Matrix.mulVec_mulVec,action_fixed c p i x hx,
    rotation_fixed c p i.succ x hT false]

/-- Every list, including the empty list, preserves the already fixed ket.
No order, distinctness, or output-support certificate is required. -/
theorem idealFrom_fixed (c p : ℕ) (x : Reg (bankWidth c p))
    (hT : leafTotal c p x=0) (hx : ∀ i : Fin p, x (prefixSlot c p i)=false)
    (js : List (Fin p))
    (V : Matrix (Bool × Reg (bankWidth c p)) (Bool × Reg (bankWidth c p)) ℂ)
    (hV : V *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=Qatlib.Foundations.PureStateMath.Ket (false,x)) :
    RegisteredScanDepth.idealFrom c p V js *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=Qatlib.Foundations.PureStateMath.Ket (false,x) := by
  induction js generalizing V with
  | nil => exact hV
  | cons i js ih =>
    change RegisteredScanDepth.idealFrom c p (RegisteredScanDepth.localIdeal c p i*V) js *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (false,x)=Qatlib.Foundations.PureStateMath.Ket (false,x)
    apply ih
    rw [← Matrix.mulVec_mulVec,hV,localIdeal_fixed c p i x hT (hx i)]

/-- At zero total mass the complete ideal tree returns the initial unit ket.
This includes p=0 and never identifies a zero vector with a normalized state. -/
theorem treeIdeal_zero (c p : ℕ) (x : Reg (bankWidth c p))
    (hT : leafTotal c p x=0) (hx : ∀ i : Fin p, x (prefixSlot c p i)=false) :
    RegisteredScanDepth.treeIdeal c p *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,x)=Qatlib.Foundations.PureStateMath.Ket (false,x) := by
  unfold RegisteredScanDepth.treeIdeal
  exact idealFrom_fixed c p x hT hx (List.finRange p)
    (RegisteredScanIdeal.rotation c p 0) (rotation_fixed c p 0 x hT false)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanZero
