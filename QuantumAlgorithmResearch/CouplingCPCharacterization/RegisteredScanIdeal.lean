import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanLayer
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.LinearCombination
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab

/-! The bank-controlled logical rotations of the actual arbitrary-height scan stages.
The common physical input frame is retained on the left of every rotation;
its adjoint is never used to compress an actual output. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanIdeal

set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open RegisteredScanMass
open RegisteredScanChooser (returnedRaw returned_legal)
open scoped BigOperators Classical

noncomputable def rotation (c p : ℕ) (stage : Fin (p+1)) :
    Matrix (Bool × Reg (bankWidth c p)) (Bool × Reg (bankWidth c p)) ℂ :=
  Matrix.blockDiagonal (fun x : Reg (bankWidth c p) =>
    RegisteredFrame.idealRotation (massWidth c p) (returnedRaw c p stage x))

theorem rotation_ket (c p : ℕ) (stage : Fin (p+1)) (v : Bool × Reg (bankWidth c p)) :
    rotation c p stage *ᵥ Qatlib.Foundations.PureStateMath.Ket v =
      RegisteredFrame.idealRotation (massWidth c p) (returnedRaw c p stage v.2) false v.1 •
        Qatlib.Foundations.PureStateMath.Ket (false,v.2) +
      RegisteredFrame.idealRotation (massWidth c p) (returnedRaw c p stage v.2) true v.1 •
        Qatlib.Foundations.PureStateMath.Ket (true,v.2) := by
  funext r
  simp only [mulVec_ket_apply]
  rcases r with ⟨t,x⟩
  by_cases hx : x=v.2
  · subst x
    cases t <;> simp [rotation,Matrix.blockDiagonal_apply,Qatlib.Foundations.PureStateMath.Ket,Prod.ext_iff]
  · cases t <;> simp [rotation,Matrix.blockDiagonal_apply,Qatlib.Foundations.PureStateMath.Ket,Prod.ext_iff,hx]

theorem rotation_unitary (c p : ℕ) (stage : Fin (p+1)) :
    rotation c p stage ∈ Matrix.unitaryGroup (Bool × Reg (bankWidth c p)) ℂ := by
  have hu (x : Reg (bankWidth c p)) :
      (RegisteredFrame.idealRotation (massWidth c p) (returnedRaw c p stage x)).conjTranspose *
        RegisteredFrame.idealRotation (massWidth c p) (returnedRaw c p stage x) = 1 := by
    have hl := returned_legal c p stage x
    have hp := RegisteredFrame.probability_range (massWidth c p) (returnedRaw c p stage x) hl.1 hl.2
    exact Matrix.mem_unitaryGroup_iff'.mp
      (Dyadic.realRotation_unitary _ _
        (Dyadic.rational_target_unit_circle _ hp.1 hp.2 false false))
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (Matrix.blockDiagonal (fun x : Reg (bankWidth c p) =>
      RegisteredFrame.idealRotation (massWidth c p) (returnedRaw c p stage x))).conjTranspose *
    Matrix.blockDiagonal (fun x : Reg (bankWidth c p) =>
      RegisteredFrame.idealRotation (massWidth c p) (returnedRaw c p stage x)) = 1
  rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
  simp only [hu]
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hxy : x=y
  · subst y
    simp [Matrix.blockDiagonal_apply,Matrix.one_apply,Prod.ext_iff]
  · simp [Matrix.blockDiagonal_apply,Prod.ext_iff,hxy]

theorem allInputs_ket (c p b : ℕ) (hb : 0<b) (v : Bool × Reg (bankWidth c p)) :
    RegisteredScanLayer.allInputs c p b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket v =
      Qatlib.Foundations.PureStateMath.Ket (RegisteredScanLayer.frame c p b hb v.2 (fun _ => false) (fun _ => false) v.1) := by
  funext r
  simp [RegisteredScanLayer.allInputs,RegisteredScanLayer.inputColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem allIdeal_ket (c p b : ℕ) (hb : 0<b) (stage : Fin (p+1))
    (v : Bool × Reg (bankWidth c p)) :
    RegisteredScanLayer.allIdeal c p b hb stage *ᵥ Qatlib.Foundations.PureStateMath.Ket v =
      RegisteredFrame.idealRotation (massWidth c p) (returnedRaw c p stage v.2) false v.1 •
        Qatlib.Foundations.PureStateMath.Ket (RegisteredScanLayer.frame c p b hb v.2 (fun _ => false) (fun _ => false) false) +
      RegisteredFrame.idealRotation (massWidth c p) (returnedRaw c p stage v.2) true v.1 •
        Qatlib.Foundations.PureStateMath.Ket (RegisteredScanLayer.frame c p b hb v.2 (fun _ => false) (fun _ => false) true) := by
  have he : RegisteredScanLayer.allIdeal c p b hb stage *ᵥ Qatlib.Foundations.PureStateMath.Ket v =
      (RegisteredScanLayer.columns c p b hb v.2 (fun _ => false) *
        RegisteredFrame.targetModel b
          (RegisteredFrame.idealRotation (massWidth c p) (returnedRaw c p stage v.2)) *
        RegisteredFrame.zeroColumns b) *ᵥ Qatlib.Foundations.PureStateMath.Ket v.1 := by
    funext r
    simp [RegisteredScanLayer.allIdeal,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
  rw [he,← Matrix.mulVec_mulVec,RegisteredFrame.zeroColumns_ket,← Matrix.mulVec_mulVec,
    RegisteredFrame.targetModel_ket,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
    RegisteredScanLayer.columns_ket,RegisteredScanLayer.columns_ket]

/-- Every stage's ideal has the very same physical input frame. -/
theorem allIdeal_factor (c p b : ℕ) (hb : 0<b) (stage : Fin (p+1)) :
    RegisteredScanLayer.allIdeal c p b hb stage =
      RegisteredScanLayer.allInputs c p b hb * rotation c p stage := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,rotation_ket,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_smul,allInputs_ket,allInputs_ket,allIdeal_ket]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanIdeal
