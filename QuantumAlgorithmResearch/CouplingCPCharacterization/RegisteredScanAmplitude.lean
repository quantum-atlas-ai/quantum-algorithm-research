import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanProbability
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanIdeal
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! A single actual scan parameter's ideal branch amplitude. Zero parent mass
is retained through the executed guard; no positive-parent premise is needed.
This does not identify the full ordered preparation column. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanAmplitude

set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open RegisteredScanMass

private theorem ideal_massRotation_eq (w : ℕ) (raw : Reg (2*w)) (l r : ℕ)
    (hp : RegisteredFrame.probability w raw=if l+r=0 then 0 else (r : ℚ)/(l+r)) :
    RegisteredFrame.idealRotation w raw=RegisteredTree.massRotation l r := by
  rw [RegisteredFrame.idealRotation,hp]
  by_cases h : l+r=0
  · simp [RegisteredTree.massRotation,h,Dyadic.signedRoot]
  · have hc : (1-(r : ℚ)/(l+r) : ℚ)=(l : ℚ)/(l+r) := by
      have hzq : (l : ℚ)+r≠0 := by exact_mod_cast h
      field_simp
      ring
    simp only [if_neg h,hc,Dyadic.signedRoot,Bool.false_eq_true,if_false,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_add,RegisteredTree.massRotation]

private theorem massRotation_column (l r : ℕ) (q : Bool) :
    RegisteredTree.massRotation l r q false=
      ((if l+r=0 then (if q then 0 else 1)
        else Real.sqrt (((if q then r else l : ℕ) : ℝ)/(l+r))) : ℂ) := by
  by_cases h : l+r=0
  · simp only [RegisteredTree.massRotation,if_pos h]
    cases q <;> simp [Dyadic.realRotation,PauliX,PauliZ,permMatrix]
  · simp only [RegisteredTree.massRotation,if_neg h]
    cases q <;> simp [Dyadic.realRotation,Matrix.mul_apply,PauliX,PauliZ,permMatrix]

private theorem sqrt_mass_split (a parent total : ℕ) (ha : a≤parent) (ht : 0<total) :
    Real.sqrt ((parent : ℝ)/total)*
      (if parent=0 then (1 : ℝ) else Real.sqrt ((a : ℝ)/parent))=
      Real.sqrt ((a : ℝ)/total) := by
  by_cases hp : parent=0
  · have hz : a=0 := by omega
    simp [hp,hz]
  · have htR : 0<(total : ℝ) := by exact_mod_cast ht
    rw [if_neg hp,← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg parent) htR.le)]
    congr 1
    have hp' : (parent : ℝ)≠0 := by exact_mod_cast hp
    field_simp

private theorem mass_rotation_split (l r total : ℕ) (q : Bool) (ht : 0<total) :
    (Real.sqrt (((l+r : ℕ) : ℝ)/total) : ℂ)*RegisteredTree.massRotation l r q false=
      (Real.sqrt (((if q then r else l : ℕ) : ℝ)/total) : ℂ) := by
  rw [massRotation_column]
  by_cases hz : l+r=0
  · have hl : l=0 := by omega
    have hr : r=0 := by omega
    simp [hl,hr]
  · rw [if_neg hz,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    simpa only [if_neg hz,Nat.cast_add] using
      sqrt_mass_split (if q then r else l) (l+r) total (by cases q <;> simp) ht

/-- Multiplying the incoming prefix mass by the actual scan's ideal column
gives its selected child mass, including every zero-parent guarded branch. -/
theorem rotation_mass_split (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (total : ℕ) (q : Bool) (ht : 0<total) :
    (Real.sqrt ((parentMass c p stage x : ℝ)/total) : ℂ)*
      RegisteredFrame.idealRotation (massWidth c p) (RegisteredScanChooser.returnedRaw c p stage x) q false=
      (Real.sqrt (((if q then rightMass c p stage x
        else parentMass c p stage x-rightMass c p stage x : ℕ) : ℝ)/total) : ℂ) := by
  have hs : parentMass c p stage x-rightMass c p stage x+rightMass c p stage x=
      parentMass c p stage x := Nat.sub_add_cancel (right_le_parent c p stage x)
  have hr : RegisteredFrame.idealRotation (massWidth c p) (RegisteredScanChooser.returnedRaw c p stage x)=
      RegisteredTree.massRotation (parentMass c p stage x-rightMass c p stage x)
        (rightMass c p stage x) := by
    apply ideal_massRotation_eq
    have hsq : ((parentMass c p stage x-rightMass c p stage x : ℕ) : ℚ)+
        (rightMass c p stage x : ℚ)=(parentMass c p stage x : ℚ) := by
      exact_mod_cast hs
    rw [hs,hsq]
    exact RegisteredScanProbability.returned_probability c p stage x
  rw [hr]
  simpa only [hs] using
    mass_rotation_split (parentMass c p stage x-rightMass c p stage x)
      (rightMass c p stage x) total q ht

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanAmplitude
