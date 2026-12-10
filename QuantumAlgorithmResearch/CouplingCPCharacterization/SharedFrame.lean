import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedAction
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! # The actual shared ideal node preserves the common error input frame

These are invariants of the explicit ideal comparison. No support or
cleanup condition is imposed on an actual approximate intermediate state.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical

theorem sharedPositiveRotation_eq (p : ℚ) :
    realRotation (Real.sqrt (1-(p : ℝ))) (Real.sqrt (p : ℝ)) =
      realRotation (signedRoot false (1-p)) (signedRoot false p) := by
  simp [signedRoot, Rat.cast_sub]

private theorem target_extra {N : ℕ} (flag target extra : Fin N) (ws : List (Fin N))
    (ht : extra ≠ target) (A : Matrix Bool Bool ℂ) :
    workMatrix flag ws (wireGate N target A) * workExtraProjector flag ws extra =
      workExtraProjector flag ws extra * workMatrix flag ws (wireGate N target A) := by
  have he : workZeroProjector (fun _ : Fin 1 => extra) flag ws = workExtraProjector flag ws extra := by
    unfold workZeroProjector workExtraProjector
    congr 1
    funext x
    have hz : FixedAngle.labelValue (fun _ : Fin 1 => extra) x.val = 0 ↔ x.val extra = false := by
      rw [labelValue_zero_iff]
      simp
    simp only [hz]
  have h := targetFrame_commutes_zero (fun _ : Fin 1 => extra) flag target ws (fun _ => ht) A
  rwa [he] at h

theorem sharedNodeIdeal_invariants (s r q bit pref : ℕ) (hb : bit < r)
    (A : Matrix Bool Bool ℂ) (hA : A ∈ Matrix.unitaryGroup Bool ℂ) :
    sharedNodeIdeal s r q bit pref A ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    PreservesWork (sharedLocal s r q) (sharedWork s r q) (sharedNodeIdeal s r q bit pref A) ∧
    workMatrix (sharedLocal s r q) (sharedWork s r q) (sharedNodeIdeal s r q bit pref A) *
        workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) =
      workZeroProjector (sharedLabel s r q) (sharedLocal s r q) (sharedWork s r q) *
        workMatrix (sharedLocal s r q) (sharedWork s r q) (sharedNodeIdeal s r q bit pref A) ∧
    workMatrix (sharedLocal s r q) (sharedWork s r q) (sharedNodeIdeal s r q bit pref A) *
        workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q) =
      workExtraProjector (sharedLocal s r q) (sharedWork s r q) (sharedExtra s r q) *
        workMatrix (sharedLocal s r q) (sharedWork s r q) (sharedNodeIdeal s r q bit pref A) := by
  have hd := shared_body_nodup s r q bit hb
  have ht := hd.of_cons.of_cons
  have hct : sharedPrefix s r q ≠ sharedTarget s r q bit := fun he => hd.notMem (by simp [he])
  have hfc : sharedLocal s r q ≠ sharedPrefix s r q := fun he => hd.notMem (by simp [he])
  have hft : sharedLocal s r q ≠ sharedTarget s r q bit := fun he => ht.notMem (by simp [he])
  have htw : sharedTarget s r q bit ∉ sharedWork s r q := fun he => ht.notMem (by simp [he])
  have hlc (i : Fin q) : sharedLabel s r q i ≠ sharedPrefix s r q :=
    fun he => hd.notMem (by simp [← he])
  have hlt (i : Fin q) : sharedLabel s r q i ≠ sharedTarget s r q bit :=
    fun he => ht.notMem (by simp [← he])
  have hec : sharedExtra s r q ≠ sharedPrefix s r q := fun he => hd.notMem (by simp [he])
  have het : sharedExtra s r q ≠ sharedTarget s r q bit :=
    fun he => hd.of_cons.notMem (by simp [he])
  have hw : ((sharedSystem s r q).drop (bit+1)).length-1 ≤ (sharedWork s r q).length := by
    simp only [List.length_drop, sharedSystem_length, sharedWork_length]
    have h := Nat.le_max_right q r
    omega
  unfold sharedNodeIdeal
  split
  · exact ⟨wireGate_unitary _ _ _ hA, wireGate_preserves_work _ _ _ hft htw A,
      targetFrame_commutes_zero _ _ _ _ hlt A, target_extra _ _ _ _ het A⟩
  · exact ⟨patternIdealMatrix_unitary _ _ _ _ _ (shared_high_test_nodup s r q bit)
        (by omega) hct A hA,
      patternIdealMatrix_preserves_work _ _ _ _ _ _ (shared_high_test_nodup s r q bit) hw hfc hft htw A,
      patternIdealFrame_commutes_selector _ _ _ _ _ _ _ (shared_high_test_nodup s r q bit)
        hw hfc hft htw hlc hlt A,
      patternIdealFrame_commutes_extra _ _ _ _ _ _ _ (shared_high_test_nodup s r q bit)
        hw hfc hft htw hec het A⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
