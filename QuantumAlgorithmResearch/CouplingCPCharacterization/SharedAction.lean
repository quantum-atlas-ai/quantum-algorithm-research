import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedState
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedTree
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicCompilerAction
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! # The shared tree's ideal node on complete physical registers

The top node has no prefix test. Other nodes select only the higher system
bits, without an old-row address block. Zero-mass slots remain identity.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Matrix
open scoped Classical

noncomputable def sharedNodeIdeal (s r q bit pref : ℕ) (A : Matrix Bool Bool ℂ) :
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ :=
  if (sharedSystem s r q).drop (bit+1) = [] then wireGate _ (sharedTarget s r q bit) A
  else patternIdealMatrix (sharedPrefix s r q) ((sharedSystem s r q).drop (bit+1)) pref
    (sharedWork s r q) (sharedTarget s r q bit) A

theorem sharedNodeIdeal_action (s r q bit pref outer value : ℕ) (hb : bit < r)
    (hv : value < 2^r) (hp : pref < 2^(r-(bit+1))) (A : Matrix Bool Bool ℂ) :
    ApplyGate (sharedNodeIdeal s r q bit pref A) (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value)) =
      if value >>> (bit+1) = pref then
        ApplyGate (wireGate (sharedWidth s r q) (sharedTarget s r q bit) A)
          (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value)) else Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer value) := by
  have hd := shared_body_nodup s r q bit hb
  have ht := hd.of_cons.of_cons
  have hct : sharedPrefix s r q ≠ sharedTarget s r q bit := fun he => hd.notMem (by simp [he])
  have htw : sharedTarget s r q bit ∉ sharedWork s r q := fun he => ht.notMem (by simp [he])
  have hw : ((sharedSystem s r q).drop (bit+1)).length-1 ≤ (sharedWork s r q).length := by
    simp only [List.length_drop, sharedSystem_length, sharedWork_length]
    have h := Nat.le_max_right q r
    omega
  unfold sharedNodeIdeal
  split
  · rename_i he
    have hr : r ≤ bit+1 := by
      have hl := congrArg List.length he
      simp only [List.length_drop, sharedSystem_length, List.length_nil] at hl
      omega
    have hp0 : pref = 0 := by simpa [Nat.sub_eq_zero_of_le hr] using hp
    have hv0 : value >>> (bit+1) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (hv.trans_le (Nat.pow_le_pow_right (by decide) hr))
    simp [hp0, hv0]
  · rw [patternIdealMatrix_action _ _ _ _ _ (shared_high_test_nodup s r q bit) hct
      (sharedTarget_not_high s r q bit hb) htw hw A _
      (sharedRegister_prefix s r q outer value) (sharedRegister_work s r q outer value),
      sharedPattern_matches s r q outer value bit pref hv hp]
    simp only [decide_eq_true_eq]

theorem sharedPrefixRotation_action (s r q bit pref outer current : ℕ) (hb : bit < r)
    (hp : pref < 2^(r-(bit+1))) (hc : current < 2^(r-(bit+1))) (p : ℚ) :
    ApplyGate (sharedNodeIdeal s r q bit pref
      (realRotation (Real.sqrt (1-(p : ℝ))) (Real.sqrt (p : ℝ))))
      (Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer (current <<< (bit+1)))) =
      if current = pref then
        (Real.sqrt (1-(p : ℝ)) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer (Nat.bit false current <<< bit)) +
        (Real.sqrt (p : ℝ) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer (Nat.bit true current <<< bit))
      else Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer (current <<< (bit+1))) := by
  have hshift : current <<< (bit+1) >>> (bit+1) = current := by
    simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [sharedNodeIdeal_action s r q bit pref outer _ hb
    (prefixOutput_bound r bit current hb hc) hp, hshift]
  split
  · rw [applyGate_wireGate_ket, sharedRegister_prefix_target_zero _ _ _ _ _ _ hb,
      sharedRegister_child _ _ _ _ _ _ hb false, sharedRegister_child _ _ _ _ _ _ hb true]
    simp [realRotation, Matrix.mul_apply, PauliX, PauliZ, permMatrix]
  · rfl

noncomputable def sharedPrefixIdeal (v : List ℚ) (s r q bit pref : ℕ) :
    Matrix (Reg (sharedWidth s r q)) (Reg (sharedWidth s r q)) ℂ :=
  match prefixRequest (directionMass v) bit pref with
  | none => 1
  | some p => sharedNodeIdeal s r q bit pref
      (realRotation (Real.sqrt (1-(p : ℝ))) (Real.sqrt (p : ℝ)))

/-- Normalized splitting uses the raw input direction, including zero skips.
This is a full physical-vector equality, not a projected amplitude claim. -/
theorem sharedPrefixIdeal_mass (v : List ℚ) (s r q outer bit pref : ℕ)
    (hb : bit < r) (hp : pref < 2^(r-(bit+1))) :
    ApplyGate (sharedPrefixIdeal v s r q bit pref)
      (((Real.sqrt (prefixMass (directionMass v) (bit+1) pref : ℝ) /
          Real.sqrt (directionNormSq v : ℝ) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer (pref <<< (bit+1)))) =
      ((Real.sqrt (prefixMass (directionMass v) bit (2*pref) : ℝ) /
          Real.sqrt (directionNormSq v : ℝ) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer (Nat.bit false pref <<< bit)) +
      ((Real.sqrt (prefixMass (directionMass v) bit (2*pref+1) : ℝ) /
          Real.sqrt (directionNormSq v : ℝ) : ℝ) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (sharedRegister s r q outer (Nat.bit true pref <<< bit)) := by
  by_cases hz : prefixMass (directionMass v) (bit+1) pref = 0
  · obtain ⟨hl,hr⟩ := prefixMass_zero_children _ (directionMass_nonneg v) bit pref hz
    simp [sharedPrefixIdeal, prefixRequest, hz, hl, hr]
  · simp only [sharedPrefixIdeal, prefixRequest, if_neg hz]
    rw [reflectionApplyGate_smul, sharedPrefixRotation_action s r q bit pref outer pref hb hp hp]
    simp only [↓reduceIte, smul_add, smul_smul]
    obtain ⟨hl,hr⟩ := direction_branch_amplitudes v bit pref
    simp only [← Complex.ofReal_mul, hl, hr]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
