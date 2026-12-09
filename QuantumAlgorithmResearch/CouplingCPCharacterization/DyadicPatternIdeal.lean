import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPatternError
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! # The ideal two-test word is the requested conditional target action

This identifies the target of the physical error theorem on clean test work
and outer c=0. It does not replace a dirty-work test by an ideal predicate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open scoped Classical

theorem patternMatches_update_outside {N : ℕ} (cs : List (Fin N)) (value : ℕ)
    (w : Fin N) (hw : w ∉ cs) (x : Reg N) (b : Bool) :
    patternMatches cs value (Function.update x w b) = patternMatches cs value x := by
  apply Bool.eq_iff_iff.mpr
  simp only [patternMatches, List.all_eq_true]
  have hf (p : Fin N × ℕ) (hp : p ∈ cs.zipIdx) : Function.update x w b p.1 = x p.1 := by
    have hm : p.1 ∈ cs := by
      simpa only [List.zipIdx_map_fst] using (List.mem_map_of_mem (f := Prod.fst) hp)
    exact Function.update_of_ne (show p.1 ≠ w from fun he => hw (he ▸ hm)) _ _
  constructor <;> intro h p hp <;> simpa only [hf p hp] using h p hp

theorem coherentMatrix_action {N : ℕ} (c : Fin N) (U : Matrix (Reg N) (Reg N) ℂ) (x : Reg N) :
    ApplyGate (coherentMatrix c U) (Qatlib.Foundations.PureStateMath.Ket x) = if x c then ApplyGate U (Qatlib.Foundations.PureStateMath.Ket x) else Qatlib.Foundations.PureStateMath.Ket x := by
  funext y
  cases hc : x c <;> simp [native_matrix_ket_entry, coherentMatrix, hc, Matrix.one_apply, Qatlib.Foundations.PureStateMath.Ket]

private theorem updated_clean {N : ℕ} (c target : Fin N) (ws : List (Fin N))
    (hc : c ∉ ws) (ht : target ∉ ws) (x : Reg N) (hx : ∀ w ∈ ws, x w = false) (b : Bool) :
    ∀ w ∈ ws, Function.update (Function.update x c true) target b w = false := by
  intro w hw
  have hwc : w ≠ c := fun he => hc (he ▸ hw)
  have hwt : w ≠ target := fun he => ht (he ▸ hw)
  simpa only [Function.update_of_ne hwt, Function.update_of_ne hwc] using hx w hw

/-- Complete complex vector, with the original target matrix and exact
outer uncompute. Both target columns and all spectators are retained. -/
theorem patternIdealMatrix_action {N : ℕ} (c target : Fin N)
    (cs : List (Fin N)) (value : ℕ) (ws : List (Fin N))
    (hd : (c :: (cs ++ ws)).Nodup) (hct : c ≠ target)
    (htcs : target ∉ cs) (htws : target ∉ ws) (hw : cs.length-1 ≤ ws.length)
    (A : Matrix Bool Bool ℂ) (x : Reg N) (hxc : x c = false)
    (hxw : ∀ w ∈ ws, x w = false) :
    ApplyGate (patternIdealMatrix c cs value ws target A) (Qatlib.Foundations.PureStateMath.Ket x) =
      if patternMatches cs value x then ApplyGate (wireGate N target A) (Qatlib.Foundations.PureStateMath.Ket x) else Qatlib.Foundations.PureStateMath.Ket x := by
  have hc : c ∉ cs := fun h => hd.notMem (List.mem_append_left _ h)
  have hcw : c ∉ ws := fun h => hd.notMem (List.mem_append_right _ h)
  rw [patternIdealMatrix, applyGate_mul, applyGate_mul,
    patternMatrix_action c cs value ws hd hw x hxw]
  cases hp : patternMatches cs value x
  · have hu : patternUpdate c cs value x = x := by simp [patternUpdate, hp, hxc]
    rw [hu, coherentMatrix_action]
    simp only [hxc, Bool.false_eq_true, ↓reduceIte]
    rw [patternMatrix_action c cs value ws hd hw x hxw, hu]
  · have hu : patternUpdate c cs value x = Function.update x c true := by simp [patternUpdate, hp, hxc]
    rw [hu, coherentMatrix_action]
    simp only [Function.update_self, ↓reduceIte]
    rw [applyGate_wireGate_ket]
    simp only [reflectionApplyGate_add, reflectionApplyGate_smul]
    have hpat (b : Bool) : patternMatches cs value
        (Function.update (Function.update x c true) target b) = true := by
      rw [patternMatches_update_outside cs value target htcs,
        patternMatches_update_outside cs value c hc, hp]
    have hrestore (b : Bool) : patternUpdate c cs value
        (Function.update (Function.update x c true) target b) = Function.update x target b := by
      simp only [patternUpdate, hpat, Function.update_of_ne hct, Function.update_self, Bool.xor_self]
      ext w
      by_cases hwc : w = c
      · subst w
        simp [Function.update, hct, hxc]
      · by_cases hwt : w = target
        · subst w
          simp [Function.update, Ne.symm hct]
        · simp [Function.update, hwc, hwt]
    rw [patternMatrix_action c cs value ws hd hw _ (updated_clean c target ws hcw htws x hxw false),
      patternMatrix_action c cs value ws hd hw _ (updated_clean c target ws hcw htws x hxw true),
      hrestore false, hrestore true, applyGate_wireGate_ket]
    simp only [Function.update_of_ne (Ne.symm hct)]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
