import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedResources
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPatternIdeal
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual half-probability and signed-coordinate preparation words

The shared-basis emitter uses Z;H directly at an empty higher prefix. Its
negative coordinates are corrected by test;Z;inverse(test), with the inverse
taken before lowering. These statements retain phases, flags and work.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical

def sharedHalfNative {N : ℕ} (target : Fin N) : List (SharedGate N) :=
  [.base (.z target), .base (.h target)]

theorem sharedHalf_lower {N : ℕ} (target : Fin N) :
    sharedLower (sharedHalfNative target) = zCode target ++ [.h target.val] := rfl

private theorem half_rotation : Hadamard * PauliZ =
    realRotation (Real.sqrt (1/2 : ℝ)) (Real.sqrt (1/2 : ℝ)) := by
  have hs : Real.sqrt (1/2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
  rw [hs]
  ext i j
  cases i <;> cases j <;>
    simp [Hadamard, realRotation, Matrix.mul_apply, PauliX, PauliZ, permMatrix]

/-- Exact full matrix, not just the first column or its probabilities. -/
theorem sharedHalf_matrix {N : ℕ} (target : Fin N) :
    finiteCodeWordMatrix N (sharedLower (sharedHalfNative target)) =
      wireGate N target (realRotation (Real.sqrt (1/2 : ℝ)) (Real.sqrt (1/2 : ℝ))) := by
  rw [sharedHalf_lower, finiteWordMatrix_append, zCode_matrix]
  have hh : finiteCodeWordMatrix N [.h target.val] = wireGate N target Hadamard := by
    simp [finite_phase_word_cons, finiteCodeMatrix, target.isLt,
      show finiteCodeWordMatrix N [] = 1 from rfl]
  rw [hh, wireGate_mul, half_rotation]

theorem sharedHalf_length {N : ℕ} (target : Fin N) :
    (sharedLower (sharedHalfNative target)).length = 5 := rfl

theorem sharedHalf_control_length {N : ℕ} (c extra target : Fin N) :
    (sharedLower (sharedControl c extra (sharedHalfNative target))).length = 20 := by
  rw [sharedControl_length]
  rfl

/-- The literal native test and inverse from the sign loop. It also represents
the all-prepared-zero reflection when cs is the entire prepared register. -/
def sharedPatternPhaseNative {N : ℕ} (flag : Fin N) (cs : List (Fin N))
    (value : ℕ) (ws : List (Fin N)) : List (SharedGate N) :=
  let test : List (NativeGate N) := nativeMasked flag cs (patternNegative cs value) ws
  (test ++ [NativeGate.z flag] ++ test.reverse).map SharedGate.base

theorem sharedPatternPhase_lower {N : ℕ} (flag : Fin N) (cs : List (Fin N))
    (value : ℕ) (ws : List (Fin N)) :
    sharedLower (sharedPatternPhaseNative flag cs value ws) =
      patternCode flag cs value ws ++ zCode flag ++ patternCode flag cs value ws := by
  simp only [sharedPatternPhaseNative, sharedLower_base, nativeLower_append,
    nativeLower_cons, nativeLower_nil, nativeGateCode, List.append_nil,
    patternCode_native_inverse]
  rw [nativeMasked_lower]
  rfl

theorem sharedPatternPhase_action {N : ℕ} (flag : Fin N) (cs : List (Fin N))
    (value : ℕ) (ws : List (Fin N)) (hd : (flag :: (cs ++ ws)).Nodup)
    (hw : cs.length-2 ≤ ws.length) (x : Reg N) (hf : x flag = false)
    (hxw : ∀ w ∈ ws, x w = false) :
    ApplyGate (finiteCodeWordMatrix N (sharedLower (sharedPatternPhaseNative flag cs value ws)))
      (Qatlib.Foundations.PureStateMath.Ket x) = (if patternMatches cs value x then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  have hfc : flag ∉ cs := fun h => hd.notMem (List.mem_append_left ws h)
  have hfw : flag ∉ ws := fun h => hd.notMem (List.mem_append_right cs h)
  have hxw' : ∀ w ∈ ws,
      Function.update x flag (patternMatches cs value x) w = false := by
    intro w hw
    simpa only [Function.update_of_ne (show w ≠ flag from fun he => hfw (he ▸ hw))] using hxw w hw
  have hup : Function.update (Function.update x flag (patternMatches cs value x)) flag false = x := by
    rw [Function.update_idem, ← hf, Function.update_eq_self]
  rw [sharedPatternPhase_lower, finiteWordMatrix_append, finiteWordMatrix_append,
    applyGate_mul, applyGate_mul, patternCode_action_minimal flag cs value ws hd hw x hxw,
    hf, Bool.false_xor, zCode_action, Function.update_self, reflectionApplyGate_smul,
    patternCode_action_minimal flag cs value ws hd hw _ hxw', Function.update_self,
    patternMatches_update_outside cs value flag hfc, Bool.xor_self, hup]

theorem sharedPatternPhase_length {N : ℕ} (flag : Fin N) (cs : List (Fin N))
    (value : ℕ) (ws : List (Fin N)) (hw : cs.length-2 ≤ ws.length) :
    (sharedLower (sharedPatternPhaseNative flag cs value ws)).length =
      2 * (2 * (patternNegative cs value).length + mcxCost cs.length) + 4 := by
  rw [sharedPatternPhase_lower]
  simp only [List.length_append, patternCode_length flag cs value ws hw]
  change _ + 4 + _ = _
  omega

theorem sharedPatternPhase_legal {N : ℕ} (flag : Fin N) (cs : List (Fin N))
    (value : ℕ) (ws : List (Fin N)) (hd : (flag :: (cs ++ ws)).Nodup)
    (hw : cs.length-2 ≤ ws.length) :
    finiteWordLegal N (sharedLower (sharedPatternPhaseNative flag cs value ws)) = true := by
  have hp := patternCode_legal flag cs value ws hd hw
  have hz : finiteWordLegal N (zCode flag) = true := (nativeGate_legal_iff (.z flag)).mpr (by simp [nativeWires])
  simpa only [sharedPatternPhase_lower, finiteWordLegal, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro hp hz) hp

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
