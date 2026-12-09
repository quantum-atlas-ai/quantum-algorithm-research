import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedFrame
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedLowering
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Zero physical error of the actual controlled half shortcut

The physical tests are kept even on dirty outputs. Only their clean-input
right restriction is used; the body and its controlled word are exact.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 200000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord Matrix
open scoped Classical

theorem sharedHalf_control_error_zero {q N : ℕ} (label : Fin q → Fin N)
    (flag c extra target : Fin N) (ws : List (Fin N))
    (hd : [c,extra,target].Nodup) :
    workColumns flag ws
      (finiteCodeWordMatrix N (sharedLower (sharedControl c extra (sharedHalfNative target))) -
        coherentMatrix c (wireGate N target
          (realRotation (Real.sqrt (1/2 : ℝ)) (Real.sqrt (1/2 : ℝ))))) *
      workZeroProjector label flag ws * workExtraProjector flag ws extra = 0 := by
  have ha : SharedAdmissible c extra (sharedHalfNative target) := by
    intro g hg
    have h : g = .base (.z target) ∨ g = .base (.h target) := by
      simpa [sharedHalfNative] using hg
    rcases h with rfl|rfl <;> simpa [sharedWires, nativeWires] using hd
  have hc := sharedControl_columns c extra (sharedHalfNative target) ha
  rw [controlled_physical_error_factor label c extra flag ws _ _ _ hc, sharedHalf_matrix]
  simp [workColumns]

theorem sharedHalf_node_error_zero {q N : ℕ} (label : Fin q → Fin N)
    (flag c extra target : Fin N) (ws cs : List (Fin N)) (value : ℕ)
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (ht : (c :: (cs ++ ws)).Nodup) (hw : cs.length-1 ≤ ws.length) :
    workColumns flag ws
      (finiteCodeWordMatrix N (sharedLower (sharedTreeNode (1/2) target label flag c extra ws cs value)) -
        (if cs = [] then wireGate N target
          (realRotation (Real.sqrt (1/2 : ℝ)) (Real.sqrt (1/2 : ℝ))) else
          patternIdealMatrix c cs value ws target
            (realRotation (Real.sqrt (1/2 : ℝ)) (Real.sqrt (1/2 : ℝ))))) *
      workZeroProjector label flag ws * workExtraProjector flag ws extra = 0 := by
  have hbody : sharedTreeBody (1/2 : ℚ) target label flag ws = sharedHalfNative target := by
    unfold sharedTreeBody
    rw [if_pos rfl]
  by_cases hcs : cs = []
  · simp only [sharedTreeNode, if_pos hcs]
    rw [hbody, sharedHalf_matrix]
    simp [workColumns]
  · simp only [sharedTreeNode, if_neg hcs, hbody, sharedLower_append, sharedTreeTest_reverse,
      sharedTreeTest_lower, finiteWordMatrix_append, ← Matrix.mul_assoc]
    change workColumns flag ws (patternMatrix c cs value ws * _ * patternMatrix c cs value ws -
      patternMatrix c cs value ws * _ * patternMatrix c cs value ws) * _ * _ = 0
    rw [pattern_physical_error_factor label flag c extra cs value ws ht
      (fun he => hd.notMem (by simp [he])) hw (fun i he => hd.notMem (by simp [← he]))
      (fun he => hd.notMem (by simp [he])), sharedHalf_control_error_zero label flag c extra target ws
        (hd.take (i := 3))]
    simp

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
