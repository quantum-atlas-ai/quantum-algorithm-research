import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedTree
set_option backward.isDefEq.respectTransparency false
/-! # Uniform literal bridge to the existing rational-rotation error model -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped Classical

theorem sharedControl_base {N : ℕ} (c extra : Fin N) (word : List (NativeGate N)) :
    sharedLower (sharedControl c extra (word.map SharedGate.base)) = nativeControl c extra word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    simpa only [List.map_cons, sharedControl, List.flatMap_cons, sharedLower_append,
      sharedControlledNative_base, nativeControl] using congrArg (nativeControlledGate c extra g ++ ·) ih

/-- The actual empty-prefix branch is direct. Every other non-half node is
the same positive literal word as the previously proved controlled model. -/
theorem sharedTreeNode_nonhalf {q N : ℕ} (p : ℚ) (hp : p ≠ 1/2) (target : Fin N)
    (label : Fin q → Fin N) (localFlag c extra : Fin N) (ws cs : List (Fin N)) (value : ℕ) :
    sharedLower (sharedTreeNode p target label localFlag c extra ws cs value) =
      if cs = [] then rationalRotationCode p false false label localFlag target ws else
        patternControlledCode p false false label c extra localFlag target cs value ws := by
  unfold sharedTreeNode
  split
  · simp only [sharedTreeBody_lower, if_neg hp]
  · simp only [sharedLower_append, sharedTreeTest_reverse, sharedTreeTest_lower,
      sharedTreeBody, if_neg hp, sharedControl_base, patternControlledCode,
      controlledRationalRotationCode]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
