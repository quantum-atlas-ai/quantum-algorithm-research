import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalPlanReplay
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! Strict actual-table/replay and distinct emitted-product consumers. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Tests.CouplingCPPlanReplay
open Qatlib QuantumAlgorithmResearch.CouplingCPCharacterization Matrix RationalLDL
open scoped BigOperators

example {D : ℕ} (h : ℕ) (vs ws : List (Vector ℚ D)) (M : Vector (Vector ℚ D) D) :
    replay h (vs++ws) M = (replay h vs M).bind (replay h ws) :=
  replay_append h vs ws M

example {n : ℕ} (T : RoundedTargets n) (x : Fin n)
    (out : CompletionBlock (2^T.registerBits)) (hout : compileBlock T x = some out) :
    replay T.classicalBits out.directions (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) = some out.table :=
  compileBlock_replay T x out hout

example {D : ℕ} (vs : List (Vector ℚ D))
    (U : Matrix (Fin D) (Fin D) ℝ) (hU : Uᵀ*U=1)
    (hsafe : ∀ v, v ∈ vs → (∑ j, (v.get j)^2) ≠ 0) :
    (emittedProduct vs U)ᵀ*emittedProduct vs U = 1 :=
  emittedProduct_orthogonal vs U hU hsafe

example {D : ℕ} (hD : 1 ≤ D) (h : ℕ) (vs : List (Vector ℚ D))
    (out : Vector (Vector ℚ D) D) (hout : replay h vs (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) = some out) :
    ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out i j : ℝ)-emittedProduct vs 1 i j| ≤ replayBudget D h vs.length :=
  replay_identity_error hD h vs out hout

-- Replay consumes the list in chronological order and left-multiplies.
def first : Vector ℚ 2 := Vector.ofFn ![3/2,3/4]
def second : Vector ℚ 2 := Vector.ofFn ![1/2,3/4]
example : (match replay 2 [first,second] (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) with
    | none => false
    | some out => decide (out.toList.map Vector.toList = [[1/2,-1],[1,1/2]])) = true := by decide +kernel
example : (match replay 2 [second,first] (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) with
    | none => false
    | some out => decide (out.toList.map Vector.toList = [[1/2,1],[-1,1/2]])) = true := by decide +kernel
-- Actual h=0 signed floors, not truncation; zero directions reject.
example : (match replay 0 [Vector.ofFn ![1,2]] (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) with
    | none => false
    | some out => decide (out.toList.map Vector.toList = [[0,-1],[-1,-1]])) = true := by decide +kernel
example : (replay 3 [Vector.ofFn (fun _ : Fin 1 => 0)] (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1)).isNone = true := by decide +kernel
example : (replay (D := 0) 0 [] (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1)).isSome = true := by decide +kernel
end Tests.CouplingCPPlanReplay
