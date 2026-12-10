import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalCompletionLoop
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! Strict consumers of the actual labelled completion loop and derived guard.
The final statements have no input error/reference/smallness certificate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Tests.CouplingCPCompletionLoop
open Qatlib QuantumAlgorithmResearch.CouplingCPCharacterization Matrix RationalLDL
open scoped BigOperators

example (n r k : ℕ) (hn : 0 < n) :
    (((20*2^r)^(2*n) : ℕ) : ℝ)/((2^(targetGuardBits n r k) : ℕ) : ℝ) <
      1/(((2^k : ℕ) : ℝ)*(2^20 : ℝ)*(n : ℝ)^2*((2^r : ℕ) : ℝ)^2) :=
  targetGuardBits_budget n r k hn

example (n r k t : ℕ) (hn : 0 < n) (ht : t ≤ 2*n) :
    (((2^r : ℕ) : ℝ))*(completionBudget (2^r) (targetGuardBits n r k) t+
      1/((2^(targetGuardBits n r k) : ℕ) : ℝ)) < 1/4 :=
  targetGuardBits_small n r k t hn ht

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x : Fin n) :
    ∃ out U, compileBlock T x = some out ∧ out.directions.length ≤ 2*n ∧
      (∀ v, v ∈ out.directions → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2) ∧ Uᵀ*U=1 ∧
      (∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j : ℝ)-U i j| ≤
        completionBudget (2^T.registerBits) T.classicalBits out.directions.length) ∧
      (∀ a, 0 < P a x → ∀ aD : Fin (2^T.registerBits), aD.val = a.val →
        (fun j => U j aD) = idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))) :=
  compileBlock_endpoint S C P hC hP k T hT x

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x : Fin n) :
    ∃ out, compileBlock T x = some out ∧ out.directions.length ≤ 2*n ∧
      (∀ v, v ∈ out.directions → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2) ∧
      (∀ a, 0 < P a x → ∀ aD : Fin (2^T.registerBits), aD.val = a.val → ∀ j,
        |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table j aD : ℝ)-idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j| <
          1/(((2^k : ℕ) : ℝ)*(2^20 : ℝ)*(n : ℝ)^2*((2^T.registerBits : ℕ) : ℝ)^2)) :=
  compileBlock_columns S C P hC hP k T hT x

example {D : ℕ} (old : List (Vector ℚ D)) (d : DirectionStep D) :
    (pushDirections old d).reverse = old.reverse ++ [d.first] ++ d.second.toList :=
  pushDirections_reverse old d

example {n : ℕ} (T : RoundedTargets n) :
    (∑ x, (((compileBlocks T).get x).map (fun out => out.directions.length)).getD 0) ≤ 2*n^2 :=
  compileBlocks_directionCount T

-- Net identity still emits two actual directions, in time order.
example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some t => match (compileBlocks t).get 0 with
      | none => false
      | some out => decide (out.directions.map Vector.toList = [[2],[1]]) &&
        decide (out.table.toList.map Vector.toList = [[1]])) = true := by decide +kernel

-- Stored None skips; a stored Some zero direction which fails is propagated.
-- This malformed target is outside the legal-source theorem's premises.
example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some t => (compileBlock {t with columns := Vector.ofFn (fun _ =>
        Vector.ofFn (fun _ => some [0]))} 0).isNone) = true := by decide +kernel
example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some t => match compileBlock {t with columns := Vector.ofFn (fun _ =>
        Vector.ofFn (fun _ => none))} 0 with
      | none => false
      | some out => out.directions.isEmpty &&
        decide (out.table.toList.map Vector.toList = [[1]])) = true := by decide +kernel

-- The two orders differ, so an accidental reversal is observable.
def ordered : DirectionStep 2 :=
  ⟨true,Vector.ofFn ![3/2,3/4],some (Vector.ofFn ![1/2,3/4])⟩
def reversed : DirectionStep 2 :=
  ⟨true,Vector.ofFn ![1/2,3/4],some (Vector.ofFn ![3/2,3/4])⟩
example : (match applyDirection (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) ordered 2 with
    | none => false
    | some out => decide (out.resultTable.toList.map Vector.toList = [[1/2,-1],[1,1/2]])) = true := by decide +kernel
example : (match applyDirection (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) reversed 2 with
    | none => false
    | some out => decide (out.resultTable.toList.map Vector.toList = [[1/2,1],[-1,1/2]])) = true := by decide +kernel

end Tests.CouplingCPCompletionLoop
