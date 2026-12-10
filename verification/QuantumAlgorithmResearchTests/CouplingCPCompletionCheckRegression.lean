import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalCompletionCheck
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! Strict actual max, derived check success and emitted-product certificate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Tests.CouplingCPCompletionCheck
open Qatlib QuantumAlgorithmResearch.CouplingCPCharacterization Matrix RationalLDL
open scoped BigOperators

example (n r k : ℕ) (hn : 0 < n) :
    6*((2^r : ℕ) : ℝ)*completionBudget (2^r) (targetGuardBits n r k) (2*n) <
      1/((2^(k+3) : ℕ) : ℝ) :=
  targetGuardBits_certificate n r k hn

example {n : ℕ} (T : RoundedTargets n) (x : Fin n)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) (B : ℝ) :
    (storedEntryError T x M : ℝ) ≤ B ↔ 0 ≤ B ∧
      ∀ a w, (T.columns.get x).get a = some w → ∀ j : Fin (2^T.registerBits),
        |(currentColumn M a.val j : ℝ)-(w.getD j.val 0 : ℝ)| ≤ B :=
  storedEntryError_le T x M B

example {n : ℕ}
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x : Fin n) (out : CompletionBlock (2^T.registerBits))
    (high : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits))
    (hhigh : replay (2*T.classicalBits) out.directions (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) = some high)
    (a : Fin n) (ha : 0 < P a x) (aD : Fin (2^T.registerBits)) (haD : aD.val = a.val)
    (j : Fin (2^T.registerBits)) :
    ((2^T.registerBits : ℕ) : ℝ)*|emittedProduct out.directions 1 j aD-
      idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j| ≤
        (completionCertificate T x out high : ℝ) :=
  replay_certificate_columns C P k T hT x out high hhigh a ha aD haD j

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T) (x : Fin n) :
    ∃ checked, compileCheckedBlock T k x = some checked ∧
      compileBlock T x = some checked.block ∧
      replay (2*T.classicalBits) checked.block.directions (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) = some checked.highTable ∧
      checked.bound = completionCertificate T x checked.block checked.highTable ∧
      0 ≤ checked.bound ∧ checked.bound ≤ 1/((2^(k+3) : ℕ) : ℚ) ∧
      checked.block.directions.length ≤ 2*n ∧
      (∀ v, v ∈ checked.block.directions → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2) ∧
      (emittedProduct checked.block.directions 1)ᵀ*emittedProduct checked.block.directions 1=1 ∧
      (∀ a, 0 < P a x → ∀ aD : Fin (2^T.registerBits), aD.val = a.val → ∀ j,
        ((2^T.registerBits : ℕ) : ℝ)*|emittedProduct checked.block.directions 1 j aD-
          idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j| ≤ (checked.bound : ℝ)) :=
  compileCheckedBlock_endpoint S C P hC hP k T hT x

-- The actual independent check runs, including its failure branch.
example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some t => match (compileCheckedBlocks t 1).get 0 with
      | none => false
      | some c => decide (c.block.directions.map Vector.toList = [[2],[1]]) &&
        decide (c.highTable.toList.map Vector.toList = [[1]]) &&
        decide (c.bound = 1/((2^t.classicalBits : ℕ) : ℚ)+4/((2^(2*t.classicalBits) : ℕ) : ℚ))) = true := by decide +kernel
-- This malformed low-h table has no legal compileTargets derivation.
example : (match compileTargets 1 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some t => (compileCheckedBlock {t with classicalBits := 0} 1 0).isNone) = true := by decide +kernel
-- Original label 1 is kept despite the missing label 0.
example : (match compileTargets 2 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some t => decide (storedEntryError {t with registerBits := 1, columns := Vector.ofFn (fun _ => Vector.ofFn (fun a => if a.val=1 then some [1,0] else none))}
        0 (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData ![![0,1],![1,0]]) = 0)) = true := by decide +kernel
-- Generic getD can pad a malformed short list; MAX is not a validator.
example : (match compileTargets 2 (fun _ _ _ _ => 1) (fun _ _ => 1) 1 with
    | none => false
    | some t => decide (storedEntryError {t with registerBits := 1, columns := Vector.ofFn (fun _ => Vector.ofFn (fun a => if a.val=0 then some [1] else none))}
        0 (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) = 0)) = true := by decide +kernel
end Tests.CouplingCPCompletionCheck
