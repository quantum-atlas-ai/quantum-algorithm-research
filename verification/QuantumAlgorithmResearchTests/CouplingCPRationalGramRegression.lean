import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalGram
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Strict actual positive-pivot data, source Gram and signed target consumers. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Tests.CouplingCPRationalGram
open Qatlib QuantumAlgorithmResearch.CouplingCPCharacterization Matrix
open RationalLDL
open scoped BigOperators

example (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (Q : Compression (n*n)) (hQ : sourceCompression n C = some Q) :
    (∃ F, sourceCompute n C = some F ∧ Q = compress F) ∧
    Q.indices.length ≤ n*n ∧ (∀ j, 0 < Q.diagonal j) ∧
    gram Q * (gram Q)ᵀ = (fun i j => (sourceMatrix n C i j : ℝ)) :=
  ⟨sourceCompression_data n C Q hQ,sourceCompression_sound n C Q hQ⟩

example {n : ℕ} (S : General.CouplingSource (Fin n)) (π : General.StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) :
    (∃ Q, sourceCompression n C = some Q) ↔ CompletelyPositive (General.weightedMap S π) :=
  sourceCompression_cp_iff S π C hC

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (Q : Compression (n*n)) (hQ : sourceCompression n C = some Q)
    (a b x : Fin n) (ha : 0 < P a x) (hb : 0 < P b x) :
    (0 < Q.indices.length) ∧
    (∑ j, ((Q.lower (finProdFinEquiv (a,x)) j : ℝ) * Real.sqrt ((Q.diagonal j : ℝ)/(P a x : ℝ))) *
      ((Q.lower (finProdFinEquiv (b,x)) j : ℝ) * Real.sqrt ((Q.diagonal j : ℝ)/(P b x : ℝ)))) =
        if a = b then 1 else 0 :=
  ⟨sourceCompression_nonempty S C hC Q hQ x,
    sourceCompression_orthonormal S C P hC hP Q hQ a b x ha hb⟩

example {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (Q : Compression (n*n)) (hQ : sourceCompression n C = some Q)
    (a x : Fin n) (ha : 0 < P a x) (j : Fin Q.indices.length) :
    0 ≤ Q.lower (finProdFinEquiv (a,x)) j ^ 2 * Q.diagonal j / P a x ∧
    Q.lower (finProdFinEquiv (a,x)) j ^ 2 * Q.diagonal j / P a x ≤ 1 :=
  sourceCompression_radicand S C P hC hP Q hQ a x ha j

example {m : ℕ} (Q : Compression m) (hd : ∀ j, 0 ≤ Q.diagonal j) (p : ℚ) (hp : 0 < p)
    (i : Fin m) (j : Fin Q.indices.length) :
    (Q.lower i j : ℝ) * Real.sqrt ((Q.diagonal j : ℝ)/(p : ℝ)) =
      if 0 ≤ Q.lower i j then Real.sqrt ((Q.lower i j ^ 2 * Q.diagonal j / p : ℚ) : ℝ)
      else -Real.sqrt ((Q.lower i j ^ 2 * Q.diagonal j / p : ℚ) : ℝ) :=
  normalizedRow_signed_sqrt Q hd p hp i j

example {m : ℕ} (Q : Compression m) (i : Fin m) : normalizedRow Q 0 i = 0 := by
  funext j
  simp [normalizedRow]

example {n : ℕ} (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n) : (positivePivots F).Pairwise (fun i j => i < j) :=
  positivePivots_ordered F

-- Removing zero pivots must keep original, possibly nonconsecutive indices.
example : (match Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute 4 ![![0,0,0,0],![0,2,0,0],![0,0,0,0],![0,0,0,3]] with
    | none => false
    | some F => (compress F).indices.map Fin.val == [1,3]) = true := by decide +kernel
example : (match Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute 3 ![![0,0,0],![0,2,4],![0,4,8]] with
    | none => false
    | some F => (compress F).indices.map Fin.val == [1]) = true := by decide +kernel
example : (match Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute 2 ![![1,-2],![-2,4]] with
    | none => false
    | some F => decide ((compress F).indices.map Fin.val = [0]) &&
        decide (List.ofFn (fun j => (compress F).lower 1 j) = [-2])) = true := by decide +kernel

end Tests.CouplingCPRationalGram
