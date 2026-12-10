import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDLSource
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Strict consumers of computed data, not supplied factors or CP certificates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Tests.CouplingCPRationalLDL
open Qatlib QuantumAlgorithmResearch.CouplingCPCharacterization Matrix
open RationalLDL
open scoped ComplexOrder

example (n : ℕ) (K : Matrix (Fin n) (Fin n) ℚ) :
    ((∃ F, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute n K = some F) ↔ Matrix.PosSemidef (fun i j => (K i j : ℝ))) ∧
    ((∃ F, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute n K = some F) ↔ Matrix.PosSemidef (fun i j => (K i j : ℂ))) :=
  ⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute_success_iff n K,compute_complex_success_iff n K⟩

example (n : ℕ) (K : Matrix (Fin n) (Fin n) ℚ) (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n)
    (hF : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute n K = some F) :
    F.lower * Matrix.diagonal F.diagonal * F.lowerᵀ = K ∧
    (∀ i, 0 ≤ F.diagonal i) ∧ (∀ i, F.lower i i = 1) ∧
    (∀ i j, i < j → F.lower i j = 0) := by
  obtain ⟨he,hd⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute_sound n K F hF
  obtain ⟨hu,ht⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute_lower n K F hF
  exact ⟨he,hd,hu,ht⟩

example {n : ℕ} (S : General.CouplingSource (Fin n)) (π : General.StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) :
    (sourceIsCP n C = true ↔ CompletelyPositive (General.weightedMap S π)) ∧
    ((∃ F, sourceCompute n C = some F) ↔ CompletelyPositive (General.weightedMap S π)) :=
  ⟨sourceIsCP_iff S π C hC,sourceCompute_cp_iff S π C hC⟩

example (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ) (a b x y : Fin n) :
    (finProdFinEquiv (a,x) : Fin (n*n)).val = a.val*n+x.val ∧
    sourceMatrix n C (finProdFinEquiv (a,x)) (finProdFinEquiv (b,y)) = C a b x y :=
  ⟨sourceMatrix_index n a x,sourceMatrix_entry n C a b x y⟩

example : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD 0 (fun i => Fin.elim0 i) = true := by decide +kernel
example : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD 1 (fun _ _ => -1) = false := by decide +kernel
-- A zero diagonal does not permit a nonzero residual column.
example : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD 2 ![![0,1],![1,0]] = false := by decide +kernel
example : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD 2 ![![1,2],![2,1]] = false := by decide +kernel
example : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD 2 ![![1,1],![0,1]] = false := by decide +kernel
example : (match Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute 2 ![![1,1],![1,1]] with
    | none => false
    | some F => decide (F.lower 1 0 = 1 ∧ F.diagonal 0 = 1 ∧ F.diagonal 1 = 0)) = true := by
  decide +kernel
example : (match Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute 3 ![![0,0,0],![0,2,4],![0,4,8]] with
    | none => false
    | some F => decide (F.diagonal 0 = 0 ∧ F.diagonal 1 = 2 ∧ F.diagonal 2 = 0 ∧
        F.lower 2 1 = 2)) = true := by
  decide +kernel
example : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD 2 ![![(1/1048576), (1/1024)],![(1/1024),1]] = true := by
  decide +kernel

end Tests.CouplingCPRationalLDL
