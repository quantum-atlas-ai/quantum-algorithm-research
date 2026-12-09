import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDLComplex
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedChannel
import Mathlib.Logic.Equiv.Fin.Basic
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # The actual rational reshuffle has an executable CP decision

The source array is read in the compiler's `(a*n+x,b*n+y)` order. Legal
source and stationary-law assumptions are the existing general contracts;
the numerical decision and returned factor are computed from rational C.
This does not implement the separate raw-input law validator or the
rounded shared-basis completion and quantum source channel.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open scoped BigOperators ComplexOrder

def sourceMatrix (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ) :
    Matrix (Fin (n*n)) (Fin (n*n)) ℚ := fun i j =>
  let a := finProdFinEquiv.symm i
  let b := finProdFinEquiv.symm j
  C a.1 b.1 a.2 b.2

def sourceCompute (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ) : Option (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data (n*n)) :=
  Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute (n*n) (sourceMatrix n C)

def sourceIsCP (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ) : Bool :=
  Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD (n*n) (sourceMatrix n C)

theorem sourceMatrix_entry (n : ℕ) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (a b x y : Fin n) : sourceMatrix n C (finProdFinEquiv (a,x)) (finProdFinEquiv (b,y)) = C a b x y := by
  simp [sourceMatrix]

theorem sourceMatrix_index (n : ℕ) (a x : Fin n) :
    (finProdFinEquiv (a,x) : Fin (n*n)).val = a.val*n+x.val := by
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem sourceMatrix_complex {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) :
    complexMatrix (sourceMatrix n C) =
      (General.reshuffled S).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext i j
  change (C _ _ _ _ : ℂ) = (S.coupling _ _ _ _ : ℂ)
  rw [← hC]
  norm_cast

/-- The computed LDL accepts exactly when the original weighted source
map is CP. The factor and the requested conclusion are not inputs. -/
theorem sourceCompute_cp_iff {n : ℕ} (S : General.CouplingSource (Fin n))
    (π : General.StationaryLaw S) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) :
    (∃ F, sourceCompute n C = some F) ↔ CompletelyPositive (General.weightedMap S π) := by
  rw [sourceCompute,compute_complex_success_iff,sourceMatrix_complex S C hC,
    Matrix.posSemidef_submatrix_equiv]
  exact (General.weightedMap_completelyPositive_iff S π).symm

theorem sourceIsCP_iff {n : ℕ} (S : General.CouplingSource (Fin n))
    (π : General.StationaryLaw S) (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) :
    sourceIsCP n C = true ↔ CompletelyPositive (General.weightedMap S π) := by
  rw [← sourceCompute_cp_iff S π C hC]
  unfold sourceIsCP Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.isPSD sourceCompute
  cases hc : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute (n*n) (sourceMatrix n C) <;> simp

theorem sourceCompute_factor {n : ℕ} (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data (n*n)) (hF : sourceCompute n C = some F) :
    F.lower * Matrix.diagonal F.diagonal * F.lowerᵀ = sourceMatrix n C ∧
    (∀ j, 0 ≤ F.diagonal j) ∧ (∀ i, F.lower i i = 1) ∧ (∀ i j, i < j → F.lower i j = 0) := by
  obtain ⟨hEq,hd⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute_sound (n*n) (sourceMatrix n C) F hF
  obtain ⟨hu,ht⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute_lower (n*n) (sourceMatrix n C) F hF
  exact ⟨hEq,hd,hu,ht⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
