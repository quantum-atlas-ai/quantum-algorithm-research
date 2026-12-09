import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Complex.BigOperators
/-! # The computed rational LDL criterion on the complex carrier

Complex PSD restricts to the real quadratic form. The converse is derived
from the actual computed factor, with no supplied Gram factor.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open scoped BigOperators ComplexOrder

noncomputable def complexMatrix {I J : Type*} (K : Matrix I J ℚ) : Matrix I J ℂ :=
  fun i j => (K i j : ℂ)

theorem real_psd_of_complex {n : ℕ} (K : Matrix (Fin n) (Fin n) ℚ)
    (hK : (complexMatrix K).PosSemidef) : (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix K).PosSemidef := by
  have hs : (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix K).IsHermitian := by
    ext i j
    have h := congrArg (fun A => (A i j).re) hK.1
    simpa [complexMatrix,Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix] using h
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hs
  intro x
  have h := (Complex.nonneg_iff.mp (hK.dotProduct_mulVec_nonneg (fun i => (x i : ℂ)))).1
  simpa [dotProduct,Matrix.mulVec,complexMatrix,Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix,Complex.mul_re] using h

theorem complexMatrix_factor {n : ℕ} (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n) : complexMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.factor F) =
    complexMatrix F.lower * Matrix.diagonal (fun i => (F.diagonal i : ℂ)) * (complexMatrix F.lower)ᴴ := by
  ext i j
  change (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.factor F i j : ℂ) = _
  rw [Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.factor_entry,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,complexMatrix]
  simp

theorem factor_complex_psd {n : ℕ} (F : Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.Data n) (hd : ∀ i, 0 ≤ F.diagonal i) :
    (complexMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.factor F)).PosSemidef := by
  have hD : (Matrix.diagonal (fun i => (F.diagonal i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => by
      change (0 : ℂ) ≤ (F.diagonal i : ℂ)
      have h : (0 : ℝ) ≤ (F.diagonal i : ℝ) := by exact_mod_cast hd i
      simpa using Complex.zero_le_real.mpr h)
  rw [complexMatrix_factor]
  exact hD.mul_mul_conjTranspose_same (complexMatrix F.lower)

theorem compute_complex_success_iff (n : ℕ) (K : Matrix (Fin n) (Fin n) ℚ) :
    (∃ F, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute n K = some F) ↔ (complexMatrix K).PosSemidef := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨hEq,hd⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute_sound n K F hF
    rw [← hEq]
    exact factor_complex_psd F hd
  · intro hK
    exact Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.compute_complete n K (real_psd_of_complex K hK)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
