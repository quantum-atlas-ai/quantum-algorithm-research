import QuantumAlgorithmResearch.RitzQuantumAccess.Q1Coupling
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-!
# Actual Schur-block consumer of the explicit Q1 parameter certificate

Both the stable quadratic bound and a genuine two-sided matrix inverse follow
from the cosine interval and exclusion of the common zero coarse mode. No
inverse or spectral certificate is assumed. This is not yet the finite-element
Fourier identification or an efficient implementation of the inverse.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- The coarse-eliminated block at the two explicit cosine parameters. -/
noncomputable def q1SymbolSchur (c₁ c₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock
    (3 * (1-c₁^2)/(1+2*c₁^2)) (3 * (1-c₂^2)/(1+2*c₂^2))
    (3*c₁/Real.sqrt (4-c₁^2)) (3*c₂/Real.sqrt (4-c₂^2))
    (12*(1+2*c₁^2)/(4-c₁^2)) (12*(1+2*c₂^2)/(4-c₂^2))

/-- The actual explicit symbol block inherits the uniform quadratic lower bound. -/
theorem q1_symbol_schur_lower (c₁ c₂ : ℝ)
    (h₁₀ : 0 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : 0 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hne : c₁ ≠ 1 ∨ c₂ ≠ 1) (z : Fin 3 → ℂ) :
    3 * (∑ i, Complex.normSq (z i)) ≤
      (dotProduct (star z) (q1SymbolSchur c₁ c₂ *ᵥ z)).re := by
  have hb := q1_alias_coupling_bound c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne
  exact Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_lower _ _ _ _ _ _ hb.1.1 hb.2.1.1 hb.2.2.1
    hb.1.2.2.2.1 hb.2.1.2.2.2.1 z

/-- The explicit nonzero-mode Schur block has an actual two-sided inverse;
invertibility is derived from the uniform quadratic bound, not an input. -/
theorem q1_symbol_schur_inverse (c₁ c₂ : ℝ)
    (h₁₀ : 0 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : 0 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hne : c₁ ≠ 1 ∨ c₂ ≠ 1) :
    q1SymbolSchur c₁ c₂ * (q1SymbolSchur c₁ c₂)⁻¹ = 1 ∧
      (q1SymbolSchur c₁ c₂)⁻¹ * q1SymbolSchur c₁ c₂ = 1 := by
  have hker (z : Fin 3 → ℂ) (hz : q1SymbolSchur c₁ c₂ *ᵥ z = 0) : z = 0 := by
    have hl := q1_symbol_schur_lower c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne z
    rw [hz, dotProduct_zero, Complex.zero_re] at hl
    have hs : ∑ i, Complex.normSq (z i) = 0 := by
      have hn : 0 ≤ ∑ i, Complex.normSq (z i) :=
        Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z i)
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => Complex.normSq_nonneg (z i))).mp hs
    funext i
    exact Complex.normSq_eq_zero.mp (hall i (Finset.mem_univ i))
  have hinj : Function.Injective (q1SymbolSchur c₁ c₂).mulVec := by
    intro x y hxy
    have hz : q1SymbolSchur c₁ c₂ *ᵥ (x-y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hker (x-y) hz)
  have hu := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  exact ⟨Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
