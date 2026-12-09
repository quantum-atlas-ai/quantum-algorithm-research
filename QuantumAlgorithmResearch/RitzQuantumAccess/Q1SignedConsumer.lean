import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedSymbol
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1Consumer
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
/-!
# Actual Schur bounds and inverse for signed alias representatives

The Schur matrix is unchanged. Its lower bound and inverse are derived from
signed cosine intervals and exclusion of the common squared endpoint, not from
spectral or inverse-oracle assumptions.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- The same actual Schur block is coercive on the full signed cosine interval. -/
theorem q1_symbol_schur_lower_signed (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hne : c₁ ^ 2 ≠ 1 ∨ c₂ ^ 2 ≠ 1) (z : Fin 3 → ℂ) :
    3 * (∑ i, Complex.normSq (z i)) ≤
      (dotProduct (star z) (q1SymbolSchur c₁ c₂ *ᵥ z)).re := by
  have hb := q1_alias_coupling_bound_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne
  exact Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_lower _ _ _ _ _ _ hb.1.1 hb.2.1.1 hb.2.2.1
    hb.1.2.2.2.1 hb.2.1.2.2.2.1 z

/-- The genuine Schur inverse for every nonzero natural signed alias pair. -/
theorem q1_symbol_schur_inverse_signed (c₁ c₂ : ℝ)
    (h₁₀ : -1 ≤ c₁) (h₁₁ : c₁ ≤ 1) (h₂₀ : -1 ≤ c₂) (h₂₁ : c₂ ≤ 1)
    (hne : c₁ ^ 2 ≠ 1 ∨ c₂ ^ 2 ≠ 1) :
    q1SymbolSchur c₁ c₂ * (q1SymbolSchur c₁ c₂)⁻¹ = 1 ∧
      (q1SymbolSchur c₁ c₂)⁻¹ * q1SymbolSchur c₁ c₂ = 1 := by
  have hker (z : Fin 3 → ℂ) (hz : q1SymbolSchur c₁ c₂ *ᵥ z = 0) : z = 0 := by
    have hl := q1_symbol_schur_lower_signed c₁ c₂ h₁₀ h₁₁ h₂₀ h₂₁ hne z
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
