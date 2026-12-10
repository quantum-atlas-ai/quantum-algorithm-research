module

public import QuantumAlgorithmResearch.MultivarNorm.NormalizationError
public import Qatlib.Concepts.BlockEncoding.Basic

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Relative normalization error for an actual selected matrix block

The norm is the spectral operator norm, including for rectangular blocks.
`ε` bounds the normalized selected-block error, rather than `‖P - β M‖`.
The conclusion is an approximate bound, not an exact encoding at normalization B.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Changing the requested normalization of an actual compressed block costs
at most the relative defect, uniformly over any target with norm at most B. -/
theorem compressed_normalized_target_error {H I O : Type}
    [Fintype H] [Fintype I] [Fintype O]
    [_unusedDecidableEqH : DecidableEq H] [DecidableEq I] [_unusedDecidableEqO : DecidableEq O]
    (P : Matrix O I ℂ) (U : Matrix H H ℂ) (L : Matrix H O ℂ) (R : Matrix H I ℂ)
    (B β δ ε : ℝ) (hB : 0 < B) (hP : ‖P‖ ≤ B) (hβ : B ≤ β)
    (hδ : 0 ≤ δ) (hu : β ≤ (1 + δ) * B)
    (herr : ‖compress L U R - β⁻¹ • P‖ ≤ ε) :
    ‖compress L U R - B⁻¹ • P‖ ≤ ε + δ / (1 + δ) := by
  have hβp : 0 < β := hB.trans_le hβ
  have ha : 1 ≤ β / B := (le_div_iff₀ hB).mpr (by simpa using hβ)
  have hau : β / B ≤ 1 + δ := (div_le_iff₀ hB).mpr hu
  have hx : ‖B⁻¹ • P‖ ≤ (1 : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]
    calc
      B⁻¹ * ‖P‖ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hB.le)
      _ = 1 := inv_mul_cancel₀ hB.ne'
  have he : (β / B)⁻¹ • (B⁻¹ • P) = β⁻¹ • P := by
    rw [smul_smul]
    congr 1
    field_simp
  exact normalized_target_error (Matrix O I ℂ) (B⁻¹ • P) (compress L U R)
    (β / B) δ ε ha hδ hau hx (by simpa only [he] using herr)

end QuantumAlgorithmResearch.MultivarNorm
