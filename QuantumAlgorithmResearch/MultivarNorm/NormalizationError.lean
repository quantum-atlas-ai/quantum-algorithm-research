module

public import QuantumAlgorithmResearch.MultivarNorm.NormalizationData
public import Mathlib.Tactic
/-! # The error cost of changing the ideal normalization

For `x = P/B` and `a = β/B`, an implementation of `a⁻¹ • x` is close to
`x` when the excess normalization is small. This analytic bridge does not
make its ideal selected block equal to `x`, nor synthesize an oracle circuit.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- A normalization ratio in `[1, 1+δ]` loses at most `δ/(1+δ)` in relative amplitude. -/
theorem normalization_defect_bound (a δ : ℝ) (ha : 1 ≤ a) (hδ : 0 ≤ δ)
    (hau : a ≤ 1 + δ) :
    0 ≤ normalizationDefect a ∧ normalizationDefect a ≤ δ / (1 + δ) := by
  have hap : 0 < a := by linarith
  have hdp : 0 < 1 + δ := by linarith
  unfold normalizationDefect
  constructor
  · rw [sub_nonneg]
    exact (inv_le_one₀ hap).mpr ha
  · have hi : (1 + δ)⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hdp hap).mpr hau
    have he : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by
      field_simp
      ring
    linarith

/-- Compilation error and the relative normalization defect add in the same norm. -/
theorem normalized_target_error (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x z : E) (a δ ε : ℝ) (ha : 1 ≤ a) (hδ : 0 ≤ δ) (hau : a ≤ 1 + δ)
    (hx : ‖x‖ ≤ 1) (hz : ‖z - a⁻¹ • x‖ ≤ ε) :
    ‖z - x‖ ≤ ε + δ / (1 + δ) := by
  obtain ⟨hpos, hbound⟩ := normalization_defect_bound a δ ha hδ hau
  have hdist : ‖a⁻¹ • x - x‖ ≤ δ / (1 + δ) := by
    have he : a⁻¹ • x - x = (a⁻¹ - 1) • x := by
      rw [sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    change |normalizationDefect a| * ‖x‖ ≤ δ / (1 + δ)
    rw [abs_of_nonneg hpos]
    exact (mul_le_mul_of_nonneg_left hx hpos).trans (by simpa using hbound)
  calc
    ‖z - x‖ = ‖(z - a⁻¹ • x) + (a⁻¹ • x - x)‖ := by congr 1; abel
    _ ≤ ‖z - a⁻¹ • x‖ + ‖a⁻¹ • x - x‖ := norm_add_le _ _
    _ ≤ ε + δ / (1 + δ) := add_le_add hz hdist

end QuantumAlgorithmResearch.MultivarNorm
