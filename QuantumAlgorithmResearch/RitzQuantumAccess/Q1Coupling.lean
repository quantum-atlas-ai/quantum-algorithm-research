import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
/-!
# Explicit scalar bounds for the Q1 alias coupling

The scalar symbols are computed from two cosine parameters in `[0, 1]`.
Their bounds and the positivity of the nonzero coarse-mode denominator are
proved, rather than supplied as spectral-oracle assumptions. This module does
not identify a finite-element matrix or supply an efficient quantum circuit.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.RitzQuantumAccess

private theorem q1_scalar_bounds (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ 3 * (1 - c ^ 2) / (1 + 2 * c ^ 2) ∧
    3 * (1 - c ^ 2) / (1 + 2 * c ^ 2) ≤ 3 ∧
    (3 * c / Real.sqrt (4 - c ^ 2)) ^ 2 ≤ 3 ∧
    3 ≤ 12 * (1 + 2 * c ^ 2) / (4 - c ^ 2) ∧
    12 * (1 + 2 * c ^ 2) / (4 - c ^ 2) ≤ 12 := by
  have hc2 : c ^ 2 ≤ 1 := (sq_le_one_iff₀ hc0).2 hc1
  have hden : 0 < 1 + 2 * c ^ 2 := by nlinarith [sq_nonneg c]
  have hsqrt : 0 < 4 - c ^ 2 := by nlinarith
  refine ⟨div_nonneg (by nlinarith) hden.le, ?_, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg c]
  · rw [div_pow, Real.sq_sqrt hsqrt.le]
    apply (div_le_iff₀ hsqrt).2
    nlinarith
  · apply (le_div_iff₀ hsqrt).2
    nlinarith [sq_nonneg c]
  · apply (div_le_iff₀ hsqrt).2
    nlinarith

private theorem q1_t_pos (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc : c ≠ 1) :
    0 < 3 * (1 - c ^ 2) / (1 + 2 * c ^ 2) := by
  have hc2 : c ^ 2 < 1 := (sq_lt_one_iff₀ hc0).2 (lt_of_le_of_ne hc1 hc)
  apply div_pos
  · nlinarith
  · nlinarith [sq_nonneg c]

/-- Nonzero coarse Q1 modes have bounded explicit alias couplings. The
single-variable `t`, `r`, and `s` bounds are derived from their formulas and
are included for consumers such as the Schur quadratic-form certificate. -/
theorem q1_alias_coupling_bound
    (c₁ c₂ : ℝ) (h₁₀ : 0 ≤ c₁) (h₁₁ : c₁ ≤ 1)
    (h₂₀ : 0 ≤ c₂) (h₂₁ : c₂ ≤ 1) (hne : c₁ ≠ 1 ∨ c₂ ≠ 1) :
    let t : ℝ → ℝ := fun c => 3 * (1-c^2)/(1+2*c^2)
    let r : ℝ → ℝ := fun c => 3*c/Real.sqrt (4-c^2)
    let s : ℝ → ℝ := fun c => 12*(1+2*c^2)/(4-c^2)
    (0 ≤ t c₁ ∧ t c₁ ≤ 3 ∧ (r c₁)^2 ≤ 3 ∧ 3 ≤ s c₁ ∧ s c₁ ≤ 12) ∧
    (0 ≤ t c₂ ∧ t c₂ ≤ 3 ∧ (r c₂)^2 ≤ 3 ∧ 3 ≤ s c₂ ∧ s c₂ ≤ 12) ∧
    0 < t c₁ + t c₂ ∧
    (t c₂*r c₂/(t c₁+t c₂))^2 +
    (t c₁*r c₁/(t c₁+t c₂))^2 ≤ 3 := by
  have h₁ := q1_scalar_bounds c₁ h₁₀ h₁₁
  have h₂ := q1_scalar_bounds c₂ h₂₀ h₂₁
  let t₁ := 3 * (1 - c₁ ^ 2) / (1 + 2 * c₁ ^ 2)
  let t₂ := 3 * (1 - c₂ ^ 2) / (1 + 2 * c₂ ^ 2)
  let r₁ := 3 * c₁ / Real.sqrt (4 - c₁ ^ 2)
  let r₂ := 3 * c₂ / Real.sqrt (4 - c₂ ^ 2)
  have ht₁ : 0 ≤ t₁ := h₁.1
  have ht₂ : 0 ≤ t₂ := h₂.1
  have hr₁ : r₁ ^ 2 ≤ 3 := h₁.2.2.1
  have hr₂ : r₂ ^ 2 ≤ 3 := h₂.2.2.1
  have hT : 0 < t₁ + t₂ := by
    rcases hne with hc₁ | hc₂
    · exact add_pos_of_pos_of_nonneg (q1_t_pos c₁ h₁₀ h₁₁ hc₁) ht₂
    · exact add_pos_of_nonneg_of_pos ht₁ (q1_t_pos c₂ h₂₀ h₂₁ hc₂)
  dsimp only
  refine ⟨h₁, h₂, hT, ?_⟩
  change (t₂ * r₂ / (t₁ + t₂)) ^ 2 + (t₁ * r₁ / (t₁ + t₂)) ^ 2 ≤ 3
  rw [div_pow, div_pow, ← add_div]
  apply (div_le_iff₀ (pow_pos hT 2)).2
  have hprod₁ := mul_le_mul_of_nonneg_left hr₁ (sq_nonneg t₁)
  have hprod₂ := mul_le_mul_of_nonneg_left hr₂ (sq_nonneg t₂)
  nlinarith [mul_nonneg ht₁ ht₂]

end QuantumAlgorithmResearch.RitzQuantumAccess
