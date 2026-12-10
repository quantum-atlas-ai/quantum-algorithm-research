module

public import QuantumAlgorithmResearch.NsdeWiener.DirectionalLyapunov

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict consumers for the transverse and aligned covariance blocks
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerDirectionalLyapunovRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weak-noise eigenspace containing the quadratic outputs keeps
the actual physical drift difference within the certified margin for a
unit displacement in the transverse-noise example. -/
theorem transverse_noise_feedback_margin
    (L K : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSym : ∀ x y, ⟪x, K y⟫_ℝ = ⟪y, K x⟫_ℝ)
    (hNonneg : ∀ x, 0 ≤ ⟪x, K x⟫_ℝ)
    (hDamp : ∀ d, ⟪d, L d⟫_ℝ = -‖d‖ ^ 2)
    (hEnergy : ∀ z, ⟪z, Q z z⟫_ℝ = 0)
    (hWeak : ∀ u, K (Q u u) = (127 / 128 : ℝ) • Q u u)
    (hNorm : ∀ u, ‖u‖ = 1 → ‖Q u u‖ ≤ 5 / 4)
    (x y : E) (hUnit : ‖y - x‖ = 1) :
    (33 / 64 - ⟪x, K x⟫_ℝ) +
      (⟪y - x, (L y + Q y y) - (L x + Q x x)⟫_ℝ + 1 / 16) ≤ 0 := by
  let d := y - x
  let q := Q d d
  let v : E := (128 / 127 : ℝ) • q
  have hSolve : K v = q := by
    change K ((128 / 127 : ℝ) • Q d d) = Q d d
    rw [map_smul, hWeak d, smul_smul]
    norm_num
  have hSq : ‖q‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hNorm d hUnit) 2
  have hCert : ⟪v, q⟫_ℝ ≤ -4 * ((33 / 64 : ℝ) - 1 + 1 / 16) := by
    change ⟪(128 / 127 : ℝ) • q, q⟫_ℝ ≤ _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith only [hSq]
  have hPoint := (directional_quadratic_drift_iff K q v
    ((33 / 64 : ℝ) - 1 + 1 / 16) hSym hNonneg hSolve).2 hCert x
  have hDampEq (u : E) : ⟪u, L u⟫_ℝ = -⟪u, (LinearMap.id : E →ₗ[ℝ] E) u⟫_ℝ := by
    simpa only [LinearMap.id_apply, real_inner_self_eq_norm_sq] using hDamp u
  have hPhysical := quadratic_reference_direction_identity L LinearMap.id Q hDampEq
    hEnergy x y (0 : E) (fun _ => inner_zero_left _)
  simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq, hUnit, one_pow, sub_zero] at hPhysical
  rw [hPhysical]
  change (33 / 64 - ⟪x, K x⟫_ℝ) + (-1 - ⟪x, q⟫_ℝ + 1 / 16) ≤ 0
  linarith only [hPoint]

/-- The same trace term and damping fail the pointwise certificate when
the norm-saturating quadratic output is aligned with the high-noise
eigenspace. This failure uses the minimizing shift in the equivalence. -/
theorem aligned_noise_violates_directional_margin
    (K : E →ₗ[ℝ] E) (q : E)
    (hSym : ∀ x y, ⟪x, K y⟫_ℝ = ⟪y, K x⟫_ℝ)
    (hNonneg : ∀ x, 0 ≤ ⟪x, K x⟫_ℝ)
    (hHigh : K q = (1 / 2 : ℝ) • q) (hNorm : ‖q‖ = 5 / 4) :
    ¬ (∀ x, (33 / 64 - ⟪x, K x⟫_ℝ) + (-1 - ⟪x, q⟫_ℝ + 1 / 16) ≤ 0) := by
  intro hMargin
  have hSolve : K ((2 : ℝ) • q) = q := by
    rw [map_smul, hHigh, smul_smul]
    norm_num
  have hPoint (x : E) :
      ((33 / 64 : ℝ) - 1 + 1 / 16) - ⟪x, K x⟫_ℝ - ⟪x, q⟫_ℝ ≤ 0 := by
    linarith only [hMargin x]
  have hNecessary := (directional_quadratic_drift_iff K q ((2 : ℝ) • q)
    ((33 / 64 : ℝ) - 1 + 1 / 16) hSym hNonneg hSolve).1 hPoint
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hNorm] at hNecessary
  norm_num at hNecessary

end QuantumAlgorithmResearchTests.NsdeWienerDirectionalLyapunovRegression
