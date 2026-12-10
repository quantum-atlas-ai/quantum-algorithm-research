module

public import QuantumAlgorithmResearch.NsdeWiener.DirectionalLyapunov

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# A Schur bound for weighted Wiener stability

Eliminating a scalar coordinate gives a directional certificate on the
active drift subspace. The unweighted trace condition provides a
separate obstruction even when the direction has small diffusion.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped InnerProductSpace

/-- If the linear drift term lies in the active subspace, eliminating
the extra scalar coordinate reduces the quadratic drift certificate to
the Schur lower bound on the active energy. -/
public theorem scalar_block_directional_margin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b k base x : ℝ) (cross q y : E) (ha : 0 < a) (hk : 0 < k)
    (hSchur : k + ‖cross‖ ^ 2 / a ≤ b)
    (hDrive : ‖q‖ ^ 2 ≤ (-4 * base) * k) :
    base - (a * x ^ 2 - 2 * x * ⟪cross, y⟫_ℝ + b * ‖y‖ ^ 2) - ⟪y, q⟫_ℝ ≤ 0 := by
  let t := ⟪cross, y⟫_ℝ
  have hCrossSq : t ^ 2 ≤ ‖cross‖ ^ 2 * ‖y‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) (abs_real_inner_le_norm cross y) 2
    simpa only [t, sq_abs, mul_pow] using h
  have hCoeff : 0 ≤ a * (b - k) - ‖cross‖ ^ 2 := by
    have h := (div_le_iff₀ ha).mp (show ‖cross‖ ^ 2 / a ≤ b - k by
      linarith only [hSchur])
    simpa only [mul_comm (b - k) a] using sub_nonneg.mpr h
  have hScaled : 0 ≤ a * (a * x ^ 2 - 2 * x * t + (b - k) * ‖y‖ ^ 2) := by
    calc
      0 ≤ (a * x - t) ^ 2 + (a * (b - k) - ‖cross‖ ^ 2) * ‖y‖ ^ 2 +
          (‖cross‖ ^ 2 * ‖y‖ ^ 2 - t ^ 2) :=
        add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hCoeff (sq_nonneg _)))
          (sub_nonneg.mpr hCrossSq)
      _ = _ := by ring
  have hDen := (mul_nonneg_iff_of_pos_left ha).mp hScaled
  have hBlock : k * ‖y‖ ^ 2 ≤ a * x ^ 2 - 2 * x * t + b * ‖y‖ ^ 2 := by
    nlinarith only [hDen]
  let active : E →ₗ[ℝ] E := k • LinearMap.id
  have hSym (z w : E) : ⟪z, active w⟫_ℝ = ⟪w, active z⟫_ℝ := by
    simp only [active, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right]
    rw [real_inner_comm z w]
  have hNonneg (z : E) : 0 ≤ ⟪z, active z⟫_ℝ := by
    simp only [active, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_nonneg hk.le (sq_nonneg _)
  have hSolve : active (k⁻¹ • q) = q := by
    simp only [active, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      mul_inv_cancel₀ hk.ne', one_smul]
  have hInverse : ⟪k⁻¹ • q, q⟫_ℝ ≤ -4 * base := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_eq_div]
    exact (div_le_iff₀ hk).mpr hDrive
  have hActive := (directional_quadratic_drift_iff active q (k⁻¹ • q)
    base hSym hNonneg hSolve).mpr hInverse y
  simp only [active, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hActive
  change base - (a * x ^ 2 - 2 * x * t + b * ‖y‖ ^ 2) - ⟪y, q⟫_ℝ ≤ 0
  linarith only [hActive, hBlock]

/-- A large unweighted covariance trace precludes the required margin
in a unit-strength direction when its diffusion correction is between
zero and one. The estimate holds for every exponent and margin. -/
public theorem radial_trace_direction_budget_lt_one
    (c theta correction gamma : ℝ) (hc : 2 < c) (hTheta : 0 ≤ theta)
    (hCorrection : 0 ≤ correction) (hCorrectionMax : correction ≤ 1)
    (hGamma : 0 ≤ gamma) :
    8 * theta * correction * (1 - theta * c - gamma) < 1 := by
  have hcPos : 0 < c := by linarith only [hc]
  have hTimes : 0 ≤ (8 : ℝ) * theta := mul_nonneg (by norm_num) hTheta
  by_cases hRem : 1 - theta * c - gamma ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hTimes hCorrection) hRem).trans_lt
      (by norm_num)
  · have hRemPos : 0 ≤ 1 - theta * c - gamma := le_of_lt (lt_of_not_ge hRem)
    have hCap : 8 * theta * (1 - theta * c) ≤ 2 / c := by
      apply (le_div_iff₀ hcPos).mpr
      nlinarith only [sq_nonneg (2 * theta * c - 1)]
    calc
      _ = (8 * theta) * (correction * (1 - theta * c - gamma)) := by ring
      _ ≤ (8 * theta) * (1 - theta * c - gamma) := by
        apply mul_le_mul_of_nonneg_left _ hTimes
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hCorrectionMax hRemPos
      _ ≤ (8 * theta) * (1 - theta * c) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hGamma) hTimes
      _ ≤ 2 / c := hCap
      _ < 1 := (div_lt_iff₀ hcPos).mpr (by simpa only [one_mul] using hc)

end QuantumAlgorithmResearch.NsdeWiener
