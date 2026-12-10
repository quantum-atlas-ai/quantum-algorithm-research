module

public import QuantumAlgorithmResearch.NsdeWiener.RecenteredBridgeResidual

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict consumer for a physical clamp and two defect sources
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerRecenteredBridgeResidualRegression

open QuantumAlgorithmResearch.NsdeWiener
open MeasureTheory
open scoped BigOperators

private theorem clamp_dist_to_inner_point_le (M raw y : ℝ)
    (hLower : -M ≤ y) (hUpper : y ≤ M) :
    ‖min M (max (-M) raw) - y‖ ≤ ‖raw - y‖ := by
  have hRadius : -M ≤ M := hLower.trans hUpper
  simp only [Real.norm_eq_abs]
  by_cases hBelow : raw ≤ -M
  · rw [max_eq_left hBelow, min_eq_right hRadius,
      abs_of_nonpos (sub_nonpos.mpr hLower),
      abs_of_nonpos (sub_nonpos.mpr (hBelow.trans hLower))]
    linarith only [hBelow]
  · have hAboveLower : -M ≤ raw := le_of_lt (lt_of_not_ge hBelow)
    rw [max_eq_right hAboveLower]
    by_cases hAbove : M ≤ raw
    · rw [min_eq_left hAbove, abs_of_nonneg (sub_nonneg.mpr hUpper),
        abs_of_nonneg (sub_nonneg.mpr (hUpper.trans hAbove))]
      linarith only [hAbove]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hAbove))]

/-- The actual scalar clamp can transport a combined Gram residual
and canonical endpoint error. The affine reference flow contributes a
translation cost proportional to the deviation of its propagator
from one, while the individual defect increments cancel. -/
theorem clipped_affine_recentered_endpoint
    (grid defect : ℕ → ℝ) (rate : ℝ → ℝ)
    (x target gram endpoint remainder : ℕ → ℝ)
    (M : ℝ) (hIntegrable : ∀ i, IntervalIntegrable rate volume (grid i) (grid (i + 1)))
    (hInterior : ∀ i, -M ≤ target (i + 1) + (gram (i + 1) + endpoint (i + 1)) ∧
      target (i + 1) + (gram (i + 1) + endpoint (i + 1)) ≤ M)
    (hStep : ∀ i, x (i + 1) = min M (max (-M)
      (target (i + 1) + Real.exp (∫ t in grid i..grid (i + 1), rate t) * (x i - target i) +
        (gram (i + 1) - gram i) + (endpoint (i + 1) - endpoint i) + remainder i)))
    (hRemainder : ∀ i, ‖remainder i‖ ≤ defect i) (m : ℕ) :
    ‖x m - target m‖ ≤ ‖gram m + endpoint m‖ +
      (‖x 0 - (gram 0 + endpoint 0) - target 0‖ * Real.exp (∫ t in grid 0..grid m, rate t) +
        ∑ i ∈ Finset.Ico 0 m,
          (defect i + |Real.exp (∫ t in grid i..grid (i + 1), rate t) - 1| *
            ‖gram i + endpoint i‖) * Real.exp (∫ t in grid (i + 1)..grid m, rate t)) := by
  let shift (i : ℕ) := gram i + endpoint i
  let factor (i : ℕ) := Real.exp (∫ t in grid i..grid (i + 1), rate t)
  let gain (i : ℕ) := |factor i - 1|
  let flow (i : ℕ) (z : ℝ) := target (i + 1) + factor i * (z - target i)
  let raw (i : ℕ) :=
    flow i (x i) + (gram (i + 1) - gram i) + (endpoint (i + 1) - endpoint i) + remainder i
  have hRaw (i : ℕ) : raw i = flow i (x i) + (shift (i + 1) - shift i) + remainder i := by
    dsimp only [raw, shift]
    ring
  have hProject (i : ℕ) : ‖x (i + 1) - (target (i + 1) + shift (i + 1))‖ ≤
      ‖raw i - (target (i + 1) + shift (i + 1))‖ + (0 : ℝ) := by
    have hx : x (i + 1) = min M (max (-M) (raw i)) := hStep i
    rw [hx, add_zero]
    exact clamp_dist_to_inner_point_le M (raw i) (target (i + 1) + shift (i + 1))
      (hInterior i).1 (hInterior i).2
  have hFlow (i : ℕ) : ‖flow i (x i - shift i) - target (i + 1)‖ ≤
      factor i * ‖x i - shift i - target i‖ := by
    have hDiff : flow i (x i - shift i) - target (i + 1) =
        factor i * (x i - shift i - target i) := by
      dsimp only [flow]
      ring
    have hPos : 0 < factor i := Real.exp_pos _
    simp only [hDiff, Real.norm_eq_abs, abs_mul, abs_of_pos hPos, le_refl]
  have hTranslation (i : ℕ) : ‖flow i (x i) - flow i (x i - shift i) - shift i‖ ≤
      gain i * ‖shift i‖ := by
    have hDiff : flow i (x i) - flow i (x i - shift i) - shift i =
        (factor i - 1) * shift i := by
      dsimp only [flow]
      ring
    simp only [hDiff, gain, Real.norm_eq_abs, abs_mul, le_refl]
  have hBound := recentered_restart_integrated_bound grid gain defect (fun _ => 0) rate
    flow x target raw shift remainder hIntegrable hRaw hProject hFlow hTranslation hRemainder m
  simpa only [shift, gain, factor, add_zero] using hBound

end QuantumAlgorithmResearchTests.NsdeWienerRecenteredBridgeResidualRegression
