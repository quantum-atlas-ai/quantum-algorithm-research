module

public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!

# Diameter of a capped terminal noise slice

An integrated Gaussian driver separates endpoints even when the nonlinear
drift is controlled only along the two trajectories being compared.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- An endpoint displacement with a controlled drift defect separates
two driver values. Two endpoints in the same norm ball therefore force
an explicit upper bound on the width of their common noise slice. -/
public theorem capped_terminal_slice_width
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e x y : E) (gain g₁ g₂ q M u : ℝ) (he : ‖e‖ = 1)
    (hgain : 0 < gain) (hg : g₁ ≤ g₂) (hq : q ≤ 1 / 3) (hM : 0 ≤ M)
    (hsup : M ≤ gain * (g₂ - g₁) + q * M)
    (hendpoint : ‖y - x - (gain * (g₂ - g₁)) • e‖ ≤ q * M)
    (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ u) :
    g₂ - g₁ ≤ 4 * u / gain := by
  have hA : 0 ≤ gain * (g₂ - g₁) := mul_nonneg hgain.le (sub_nonneg.mpr hg)
  have hqM : q * M ≤ (1 / 3 : ℝ) * M := mul_le_mul_of_nonneg_right hq hM
  have hhalf : q * M ≤ gain * (g₂ - g₁) / 2 := by
    linarith only [hsup, hqM]
  have hsplit :
      (gain * (g₂ - g₁)) • e = (y - x) - (y - x - (gain * (g₂ - g₁)) • e) := by
    abel
  have hdist : ‖y - x‖ ≤ u + u := (norm_sub_le y x).trans (add_le_add hy hx)
  have hbound : gain * (g₂ - g₁) ≤ u + u + q * M := by
    calc
      _ = ‖(gain * (g₂ - g₁)) • e‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA, he, mul_one]
      _ = ‖(y - x) - (y - x - (gain * (g₂ - g₁)) • e)‖ :=
        congrArg (fun z : E => ‖z‖) hsplit
      _ ≤ ‖y - x‖ + ‖y - x - (gain * (g₂ - g₁)) • e‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hdist hendpoint
  have hwidth : gain * (g₂ - g₁) ≤ 4 * u := by linarith only [hbound, hhalf]
  exact (le_div_iff₀ hgain).2 (by simpa only [mul_comm (g₂ - g₁) gain] using hwidth)

end QuantumAlgorithmResearch.NsdeWiener
