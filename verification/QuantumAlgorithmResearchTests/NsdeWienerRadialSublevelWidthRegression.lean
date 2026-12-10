module

public import QuantumAlgorithmResearch.NsdeWiener.RadialSublevelWidth

public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumer for the two half-window bridge tents
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerRadialSublevelWidthRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- Each normalized half-window bridge tent has squared integral `1/48`.
Thus the frozen transverse Itô response along a unit parameter ray
has quadratic coefficient `gamma * ell² / 48`. A nonnegative initial
ray slope is allowed, as for a constrained minimum on a box boundary. -/
theorem half_window_tent_radial_area_bound
    (gamma ell d a b r : ℝ) (hgamma : 0 < gamma) (hell : 0 < ell)
    (hd : 0 ≤ d) (hab : a ≤ b)
    (hBand : (d * b + (gamma * ell ^ 2 / 48) * b ^ 2) -
        (d * a + (gamma * ell ^ 2 / 48) * a ^ 2) ≤ 2 * r) :
    (∫ t in a..b, t) ≤ 48 * r / (gamma * ell ^ 2) := by
  have hk : 0 < gamma * ell ^ 2 / 24 :=
    div_pos (mul_pos hgamma (pow_pos hell 2)) (by norm_num)
  have hCont : Continuous (fun t : ℝ => d * t + (gamma * ell ^ 2 / 48) * t ^ 2) :=
    (continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.pow 2))
  have hDerivative (t : ℝ) : HasDerivAt
      (fun s => d * s + (gamma * ell ^ 2 / 48) * s ^ 2)
      (d + (gamma * ell ^ 2 / 24) * t) t := by
    have hSquare : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hScaled := hSquare.const_mul (gamma * ell ^ 2 / 48)
    have hCoefficient : (gamma * ell ^ 2 / 48) * (2 * t) =
        (gamma * ell ^ 2 / 24) * t := by ring
    rw [hCoefficient] at hScaled
    exact (hasDerivAt_const_mul d).add hScaled
  calc
    _ ≤ (2 * r) / (gamma * ell ^ 2 / 24) :=
      radial_area_le_band_width _ _ a b _ _ hab hk hCont.continuousOn
        (fun t _ => hDerivative t) (fun t _ => by linarith only [hd]) hBand
    _ = _ := by
      rw [div_div_eq_mul_div]
      ring

end QuantumAlgorithmResearchTests.NsdeWienerRadialSublevelWidthRegression
