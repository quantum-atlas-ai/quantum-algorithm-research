module

public import QuantumAlgorithmResearch.NsdeWiener.PathwiseDensityRecovery

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict consumer for the unscaled ordinate of a planar physical state
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerPathwiseDensityRecoveryRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- The actual entries of the density of a real two-coordinate state
permit recovery of the second coordinate on the bounded nonzero chart. -/
theorem planar_physical_density_recovers_ordinate
    (x y xHat s M pHat qHat e d : ℝ)
    (hs : 0 < s) (hM : 0 < M) (hx : s ≤ |x|) (hy : |y| ≤ M)
    (hNorm : x ^ 2 + y ^ 2 ≤ M ^ 2) (hHat : |xHat| ≤ M)
    (hErr : |xHat - x| ≤ e) (hd : 0 ≤ d)
    (hDiagErr : |pHat - x ^ 2 / (x ^ 2 + y ^ 2)| ≤ d)
    (hOffErr : |qHat - (x * y) / (x ^ 2 + y ^ 2)| ≤ d) :
    |xHat * qHat / max ((s ^ 2 / M ^ 2) / 2) pHat - y| ≤
      M * ((d + (M / s) * d) / ((s ^ 2 / M ^ 2) / 2)) + (M / s) * e := by
  let n := x ^ 2 + y ^ 2
  have hxSq : s ^ 2 ≤ x ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hs.le hx 2
  have hn : 0 < n := by
    change 0 < x ^ 2 + y ^ 2
    nlinarith only [hxSq, sq_pos_of_pos hs, sq_nonneg y]
  have hEll : 0 < s ^ 2 / M ^ 2 := div_pos (sq_pos_of_pos hs) (sq_pos_of_pos hM)
  have hdiag : s ^ 2 / M ^ 2 ≤ x ^ 2 / n :=
    (div_le_div_of_nonneg_right hxSq (sq_nonneg M)).trans
      (div_le_div_of_nonneg_left (sq_nonneg x) hn hNorm)
  have hK : 0 ≤ M / s := div_nonneg hM.le hs.le
  have hScale : |y| ≤ (M / s) * |x| := by
    calc
      _ ≤ M := hy
      _ = (M / s) * s := by field_simp [hs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hK
  have hOff : |(x * y) / n| ≤ (M / s) * (x ^ 2 / n) := by
    rw [abs_div, abs_of_pos hn, abs_mul, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hn.le
    calc
      _ ≤ |x| * ((M / s) * |x|) := mul_le_mul_of_nonneg_left hScale (abs_nonneg _)
      _ = _ := by rw [← sq_abs x]; ring
  have hRecover : x * ((x * y) / n) = y * (x ^ 2 / n) := by ring
  exact abs_clamped_density_recovery_error x xHat y (x ^ 2 / n) ((x * y) / n)
    pHat qHat (s ^ 2 / M ^ 2) M (M / s) e d hEll hdiag hK hd
    hRecover hOff hHat hErr hDiagErr hOffErr

end QuantumAlgorithmResearchTests.NsdeWienerPathwiseDensityRecoveryRegression
