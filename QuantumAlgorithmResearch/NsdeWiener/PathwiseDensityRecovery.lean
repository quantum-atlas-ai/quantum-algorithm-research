module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Recovering a coordinate from a pathwise density estimate

A certified floor on the true diagonal entry lets a clipped ratio recover
a physical coordinate. The estimate tolerates error in both density entries
and in the physical coordinate that supplies the scale.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- The ratio with a floored denominator controls the coordinate error
even when the candidate diagonal entry falls below the floor. -/
public theorem abs_clamped_density_recovery_error
    (x xHat y p q pHat qHat ell M K e d : ℝ)
    (hEll : 0 < ell) (hp : ell ≤ p) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hcoord : x * q = y * p) (hq : |q| ≤ K * p)
    (hM : |xHat| ≤ M) (hx : |xHat - x| ≤ e)
    (hpHat : |pHat - p| ≤ d) (hqHat : |qHat - q| ≤ d) :
    |xHat * qHat / max (ell / 2) pHat - y| ≤ M * ((d + K * d) / (ell / 2)) + K * e := by
  let v := max (ell / 2) pHat
  have hvFloor : ell / 2 ≤ v := le_max_left _ _
  have hv : 0 < v := (half_pos hEll).trans_le hvFloor
  have hpPos : 0 < p := hEll.trans_le hp
  have hClamp : |v - p| ≤ d := by
    have hraw := abs_le.mp hpHat
    apply abs_le.mpr
    constructor
    · exact hraw.1.trans (sub_le_sub_right (le_max_right (ell / 2) pHat) p)
    · have hupper : v ≤ p + d :=
        max_le (by linarith only [hp, hEll, hd]) (by linarith only [hraw.2])
      linarith only [hupper]
  have hRefRatio : |q / p| ≤ K := by
    rw [abs_div, abs_of_pos hpPos, div_le_iff₀ hpPos]
    exact hq
  have hRecover : x * (q / p) = y := by
    rw [← mul_div_assoc]
    exact (div_eq_iff hpPos.ne').mpr hcoord
  have hDiff : qHat / v - q / p = ((qHat - q) - (q / p) * (v - p)) / v := by
    field_simp [hpPos.ne', hv.ne'] <;> ring
  have hRatio : |qHat / v - q / p| ≤ (d + K * d) / (ell / 2) := by
    have hNum : |(qHat - q) - (q / p) * (v - p)| ≤ d + K * d := by
      calc
        _ ≤ |qHat - q| + |(q / p) * (v - p)| := abs_sub _ _
        _ = |qHat - q| + |q / p| * |v - p| := by rw [abs_mul]
        _ ≤ _ := add_le_add hqHat (mul_le_mul hRefRatio hClamp (abs_nonneg _) hK)
    rw [hDiff, abs_div, abs_of_pos hv]
    exact (div_le_div_of_nonneg_right hNum hv.le).trans
      (div_le_div_of_nonneg_left (by positivity) (half_pos hEll) hvFloor)
  change |xHat * qHat / v - y| ≤ _
  have hSplit : xHat * qHat / v - y =
      xHat * (qHat / v - q / p) + (xHat - x) * (q / p) := by
    rw [← hRecover]
    ring
  rw [hSplit]
  calc
    _ ≤ |xHat * (qHat / v - q / p)| + |(xHat - x) * (q / p)| := abs_add_le _ _
    _ = |xHat| * |qHat / v - q / p| + |q / p| * |xHat - x| := by
      simp only [abs_mul]
      rw [mul_comm |xHat - x|]
    _ ≤ _ := add_le_add
      (mul_le_mul hM hRatio (abs_nonneg _) ((abs_nonneg _).trans hM))
      (mul_le_mul hRefRatio hx (abs_nonneg _) hK)

end QuantumAlgorithmResearch.NsdeWiener
