module

public import QuantumAlgorithmResearch.NsdeWiener.TangentRootVariance

public import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Ring

/-!
# Physical two-register amplitudes with a clipped tangent variance
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTangentRootVarianceRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- In the actual physical basis of the doubled output register, a
possibly negative numerical variance is clipped to zero. Its absolute
error bounds the squared change in all four positive-root amplitudes. -/
theorem clipped_tangent_root_physical_error_sq_le
    (x y a numerical : ℝ) (hUnit : x ^ 2 + y ^ 2 = 1) (ha : 0 ≤ a) :
    let b := max numerical 0
    let r00 (z : ℝ) := (x ^ 2 + Real.sqrt z * y ^ 2) / Real.sqrt (1 + z)
    let r01 (z : ℝ) := ((1 - Real.sqrt z) * x * y) / Real.sqrt (1 + z)
    let r11 (z : ℝ) := (y ^ 2 + Real.sqrt z * x ^ 2) / Real.sqrt (1 + z)
    (r00 a - r00 b) ^ 2 + 2 * (r01 a - r01 b) ^ 2 + (r11 a - r11 b) ^ 2 ≤
      |a - numerical| := by
  let b := max numerical 0
  let r00 (z : ℝ) := (x ^ 2 + Real.sqrt z * y ^ 2) / Real.sqrt (1 + z)
  let r01 (z : ℝ) := ((1 - Real.sqrt z) * x * y) / Real.sqrt (1 + z)
  let r11 (z : ℝ) := (y ^ 2 + Real.sqrt z * x ^ 2) / Real.sqrt (1 + z)
  let d0 := 1 / Real.sqrt (1 + a) - 1 / Real.sqrt (1 + b)
  let d1 := Real.sqrt a / Real.sqrt (1 + a) - Real.sqrt b / Real.sqrt (1 + b)
  have hb : 0 ≤ b := le_max_right _ _
  have hClip : |a - b| ≤ |a - numerical| := by
    simpa only [b, max_eq_left ha] using abs_max_sub_max_le_abs a numerical 0
  change (r00 a - r00 b) ^ 2 + 2 * (r01 a - r01 b) ^ 2 + (r11 a - r11 b) ^ 2 ≤ _
  calc
    _ = (x ^ 2 + y ^ 2) ^ 2 * (d0 ^ 2 + d1 ^ 2) := by
      dsimp only [r00, r01, r11, d0, d1]
      ring
    _ = d0 ^ 2 + d1 ^ 2 := by rw [hUnit, one_pow, one_mul]
    _ ≤ |a - b| := tangent_root_amplitude_error_sq_le a b ha hb
    _ ≤ _ := hClip

end QuantumAlgorithmResearchTests.NsdeWienerTangentRootVarianceRegression
