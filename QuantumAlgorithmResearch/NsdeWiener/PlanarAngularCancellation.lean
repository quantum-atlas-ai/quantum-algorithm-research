module

public import QuantumAlgorithmResearch.NsdeWiener.PlanarConditionalDensity
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Group.MinMax

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Angular cancellation of constant-covariance normalization bias

The first diagonal and the off-diagonal entries determine the real,
symmetric, trace-zero quadratic response. The four physical directions
give their exact angular cancellation without trigonometric integration.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- The quadratic term of the off-diagonal entry of the normalized
outer product in the same affine and quadratic split as the first diagonal. -/
@[expose] public noncomputable def planarOffDiagonalQuadratic (x y u v : ℝ) : ℝ :=
  let n := x ^ 2 + y ^ 2
  let p := x * y / n
  let k := x * u + y * v
  let linear := (x * v + u * y - 2 * k * p) / n
  (u * v - (u ^ 2 + v ^ 2) * p - 2 * k * linear) / n

/-- The off-diagonal response to each squared increment and the full
mixed increment. -/
public theorem planar_off_diagonal_quadratic_coefficients (x y u v : ℝ)
    (hn : x ^ 2 + y ^ 2 ≠ 0) :
    planarOffDiagonalQuadratic x y u v =
      (x * y * (x ^ 2 - 3 * y ^ 2) * u ^ 2 +
        (6 * x ^ 2 * y ^ 2 - x ^ 4 - y ^ 4) * (u * v) +
        x * y * (y ^ 2 - 3 * x ^ 2) * v ^ 2) / (x ^ 2 + y ^ 2) ^ 3 := by
  unfold planarOffDiagonalQuadratic
  dsimp only
  field_simp [hn]
  ring

/-- The first diagonal and off-diagonal quadratic responses averaged
against the three entries of a fixed real symmetric covariance. -/
@[expose] public noncomputable def planarCovarianceEntries (x y cxx cxy cyy : ℝ) : ℝ × ℝ :=
  let denom := (x ^ 2 + y ^ 2) ^ 3
  ((y ^ 2 * (y ^ 2 - 3 * x ^ 2) * cxx +
      4 * x * y * (x ^ 2 - y ^ 2) * cxy + x ^ 2 * (3 * y ^ 2 - x ^ 2) * cyy) / denom,
   (x * y * (x ^ 2 - 3 * y ^ 2) * cxx +
      (6 * x ^ 2 * y ^ 2 - x ^ 4 - y ^ 4) * cxy + x * y * (y ^ 2 - 3 * x ^ 2) * cyy) / denom)

/-- Four angular directions annihilate both independent covariance
response entries. The two diagonal directions are written before radius
normalization; their factor two uses degree minus two homogeneity. -/
public theorem planar_covariance_four_angles_cancel
    (x y cxx cxy cyy : ℝ) (hn : x ^ 2 + y ^ 2 ≠ 0) :
    ((planarCovarianceEntries x y cxx cxy cyy).1 +
      (planarCovarianceEntries (-y) x cxx cxy cyy).1 +
      2 * (planarCovarianceEntries (x - y) (x + y) cxx cxy cyy).1 +
      2 * (planarCovarianceEntries (-y - x) (x - y) cxx cxy cyy).1 = 0) ∧
    ((planarCovarianceEntries x y cxx cxy cyy).2 +
      (planarCovarianceEntries (-y) x cxx cxy cyy).2 +
      2 * (planarCovarianceEntries (x - y) (x + y) cxx cxy cyy).2 +
      2 * (planarCovarianceEntries (-y - x) (x - y) cxx cxy cyy).2 = 0) := by
  have hQuarter : (-y) ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 := by ring
  have hDiagonal : (x - y) ^ 2 + (x + y) ^ 2 = 2 * (x ^ 2 + y ^ 2) := by ring
  have hOther : (-y - x) ^ 2 + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) := by ring
  have hTwice : 2 * (x ^ 2 + y ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hn
  constructor
  all_goals
    simp only [planarCovarianceEntries, hQuarter, hDiagonal, hOther]
    field_simp [hn, hTwice]
    ring

private theorem ordered_radial_profile_lipschitz
    (profile : ℝ → ℝ) (A B cap x y : ℝ)
    (hB : 0 ≤ B) (hy : 0 ≤ y) (hyx : y ≤ x) (hxCap : x ≤ cap)
    (hValue : ∀ t, |profile t| ≤ A)
    (hSlope : ∀ t s, |profile t - profile s| ≤ B * |t - s|) :
    |x * profile (Real.sqrt x) - y * profile (Real.sqrt y)| ≤
      (A + B * Real.sqrt cap) * |x - y| := by
  have hx := hy.trans hyx
  have hDiff : 0 ≤ Real.sqrt x - Real.sqrt y := sub_nonneg.mpr (Real.sqrt_le_sqrt hyx)
  have hIdentity : (Real.sqrt x + Real.sqrt y) * (Real.sqrt x - Real.sqrt y) = x - y := by
    calc
      _ = Real.sqrt x ^ 2 - Real.sqrt y ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hWeighted : y * (Real.sqrt x - Real.sqrt y) ≤ Real.sqrt cap * (x - y) := by
    calc
      _ = Real.sqrt y * (Real.sqrt y * (Real.sqrt x - Real.sqrt y)) := by
        rw [← mul_assoc, Real.mul_self_sqrt hy]
      _ ≤ Real.sqrt y * ((Real.sqrt x + Real.sqrt y) * (Real.sqrt x - Real.sqrt y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (Real.sqrt_nonneg x)) hDiff) (Real.sqrt_nonneg y)
      _ = Real.sqrt y * (x - y) := by rw [hIdentity]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hyx.trans hxCap)) (sub_nonneg.mpr hyx)
  calc
    _ = |(x - y) * profile (Real.sqrt x) +
        y * (profile (Real.sqrt x) - profile (Real.sqrt y))| := by
      congr 1
      ring
    _ ≤ |(x - y) * profile (Real.sqrt x)| +
        |y * (profile (Real.sqrt x) - profile (Real.sqrt y))| := abs_add_le _ _
    _ = (x - y) * |profile (Real.sqrt x)| +
        y * |profile (Real.sqrt x) - profile (Real.sqrt y)| := by
      simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg hy]
    _ ≤ (x - y) * A + y * (B * |Real.sqrt x - Real.sqrt y|) :=
      add_le_add (mul_le_mul_of_nonneg_left (hValue _) (sub_nonneg.mpr hyx))
        (mul_le_mul_of_nonneg_left (hSlope _ _) hy)
    _ = (x - y) * A + B * (y * (Real.sqrt x - Real.sqrt y)) := by
      rw [abs_of_nonneg hDiff]
      ring
    _ ≤ (x - y) * A + B * (Real.sqrt cap * (x - y)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hWeighted hB)
    _ = _ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      ring

/-- The radial weight of a four-mode quadratic density makes its
square-root profile Lipschitz through the zero-extension boundary.
The constants depend only on the profile bounds and the positive cap. -/
public theorem four_mode_radial_zero_extension_lipschitz
    (profile : ℝ → ℝ) (A B cap r s : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCap : 0 ≤ cap) (hr : r ≤ cap) (hs : s ≤ cap)
    (hValue : ∀ t, |profile t| ≤ A)
    (hSlope : ∀ t u, |profile t - profile u| ≤ B * |t - u|) :
    |max r 0 * profile (Real.sqrt (max r 0)) -
        max s 0 * profile (Real.sqrt (max s 0))| ≤
      (A + B * Real.sqrt cap) * |r - s| := by
  let x := max r 0
  let y := max s 0
  have hx : 0 ≤ x := le_max_right _ _
  have hy : 0 ≤ y := le_max_right _ _
  have hxCap : x ≤ cap := max_le hr hCap
  have hyCap : y ≤ cap := max_le hs hCap
  have hBoth :
      |x * profile (Real.sqrt x) - y * profile (Real.sqrt y)| ≤
        (A + B * Real.sqrt cap) * |x - y| := by
    rcases le_total y x with hyx | hxy
    · exact ordered_radial_profile_lipschitz profile A B cap x y hB hy hyx hxCap hValue hSlope
    · have hReverse :=
        ordered_radial_profile_lipschitz profile A B cap y x hB hx hxy hyCap hValue hSlope
      rw [abs_sub_comm (y * profile (Real.sqrt y)) (x * profile (Real.sqrt x)),
        abs_sub_comm y x] at hReverse
      exact hReverse
  change |x * profile (Real.sqrt x) - y * profile (Real.sqrt y)| ≤ _
  exact hBoth.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs r s 0)
    (add_nonneg hA (mul_nonneg hB (Real.sqrt_nonneg cap))))

end QuantumAlgorithmResearch.NsdeWiener
