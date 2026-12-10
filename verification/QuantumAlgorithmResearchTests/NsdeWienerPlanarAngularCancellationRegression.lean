module

public import QuantumAlgorithmResearch.NsdeWiener.PlanarAngularCancellation

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four-direction cancellation of the physical normalization response
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerPlanarAngularCancellationRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- The actual diagonal and off-diagonal quadratic terms obtained by
normalizing a shifted real amplitude vector cancel over four reference
directions for any fixed physical perturbation. -/
theorem physical_shift_two_entry_angular_response_zero
    (x y u v : ℝ) (hn : x ^ 2 + y ^ 2 ≠ 0) :
    (planarDiagonalQuadratic x y u v +
      planarDiagonalQuadratic (-y) x u v +
      2 * planarDiagonalQuadratic (x - y) (x + y) u v +
      2 * planarDiagonalQuadratic (-y - x) (x - y) u v = 0) ∧
    (planarOffDiagonalQuadratic x y u v +
      planarOffDiagonalQuadratic (-y) x u v +
      2 * planarOffDiagonalQuadratic (x - y) (x + y) u v +
      2 * planarOffDiagonalQuadratic (-y - x) (x - y) u v = 0) := by
  have hQuarter : (-y) ^ 2 + x ^ 2 ≠ 0 := by
    rwa [show (-y) ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 by ring]
  have hDiagonal : (x - y) ^ 2 + (x + y) ^ 2 ≠ 0 := by
    rw [show (x - y) ^ 2 + (x + y) ^ 2 = 2 * (x ^ 2 + y ^ 2) by ring]
    exact mul_ne_zero (by norm_num) hn
  have hOther : (-y - x) ^ 2 + (x - y) ^ 2 ≠ 0 := by
    rw [show (-y - x) ^ 2 + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) by ring]
    exact mul_ne_zero (by norm_num) hn
  obtain ⟨hFirst, hSecond⟩ := planar_covariance_four_angles_cancel x y (u ^ 2) (u * v) (v ^ 2) hn
  constructor
  · rw [planar_diagonal_quadratic_coefficients x y u v hn,
      planar_diagonal_quadratic_coefficients (-y) x u v hQuarter,
      planar_diagonal_quadratic_coefficients (x - y) (x + y) u v hDiagonal,
      planar_diagonal_quadratic_coefficients (-y - x) (x - y) u v hOther]
    simpa only [planarCovarianceEntries] using hFirst
  · rw [planar_off_diagonal_quadratic_coefficients x y u v hn,
      planar_off_diagonal_quadratic_coefficients (-y) x u v hQuarter,
      planar_off_diagonal_quadratic_coefficients (x - y) (x + y) u v hDiagonal,
      planar_off_diagonal_quadratic_coefficients (-y - x) (x - y) u v hOther]
    simpa only [planarCovarianceEntries] using hSecond

/-- On a fixed ray of the four-mode ellipse, the shift of the argument
does not enter the Lipschitz bound for the radially weighted density. -/
theorem four_mode_ellipse_ray_lipschitz
    (profile : ℝ → ℝ) (A B slope center cap r s : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCap : 0 ≤ cap) (hr : r ≤ cap) (hs : s ≤ cap)
    (hValue : ∀ t, |profile t| ≤ A)
    (hSlope : ∀ t u, |profile t - profile u| ≤ B * |t - u|) :
    |max r 0 * profile (slope * Real.sqrt (max r 0) - center) -
        max s 0 * profile (slope * Real.sqrt (max s 0) - center)| ≤
      (A + (B * |slope|) * Real.sqrt cap) * |r - s| := by
  apply four_mode_radial_zero_extension_lipschitz
    (fun t => profile (slope * t - center)) A (B * |slope|) cap r s
    hA (mul_nonneg hB (abs_nonneg slope)) hCap hr hs
  · intro t
    exact hValue (slope * t - center)
  · intro t u
    calc
      _ ≤ B * |(slope * t - center) - (slope * u - center)| := hSlope _ _
      _ = _ := by
        rw [show (slope * t - center) - (slope * u - center) = slope * (t - u) by ring,
          abs_mul]
        ring

end QuantumAlgorithmResearchTests.NsdeWienerPlanarAngularCancellationRegression
