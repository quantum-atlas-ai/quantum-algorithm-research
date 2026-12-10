module

public import QuantumAlgorithmResearch.NsdeWiener.CovarianceDensityBias
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict consumers for the planar conditional-density covariance step
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerCovarianceDensityBiasRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- The physical off-diagonal density entry has the cubic remainder
with the true squared norms in both denominators. -/
theorem planar_offdiag_exact_cubic_remainder
    (a b u v : ℝ) (hzero : a ^ 2 + b ^ 2 ≠ 0)
    (hshift : (a + u) ^ 2 + (b + v) ^ 2 ≠ 0) :
    let n := a ^ 2 + b ^ 2
    let k := a * u + b * v
    let s := u ^ 2 + v ^ 2
    let p := a * b / n
    let linear := (a * v + u * b - 2 * k * p) / n
    let quadratic := (u * v - s * p - 2 * k * linear) / n
    (a + u) * (b + v) / ((a + u) ^ 2 + (b + v) ^ 2) - p - linear - quadratic =
      -(s * linear + (2 * k + s) * quadratic) / ((a + u) ^ 2 + (b + v) ^ 2) := by
  have hden : ((a ^ 2 + b ^ 2) + 2 * (a * u + b * v) + (u ^ 2 + v ^ 2)) =
      (a + u) ^ 2 + (b + v) ^ 2 := by ring
  have hN : ((a ^ 2 + b ^ 2) + 2 * (a * u + b * v) + (u ^ 2 + v ^ 2)) ≠ 0 := by
    rw [hden]
    exact hshift
  have h := normalized_product_cubic_remainder a b u v (a ^ 2 + b ^ 2)
    (a * u + b * v) (u ^ 2 + v ^ 2) hzero hN
  dsimp at h ⊢
  rw [hden] at h
  exact h

/-- Using the four actual scaled columns gives exactly the covariance
contraction by the square of the shrink factor in every quadratic entry. -/
theorem shrunk_four_state_covariance_contraction
    (a b c d α constant linearX linearY qxx qxy qyy : ℝ) :
    let t := Real.sqrt 2 * α
    let f := fun x y : ℝ =>
      constant + linearX * x + linearY * y + qxx * x ^ 2 + qxy * x * y + qyy * y ^ 2
    (f (t * a) (t * b) + f (-(t * a)) (-(t * b)) +
        f (t * c) (t * d) + f (-(t * c)) (-(t * d))) / 4 =
      constant + α ^ 2 *
        (qxx * (a ^ 2 + c ^ 2) + qxy * (a * b + c * d) + qyy * (b ^ 2 + d ^ 2)) := by
  have h := four_point_quadratic_average a b c d (Real.sqrt 2 * α)
    constant linearX linearY qxx qxy qyy
  have ht : (Real.sqrt 2 * α) ^ 2 = 2 * α ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  dsimp at h ⊢
  rw [h, ht]
  ring

end QuantumAlgorithmResearchTests.NsdeWienerCovarianceDensityBiasRegression
