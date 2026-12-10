module

public import QuantumAlgorithmResearch.Concepts.Probability.ConditionalDensityBias

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Third-order remainder and four-point covariance matching

Matching both the affine and the quadratic terms leaves a third-order
rational remainder. The symmetric four-point rule keeps all weights
positive and contracts the covariance by the square of its scale.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- Removing the linear and quadratic responses of a normalized product
leaves the stated exact rational remainder at cubic order. -/
public theorem normalized_product_cubic_remainder
    (a b u v n k s : ℝ) (hn : n ≠ 0) (hN : n + 2 * k + s ≠ 0) :
    let p := a * b / n
    let linear := (a * v + u * b - 2 * k * p) / n
    let quadratic := (u * v - s * p - 2 * k * linear) / n
    (a + u) * (b + v) / (n + 2 * k + s) - p - linear - quadratic =
      -(s * linear + (2 * k + s) * quadratic) / (n + 2 * k + s) := by
  dsimp
  field_simp [hn, hN]; ring

/-- The equal-weight symmetric pairs annihilate the linear terms and
average the quadratic form against the two columns of a covariance factor. -/
public theorem four_point_quadratic_average
    (a b c d t constant linearX linearY qxx qxy qyy : ℝ) :
    let f := fun x y : ℝ =>
      constant + linearX * x + linearY * y + qxx * x ^ 2 + qxy * x * y + qyy * y ^ 2
    (f (t * a) (t * b) + f (-(t * a)) (-(t * b)) +
        f (t * c) (t * d) + f (-(t * c)) (-(t * d))) / 4 =
      constant + t ^ 2 / 2 *
        (qxx * (a ^ 2 + c ^ 2) + qxy * (a * b + c * d) + qyy * (b ^ 2 + d ^ 2)) := by
  dsimp
  ring

end QuantumAlgorithmResearch.NsdeWiener
