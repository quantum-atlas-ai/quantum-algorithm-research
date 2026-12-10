module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Incremental dissipation of positive occupation feedback
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- The planar drift with quadratic occupation in its second coordinate
and reciprocal damping of its first coordinate. -/
@[expose] public noncomputable def occupationFeedbackDrift
    (a b omega x y : ℝ) : ℝ × ℝ :=
  (-(a + omega * y) * x, -b * y + omega * x ^ 2)

/-- The two-point drift dissipates the difference in the metric
`diag (2, 1)` on the positive occupation half-plane. The two
mixed feedback contributions cancel in this metric. -/
public theorem occupation_feedback_drift_contracts
    (a b omega decay x y xc yc : ℝ)
    (ha : decay ≤ a) (hb : decay ≤ b) (hOmega : 0 ≤ omega)
    (hy : 0 ≤ y) (hyc : 0 ≤ yc) :
    2 * (x - xc) * ((occupationFeedbackDrift a b omega x y).1 -
        (occupationFeedbackDrift a b omega xc yc).1) +
      (y - yc) * ((occupationFeedbackDrift a b omega x y).2 -
        (occupationFeedbackDrift a b omega xc yc).2) ≤
      -decay * (2 * (x - xc) ^ 2 + (y - yc) ^ 2) := by
  calc
    _ = -2 * a * (x - xc) ^ 2 - b * (y - yc) ^ 2 -
        omega * (y + yc) * (x - xc) ^ 2 := by
      simp only [occupationFeedbackDrift]
      ring
    _ ≤ _ := by
      have hFirst := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (x - xc))
      have hSecond := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (y - yc))
      have hInteraction :=
        mul_nonneg (mul_nonneg hOmega (add_nonneg hy hyc)) (sq_nonneg (x - xc))
      nlinarith only [hFirst, hSecond, hInteraction]

end QuantumAlgorithmResearch.NsdeWiener
