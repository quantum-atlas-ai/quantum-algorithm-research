module

public import QuantumAlgorithmResearch.NsdeWiener.NodalBridgeFeedback

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumer for the causal feedback contribution
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerNodalBridgeFeedbackRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- In the model `F(x,y)=(-x-xy,-y+x²)` with first-axis noise, the second
component of `2 Q(DF(1,0)e₁,e₁)` is `-2`. Its causal bridge response obeys
the sharp cell bound and attains it at two thirds of the cell. -/
theorem frozen_energy_feedback_bridge_response (h s : ℝ)
    (hh : 0 < h) (hs : 0 ≤ s) (hsh : s ≤ h) :
    |∫ u in 0..s, (-2 : ℝ) * nodalBridgeCovariance h s u| ≤ 4 * h ^ 2 / 27 ∧
    (∫ u in 0..(2 * h / 3), (-2 : ℝ) * nodalBridgeCovariance h (2 * h / 3) u) =
      -(4 * h ^ 2 / 27) := by
  constructor
  · have hBound := causal_bridge_covariance_weighted_abs_le h s 2 (fun _ => -2)
      hh hs hsh (by norm_num) continuousOn_const (by
        intro _ _
        norm_num)
    exact hBound.trans_eq (by ring)
  · have hTime : 0 ≤ 2 * h / 3 := by linarith only [hh]
    rw [intervalIntegral.integral_const_mul, causal_bridge_covariance_mass h (2 * h / 3) hh hTime]
    rw [← mul_div_assoc]
    apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hh.ne')).2
    ring

end QuantumAlgorithmResearchTests.NsdeWienerNodalBridgeFeedbackRegression
