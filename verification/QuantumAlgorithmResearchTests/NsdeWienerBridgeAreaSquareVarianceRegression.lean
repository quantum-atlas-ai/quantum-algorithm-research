module

public import QuantumAlgorithmResearch.NsdeWiener.BridgeAreaSquareVariance
public import QuantumAlgorithmResearch.NsdeWiener.TriangularBridgeInformation

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two hidden phase variance terms of a physical Itô cell
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerBridgeAreaSquareVarianceRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- After the true bridge area is observed, the normalized tangent
response to the additive Itô drift contains an odd time moment with
the observed endpoint increment as its coefficient and a centered
occupation residual. This integrates both of their actual cell kernels. -/
theorem frozen_ito_area_hidden_variance (h increment tangentGain : ℝ) :
    tangentGain ^ 2 *
      (4 * increment ^ 2 * h ^ 3 *
        (∫ t in (0 : ℝ)..1, ((-1 / 12 : ℝ) * (6 * t ^ 2 - 6 * t + 1)) ^ 2) +
       h ^ 4 *
        (4 * (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..t, (x * (1 - t)) ^ 2) -
         2 * ((1 / 12 : ℝ) * (∫ t in (0 : ℝ)..1, (6 * t * (1 - t)) ^ 2)) ^ 2)) =
      tangentGain ^ 2 * (increment ^ 2 * h ^ 3 / 180 + h ^ 4 / 450) := by
  obtain ⟨_, _, hLegendreSq, _⟩ := hidden_bridge_legendre_integrals
  have hOdd :
      (∫ t in (0 : ℝ)..1, ((-1 / 12 : ℝ) * (6 * t ^ 2 - 6 * t + 1)) ^ 2) =
        1 / 720 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (1 / 144 : ℝ) * (6 * t ^ 2 - 6 * t + 1) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        change ((-1 / 12 : ℝ) * (6 * t ^ 2 - 6 * t + 1)) ^ 2 =
          (1 / 144 : ℝ) * (6 * t ^ 2 - 6 * t + 1) ^ 2
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, hLegendreSq]
        norm_num
  rw [hOdd, unit_bridge_area_hidden_square_variance]
  ring

end QuantumAlgorithmResearchTests.NsdeWienerBridgeAreaSquareVarianceRegression
