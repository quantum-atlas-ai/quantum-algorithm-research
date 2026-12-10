module

public import QuantumAlgorithmResearch.NsdeWiener.EncodedCarlemanReadout

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strict consumer for dimension-independent Carleman readout
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerEncodedCarlemanReadoutRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- A checkpoint at half the radial scale, with the maximal allowed shift
for one segment, has a uniform coordinate error for every degree cutoff. -/
theorem half_radius_checkpoint_readout
    (N : ℕ) (physical observed error : ℝ)
    (hObserved : |observed -
      (2 * Real.exp (-(1 / 2 : ℝ)) * physical) /
        (3 * encodedLiftNormSq (1 / 2) N)| ≤ error) :
    |(3 * encodedLiftNormSq (1 / 2) N * Real.exp (1 / 2) / 2) * observed -
        physical| ≤ 2 * Real.exp (1 / 2) * error := by
  have hB := (encoded_lift_norm_sq_bounds (1 / 2) N (by norm_num) (by norm_num)).1
  have hB_pos : 0 < encodedLiftNormSq (1 / 2) N := lt_of_lt_of_le zero_lt_one hB
  have hden : 3 * encodedLiftNormSq (1 / 2) N ≠ 0 := by positivity
  let mean := (2 * Real.exp (-(1 / 2 : ℝ)) * physical) /
    (3 * encodedLiftNormSq (1 / 2) N)
  have hTime : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
  have hScale : (2 : ℝ) * 3 / 3 = 2 := by norm_num
  have hMean : mean * (3 * encodedLiftNormSq (1 / 2) N) =
      2 * Real.exp (-(2 * (1 / 4 : ℝ))) * physical := by
    rw [hTime]
    exact div_mul_cancel₀ _ hden
  have h := encoded_checkpoint_readout (1 / 2) 3 (1 / 4) N
    (by norm_num) (by norm_num) (by norm_num) le_rfl hMean hObserved
  simpa only [hTime, hScale] using h

end QuantumAlgorithmResearchTests.NsdeWienerEncodedCarlemanReadoutRegression
