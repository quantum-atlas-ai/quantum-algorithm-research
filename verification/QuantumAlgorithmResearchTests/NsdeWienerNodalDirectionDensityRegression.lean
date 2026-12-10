module

public import QuantumAlgorithmResearch.NsdeWiener.NodalDirectionDensity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumer for a centered three-coordinate terminal direction
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerNodalDirectionDensityRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- For the physical terminal vectors `(1+t,t,t)` and `(1-t,-t,-t)`,
the first-order responses of the normalized mixed entry cancel under
equal original path weights. -/
theorem centered_three_coordinate_projector_mixed (t : ℝ) :
    |((1 + t) * t / (1 + 2 * t + 3 * t ^ 2) +
      (1 + (-t)) * (-t) / (1 + 2 * (-t) + 3 * t ^ 2)) / 2| ≤ 12 * t ^ 2 := by
  let plus := (1 + t) * t / (1 + 2 * t + 3 * t ^ 2)
  let minus := (1 + (-t)) * (-t) / (1 + 2 * (-t) + 3 * t ^ 2)
  change |(plus + minus) / 2| ≤ _
  have hPlus : |plus - t| ≤ 4 * (3 * t ^ 2) :=
    normalized_mixed_entry_remainder_le t t (3 * t ^ 2)
      (by nlinarith only [sq_nonneg t])
  have hMinus : |minus - (-t)| ≤ 4 * (3 * t ^ 2) :=
    normalized_mixed_entry_remainder_le (-t) (-t) (3 * t ^ 2)
      (by nlinarith only [sq_nonneg t])
  have hSum : plus + minus = (plus - t) + (minus - (-t)) := by ring
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num), hSum]
  apply (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
  calc
    _ ≤ |plus - t| + |minus - (-t)| := abs_add_le _ _
    _ ≤ 4 * (3 * t ^ 2) + 4 * (3 * t ^ 2) := add_le_add hPlus hMinus
    _ = _ := by ring

end QuantumAlgorithmResearchTests.NsdeWienerNodalDirectionDensityRegression
