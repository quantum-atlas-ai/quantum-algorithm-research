module

public import QuantumAlgorithmResearch.NsdeWiener.TaggedCharacteristicReadout

import Mathlib.Tactic.NormNum

/-! # Strict consumers for the conditional characteristic readout -/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTaggedCharacteristicReadoutRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped InnerProductSpace

/-- A two-atom conditional output at a negative upstream endpoint
recovers both density entries from the actual damped responses. -/
theorem negative_upstream_conditional_mixture :
    let upper := taggedDampedDirectionResponse (-2) 3
    let lower := taggedDampedDirectionResponse (-2) (-1)
    (1 / 4 : ℝ) * upper.re + (3 / 4 : ℝ) * lower.re = 44 / 65 ∧
      (1 / 4 : ℝ) * (-upper.im) + (3 / 4 : ℝ) * (-lower.im) = 12 / 65 := by
  intro upper lower
  have hUpper := tagged_damped_direction_projector_entries (-2) 3 (by norm_num)
  have hLower := tagged_damped_direction_projector_entries (-2) (-1) (by norm_num)
  norm_num at hUpper hLower
  change (1 / 4 : ℝ) * (taggedDampedDirectionResponse (-2) 3).re +
      (3 / 4 : ℝ) * (taggedDampedDirectionResponse (-2) (-1)).re = 44 / 65 ∧
    (1 / 4 : ℝ) * (-(taggedDampedDirectionResponse (-2) 3).im) +
      (3 / 4 : ℝ) * (-(taggedDampedDirectionResponse (-2) (-1)).im) = 12 / 65
  constructor
  · rw [hUpper.1, hLower.1]
    norm_num
  · rw [hUpper.2, hLower.2]
    norm_num

/-- The conditional second cumulant, with both a quadratic trace term and
an affine linear term, has an attained projected lower bound. -/
theorem conditional_second_cumulant_floor
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (intercept slope : E) (traceSq : ℝ) (hSlope : slope ≠ 0) :
    let a := ⟪intercept, slope⟫_ℝ / ‖slope‖ ^ 2
    let floor := 2 * traceSq + ‖intercept - a • slope‖ ^ 2
    (∀ g : ℝ, floor ≤ 2 * traceSq + ‖intercept + g • slope‖ ^ 2) ∧
      ∃ g : ℝ, 2 * traceSq + ‖intercept + g • slope‖ ^ 2 = floor := by
  intro a floor
  have hSplit (g : ℝ) : ‖intercept + g • slope‖ ^ 2 =
      ‖intercept - a • slope‖ ^ 2 + ‖(g + a) • slope‖ ^ 2 :=
    tagged_affine_witness_energy_split intercept slope hSlope g
  constructor
  · intro g
    change 2 * traceSq + ‖intercept - a • slope‖ ^ 2 ≤ _
    rw [hSplit]
    exact add_le_add le_rfl (le_add_of_nonneg_right (sq_nonneg _))
  · refine ⟨-a, ?_⟩
    rw [hSplit]
    simp [floor]

end QuantumAlgorithmResearchTests.NsdeWienerTaggedCharacteristicReadoutRegression
