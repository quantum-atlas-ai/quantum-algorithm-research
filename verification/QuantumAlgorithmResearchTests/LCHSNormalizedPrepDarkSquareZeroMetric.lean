module

public import QuantumAlgorithmResearch.Concepts.DissipativeDynamics.DarkSquareZeroMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Optimal two-sided metric certificate on the unit critical chain -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSNormalizedPrepDarkSquareZeroMetric

open QuantumAlgorithmResearch.LCHSNormalizedPreparation.DarkSquareZeroMetric

/-- At rate slack three fifths, the same metric certifies both edges and no symmetric
positive metric can have a smaller diagonal-weight ratio than twenty-five ninths. -/
theorem critical_two_sided_metric :
    (slack 1 (3 / 5) (9 / 25) 0 1).PosSemidef ∧
      (slack (-1) (3 / 5) (9 / 25) 0 1).PosSemidef ∧
      ∀ p q r : ℝ, 0 < p → (slack 1 (3 / 5) p q r).PosSemidef → 25 * p ≤ 9 * r := by
  obtain ⟨hleft, hright⟩ := metric_attains 1 (3 / 5) (by norm_num)
  have hs : (3 / 5 : ℝ) ^ 2 = 9 / 25 := by norm_num
  simp only [hs, one_pow] at hleft hright
  refine ⟨hleft, hright, ?_⟩
  intro p q r hp h
  have hratio := optimal_metric_obstruction 1 (3 / 5) p q r hp h
  norm_num at hratio
  linarith

end QuantumAlgorithmResearchTests.LCHSNormalizedPrepDarkSquareZeroMetric
