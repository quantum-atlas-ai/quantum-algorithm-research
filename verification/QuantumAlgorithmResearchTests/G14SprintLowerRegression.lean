module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Strict consumer of the two-dimensional hard pair and cap-zero bridge -/

public section

namespace QuantumAlgorithmResearchTests.G14SprintLowerRegression

open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower
open Matrix
open scoped Matrix.Norms.L2Operator

/-- At ratio four thirds the two full preparations are legal and the
conditional reference directions are orthogonal. The floor-cap lower bound
applies even when the integral cap used in the argument rounds to zero. -/
theorem rational_hard_pair (queries : ℝ)
    (h : ∀ cap : ℕ, (1 / 2 : ℝ) ≤
      2 / (4 / 3 : ℝ) * (cap : ℝ) + 2 * queries / ((cap : ℝ) + 1)) :
    let U := g14Completion (4 / 3) true
    let V := g14Completion (4 / 3) false
    let F := relativeFilter (4 / 3)
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      ‖U - V‖ ≤ 3 / 2 ∧ ‖Uᴴ - Vᴴ‖ ≤ 3 / 2 ∧
      (star ((F * U) *ᵥ ![1, 0])) ⬝ᵥ ((F * V) *ᵥ ![1, 0]) = 0 ∧
      1 / 48 ≤ queries := by
  have hd := g14Completion_distance (χ := 4 / 3) (by norm_num)
  refine ⟨g14Completion_unitary _ _, g14Completion_unitary _ _, ?_, ?_,
    g14Completion_filtered_orthogonal _, ?_⟩
  · norm_num at hd
    exact hd.1
  · norm_num at hd
    exact hd.2
  · have hl := g14OracleLower (χ := 4 / 3) (gap := 1 / 2) (by norm_num) (by norm_num) h
    norm_num at hl
    exact hl

end QuantumAlgorithmResearchTests.G14SprintLowerRegression
