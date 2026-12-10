module

public import QuantumAlgorithmResearch.NsdeWiener.StrongOutputQueryObstruction

import Mathlib.Tactic.Linarith

/-!
# Strict consumer for two normalized physical axes
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerStrongOutputQueryObstructionRegression

open scoped BigOperators
open Qatlib.Concepts.QueryComplexity.PrepQueries
open QuantumAlgorithmResearch.NsdeWiener

/-- For finite path labels with shared sampling weights, approximation of
the populated axis and the empty axis requires queries proportional to the
square root of the good-path population guarantee. -/
theorem dual_axis_population_query_budget
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p x H : I → ℝ) (good : Finset I) (mass floor cap eps : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hH : ∀ i, 0 < H i)
    (hm : 0 ≤ mass) (hf : 0 ≤ floor) (hc : 0 < cap)
    (hMass : mass ≤ ∑ i, if i ∈ good then p i else 0)
    (hBranch : ∀ i ∈ good, floor ≤ x i ^ 2 ∧ H i ≤ cap)
    (hEps : eps ≤ mass * (floor / cap) / 8)
    (U Q R : ℕ → EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J)
    (hU : ∀ i z, ‖U i z‖ = ‖z‖) (hQ : ∀ i z, ‖Q i z‖ = ‖z‖)
    (hR : ∀ i z, ‖R i z‖ = ‖z‖)
    (eta : ℝ) (hGap : ∀ i, ‖Q i - R i‖ ≤ 2 * eta)
    (q : ℕ) (z : EuclideanSpace ℂ J) (hz : ‖z‖ = 1)
    (event : Finset J)
    (hPop : (∑ i, p i * (x i ^ 2 / H i)) - eps ≤ born event (queryRun U Q q z))
    (hEmpty : born event (queryRun U R q z) ≤ eps) :
    Real.sqrt (mass * (floor / cap) / 2) ≤ 4 * (q : ℝ) * eta := by
  have hLower := normalized_axis_population_lower p x H good mass floor cap
    hp hH hf hc hMass hBranch
  have hNonneg : 0 ≤ mass * (floor / cap) := mul_nonneg hm (div_nonneg hf hc.le)
  apply rare_projection_query_lower U Q R hU hQ hR eta hGap q z hz event
  · exact div_nonneg hNonneg zero_le_two
  · linarith only [hLower, hEps, hPop, hNonneg]
  · linarith only [hEmpty, hEps]

end QuantumAlgorithmResearchTests.NsdeWienerStrongOutputQueryObstructionRegression
