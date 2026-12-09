import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RationalDirectionIntervals
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open RationalDirectionIntervals WholeGraphMatchingEnergy

private def fixtureX : Fin 3 → ℚ := ![1, 1, 0]
private def fixtureY : Fin 3 → ℚ := ![1, 0, 1]

-- Non-square rational squared norms exercise actual bisection. The ledger
-- counts the two square-root calls only, not the two clipping comparisons.
example : (directionIntervalCounted fixtureX fixtureY 2 (1/2) 6).2 = 12 := by decide +kernel
example : (directionInterval fixtureX fixtureY 2 (1/2) 6).2 -
    (directionInterval fixtureX fixtureY 2 (1/2) 6).1 ≤ (1/2 : ℚ) := by decide +kernel

example : ((directionInterval fixtureX fixtureY 2 (1/2) 6).1 : ℝ) ≤
    blochInner (exactDirection fixtureX) (exactDirection fixtureY) ∧
    blochInner (exactDirection fixtureX) (exactDirection fixtureY) ≤
      ((directionInterval fixtureX fixtureY 2 (1/2) 6).2 : ℝ) := by
  have h := directionInterval_sound fixtureX fixtureY 1 2 (1/2) 6
    (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by norm_num)
  exact ⟨h.1, h.2.1⟩

-- The boundary of the permitted norm range is inclusive. Parallel and
-- antiparallel inputs make the outward clipping endpoints exactly ±1.
example : (directionInterval ![1, 0, 0] ![1, 0, 0] 1 (1/2) 4).2 = 1 := by decide +kernel
example : (directionInterval ![1, 0, 0] ![-1, 0, 0] 1 (1/2) 4).1 = -1 := by decide +kernel
