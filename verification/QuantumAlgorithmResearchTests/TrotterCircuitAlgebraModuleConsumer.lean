module

import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeDecaySelector
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeDyadicTimeRounding
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.WeightedFifthLie
meta import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeDecaySelector

/-! Public theorem, definitional equality, and compile-time computation checks for Trotter algebra. -/

open TrotterConnectedIsingResearch TrotterLongRangeResearch

example (x : ℚ) :
    nearestEven x = if x < 0 then -nearestEvenMagnitude |x| else nearestEvenMagnitude |x| :=
  rfl

example (base a w : ℕ) :
    certifiedDecayUpper base a 1 w = 1 / (base : ℚ)^a := rfl

#guard certifiedDecayUpper 4 1 2 3 == (1 / 2 : ℚ)

example (base a b w : ℕ) (hbase : 0 < base) (hb : 0 < b) :
    rationalDecay base a b ≤ (certifiedDecayUpper base a b w : ℝ) :=
  certifiedDecayUpper_sound base a b w hbase hb

example (a : ℝ) :
    fifthKappa a = -1 / 300 + (13 / 450) * a - (2 / 75) * a^2 := rfl

example {R : Type} [Ring R] [Algebra ℝ R] (A B : R) :
    strangDefectThree A B = (-1 / 24 : ℝ) • ⁅A, ⁅A, B⁆⁆ + (1 / 12 : ℝ) • ⁅⁅A, B⁆, B⁆ :=
  strangDefectThree_lie A B
