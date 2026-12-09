module

import QuantumAlgorithmResearch.QlsParallelDepth.BellContraction
import QuantumAlgorithmResearch.QlsParallelDepth.HistoryCompensation

open scoped BigOperators
open QuantumAlgorithmResearch.QlsParallelDepth

namespace QuantumAlgorithmResearchTests.QlsParallelDepthRoundTwo

/-- The finite clock uses the same geometric amplitude before weighting and after attenuation. -/
theorem originalClockAmplitude {ρ d : ℝ} (hd : d ≠ 0) (r j : ℕ) :
    (ρ ^ j * d ^ ((j - 1) / r)) * (d ^ ((j - 1) / r))⁻¹ = ρ ^ j :=
  compensated_amp_recovers hd r j

/-- At segment length `2Km`, projection succeeds on at least half the prepared mass. -/
theorem compensatedClockProbability (K m T : ℕ) (hK : 2 ≤ K) (hT : 0 < T) :
    let ρ : ℝ := 1 - 1 / (K : ℝ)
    (1 / 2 : ℝ) ≤
      (∑ j ∈ Finset.range T, (ρ ^ j) ^ 2) /
        (∑ j ∈ Finset.range T, (ρ ^ j * ((2 : ℝ) ^ m) ^ ((j - 1) / (2 * K * m))) ^ 2) :=
  history_success_at_least_half K m T hK hT

/-- Two Bell closures preserve the three-segment product in its noncommutative order. -/
theorem orderedBellContraction {I : Type} [Fintype I] [DecidableEq I]
    (first second third : Matrix I I ℂ) :
    let a : ℂ := ((Real.sqrt (Fintype.card I : ℝ) : ℝ) : ℂ)⁻¹
    bellClose a third (bellClose a second first) =
      ((Fintype.card I : ℂ)⁻¹) ^ 2 • (third * (second * first)) :=
  three_segments third second first

#print axioms originalClockAmplitude
#print axioms compensatedClockProbability
#print axioms orderedBellContraction

#print axioms bridges
#print axioms bridges_mul_le
#print axioms history_decay
#print axioms history_segment_budget
#print axioms compensated_square_le
#print axioms compensated_amp_recovers
#print axioms sum_compensated_square_le
#print axioms history_success_at_least_half
#print axioms bellEntry
#print axioms bellClose
#print axioms bellClose_eq_smul
#print axioms normalizedBellAmp
#print axioms normalized_bellClose
#print axioms three_segments

end QuantumAlgorithmResearchTests.QlsParallelDepthRoundTwo
