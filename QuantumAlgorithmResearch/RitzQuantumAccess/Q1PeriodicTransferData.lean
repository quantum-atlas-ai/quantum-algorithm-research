import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicCoordinatesData
/-!
# Complete two-alias transfer matrices

Both matrices are sparse in the actual `Fin (2*N)` frequency register. Their
matrix-level relations to the full nodal interpolator and physical mass frames
are proved separately, not included in their definitions.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

/-- Normalized-QFT interpolation weights in the two natural aliases. -/
noncomputable def q1PeriodicFourierTransfer (N : ℕ) : Matrix (Fin (2*N)) (Fin N) ℂ :=
  fun i k =>
    (if i = q1AliasIndex N 0 k then (((1+q1AliasCos N k)/Real.sqrt 2 : ℝ) : ℂ) else 0) +
    (if i = q1AliasIndex N 1 k then (((1-q1AliasCos N k)/Real.sqrt 2 : ℝ) : ℂ) else 0)

/-- Actual candidate mass-coordinate coarse embedding, with signed cosines. -/
noncomputable def q1PeriodicMassTransfer (N : ℕ) : Matrix (Fin (2*N)) (Fin N) ℂ :=
  fun i k =>
    (if i = q1AliasIndex N 0 k then (q1PPlus (q1AliasCos N k) : ℂ) else 0) +
    (if i = q1AliasIndex N 1 k then (q1PMinus (q1AliasCos N k) : ℂ) else 0)

end QuantumAlgorithmResearch.RitzQuantumAccess
