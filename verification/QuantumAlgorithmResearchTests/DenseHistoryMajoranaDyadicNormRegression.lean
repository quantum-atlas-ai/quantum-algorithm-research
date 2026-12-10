import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDyadicRoundNorm
set_option backward.isDefEq.respectTransparency false
/-! The actual simultaneous signed-integer update, now consumed in complete
real operator and Euclidean vector norms, including empty dimension. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaDyadicNormRegression

open Matrix QuantumAlgorithmResearch.DenseHistory
open BoundaryMajoranaDyadicKernel BoundaryMajoranaDyadicRoundNorm
open scoped Matrix.Norms.L2Operator

example {d : ℕ} (p : ℕ) (old : State d) :
    ‖realMatrix p (double p old)-realMatrix p old*realMatrix p old‖ ≤
      (d:ℝ)/(2:ℝ)^p := matrix_round_norm p old

example {d : ℕ} (p : ℕ) (old : State d) :
    ‖(WithLp.toLp 2 (realVector p (double p old)-
      (1/2:ℝ) • (realVector p old+realMatrix p old*ᵥrealVector p old)):
        EuclideanSpace ℝ (Fin d))‖ ≤ ((d:ℝ)+1)/(2:ℝ)^p := vector_round_norm p old

example (p : ℕ) (old : State 0) :
    ‖realMatrix p (double p old)-realMatrix p old*realMatrix p old‖=0 := by
  exact le_antisymm (by simpa using matrix_round_norm p old) (norm_nonneg _)

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaDyadicNormRegression
