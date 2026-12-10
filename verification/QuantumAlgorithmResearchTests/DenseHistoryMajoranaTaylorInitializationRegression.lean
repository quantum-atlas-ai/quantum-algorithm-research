import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTaylorTable
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaRealTaylor
set_option backward.isDefEq.respectTransparency false
/-! Actual materialized Taylor initialization and its separate genuine
real-exponential tail, including the important zero-cutoff semantics. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaTaylorInitializationRegression

open Matrix QuantumAlgorithmResearch.DenseHistory
open BoundaryMajoranaTaylorTable
open scoped BigOperators Matrix.Norms.L2Operator

example {d : ℕ} (A : MatrixTable d) (source : VectorTable d) (p : ℕ) :
    vectorView (initializeTable A source (p+2)).a=
      ∑ r ∈ Finset.range (p+2), ((r+1).factorial:ℚ)⁻¹ •
        ((matrixView A)^r*ᵥvectorView source) :=
  initialize_a A source (p+2) (by omega)

example {d : ℕ} (A : MatrixTable d) (source : VectorTable d) :
    matrixView (initializeTable A source 0).E=1 := by
  simp [initialize_zero,initial]

example {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : ℕ) (hA : ‖A‖ ≤ 1/2)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖NormedSpace.exp (t • A)-
      ∑ r ∈ Finset.range (p+2), ((r.factorial:ℝ)⁻¹) • (t • A)^r‖ ≤
        1/(2*(2:ℝ)^p) :=
  BoundaryMajoranaRealTaylor.matrix_exp_half_uniform A p hA t ht0 ht1

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaTaylorInitializationRegression
