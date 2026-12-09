import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAccuracy
set_option backward.isDefEq.respectTransparency false
/-! The actual two-vector sparse producer, not a caller-certified ODE law.
Its stored integral is transported directly to the complete original matrix
integral, including signed time and arbitrary signed or singular coefficients. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaSparseIntegralRegression

open Matrix MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open BoundaryMajoranaSparseGenerator (Input n fieldsReal bondsReal)
open scoped Classical Matrix.Norms.L2Operator

example (x : Input) (T eps : ℚ) (heps : 0 < eps) (hn : 0 < n x) :
    let packet := BoundaryMajoranaSparseData.produce x T eps
    packet.v.size=2*n x ∧
      ‖BoundaryMajoranaLinear.observable
          (BoundaryMajoranaArrayNorm.arrayCoefficients (BoundaryMajoranaSparseData.tailInput x T eps))-
        (∫ t in (0 : ℝ)..(T : ℝ),
          (FilteredEvolution.hamiltonianDynamics
            (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
            (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).flow t
              (FilteredEvolution.PauliChain.single (n x) .Y 0))‖ ≤ (eps : ℝ)/16 := by
  exact ⟨(BoundaryMajoranaSparseData.produce x T eps).size_eq,
    BoundaryMajoranaSparseAccuracy.observable_integral_error x T eps heps hn⟩

-- Empty storage is a total data result; the original physical T*I remains
-- the separate zero-spin consumer, with no manufactured boundary coordinate.
example (x : Input) (T eps : ℚ) (hn : n x=0) :
    (BoundaryMajoranaSparseData.produce x T eps).v=#[] :=
  BoundaryMajoranaSparseData.produce_zero_chain x T eps hn

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaSparseIntegralRegression
