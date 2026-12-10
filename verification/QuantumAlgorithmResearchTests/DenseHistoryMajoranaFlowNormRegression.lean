import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFlowNorm
set_option backward.isDefEq.respectTransparency false
/-! Physical norm conservation certifies the real coefficient stability.
No orthogonality, numerical error, or positive-gap premise is supplied. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaFlowNormRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open BoundaryMajoranaAlgebra
open scoped Classical Matrix.Norms.L2Operator

example (n : ℕ) (h J : ℕ → ℝ) (v : MajoranaIndex n → ℝ) (t : ℝ) :
    ‖(WithLp.toLp 2
      (NormedSpace.exp (t • Matrix.transpose (BoundaryMajoranaGenerator.K n h J))*ᵥv):
        EuclideanSpace ℝ (MajoranaIndex n))‖=
      ‖(WithLp.toLp 2 v:EuclideanSpace ℝ (MajoranaIndex n))‖ :=
  BoundaryMajoranaFlowNorm.coefficients_norm n h J v t

example (n : ℕ) (hn : 0<n) (h J : ℕ → ℝ) (T : ℝ) :
    ‖(WithLp.toLp 2 (BoundaryMajoranaIntegral.integratedCoefficients n h J
      (BoundaryMajoranaIntegral.boundarySeed n hn) T):EuclideanSpace ℝ (MajoranaIndex n))‖ ≤ |T| :=
  BoundaryMajoranaFlowNorm.boundary_integratedCoefficients_norm n hn h J T

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaFlowNormRegression
