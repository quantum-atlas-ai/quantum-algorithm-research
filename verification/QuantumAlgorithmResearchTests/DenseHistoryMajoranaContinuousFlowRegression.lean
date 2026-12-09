import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFlow
set_option backward.isDefEq.respectTransparency false
/-! The actual original full-H flow, with real column convention K transpose.
No closure, evolution law, gap, or approximation certificate is an input. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaContinuousFlowRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open BoundaryMajoranaAlgebra BoundaryMajoranaLinear
open scoped Classical Matrix.Norms.L2Operator

example (n : ℕ) (h J : ℕ → ℝ) (v : MajoranaIndex n → ℝ) (t : ℝ) :
    (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
      (FilteredEvolution.PauliChain.full_hermitian n h J)).flow t (observable v)=
      observable (NormedSpace.exp (t • Matrix.transpose (BoundaryMajoranaGenerator.K n h J))*ᵥv) :=
  BoundaryMajoranaFlow.actualfullflow_observable n h J v t

example (h J : ℕ → ℝ) (v : MajoranaIndex 0 → ℝ) (t : ℝ) :
    (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full 0 h J)
      (FilteredEvolution.PauliChain.full_hermitian 0 h J)).flow t (observable v)=0 := by
  rw [observable_zero_qubits,map_zero]

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaContinuousFlowRegression
