import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIntegral
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! A literal original-full-H / boundary-Y matrix integral, including zero spins. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaOriginalIntegralRegression

open Matrix MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open BoundaryMajoranaAlgebra BoundaryMajoranaLinear
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator

example (n : ℕ) (hn : 0<n) (h J : ℕ → ℝ) (T : ℝ) :
    (∫ t in (0:ℝ)..T,
      (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
        (FilteredEvolution.PauliChain.full_hermitian n h J)).flow t
          (FilteredEvolution.PauliChain.single n .Y 0))=
      observable (∫ t in (0:ℝ)..T,
        NormedSpace.exp (t • Matrix.transpose (BoundaryMajoranaGenerator.K n h J))*ᵥ
          (Pi.single (((⟨0,hn⟩:Fin n),true):MajoranaIndex n) (1:ℝ))) :=
  BoundaryMajoranaIntegral.boundary_integral n hn h J T

example (h J : ℕ → ℝ) (T : ℝ) :
    (∫ t in (0:ℝ)..T,
      (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full 0 h J)
        (FilteredEvolution.PauliChain.full_hermitian 0 h J)).flow t
          (FilteredEvolution.PauliChain.single 0 .Y 0))=T • (1:Matrix (Reg 0) (Reg 0) ℂ) :=
  BoundaryMajoranaIntegral.zero_boundary_integral h J T

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaOriginalIntegralRegression
