import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIntegral
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Stability of the exact coefficient flow is derived from the actual
physical Heisenberg group and the CAR norm isometry. No orthogonality or norm
law is supplied by a numerical caller. The oriented integral bound covers
both signs of time and retains the same original full Hamiltonian. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFlowNorm

open Matrix
open BoundaryMajoranaAlgebra BoundaryMajoranaLinear BoundaryMajoranaFlow BoundaryMajoranaIntegral
open scoped Classical Matrix.Norms.L2Operator

private theorem physical_flow_norm (n : ℕ) (h J : ℕ → ℝ)
    (t : ℝ) (B : Matrix (Reg n) (Reg n) ℂ) :
    ‖(FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
      (FilteredEvolution.PauliChain.full_hermitian n h J)).flow t B‖=‖B‖ := by
  let D := FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
    (FilteredEvolution.PauliChain.full_hermitian n h J)
  apply le_antisymm (D.norm_le t B)
  have hb := D.norm_le (-t) (D.flow t B)
  rw [← D.flow_add,neg_add_cancel,D.flow_zero] at hb
  exact hb

/-- The exact real coefficient evolution is an L2 isometry, with no gap. -/
theorem coefficients_norm (n : ℕ) (h J : ℕ → ℝ) (v : MajoranaIndex n → ℝ) (t : ℝ) :
    ‖(WithLp.toLp 2 (coefficients n h J v t):EuclideanSpace ℝ (MajoranaIndex n))‖=
      ‖(WithLp.toLp 2 v:EuclideanSpace ℝ (MajoranaIndex n))‖ := by
  rw [← observable_norm_euclidean,← observable_norm_euclidean]
  rw [coefficients,coefficientGenerator,← actualfullflow_observable]
  exact physical_flow_norm n h J t (observable v)

/-- The true integral, before any rational approximation or zero-mode split. -/
theorem integratedCoefficients_norm (n : ℕ) (h J : ℕ → ℝ)
    (v : MajoranaIndex n → ℝ) (T : ℝ) :
    ‖(WithLp.toLp 2 (integratedCoefficients n h J v T):EuclideanSpace ℝ (MajoranaIndex n))‖ ≤
      |T| * ‖(WithLp.toLp 2 v:EuclideanSpace ℝ (MajoranaIndex n))‖ := by
  rw [← observable_norm_euclidean,← observable_norm_euclidean,
    ← full_timeIntegral_observable]
  exact (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
    (FilteredEvolution.PauliChain.full_hermitian n h J)).timeIntegral_norm T (observable v)

theorem boundarySeed_norm (n : ℕ) (hn : 0<n) :
    ‖(WithLp.toLp 2 (boundarySeed n hn):EuclideanSpace ℝ (MajoranaIndex n))‖=1 := by
  rw [← observable_norm_euclidean,observable_boundarySeed]
  exact CStarRing.norm_of_mem_unitary (PaidLocalY.localTarget_unitary n)

theorem boundary_integratedCoefficients_norm (n : ℕ) (hn : 0<n)
    (h J : ℕ → ℝ) (T : ℝ) :
    ‖(WithLp.toLp 2 (integratedCoefficients n h J (boundarySeed n hn) T):
      EuclideanSpace ℝ (MajoranaIndex n))‖ ≤ |T| := by
  have hb := integratedCoefficients_norm n h J (boundarySeed n hn) T
  rwa [boundarySeed_norm n hn,mul_one] at hb

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFlowNorm
