import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.GridExactHHL

/-!
The original full-chain Heisenberg observable has an actual Bochner matrix
integral equal to the Majorana observable of the real coefficient integral.
The observable map is real continuous linear; all exponential and integral
objects in this file are proof-side, not numerical constructors.

For n>0 the initial coefficient vector is the literal singleton at b_0, whose
observable is proved to be the existing original boundary Y by boundary_y.
For n=0 that original Y is I, and its integral is T times I; it is not replaced
by the empty Majorana observable zero. Times T may have either sign. No gap,
numerical ODE error, array approximation, or free input preparation is assumed.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIntegral

open Matrix MeasureTheory BoundaryMajoranaAlgebra BoundaryMajoranaLinear
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator

noncomputable section

/-- The very same physical observable, packaged over the real scalar field. -/
def observableLinear (n : ℕ) : (MajoranaIndex n → ℝ) →ₗ[ℝ]
    Matrix (Reg n) (Reg n) ℂ where
  toFun := observable
  map_add' v w := by
    simp only [observable, Pi.add_apply, Complex.ofReal_add, add_smul,
      Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [observable, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      mul_smul, Complex.coe_smul, Finset.smul_sum, RingHom.id_apply]

/-- Continuity follows from finite-dimensionality; no supplied norm law. -/
def observableCLM (n : ℕ) : (MajoranaIndex n → ℝ) →L[ℝ]
    Matrix (Reg n) (Reg n) ℂ :=
  (observableLinear n).toContinuousLinearMap

@[simp] theorem observableCLM_apply (n : ℕ) (v : MajoranaIndex n → ℝ) :
    observableCLM n v=observable v := rfl

private def coefficientEvaluation (n : ℕ) (v : MajoranaIndex n → ℝ) :
    Matrix (MajoranaIndex n) (MajoranaIndex n) ℝ →ₗ[ℝ] (MajoranaIndex n → ℝ) where
  toFun A := A *ᵥ v
  map_add' A B := Matrix.add_mulVec A B v
  map_smul' r A := by
    rw [Matrix.smul_mulVec]
    simp only [RingHom.id_apply]

/-- Derivative in the actual real coefficient space, with K-transpose. -/
theorem coefficients_hasDerivAt (n : ℕ) (h J : ℕ → ℝ)
    (v : MajoranaIndex n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => BoundaryMajoranaFlow.coefficients n h J v s)
      (BoundaryMajoranaFlow.coefficientGenerator n h J *ᵥ
        BoundaryMajoranaFlow.coefficients n h J v t) t := by
  let E := coefficientEvaluation n v
  have hd := E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ)
      (BoundaryMajoranaFlow.coefficientGenerator n h J) t)
  simp only [BoundaryMajoranaFlow.coefficients, Matrix.mulVec_mulVec]
  exact hd

theorem coefficients_continuous (n : ℕ) (h J : ℕ → ℝ)
    (v : MajoranaIndex n → ℝ) :
    Continuous (fun t : ℝ => BoundaryMajoranaFlow.coefficients n h J v t) :=
  continuous_iff_continuousAt.mpr
    (fun t => (coefficients_hasDerivAt n h J v t).continuousAt)

/-- The unnormalized oriented real vector integral, not a numerical output. -/
def integratedCoefficients (n : ℕ) (h J : ℕ → ℝ)
    (v : MajoranaIndex n → ℝ) (T : ℝ) : MajoranaIndex n → ℝ :=
  ∫ t in (0 : ℝ)..T, BoundaryMajoranaFlow.coefficients n h J v t

/-- Actual Bochner matrix integral for the same original full Hamiltonian. -/
theorem full_integral_observable (n : ℕ) (h J : ℕ → ℝ)
    (v : MajoranaIndex n → ℝ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      (FilteredEvolution.hamiltonianDynamics
        (FilteredEvolution.PauliChain.full n h J)
        (FilteredEvolution.PauliChain.full_hermitian n h J)).flow t (observable v)) =
      observable (integratedCoefficients n h J v T) := by
  have hi := (coefficients_continuous n h J v).intervalIntegrable
    (μ := MeasureTheory.volume) 0 T
  have hc := (observableCLM n).intervalIntegral_comp_comm hi
  simpa only [observableCLM_apply, integratedCoefficients,
    BoundaryMajoranaFlow.coefficients, BoundaryMajoranaFlow.coefficientGenerator,
    BoundaryMajoranaFlow.actualfullflow_observable] using hc

theorem full_timeIntegral_observable (n : ℕ) (h J : ℕ → ℝ)
    (v : MajoranaIndex n → ℝ) (T : ℝ) :
    (FilteredEvolution.hamiltonianDynamics
      (FilteredEvolution.PauliChain.full n h J)
      (FilteredEvolution.PauliChain.full_hermitian n h J)).timeIntegral T (observable v) =
      observable (integratedCoefficients n h J v T) :=
  full_integral_observable n h J v T

/-- The actual b_0 coefficient, with a genuine site only when n>0. -/
def boundarySeed (n : ℕ) (hn : 0<n) : MajoranaIndex n → ℝ :=
  Pi.single (((⟨0,hn⟩ : Fin n),true) : MajoranaIndex n) 1

theorem observable_boundarySeed (n : ℕ) (hn : 0<n) :
    observable (boundarySeed n hn)=PaidLocalY.localTarget n := by
  have he : observable (boundarySeed n hn)=gamma ((⟨0,hn⟩ : Fin n),true) := by
    simp [observable, boundarySeed, Pi.single_apply]
  rw [he]
  exact BoundaryMajoranaAlgebra.boundary_y hn

/-- The boundary Y orbit uses the seed derived from the original Pauli word. -/
theorem boundary_flow (n : ℕ) (hn : 0<n) (h J : ℕ → ℝ) (t : ℝ) :
    (FilteredEvolution.hamiltonianDynamics
      (FilteredEvolution.PauliChain.full n h J)
      (FilteredEvolution.PauliChain.full_hermitian n h J)).flow t
        (PaidLocalY.localTarget n) =
      observable (BoundaryMajoranaFlow.coefficients n h J (boundarySeed n hn) t) := by
  rw [← observable_boundarySeed n hn]
  exact BoundaryMajoranaFlow.actualfullflow_observable n h J (boundarySeed n hn) t

/-- Original full-H / original Y_0 matrix integral, with no boundary law input. -/
theorem boundary_integral (n : ℕ) (hn : 0<n) (h J : ℕ → ℝ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      (FilteredEvolution.hamiltonianDynamics
        (FilteredEvolution.PauliChain.full n h J)
        (FilteredEvolution.PauliChain.full_hermitian n h J)).flow t
          (PaidLocalY.localTarget n)) =
      observable (integratedCoefficients n h J (boundarySeed n hn) T) := by
  rw [← observable_boundarySeed n hn]
  exact full_integral_observable n h J (boundarySeed n hn) T

theorem boundary_timeIntegral (n : ℕ) (hn : 0<n) (h J : ℕ → ℝ) (T : ℝ) :
    (FilteredEvolution.hamiltonianDynamics
      (FilteredEvolution.PauliChain.full n h J)
      (FilteredEvolution.PauliChain.full_hermitian n h J)).timeIntegral T
        (PaidLocalY.localTarget n) =
      observable (integratedCoefficients n h J (boundarySeed n hn) T) :=
  boundary_integral n hn h J T

/-- On zero spins the original boundary observable is the identity. -/
theorem zero_boundary_flow (h J : ℕ → ℝ) (t : ℝ) :
    (FilteredEvolution.hamiltonianDynamics
      (FilteredEvolution.PauliChain.full 0 h J)
      (FilteredEvolution.PauliChain.full_hermitian 0 h J)).flow t
        (PaidLocalY.localTarget 0) = (1 : Matrix (Reg 0) (Reg 0) ℂ) := by
  rw [PaidLocalY.localTarget_zero]
  exact FilteredEvolution.hamiltonian_identity_stationary _ _ t

/-- The genuine zero-spin original integral, for either sign of T. -/
theorem zero_boundary_integral (h J : ℕ → ℝ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      (FilteredEvolution.hamiltonianDynamics
        (FilteredEvolution.PauliChain.full 0 h J)
        (FilteredEvolution.PauliChain.full_hermitian 0 h J)).flow t
          (PaidLocalY.localTarget 0)) = T • (1 : Matrix (Reg 0) (Reg 0) ℂ) := by
  simp only [zero_boundary_flow, intervalIntegral.integral_const, sub_zero]

theorem zero_boundary_timeIntegral (h J : ℕ → ℝ) (T : ℝ) :
    (FilteredEvolution.hamiltonianDynamics
      (FilteredEvolution.PauliChain.full 0 h J)
      (FilteredEvolution.PauliChain.full_hermitian 0 h J)).timeIntegral T
        (PaidLocalY.localTarget 0) = T • (1 : Matrix (Reg 0) (Reg 0) ℂ) :=
  zero_boundary_integral h J T

end

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIntegral
