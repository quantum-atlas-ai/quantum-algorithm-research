import QuantumAlgorithmResearch.DenseHistory.DensityCanonicalReadout
import QuantumAlgorithmResearch.DenseHistory.DensityCanonicalEnvelope
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.TrotterFormula.LieStrang

/-! The repaired actual density lift has a physical integral consumer before
any purity, gap, inverse or spectral-access premise. Locality comes from
the existing static weighted certificate, while the propagator bounds keep
the original lifted row norms and the nonempty direct-sum boundary. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryCanonicalPhysicalIntegralRegression

open Matrix MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator ComplexOrder

example {I : Type} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (O rho : Matrix I I ℂ) (T : ℝ) :
    ((T • (densityObservableRow O*densityKernelProjection H hH)+
        (densityObservableRow O*densityComplementInverse H hH)*
          (NormedSpace.exp (T • densityLiftMatrix H)-1)) *ᵥ densityRowVec rho) () =
      Matrix.trace ((∫ t in (0 : ℝ)..T,
        NormedSpace.exp (t • (Complex.I • H))*O*
          NormedSpace.exp ((-t) • (Complex.I • H)))*rho) :=
  density_canonical_readout_timeIntegral H hH O rho T

-- An actual stationary observable retains its full signed T contribution
-- for every H and every complex rho, without dropping any zero mode.
example {I : Type} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (rho : Matrix I I ℂ) (T : ℝ) :
    (densityCanonicalIntegratedRow H hH 1 T *ᵥ densityRowVec rho) ()=
      T • Matrix.trace rho := by
  rw [density_canonical_integral_readout H hH 1 rho T]
  simp only [FilteredEvolution.hamiltonian_identity_stationary,Matrix.one_mul,
    intervalIntegral.integral_const,sub_zero]

example {I : Type} [Fintype I] [DecidableEq I]
    {L : Type*} [Fintype L] [DecidableEq L]
    (f : FilteredEvolution.CommutationFamily L I)
    (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (w : L → ℝ) (hw : ∀ i, 0 < w i) (c v : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hrow : ∀ i, 2*∑ j ∈ f.neighbors i, |f.coefficient j| * (w i / w j) ≤ v)
    (hinit : ∀ i, w i * ‖pfComm (f.term i) (H-f.hamiltonian)‖ ≤ c)
    (i : L) (rho : Matrix I I ℂ) (hρ : rho.PosSemidef) (htρ : Matrix.trace rho=1)
    (T : ℝ) :
    |((densityCanonicalIntegratedRow H hH (f.term i) T *ᵥ densityRowVec rho) ()).re-
      ((densityCanonicalIntegratedRow f.hamiltonian f.hamiltonian_hermitian
        (f.term i) T *ᵥ densityRowVec rho) ()).re| ≤
          |T|^2*(c/w i)*Real.exp (v*|T|) :=
  density_canonical_static_locality f H hH w hw c v hc hv hrow hinit i rho hρ htρ T

example {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Nonempty (K ⊕ (I × I))]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (P : Matrix K (I × I) ℂ) (t : ℝ) :
    |t| * ‖P*densityKernelProjection H hH‖ ≤
        ‖NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P)‖ ∧
      ‖NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P)‖ ≤
        1+|t| * ‖P*densityKernelProjection H hH‖+2*‖P*densityComplementInverse H hH‖ :=
  density_canonical_propagator_linear_envelope H hH P t

-- This is an interval-uniform upper bound, not endpoint-as-supremum.
example {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Nonempty (K ⊕ (I × I))]
    (H : Matrix I I ℂ) (hH : H.IsHermitian) (P : Matrix K (I × I) ℂ)
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖NormedSpace.exp (t • zeroAwareAugment (densityLiftMatrix H) P)‖ ≤
        1+T*‖P*densityKernelProjection H hH‖+2*‖P*densityComplementInverse H hH‖ :=
  density_canonical_interval_upper H hH P T hT

end QuantumAlgorithmResearchTests.DenseHistoryCanonicalPhysicalIntegralRegression
