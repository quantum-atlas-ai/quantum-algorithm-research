import QuantumAlgorithmResearch.DenseHistory.PauliClockIntegralAlgorithm
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! The measured finite estimate targets the original full-chain integral in
the same paid preparation marginal. No chosen-clock or sampling-law premise. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryIntegralAlgorithmRegression

open MeasureTheory
open Matrix hiding single
open QuantumAlgorithmResearch.DenseHistory TaylorFiniteInstructions
open FilteredEvolution FilteredEvolution.PauliChain
open scoped Classical Interval Matrix.Norms.L2Operator ComplexOrder

example (x : PauliClockIntegralAlgorithm.Input) (η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret))
    (hT : 0 ≤ x.T) (hε : 0 < x.ε) (hΔ : 0 < x.Δ) (hJmax : 0 ≤ x.Jmax)
    (hh : ∀ j,j < x.n → |x.h j| ≤ x.Jmax)
    (hJ : ∀ j,j+1 < x.n → |x.J j| ≤ x.Jmax)
    (hgap : ObservableBohrGap
      (full x.n (fun j => (x.h j:ℝ)) (fun j => (x.J j:ℝ))) (full_hermitian x.n _ _)
      (single x.n .Y 0) (x.Δ:ℝ)) (hη : 0 < η) :
    MeasureProb (PauliClockIntegralAlgorithm.output x η)
      (Finset.univ.filter (fun z => (x.ε:ℝ) <
        |(PauliClockIntegralAlgorithm.estimate x η z:ℝ)-
          ∫ t in (0:ℝ)..(x.T:ℝ),
            (Matrix.trace ((hamiltonianDynamics
              (full x.n (fun j => (x.h j:ℝ)) (fun j => (x.J j:ℝ))) (full_hermitian x.n _ _)).flow t
                (single x.n .Y 0)*PauliClockSignalExpectation.rhoPrep x.Pprep)).re|)) ≤ (η:ℝ) :=
  PauliClockIntegralAlgorithm.failure_probability x η hP hT hε hΔ hJmax hh hJ hgap hη

-- The exact zero-time branch retains its declared width but emits no gates.
example (x : PauliClockIntegralAlgorithm.Input) (η : ℚ) (hT : x.T=0) :
    PauliClockIntegralAlgorithm.instructions x η=[] ∧
      PauliClockIntegralAlgorithm.gateBudget x η=0 ∧
        ∀ z,PauliClockIntegralAlgorithm.estimate x η z=0 :=
  ⟨PauliClockIntegralAlgorithm.instructions_zero x η hT,
    PauliClockIntegralAlgorithm.gateBudget_zero x η hT,
    PauliClockIntegralAlgorithm.estimate_zero x η hT⟩

example (x : PauliClockIntegralAlgorithm.Input) (η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret)) :
    GateCount (reflectionCompile ((PauliClockIntegralAlgorithm.instructions x η).map interpret)) ≤
      PauliClockIntegralAlgorithm.gateBudget x η :=
  (PauliClockIntegralAlgorithm.resources x η hP).2.2.2

end QuantumAlgorithmResearchTests.DenseHistoryIntegralAlgorithmRegression
