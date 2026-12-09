import QuantumAlgorithmResearch.DenseHistory.FiniteChainArrayInput
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! The finite arrays generate their own coefficient bound. The measured
estimate still targets the original full chain and the same paid preparation. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryFiniteArrayIntegralRegression

open MeasureTheory
open Matrix hiding single
open QuantumAlgorithmResearch.DenseHistory TaylorFiniteInstructions
open FilteredEvolution FilteredEvolution.PauliChain
open scoped Classical Interval Matrix.Norms.L2Operator ComplexOrder

example (x : FiniteChainArrayInput.Input) (η : ℚ)
    (hP : reflectionLegal (x.Pprep.map interpret))
    (hT : 0 ≤ x.T) (hε : 0 < x.ε) (hΔ : 0 < x.Δ)
    (hgap : ObservableBohrGap
      (full x.fields.size (fun j => (FiniteChainArrayInput.h x j:ℝ))
        (fun j => (FiniteChainArrayInput.J x j:ℝ))) (full_hermitian x.fields.size _ _)
      (single x.fields.size .Y 0) (x.Δ:ℝ)) (hη : 0 < η) :
    MeasureProb (FiniteChainArrayInput.output x η)
      (Finset.univ.filter (fun z => (x.ε:ℝ) <
        |(FiniteChainArrayInput.estimate x η z:ℝ)-
          ∫ t in (0:ℝ)..(x.T:ℝ),
            (Matrix.trace ((hamiltonianDynamics
              (full x.fields.size (fun j => (FiniteChainArrayInput.h x j:ℝ))
                (fun j => (FiniteChainArrayInput.J x j:ℝ))) (full_hermitian x.fields.size _ _)).flow t
                  (single x.fields.size .Y 0)*PauliClockSignalExpectation.rhoPrep x.Pprep)).re|)) ≤ (η:ℝ) :=
  FiniteChainArrayInput.failure_probability x η hP hT hε hΔ hgap hη

example (x : FiniteChainArrayInput.Input) (hn : x.fields.size=0) :
    FiniteChainArrayInput.Jmax x=0 ∧
      (∀ j,FiniteChainArrayInput.h x j=0) ∧
        (∀ j,FiniteChainArrayInput.J x j=0) := by
  refine ⟨FiniteChainArrayInput.Jmax_zero_chain x hn,?_,?_⟩
  · intro j
    apply FiniteChainArrayInput.field_outside
    change x.fields.size ≤ j
    omega
  · intro j
    apply FiniteChainArrayInput.bond_outside
    change x.fields.size-1 ≤ j
    omega

example (x : FiniteChainArrayInput.Input) (hn : x.fields.size=1) :
    ∀ j,FiniteChainArrayInput.J x j=0 := by
  intro j
  apply FiniteChainArrayInput.bond_outside
  change x.fields.size-1 ≤ j
  omega

example (x : FiniteChainArrayInput.Input) (η : ℚ) (hT : x.T=0) :
    FiniteChainArrayInput.instructions x η=[] ∧
      ∀ z,FiniteChainArrayInput.estimate x η z=0 :=
  ⟨FiniteChainArrayInput.instructions_zero x η hT,
    FiniteChainArrayInput.estimate_zero x η hT⟩

end QuantumAlgorithmResearchTests.DenseHistoryFiniteArrayIntegralRegression
