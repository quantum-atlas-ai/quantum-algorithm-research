import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonVisitEnsemble
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel

set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonVisitEnsembleRegression
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∀ j, ‖z j‖=1) ∧
      (∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (p.prob j:ℂ)*star (z j^a)*z j^b)=(s:ℂ)^(a-b+(b-a))) ∧
      ∀ (n d : ℕ) (select : Fin d → Option (Fin n))
        (P : ObservedCircuit (Fin d)), observedWellFormed P →
        observedQueryBudget P ≤ N+1 → ∀ psi : Qatlib.Foundations.PureStateMath.QState (Fin d),
        (∀ v ∈ observedQueryVisits (poissonSelectedClock select (poissonClock N s))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))),
          v.1 < observedQueryBudget P ∧ PoissonSupport v.1 v.2 ∧ PoissonNoWrap v.2) ∧
        (((observedQueryVisits (poissonSelectedClock select (poissonClock N s))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))).map
          (fun v => branchMass v.2)).sum =
          ∑ omega : Fin n → Fin (N+2), p.probOf omega *
            expectedObservedQueries (poissonSelectedPhase select z omega) P psi) ∧
        ∀ event : Bool → List (ℕ × ℕ) → Bool,
          observedEventMass (poissonSelectedClock select (poissonClock N s))
            (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
            (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))
            (fun t => event t.accepted t.outcomes) =
          ∑ omega : Fin n → Fin (N+2), p.probOf omega *
            observedEventMass (poissonSelectedPhase select z omega) P psi
              (fun t => event t.accepted t.outcomes) := poisson_safe_source_visits N s hs

#print axioms poisson_safe_source_visits
end Qatlib.Tests.PoissonVisitEnsembleRegression
