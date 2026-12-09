import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClockMixture
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonClockMixtureRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (p : FinDist (Fin (N+2))) (z : Fin (N+2) → ℂ),
      (∀ j, ‖z j‖=1) ∧
      (∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (p.prob j:ℂ)*star (z j^a)*z j^b)=(s:ℂ)^(a-b+(b-a))) ∧
      ∀ (n d : ℕ) (select : Fin d → Option (Fin n))
        (P : ObservedCircuit (Fin d)) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)),
        (expectedObservedQueries (poissonSelectedClock select (poissonClock N s))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))) =
          (∑ omega : Fin n → Fin (N+2), p.probOf omega *
            expectedObservedQueries (poissonSelectedPhase select z omega) P psi) ∧
        ∀ event : Bool → List (ℕ × ℕ) → Bool,
          observedEventMass (poissonSelectedClock select (poissonClock N s))
            (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
            (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))
            (fun t => event t.accepted t.outcomes) =
          ∑ omega : Fin n → Fin (N+2), p.probOf omega *
            observedEventMass (poissonSelectedPhase select z omega) P psi
              (fun t => event t.accepted t.outcomes)  := poisson_clock_source_statistics N s hs

example {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (W : Matrix E E ℂ) (hW : W ∈ Matrix.unitaryGroup E ℂ)
    (A B : Matrix (I × E) (I × E) ℂ)
    (hAB : A * TensorGate (1 : Matrix I I ℂ) W = TensorGate (1 : Matrix I I ℂ) W * B)
    (P : ObservedCircuit I) (psi : Qatlib.Foundations.PureStateMath.QState (I × E))
    (event : Bool → List (ℕ × ℕ) → Bool) :
    observedEventMass A (liftObservedEnvironment (E := E) P)
      (ApplyGate (TensorGate (1 : Matrix I I ℂ) W) psi)
      (fun t => event t.accepted t.outcomes) =
    observedEventMass B (liftObservedEnvironment (E := E) P) psi
      (fun t => event t.accepted t.outcomes) :=
  observed_environment_event_mass W hW A B hAB P psi event

#print axioms poisson_clock_source_statistics
#print axioms observed_environment_event_mass
end Qatlib.Tests.PoissonClockMixtureRegression
