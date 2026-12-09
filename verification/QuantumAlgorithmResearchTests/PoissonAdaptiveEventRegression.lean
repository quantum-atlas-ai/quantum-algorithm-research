import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonAdaptiveEvent
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! The source witnesses precede every algorithm, with both original priors charged. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonAdaptiveEventRegression
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example (N : ℕ) (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1) :
    ∃ (pm : FinDist (Fin (N+2))) (zm : Fin (N+2) → ℂ)
      (pp : FinDist (Fin (N+2))) (zp : Fin (N+2) → ℂ),
      (∀ j, ‖zm j‖=1) ∧ (∀ j, ‖zp j‖=1) ∧
      (∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (pm.prob j : ℂ)*star (zm j^a)*zm j^b)=
          (-rho:ℂ)^(a-b+(b-a))) ∧
      (∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (pp.prob j : ℂ)*star (zp j^a)*zp j^b)=
          (rho:ℂ)^(a-b+(b-a))) ∧
      ∀ (n d : ℕ) (select : Fin d → Option (Fin n))
        (P : ObservedCircuit (Fin d)), observedWellFormed P →
        observedQueryBudget P ≤ N+1 → ∀ psi : Qatlib.Foundations.PureStateMath.QState (Fin d),
        Qatlib.Foundations.PureStateMath.Normalized psi → ∀ event : Bool → List (ℕ × ℕ) → Bool,
        |poissonPriorEvent pm zm select P psi event -
          poissonPriorEvent pp zp select P psi event| ≤
          Real.sqrt (4*rho^2 * (Real.sqrt (poissonPriorCost pm zm select P psi) *
            Real.sqrt (poissonPriorCost pp zp select P psi))) :=
  poisson_finite_adaptive_event_bound N rho h0 h1

example {m n d : ℕ} (p : FinDist (Fin m)) (z : Fin m → ℂ)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    poissonPriorCost p z select P psi =
      ∑ omega : Fin n → Fin m, p.probOf omega *
        expectedObservedQueries (poissonSelectedPhase select z omega) P psi := rfl

example {m n d : ℕ} (p : FinDist (Fin m)) (z : Fin m → ℂ)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (event : Bool → List (ℕ × ℕ) → Bool) :
    poissonPriorEvent p z select P psi event =
      ∑ omega : Fin n → Fin m, p.probOf omega *
        observedEventMass (poissonSelectedPhase select z omega) P psi
          (fun t => event t.accepted t.outcomes) := rfl

#print axioms poisson_finite_adaptive_event_bound
end Qatlib.Tests.PoissonAdaptiveEventRegression
