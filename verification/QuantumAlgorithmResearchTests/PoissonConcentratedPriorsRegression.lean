import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonConcentratedPriors
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonConcentratedPriorsRegression
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (z : X → ℂ) (s : ℝ) (hz : ∀ j, ‖z j‖ = 1)
    (hs : (∑ j, (p.prob j:ℂ)*z j)=(s:ℂ))
    (n : ℕ) (hn : 0 < n) (rho : ℝ) (hr : 0 < rho)
    (hsize : 384 ≤ (n:ℝ)*rho^2) :
    (23/24:ℝ) ≤ p.probEvent
      (fun w : Fin n → X => ‖poissonPhaseMean z w-(s:ℂ)‖ ≤ rho/4) :=
  poisson_phase_good_mass p z s hz hs n hn rho hr hsize

example (N : ℕ) (rho : ℝ) (hr : 0 < rho) (hr1 : rho ≤ 1) :
    ∃ (pm : FinDist (Fin (N+2))) (zm : Fin (N+2) → ℂ)
      (pp : FinDist (Fin (N+2))) (zp : Fin (N+2) → ℂ),
      (∀ j, ‖zm j‖=1) ∧ (∀ j, ‖zp j‖=1) ∧
      (∀ n : ℕ, 0 < n → 384 ≤ (n:ℝ)*rho^2 →
        (23/24:ℝ) ≤ pm.probEvent
          (fun w : Fin n → Fin (N+2) => ‖poissonPhaseMean zm w-(-rho:ℂ)‖ ≤ rho/4) ∧
        (23/24:ℝ) ≤ pp.probEvent
          (fun w : Fin n → Fin (N+2) => ‖poissonPhaseMean zp w-(rho:ℂ)‖ ≤ rho/4)) ∧
      ∀ (n d : ℕ) (select : Fin d → Option (Fin n))
        (P : ObservedCircuit (Fin d)), observedWellFormed P →
        observedQueryBudget P ≤ N+1 → ∀ psi : Qatlib.Foundations.PureStateMath.QState (Fin d),
        Qatlib.Foundations.PureStateMath.Normalized psi → ∀ event : Bool → List (ℕ×ℕ) → Bool,
        |poissonPriorEvent pm zm select P psi event-
          poissonPriorEvent pp zp select P psi event| ≤
          Real.sqrt (4*rho^2*(Real.sqrt (poissonPriorCost pm zm select P psi)*
            Real.sqrt (poissonPriorCost pp zp select P psi))) :=
  poisson_concentrated_adaptive_priors N rho hr hr1

#print axioms poisson_phase_good_mass
#print axioms poisson_concentrated_adaptive_priors
end Qatlib.Tests.PoissonConcentratedPriorsRegression
