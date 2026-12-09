import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonTreeDistance
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Complete actual-record and event expectations; no oracle-dependent decoder. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonTreeDistanceRegression
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

example {N n d : ℕ} (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hP : observedWellFormed P) (hcap : observedQueryBudget P ≤ N+1)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) :
    let A := poissonSelectedClock select (poissonClock N (-rho))
    let B := poissonSelectedClock select (poissonClock N rho)
    let L := liftObservedEnvironment (E := Fin n → Fin (N+2)) P
    let xi := TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))
    ((observedPairedTraces A B L xi xi).map
      (fun t => branchMass (t.1.state-t.2.state))).sum ≤
      4*rho^2 * (Real.sqrt (expectedObservedQueries A L xi) *
        Real.sqrt (expectedObservedQueries B L xi)) :=
  poisson_actual_record_distance rho h0 h1 select P hP hcap psi hpsi

example {N n d : ℕ} (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hP : observedWellFormed P) (hcap : observedQueryBudget P ≤ N+1)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (event : Bool → List (ℕ × ℕ) → Bool) :
    let A := poissonSelectedClock select (poissonClock N (-rho))
    let B := poissonSelectedClock select (poissonClock N rho)
    let L := liftObservedEnvironment (E := Fin n → Fin (N+2)) P
    let xi := TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))
    |observedEventMass A L xi (fun t => event t.accepted t.outcomes) -
      observedEventMass B L xi (fun t => event t.accepted t.outcomes)| ≤
      Real.sqrt (4*rho^2 * (Real.sqrt (expectedObservedQueries A L xi) *
        Real.sqrt (expectedObservedQueries B L xi))) :=
  poisson_actual_event_bound rho h0 h1 select P hP hcap psi hpsi event

#print axioms poisson_actual_record_distance
#print axioms poisson_actual_event_bound
end Qatlib.Tests.PoissonTreeDistanceRegression
