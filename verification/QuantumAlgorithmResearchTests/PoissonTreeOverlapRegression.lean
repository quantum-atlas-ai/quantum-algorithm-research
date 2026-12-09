import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonTreeOverlap
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! Independent expected signatures of actual full-tree overlap and node safety. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonTreeOverlapRegression
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix

example {N n d : ℕ} (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hP : observedWellFormed P) (hcap : observedQueryBudget P ≤ N+1)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    let A := poissonSelectedClock select (poissonClock N (-rho))
    let B := poissonSelectedClock select (poissonClock N rho)
    let L := liftObservedEnvironment (E := Fin n → Fin (N+2)) P
    let xi := TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))
    ‖((observedPairedTraces A B L xi xi).map
      (fun t => Qatlib.Foundations.PureStateMath.Inner t.1.state t.2.state)).sum - Qatlib.Foundations.PureStateMath.Inner xi xi‖ ≤
      2*rho^2 * (Real.sqrt (expectedObservedQueries A L xi) *
        Real.sqrt (expectedObservedQueries B L xi)) :=
  poisson_actual_overlap_bound rho h0 h1 select P hP hcap psi

example {N n d : ℕ} (rho : ℝ)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hcap : observedQueryBudget P ≤ N+1) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))) ×
      Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hv : v ∈ observedPairedVisits
      (poissonSelectedClock select (poissonClock N (-rho)))
      (poissonSelectedClock select (poissonClock N rho))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))) :
    PoissonNoWrap v.1 ∧ PoissonNoWrap v.2 :=
  poisson_paired_visits_safe rho select P hcap psi v hv

-- Empty visible space and empty environment have no hidden nonemptiness premise.
example (N : ℕ) :
    PoissonSupport (N := N) 0
      (TensorState (0 : Qatlib.Foundations.PureStateMath.QState (Fin 0))
        (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin 0 => (0 : Fin (N+2))))) :=
  poisson_support_initial 0

#print axioms poisson_paired_visits_safe
#print axioms poisson_actual_overlap_bound
end Qatlib.Tests.PoissonTreeOverlapRegression
