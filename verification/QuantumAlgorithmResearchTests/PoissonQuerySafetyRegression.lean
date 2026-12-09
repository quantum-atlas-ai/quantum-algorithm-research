import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonQuerySafety
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonQuerySafetyRegression
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical
variable {N n d : ℕ}

example (P : ObservedCircuit (Fin d)) :
    observedQueryBudget (liftObservedEnvironment (E := Fin n → Fin (N+2)) P) =
      observedQueryBudget P := poisson_lift_query_budget P

example {q : ℕ} (hq : q ≤ N)
    {psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2)))} (hp : PoissonSupport q psi) :
    PoissonNoWrap psi := poisson_support_noWrap hq hp

example (s : ℝ) (select : Fin d → Option (Fin n))
    (P : ObservedCircuit (Fin d)) (q : ℕ)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2)))) (hp : PoissonSupport q psi)
    (v : ℕ × Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hv : v ∈ observedQueryVisits (poissonSelectedClock select (poissonClock N s))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P) psi) :
    PoissonSupport (q+v.1) v.2 := poisson_queryVisits_support s select P q psi hp v hv

example (s : ℝ) (select : Fin d → Option (Fin n))
    (P : ObservedCircuit (Fin d)) (hcap : observedQueryBudget P ≤ N+1)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (v : ℕ × Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hv : v ∈ observedQueryVisits (poissonSelectedClock select (poissonClock N s))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))) :
    v.1 < observedQueryBudget P ∧ PoissonSupport v.1 v.2 ∧ PoissonNoWrap v.2 := poisson_actual_query_safety s select P hcap psi v hv

example (s : ℝ) (hs : |s| ≤ 1)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hP : observedWellFormed P) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    ((observedQueryVisits (poissonSelectedClock select (poissonClock N s))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))).map
      (fun v => branchMass v.2)).sum =
    expectedObservedQueries (poissonSelectedClock select (poissonClock N s))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))) := poisson_actual_visit_cost s hs select P hP psi

example (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hcap : observedQueryBudget P ≤ N+1) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (u v : ℕ × Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hu : u ∈ observedQueryVisits (poissonSelectedClock select (poissonClock N (-rho)))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))))
    (hv : v ∈ observedQueryVisits (poissonSelectedClock select (poissonClock N rho))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))) :
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock N (-rho))) u.2)
      (ApplyGate (poissonSelectedClock select (poissonClock N rho)) v.2) =
    Qatlib.Foundations.PureStateMath.Inner u.2 v.2 - (2*(rho:ℂ)^2)*Qatlib.Foundations.PureStateMath.Inner u.2
      (ApplyGate (poissonEmptySelected (N:=N) select) v.2) := poisson_actual_visit_inner rho h0 h1 select P hcap psi u v hu hv

example (N : ℕ) : ¬ PoissonNoWrap (TensorState (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 1))
    (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin 1 => Fin.last (N+1)))) := by
  intro h
  have hh := h 0 (fun _ : Fin 1 => Fin.last (N+1)) 0 rfl
  norm_num [TensorState, Qatlib.Foundations.PureStateMath.Ket] at hh

example (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin 0 → Fin (N+2)))) : PoissonNoWrap psi := by
  intro i a j
  exact Fin.elim0 j

-- A real second query visit is safe at the exact cap N+1=2.
example (s : ℝ) (psi : Qatlib.Foundations.PureStateMath.QState (Fin 1)) :
    PoissonNoWrap (N := 1) (ApplyGate
      (poissonSelectedClock (fun _ : Fin 1 => some (0 : Fin 1)) (poissonClock 1 s))
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin 1 => (0 : Fin 3))))) := by
  let P : ObservedCircuit (Fin 1) := .step .query (.step .query (.halt true))
  let O := poissonSelectedClock (fun _ : Fin 1 => some (0 : Fin 1)) (poissonClock 1 s)
  let psi0 := TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin 1 => (0 : Fin 3)))
  have hv : (1, ApplyGate O psi0) ∈ observedQueryVisits O
      (liftObservedEnvironment (E := Fin 1 → Fin 3) P) psi0 := by
    simp [observedQueryVisits, liftObservedEnvironment, P]
  exact (poisson_actual_query_safety s (fun _ : Fin 1 => some (0 : Fin 1))
    P (by decide) psi (1, ApplyGate O psi0) hv).2.2

#print axioms poisson_lift_query_budget
#print axioms poisson_support_noWrap
#print axioms poisson_queryVisits_support
#print axioms poisson_actual_query_safety
#print axioms poisson_actual_visit_cost
#print axioms poisson_actual_visit_inner

end Qatlib.Tests.PoissonQuerySafetyRegression
