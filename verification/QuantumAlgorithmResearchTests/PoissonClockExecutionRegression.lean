import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClockExecution
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonClockExecutionRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

-- A closed expected type, not an inferred #check or a renamed proposition.
example (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (W : Operator (N+2)) (z : Fin (N+2) → ℂ)
      (gamma : Qatlib.Foundations.PureStateMath.QState (Fin (N+2))) (p : FinDist (Fin (N+2))),
      W ∈ Matrix.unitaryGroup (Fin (N+2)) ℂ ∧
      (∀ j, ‖z j‖=1) ∧ (∀ j, gamma j=star (W 0 j)) ∧
      (∀ j, p.prob j=Complex.normSq (gamma j)) ∧ Qatlib.Foundations.PureStateMath.Normalized gamma ∧
      W *ᵥ gamma=Qatlib.Foundations.PureStateMath.Ket (0 : Fin (N+2)) ∧
      poissonClock N s * W=W * Matrix.diagonal z ∧
      (∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (p.prob j:ℂ)*star (z j^a)*z j^b)=(s:ℂ)^(a-b+(b-a))) ∧
      (∀ (n : ℕ) (omega : Fin n → Fin (N+2)),
        BornProb (poissonTableState n gamma) omega=p.probOf omega) ∧
      ∀ (n d : ℕ) (select : Fin d → Option (Fin n))
        (P : ObservedCircuit (Fin d)) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)),
        observedTraces (poissonSelectedClock select (poissonClock N s))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))) =
        (observedTraces (hiddenTableOracle (poissonSelectedPhase select z))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (poissonTableState n gamma))).map
          (environmentTrace (poissonTableBasis n W)) ∧
        expectedObservedQueries (poissonSelectedClock select (poissonClock N s))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))) =
        expectedObservedQueries (hiddenTableOracle (poissonSelectedPhase select z))
          (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
          (TensorState psi (poissonTableState n gamma))  :=
  poisson_spectral_execution_source N s hs

example {d m n : ℕ} (C : Operator m) :
    poissonSelectedClock (fun _ : Fin d => (none : Option (Fin n))) C = 1 := by
  ext x y
  rcases x with ⟨i,a⟩; rcases y with ⟨j,b⟩
  by_cases hij : i=j <;> by_cases hab : a=b <;>
    simp [poissonSelectedClock, poissonSelectorAction, Matrix.one_apply,
      Prod.mk.injEq, hij, hab]

example {d m n : ℕ} (z : Fin m → ℂ) (omega : Fin n → Fin m) :
    poissonSelectedPhase (fun _ : Fin d => (none : Option (Fin n))) z omega = 1 := by
  simp [poissonSelectedPhase]

example {m : ℕ} (gamma : Qatlib.Foundations.PureStateMath.QState (Fin m)) (p : FinDist (Fin m))
    (hp : ∀ j, p.prob j=Complex.normSq (gamma j)) (omega : Fin 0 → Fin m) :
    BornProb (poissonTableState 0 gamma) omega = 1 := by
  rw [poisson_table_source_weights 0 gamma p hp]
  simp [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probOf]

example {d m n : ℕ} (select : Fin d → Option (Fin n))
    (C W : Operator m) (z : Fin m → ℂ) (hCW : C*W=W*Matrix.diagonal z) :
    poissonSelectedClock select C * TensorGate (1 : Operator d) (poissonTableBasis n W) =
      TensorGate (1 : Operator d) (poissonTableBasis n W) *
        hiddenTableOracle (poissonSelectedPhase select z) :=
  poisson_selected_clock_intertwining select C W z hCW

example {d m n : ℕ} (select : Fin d → Option (Fin n)) (C : Operator m)
    (hC : C ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    poissonSelectedClock select C ∈ Matrix.unitaryGroup (Fin d × (Fin n → Fin m)) ℂ :=
  poisson_selected_clock_unitary select C hC

example {d m n : ℕ} (select : Fin d → Option (Fin n)) (z : Fin m → ℂ)
    (hz : ∀ j, ‖z j‖=1) (omega : Fin n → Fin m) :
    poissonSelectedPhase select z omega ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  poisson_selected_phase_unitary select z hz omega

#print axioms poisson_selected_clock_unitary
#print axioms poisson_selected_phase_unitary
#print axioms poisson_spectral_execution_source
#print axioms poisson_selected_clock_intertwining
#print axioms poisson_table_source_weights
example {m : ℕ} (n : ℕ) (gamma : Qatlib.Foundations.PureStateMath.QState (Fin m)) (p : FinDist (Fin m))
    (hp : ∀ j, p.prob j = Complex.normSq (gamma j)) (omega : Fin n → Fin m) :
    BornProb (poissonTableState n gamma) omega = p.probOf omega :=
  poisson_table_source_weights n gamma p hp omega

end Qatlib.Tests.PoissonClockExecutionRegression
