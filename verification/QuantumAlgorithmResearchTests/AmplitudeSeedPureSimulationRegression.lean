import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeSeedPureSimulation
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
set_option autoImplicit false
set_option warningAsError true
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder

example {d s : ℕ} (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j))
    (rho : Operator (d*k)) (hrho : IsDensityOperator rho)
    (decode : Fin s → List (ℕ×ℕ) → ℝ) :
    ∃ (l : ℕ) (R : ObservedCircuit (Fin (d*l))) (phi : Qatlib.Foundations.PureStateMath.QState (Fin (d*l)))
      (report : List (ℕ×ℕ) → ℝ), observedWellFormed R ∧ Qatlib.Foundations.PureStateMath.Normalized phi ∧
      observedQueryBudget R = Finset.univ.sup (fun j => observedQueryBudget (P j)) ∧
      (∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (a eps : ℝ),
        amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
          (amplitude_oracle_lift_unitary k U hU) rho
          (fun j rec => |decode j rec-a| ≤ eps) ≤
        observedEventMass (amplitudeOracleLift l U) R phi
          (fun t => decide (|report t.outcomes-a| ≤ eps))) ∧
      (∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
        expectedObservedQueries (amplitudeOracleLift l U) R phi =
        amplitudeSeedExpectedQueries p P hP (amplitudeOracleLift k U)
          (amplitude_oracle_lift_unitary k U hU) rho) :=
  amplitude_seed_pure_simulation k p P hP rho hrho decode

#print axioms amplitude_seed_pure_simulation
