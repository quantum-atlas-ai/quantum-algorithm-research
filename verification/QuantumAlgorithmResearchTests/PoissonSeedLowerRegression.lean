import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonSeedLower
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! Independent contracts for actual randomized mixed events and the final bound. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonSeedLowerRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder

example {d : ℕ} {J : Type} [Fintype J] [DecidableEq J] (p : FinDist J)
    (P : J → ObservedCircuit (Fin d)) (hP : ∀ j, observedWellFormed (P j))
    (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (rho : Operator d) (E : J → List (ℕ×ℕ) → Prop) :
    amplitudeSeedEventMass p P hP U hU rho E =
      ∑ j, p.prob j * mixedObservedEventMass U (P j) rho
        (fun _ rec => decide (E j rec)) :=
  amplitude_seed_event_eq_mixed p P hP U hU rho E

example {s : ℕ} (decode : Fin s → List (ℕ×ℕ) → ℝ)
    (a epsilon : ℝ) (acc : Bool) (rec : List (ℕ×ℕ)) :
    seedObservedEvent (fun j _ r => decide (|decode j r-a| ≤ epsilon)) acc rec = true →
      |seedAmplitudeDecode decode rec-a| ≤ epsilon :=
  seed_amplitude_event_sound decode a epsilon acc rec

example {d s : ℕ} (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (alpha beta epsilon : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j)) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (rho : Operator (d*k)) (hrho : IsDensityOperator rho)
    (decode : Fin s → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j rec => |decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)) :
    poissonAllRankLowerConstant alpha beta * min (d:ℝ) (1/epsilon^2) ≤ (N:ℝ) :=
  poisson_seed_mixed_uniform_query_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p P hP N hN rho hrho decode hsuccess

example (decode : Fin 2 → List (ℕ×ℕ) → ℝ) :
    seedAmplitudeDecode decode [] = 0 ∧
      seedAmplitudeDecode decode [(2,5)] = 0 := by
  simp [seedAmplitudeDecode]

example : seedAmplitudeDecode (fun (j : Fin 2) _ => (j.val:ℝ)) [(2,1),(2,0)] = 1 := by
  norm_num [seedAmplitudeDecode]

#print axioms amplitude_seed_event_eq_mixed
#print axioms seed_amplitude_event_sound
#print axioms poisson_seed_mixed_uniform_query_lower
end Qatlib.Tests.PoissonSeedLowerRegression
