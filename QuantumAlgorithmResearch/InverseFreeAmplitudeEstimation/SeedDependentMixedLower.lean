import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.SeedDependentMixedSimulation
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonCombinedLower
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The original combination lower bound with seed-dependent, oracle-independent
initial densities. The actual family is compiled once before U, then the existing
common-input theorem is applied with a trivial external seed. No successful or
inexpensive component is selected from an average guarantee.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical ComplexOrder

private def singletonLaw : FinDist (Fin 1) where
  prob := fun _ => 1
  nonneg := fun _ => zero_le_one
  sum_one := by simp

private theorem singleton_pure_event {D : ℕ}
    (P : ObservedCircuit (Fin D)) (hP : observedWellFormed P)
    (O : Operator D) (hO : O ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin D)) (E : List (ℕ×ℕ) → Prop) :
    amplitudeSeedEventMass singletonLaw (fun _ => P) (fun _ => hP) O hO
      (outerProduct psi) (fun _ rec => E rec) =
      observedEventMass O P psi (fun t => decide (E t.outcomes)) := by
  rw [amplitude_seed_event_eq_mixed]
  simp only [Fin.sum_univ_one, singletonLaw, one_mul]
  unfold mixedObservedEventMass
  rw [observedMixedTraces_pure]
  simp only [List.map_map,Function.comp_def,pureTraceToMixed,mixedMass,trace_outerProduct,
    Complex.ofReal_re]
  rfl

/-- One original seed-dependent mixed estimator obeys both original lower-bound
components, with unchanged constant and forward-U tensor identity access. -/
theorem seed_dependent_mixed_combined_lower {d s : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j)) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (rho : Fin s → Operator (d*k)) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin s → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ seedDependentMixedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j rec => |decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)) :
    max ((1-beta)/(12*epsilon))
      (poissonAllRankLowerConstant alpha beta * min (d:ℝ) (1/epsilon^2)) ≤ (N:ℝ) := by
  obtain ⟨S,phi,hS,hphi,hcap,hsim⟩ := seed_dependent_mixed_simulation k p P hP rho hrho
  have hSN : observedQueryBudget S ≤ N := by
    rw [hcap]
    exact Finset.sup_le fun j _ => hN j
  apply poisson_seed_mixed_combined_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv ((k*(d*k))*s) singletonLaw (fun _ => S) (fun _ => hS)
    N (fun _ => hSN) (outerProduct phi) (isDensityOperator_outerProduct hphi)
    (fun _ => seedAmplitudeDecode decode)
  intro U hU hlo hhi
  rw [singleton_pure_event S hS]
  have hgood := hsuccess U hU hlo hhi
  rw [← (hsim U hU).1] at hgood
  apply hgood.trans (observedEventMass_mono _ S phi _ _ ?_)
  intro t _ ht
  apply decide_eq_true
  exact seed_amplitude_event_sound decode (poissonBlockAmplitude Pi v U)
    epsilon t.accepted t.outcomes ht
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
