import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FinitePoissonChallenge
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.SeedDependentMixedSimulation
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeSeedPureSimulation
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedTruncationEvent
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
/-!
# Fixed finite challenges for seed-dependent mixed executions

The physical seed-dependent simulation constructs one actual normalized pure
program before the oracle is supplied. Accuracy and expected cost are assumed
only on the finite good family and averaged over the original external seeds.
The actual query truncation is performed after that simulation. No structural
cap on the original programs or per-seed correctness/cost bound is required.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder

/-- Produce the challenge before seed policies, then simulate and truncate the
actual mixed execution. The conclusion concerns N, not yet infinite source cost. -/
theorem exists_finite_poisson_seed_challenge {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (N : ℕ)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ ((d-Matrix.rank Pi : ℕ):ℝ)*rho^2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    ∃ (U : Bool × (Fin (d-Matrix.rank Pi) → Fin (N+2)) → Operator d)
      (good : Bool × (Fin (d-Matrix.rank Pi) → Fin (N+2)) → Prop),
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      (∀ i, good i → alpha ≤ poissonBlockAmplitude Pi v (U i) ∧
        poissonBlockAmplitude Pi v (U i) ≤ beta) ∧
      ∀ (k s : ℕ) (p : FinDist (Fin s))
        (P : Fin s → ObservedCircuit (Fin (d*k))) (_hP : ∀ j, observedWellFormed (P j))
        (sigma : Fin s → Operator (d*k)) (_hsigma : ∀ j, IsDensityOperator (sigma j))
        (decode : Fin s → List (ℕ×ℕ) → ℝ) (confidence Q : ℝ),
        0 ≤ confidence → 0 < 2*confidence*(23/24)-1 →
        (∀ i, good i → confidence + Q/((N+1:ℕ):ℝ) ≤ ∑ j, p.prob j *
          mixedObservedEventMass (amplitudeOracleLift k (U i)) (P j) (sigma j)
            (fun _ rec => decide (|decode j rec-poissonBlockAmplitude Pi v (U i)| ≤ epsilon))) →
        (∀ i, good i → (∑ j, p.prob j * mixedExpectedQueries
          (amplitudeOracleLift k (U i)) (P j) (sigma j)) ≤ Q) →
        (2*confidence*(23/24)-1)^2/(4*rho^2) ≤ (N:ℝ) := by
  obtain ⟨U,good,hU,hpromise,hhard⟩ := exists_finite_poisson_projector_challenge
    Pi hPi h0 h1 N alpha beta epsilon rho ha hab hb he hr hr1 hsep hwidth hsize v hv
  refine ⟨U,good,hU,hpromise,?_⟩
  intro k s p P hP sigma hsigma decode confidence Q hconfidence hgap haccuracy hcost
  obtain ⟨S,phi,hS,hphi,_hbudget,hsim⟩ :=
    seed_dependent_mixed_simulation k p P hP sigma hsigma
  let l := (k*(d*k))*s
  let report := seedAmplitudeDecode decode
  have hsinglecost (i) (hi : good i) : expectedObservedQueries
      (amplitudeOracleLift l (U i)) S phi ≤ Q := by
    rw [(hsim (U i) (hU i)).2, seed_dependent_mixed_expected_average]
    exact hcost i hi
  have hsingleaccuracy (i) (hi : good i) : confidence + Q/((N+1:ℕ):ℝ) ≤
      observedEventMass (amplitudeOracleLift l (U i)) S phi
        (fun t => decide (|report t.outcomes-poissonBlockAmplitude Pi v (U i)| ≤ epsilon)) := by
    have hmatch := (hsim (U i) (hU i)).1
      (fun j rec => |decode j rec-poissonBlockAmplitude Pi v (U i)| ≤ epsilon)
    rw [seed_dependent_mixed_event_average] at hmatch
    apply (haccuracy i hi).trans
    rw [← hmatch]
    apply observedEventMass_mono _ S phi _ _
    intro t _ ht
    apply decide_eq_true
    exact seed_amplitude_event_sound decode (poissonBlockAmplitude Pi v (U i))
      epsilon t.accepted t.outcomes ht
  let R := truncateObservedQueries S N
  have hR := observedWellFormed_truncate S hS N
  have hcap : observedQueryBudget R ≤ N := observedQueryBudget_truncate_le S N
  have hsuccess : ∀ i, good i → confidence ≤ observedEventMass
      (amplitudeOracleLift l (U i)) R phi
      (fun t => decide (|report t.outcomes-poissonBlockAmplitude Pi v (U i)| ≤ epsilon)) := by
    intro i hi
    let E := fun (_ : Bool) (rec : List (ℕ×ℕ)) =>
      decide (|report rec-poissonBlockAmplitude Pi v (U i)| ≤ epsilon)
    have ht := observed_event_sub_expected_le_truncate
      (amplitudeOracleLift l (U i)) S phi N E
    dsimp only [E] at ht
    have hdiv := div_le_div_of_nonneg_right (hsinglecost i hi)
      (by positivity : (0:ℝ) ≤ ((N+1:ℕ):ℝ))
    have hs := hsingleaccuracy i hi
    dsimp only [R]
    linarith
  have hlower := hhard l R hR phi hphi report confidence hconfidence hgap hcap hsuccess
  have hcapReal : (observedQueryBudget R:ℝ) ≤ (N:ℝ) := by exact_mod_cast hcap
  exact hlower.trans hcapReal

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
