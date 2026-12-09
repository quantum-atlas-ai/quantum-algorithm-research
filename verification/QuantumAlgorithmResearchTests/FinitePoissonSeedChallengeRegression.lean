import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FinitePoissonSeedChallenge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! Fixed finite challenges consume actual seed averages, without per-seed caps. -/

set_option autoImplicit false

namespace Qatlib.Tests.FinitePoissonSeedChallengeRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder

-- Literal complete public type. All seed policies, initial densities and reports
-- are quantified after the same fixed-N oracle family and good predicate.
example {d : ℕ} (Pi : Operator d)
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
        (2*confidence*(23/24)-1)^2/(4*rho^2) ≤ (N:ℝ) :=
  exists_finite_poisson_seed_challenge Pi hPi h0 h1 N alpha beta epsilon rho
    ha hab hb he hr hr1 hsep hwidth hsize v hv

-- Degree zero is already a genuine obstruction to zero averaged query cost.
-- Original maximum-path budgets are unrestricted. In particular a zero-weight
-- seed may have arbitrary finite query budget; no per-seed cost premise is added.
example {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ ((d-Matrix.rank Pi : ℕ):ℝ)*rho^2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    ∃ (U : Bool × (Fin (d-Matrix.rank Pi) → Fin 2) → Operator d)
      (good : Bool × (Fin (d-Matrix.rank Pi) → Fin 2) → Prop),
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      (∀ i, good i → alpha ≤ poissonBlockAmplitude Pi v (U i) ∧
        poissonBlockAmplitude Pi v (U i) ≤ beta) ∧
      ∀ (k s : ℕ) (p : FinDist (Fin s))
        (P : Fin s → ObservedCircuit (Fin (d*k))) (_hP : ∀ j, observedWellFormed (P j))
        (sigma : Fin s → Operator (d*k)) (_hsigma : ∀ j, IsDensityOperator (sigma j))
        (decode : Fin s → List (ℕ×ℕ) → ℝ),
        (∀ i, good i → (∑ j, p.prob j * mixedExpectedQueries
          (amplitudeOracleLift k (U i)) (P j) (sigma j)) ≤ 0) →
        ¬ (∀ i, good i → (5/8:ℝ) ≤ ∑ j, p.prob j *
          mixedObservedEventMass (amplitudeOracleLift k (U i)) (P j) (sigma j)
            (fun _ rec => decide (|decode j rec-poissonBlockAmplitude Pi v (U i)| ≤ epsilon))) := by
  obtain ⟨U,good,hU,hpromise,hhard⟩ :=
    exists_finite_poisson_seed_challenge Pi hPi h0 h1 0 alpha beta epsilon rho
      ha hab hb he hr hr1 hsep hwidth hsize v hv
  refine ⟨U,good,hU,hpromise,?_⟩
  intro k s p P hP sigma hsigma decode hcost haccuracy
  have h := hhard k s p P hP sigma hsigma decode (5/8) 0
    (by norm_num) (by norm_num) (by
      intro i hi
      simpa only [zero_div, add_zero] using haccuracy i hi) hcost
  have hpos : 0 < (2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2) := by
    apply div_pos
    · norm_num
    · positivity
  have hzero : (2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2) ≤ 0 := by
    simpa only [Nat.cast_zero] using h
  exact (not_le_of_gt hpos) hzero

end Qatlib.Tests.FinitePoissonSeedChallengeRegression
