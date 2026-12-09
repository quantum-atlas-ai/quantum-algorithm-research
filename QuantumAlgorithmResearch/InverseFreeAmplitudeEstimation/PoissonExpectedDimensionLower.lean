import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonWeakAllRankLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeSeedPureSimulation
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeExpectedProtocol
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedTruncationEvent
import Mathlib.Algebra.Order.Floor.Semiring
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Dimension lower bounds for promise-only expected query budgets
A genuine floor(24Q) query truncation retains 5/8 success on promised inputs.
No bound is placed on the original off-promise execution. Low-confidence
structural discrimination is used only after truncating the actual program. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder

/-- Truncate a single finite pure program; its expected cap is promised only. -/
theorem poisson_pure_expected_dimension_lower {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      expectedObservedQueries (amplitudeOracleLift k U) P psi ≤ Q) :
    (poissonAllRankLowerConstant alpha beta/96) * min (d:ℝ) (1/epsilon^2) ≤ Q := by
  let K := Nat.floor (24*Q)
  have hfloor : (K:ℝ) ≤ 24*Q := Nat.floor_le (by positivity)
  have hnext : 24*Q < (K:ℝ)+1 := Nat.lt_floor_add_one (24*Q)
  have hloss : Q / ((K+1:ℕ):ℝ) ≤ (1/24:ℝ) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < ((K+1:ℕ):ℝ))).2
    push_cast
    linarith
  let R := truncateObservedQueries P K
  have hR : observedWellFormed R := observedWellFormed_truncate P hP K
  have hgood : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (5/8:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) R psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon)) := by
    intro U hU hlo hhi
    let E := fun (_ : Bool) (rec : List (ℕ×ℕ)) =>
      decide (|decode rec-poissonBlockAmplitude Pi v U| ≤ epsilon)
    have ht := observed_event_sub_expected_le_truncate (amplitudeOracleLift k U) P psi K E
    have hc : expectedObservedQueries (amplitudeOracleLift k U) P psi / ((K+1:ℕ):ℝ) ≤
        (1/24:ℝ) := (div_le_div_of_nonneg_right (hQ U hU hlo hhi) (by positivity)).trans hloss
    have hs := hsuccess U hU hlo hhi
    dsimp only [E] at ht
    change (5/8:ℝ) ≤ observedEventMass (amplitudeOracleLift k U)
      (truncateObservedQueries P K) psi (fun t => E t.accepted t.outcomes)
    dsimp only [E]
    linarith
  have hl := poisson_weak_allRank_uniform_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k R hR psi hpsi decode hgood
  have hcap : (observedQueryBudget R:ℝ) ≤ (K:ℝ) := by
    exact_mod_cast observedQueryBudget_truncate_le P K
  have hbound := hl.trans (hcap.trans hfloor)
  nlinarith only [hbound]

private theorem expected_block_amplitude_eq_local {d : ℕ} (Pi U : Operator d)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) : poissonBlockAmplitude Pi v U = localBaseAmplitude Pi U v := by
  let x := ApplyGate Pi (ApplyGate U v)
  change Real.sqrt (branchMass x) = ‖toEuclidean_fromVec x‖
  rw [show branchMass x = ‖toEuclidean_fromVec x‖^2 from
    (norm_toEuclidean_fromVec_sq x).symm, Real.sqrt_sq (norm_nonneg _)]

/-- Both components on the same original randomized mixed instrument, with no
worst-path bound and no cost assumption on off-promise oracles. -/
theorem poisson_seed_mixed_expected_combined_lower {d s : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j))
    (rho : Operator (d*k)) (hrho : IsDensityOperator rho)
    (decode : Fin s → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j rec => |decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon))
    (Q : ℝ)
    (hQ : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      amplitudeSeedExpectedQueries p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho ≤ Q) :
    max ((1-beta)/(12*epsilon))
      ((poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2)) ≤ Q := by
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact h0 (Subsingleton.elim _ _)
  have hp : (1-beta)/(12*epsilon) ≤ Q := by
    apply interior_amplitude_expected_lower Pi v ⟨0,hd⟩ hPi h0 h1 hv
      alpha beta epsilon ha hab hb he hew k p P hP rho hrho.1
      (by rw [hrho.2]; rfl) decode ?_ Q ?_
    · intro U hU hlo hhi
      have hs := hsuccess U hU
        (by rw [expected_block_amplitude_eq_local]; exact hlo)
        (by rw [expected_block_amplitude_eq_local]; exact hhi)
      simpa only [expected_block_amplitude_eq_local] using hs
    · intro U hU hlo hhi
      exact hQ U hU (by rw [expected_block_amplitude_eq_local]; exact hlo)
        (by rw [expected_block_amplitude_eq_local]; exact hhi)
  have hQ0 : 0 ≤ Q := (by positivity : (0:ℝ) ≤ (1-beta)/(12*epsilon)).trans hp
  obtain ⟨l,R,phi,report,hR,hphi,_hbudget,hevent,hcost⟩ :=
    amplitude_seed_pure_simulation k p P hP rho hrho decode
  apply max_le hp
  apply poisson_pure_expected_dimension_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv l R hR phi hphi report Q hQ0
  · intro U hU hlo hhi
    exact (hsuccess U hU hlo hhi).trans (hevent U hU _ _)
  · intro U hU hlo hhi
    rw [hcost U hU]
    exact hQ U hU hlo hhi

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
