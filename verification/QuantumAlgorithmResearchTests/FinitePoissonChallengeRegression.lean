import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FinitePoissonChallenge
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedTruncationEvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Fixed-degree challenges precede all workspaces, programs, inputs and reports. -/

set_option autoImplicit false

namespace Qatlib.Tests.FinitePoissonChallengeRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

-- Literal public type: neither workspace nor estimator is supplied before the witnesses.
example {d n r : ℕ} (e : (Fin (n+1) ⊕ Fin r) ≃ Fin d) (hn : 0 < n) (N : ℕ)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ (n:ℝ)*rho^2) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    ∃ (U : Bool × (Fin n → Fin (N+2)) → Operator d)
      (good : Bool × (Fin n → Fin (N+2)) → Prop),
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      (∀ i, good i → alpha ≤ poissonBlockAmplitude
          (poissonBlockGate e (poissonOffsetProjector n ((alpha+beta)/2))) v (U i) ∧
        poissonBlockAmplitude
          (poissonBlockGate e (poissonOffsetProjector n ((alpha+beta)/2))) v (U i) ≤ beta) ∧
      ∀ (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (_hP : observedWellFormed P)
        (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (_hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
        (decode : List (ℕ×ℕ) → ℝ) (confidence : ℝ),
        0 ≤ confidence → 0 < 2*confidence*(23/24)-1 → observedQueryBudget P ≤ N →
        (∀ i, good i → confidence ≤ observedEventMass (amplitudeOracleLift k (U i)) P psi
          (fun t => decide (|decode t.outcomes-poissonBlockAmplitude
            (poissonBlockGate e (poissonOffsetProjector n ((alpha+beta)/2))) v (U i)| ≤ epsilon))) →
        (2*confidence*(23/24)-1)^2/(4*rho^2) ≤ observedQueryBudget P :=
  exists_finite_poisson_block_challenge e hn N alpha beta epsilon rho
    ha hab hb he hr hr1 hsep hwidth hsize v hv

-- Literal original-Pi type: full nullity is retained and N may be zero.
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
      ∀ (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (_hP : observedWellFormed P)
        (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (_hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
        (decode : List (ℕ×ℕ) → ℝ) (confidence : ℝ),
        0 ≤ confidence → 0 < 2*confidence*(23/24)-1 → observedQueryBudget P ≤ N →
        (∀ i, good i → confidence ≤ observedEventMass (amplitudeOracleLift k (U i)) P psi
          (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v (U i)| ≤ epsilon))) →
        (2*confidence*(23/24)-1)^2/(4*rho^2) ≤ observedQueryBudget P :=
  exists_finite_poisson_projector_challenge Pi hPi h0 h1 N alpha beta epsilon rho
    ha hab hb he hr hr1 hsep hwidth hsize v hv

-- One production, two independently chosen algorithms. Fin 2 indexes algorithms;
-- it is not a challenge label available to either estimator's decoder.
example {d n r : ℕ} (e : (Fin (n+1) ⊕ Fin r) ≃ Fin d) (hn : 0 < n) (N : ℕ)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ (n:ℝ)*rho^2) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    ∃ (U : Bool × (Fin n → Fin (N+2)) → Operator d)
      (good : Bool × (Fin n → Fin (N+2)) → Prop),
      (∀ i, U i ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
      (∀ i, good i → alpha ≤ poissonBlockAmplitude
          (poissonBlockGate e (poissonOffsetProjector n ((alpha+beta)/2))) v (U i) ∧
        poissonBlockAmplitude
          (poissonBlockGate e (poissonOffsetProjector n ((alpha+beta)/2))) v (U i) ≤ beta) ∧
      ∀ (k : Fin 2 → ℕ) (P : ∀ j : Fin 2, ObservedCircuit (Fin (d*k j)))
        (_hP : ∀ j, observedWellFormed (P j))
        (psi : ∀ j : Fin 2, Qatlib.Foundations.PureStateMath.QState (Fin (d*k j))) (_hpsi : ∀ j, Qatlib.Foundations.PureStateMath.Normalized (psi j))
        (decode : Fin 2 → List (ℕ×ℕ) → ℝ) (confidence : Fin 2 → ℝ),
        (∀ j, 0 ≤ confidence j) → (∀ j, 0 < 2*confidence j*(23/24)-1) →
        (∀ j, observedQueryBudget (P j) ≤ N) →
        (∀ j i, good i → confidence j ≤
          observedEventMass (amplitudeOracleLift (k j) (U i)) (P j) (psi j)
            (fun t => decide (|decode j t.outcomes-poissonBlockAmplitude
              (poissonBlockGate e (poissonOffsetProjector n ((alpha+beta)/2))) v (U i)| ≤ epsilon))) →
        ((2*confidence 0*(23/24)-1)^2/(4*rho^2) ≤ observedQueryBudget (P 0)) ∧
        ((2*confidence 1*(23/24)-1)^2/(4*rho^2) ≤ observedQueryBudget (P 1)) := by
  obtain ⟨U,good,hU,hpromise,hhard⟩ :=
    exists_finite_poisson_block_challenge e hn N alpha beta epsilon rho
      ha hab hb he hr hr1 hsep hwidth hsize v hv
  refine ⟨U,good,hU,hpromise,?_⟩
  intro k P hP psi hpsi decode confidence hconfidence hgap hcap hsuccess
  constructor
  · exact hhard (k 0) (P 0) (hP 0) (psi 0) (hpsi 0) (decode 0) (confidence 0)
      (hconfidence 0) (hgap 0) (hcap 0) (fun i hi => hsuccess 0 i hi)
  · exact hhard (k 1) (P 1) (hP 1) (psi 1) (hpsi 1) (decode 1) (confidence 1)
      (hconfidence 1) (hgap 1) (hcap 1) (fun i hi => hsuccess 1 i hi)

-- The same strong quantifier consumer uses the arbitrary original projector.
-- The two workspaces and normalized joint inputs may have different dimensions.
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
      ∀ (k : Fin 2 → ℕ) (P : ∀ j : Fin 2, ObservedCircuit (Fin (d*k j)))
        (_hP : ∀ j, observedWellFormed (P j))
        (psi : ∀ j : Fin 2, Qatlib.Foundations.PureStateMath.QState (Fin (d*k j))) (_hpsi : ∀ j, Qatlib.Foundations.PureStateMath.Normalized (psi j))
        (decode : Fin 2 → List (ℕ×ℕ) → ℝ) (confidence : Fin 2 → ℝ),
        (∀ j, 0 ≤ confidence j) → (∀ j, 0 < 2*confidence j*(23/24)-1) →
        (∀ j, observedQueryBudget (P j) ≤ N) →
        (∀ j i, good i → confidence j ≤
          observedEventMass (amplitudeOracleLift (k j) (U i)) (P j) (psi j)
            (fun t => decide (|decode j t.outcomes-poissonBlockAmplitude Pi v (U i)| ≤ epsilon))) →
        ((2*confidence 0*(23/24)-1)^2/(4*rho^2) ≤ observedQueryBudget (P 0)) ∧
        ((2*confidence 1*(23/24)-1)^2/(4*rho^2) ≤ observedQueryBudget (P 1)) := by
  obtain ⟨U,good,hU,hpromise,hhard⟩ :=
    exists_finite_poisson_projector_challenge Pi hPi h0 h1 N alpha beta epsilon rho
      ha hab hb he hr hr1 hsep hwidth hsize v hv
  refine ⟨U,good,hU,hpromise,?_⟩
  intro k P hP psi hpsi decode confidence hconfidence hgap hcap hsuccess
  constructor
  · exact hhard (k 0) (P 0) (hP 0) (psi 0) (hpsi 0) (decode 0) (confidence 0)
      (hconfidence 0) (hgap 0) (hcap 0) (fun i hi => hsuccess 0 i hi)
  · exact hhard (k 1) (P 1) (hP 1) (psi 1) (hpsi 1) (decode 1) (confidence 1)
      (hconfidence 1) (hgap 1) (hcap 1) (fun i hi => hsuccess 1 i hi)

-- The fixed family rules out every legal zero-budget estimator, rather than
-- requiring correctness on all promised unitaries or only checking a theorem alias.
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
      ∀ (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (_hP : observedWellFormed P)
        (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (_hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
        (decode : List (ℕ×ℕ) → ℝ), observedQueryBudget P = 0 →
        ¬ (∀ i, good i → (5/8:ℝ) ≤
          observedEventMass (amplitudeOracleLift k (U i)) P psi
            (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v (U i)| ≤ epsilon))) := by
  obtain ⟨U,good,hU,hpromise,hhard⟩ :=
    exists_finite_poisson_projector_challenge Pi hPi h0 h1 N alpha beta epsilon rho
      ha hab hb he hr hr1 hsep hwidth hsize v hv
  refine ⟨U,good,hU,hpromise,?_⟩
  intro k P hP psi hpsi decode hbudget hsuccess
  have hcap : observedQueryBudget P ≤ N := by rw [hbudget]; exact Nat.zero_le N
  have h := hhard k P hP psi hpsi decode (5/8)
    (by norm_num) (by norm_num) hcap hsuccess
  have hpos : 0 < (2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2) := by
    apply div_pos
    · norm_num
    · positivity
  have hzero : (2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2) ≤ 0 := by
    simpa only [hbudget, Nat.cast_zero] using h
  exact (not_le_of_gt hpos) hzero

-- An actual zero-query halt cannot solve the produced finite challenge at 5/8,
-- even with arbitrary finite workspace and initial entanglement.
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
      ∀ (k : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (_hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
        (decode : List (ℕ×ℕ) → ℝ),
        ¬ (∀ i, good i → (5/8:ℝ) ≤
          observedEventMass (amplitudeOracleLift k (U i)) (.halt false) psi
            (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v (U i)| ≤ epsilon))) := by
  obtain ⟨U,good,hU,hpromise,hhard⟩ :=
    exists_finite_poisson_projector_challenge Pi hPi h0 h1 N alpha beta epsilon rho
      ha hab hb he hr hr1 hsep hwidth hsize v hv
  refine ⟨U,good,hU,hpromise,?_⟩
  intro k psi hpsi decode hsuccess
  have h := hhard k (.halt false) (by trivial) psi hpsi decode (5/8)
    (by norm_num) (by norm_num) (by change 0 ≤ N; exact Nat.zero_le N) hsuccess
  have hpos : 0 < (2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2) := by
    apply div_pos
    · norm_num
    · positivity
  have hzero : (2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2) ≤ 0 := by
    simpa only [observedQueryBudget, Nat.cast_zero] using h
  exact (not_le_of_gt hpos) hzero

-- The source family precedes an arbitrary original program with no structural cap.
-- Only its actual query truncation is tested against degree N. Expected cost and
-- accuracy are assumed on good challenges, not on the off-promise tables.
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
      ∀ (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (_hP : observedWellFormed P)
        (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (_hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
        (decode : List (ℕ×ℕ) → ℝ) (confidence Q : ℝ),
        0 ≤ confidence → 0 < 2*confidence*(23/24)-1 →
        (∀ i, good i → confidence + Q/((N+1:ℕ):ℝ) ≤
          observedEventMass (amplitudeOracleLift k (U i)) P psi
            (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v (U i)| ≤ epsilon))) →
        (∀ i, good i → expectedObservedQueries (amplitudeOracleLift k (U i)) P psi ≤ Q) →
        (2*confidence*(23/24)-1)^2/(4*rho^2) ≤ (N:ℝ) := by
  obtain ⟨U,good,hU,hpromise,hhard⟩ :=
    exists_finite_poisson_projector_challenge Pi hPi h0 h1 N alpha beta epsilon rho
      ha hab hb he hr hr1 hsep hwidth hsize v hv
  refine ⟨U,good,hU,hpromise,?_⟩
  intro k P hP psi hpsi decode confidence Q hconfidence hgap haccuracy hcost
  let R := truncateObservedQueries P N
  have hR : observedWellFormed R := observedWellFormed_truncate P hP N
  have hcap : observedQueryBudget R ≤ N := observedQueryBudget_truncate_le P N
  have hsuccess : ∀ i, good i → confidence ≤
      observedEventMass (amplitudeOracleLift k (U i)) R psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v (U i)| ≤ epsilon)) := by
    intro i hi
    let E := fun (_ : Bool) (rec : List (ℕ×ℕ)) =>
      decide (|decode rec-poissonBlockAmplitude Pi v (U i)| ≤ epsilon)
    have ht := observed_event_sub_expected_le_truncate
      (amplitudeOracleLift k (U i)) P psi N E
    dsimp only [E] at ht
    have hdiv := div_le_div_of_nonneg_right (hcost i hi)
      (by positivity : (0:ℝ) ≤ ((N+1:ℕ):ℝ))
    have hs := haccuracy i hi
    dsimp only [R]
    linarith
  have h := hhard k R hR psi hpsi decode confidence hconfidence hgap hcap hsuccess
  have hcapReal : (observedQueryBudget R:ℝ) ≤ (N:ℝ) := by exact_mod_cast hcap
  exact h.trans hcapReal

end Qatlib.Tests.FinitePoissonChallengeRegression
