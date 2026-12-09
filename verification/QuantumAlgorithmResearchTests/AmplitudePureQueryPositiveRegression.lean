import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudePureQueryPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Independent full-type and zero-query consumers for the pure structural
query lower bound, including the allowed precision endpoint and empty aux.
The private trace-invariance proof is consumed through the public theorem.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.AmplitudePureQueryPositiveRegression

open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

-- Independent complete expected type: arbitrary nontrivial original Pi,
-- normalized original anchor, and every auxiliary dimension without k > 0.
example {d : ℕ} (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (alpha beta epsilon : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta - alpha) / 8)
    (k : ℕ) (P : ObservedCircuit (Fin (d * k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ × ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (2 / 3 : ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes - localBaseAmplitude Pi U v| ≤ epsilon))) :
    1 ≤ observedQueryBudget P :=
  amplitude_pure_query_positive Pi v zero hPi h0 h1 hv alpha beta epsilon
    ha hab hb he0 he k P hP psi hpsi decode hsuccess

-- Public impossibility consumer for any actual zero-budget control tree.
example {d : ℕ} (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (alpha beta epsilon : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta - alpha) / 8)
    (k : ℕ) (P : ObservedCircuit (Fin (d * k))) (hP : observedWellFormed P)
    (hzero : observedQueryBudget P = 0)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ × ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (2 / 3 : ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes - localBaseAmplitude Pi U v| ≤ epsilon))) :
    False := by
  have hpositive := amplitude_pure_query_positive Pi v zero hPi h0 h1 hv
    alpha beta epsilon ha hab hb he0 he k P hP psi hpsi decode hsuccess
  rw [hzero] at hpositive
  omega

-- Concrete zero-query syntax: rejecting halt still reports its empty record;
-- success is the unconditional estimation event, without an acceptance filter.
example {d : ℕ} (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (alpha beta epsilon : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta - alpha) / 8)
    (k : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ × ℕ) → ℝ) :
    ¬ (∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (2 / 3 : ℝ) ≤ observedEventMass (amplitudeOracleLift k U)
        (Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit.halt false) psi
        (fun t => decide (|decode t.outcomes - localBaseAmplitude Pi U v| ≤ epsilon))) := by
  intro hsuccess
  have hpositive := amplitude_pure_query_positive Pi v zero hPi h0 h1 hv
    alpha beta epsilon ha hab hb he0 he k (.halt false) (by trivial)
    psi hpsi decode hsuccess
  change 1 ≤ (0 : ℕ) at hpositive
  omega

-- Actual event invariance on that halt, for arbitrary matrices and input mass.
example {D : ℕ} (U V : Operator D) (psi : Qatlib.Foundations.PureStateMath.QState (Fin D))
    (event : BranchTrace (Fin D) → Bool) :
    observedEventMass U (.halt false) psi event =
      observedEventMass V (.halt false) psi event := rfl

-- The closed precision bound epsilon = (beta-alpha)/8 is permitted; its
-- positivity still gives strict separation of both accurate-report intervals.
example {d : ℕ} (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (alpha beta : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (k : ℕ) (P : ObservedCircuit (Fin (d * k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ × ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (2 / 3 : ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide
          (|decode t.outcomes - localBaseAmplitude Pi U v| ≤ (beta - alpha) / 8))) :
    1 ≤ observedQueryBudget P :=
  amplitude_pure_query_positive Pi v zero hPi h0 h1 hv alpha beta
    ((beta - alpha) / 8) ha hab hb (by linarith) le_rfl
    k P hP psi hpsi decode hsuccess

example (alpha beta : ℝ) (hab : alpha < beta) :
    2 * ((beta - alpha) / 8) < 4 * ((beta - alpha) / 8) := by
  linarith only [hab]

-- A gap of only 2*epsilon would allow an accurate constant midpoint report.
example : |(1 : ℝ) - 0| ≤ 1 ∧ |(1 : ℝ) - 2| ≤ 1 ∧
    ¬ (2 * (1 : ℝ) < 2 - 0) := by
  norm_num

-- Explicit empty-aux specialization keeps the original contract unchanged.
-- Normalization is still a required premise on its empty workspace.
example {d : ℕ} (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (alpha beta epsilon : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta - alpha) / 8)
    (P : ObservedCircuit (Fin (d * 0))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * 0))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ × ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (2 / 3 : ℝ) ≤ observedEventMass (amplitudeOracleLift 0 U) P psi
        (fun t => decide (|decode t.outcomes - localBaseAmplitude Pi U v| ≤ epsilon))) :
    1 ≤ observedQueryBudget P :=
  amplitude_pure_query_positive Pi v zero hPi h0 h1 hv alpha beta epsilon
    ha hab hb he0 he 0 P hP psi hpsi decode hsuccess

-- The empty auxiliary space cannot supply the normalized input premise.
example {d : ℕ} (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d * 0))) : ¬ Qatlib.Foundations.PureStateMath.Normalized psi := by
  have : IsEmpty (Fin (d * 0)) := by rw [Nat.mul_zero]; infer_instance
  simp [Qatlib.Foundations.PureStateMath.Normalized]

#print axioms amplitude_pure_query_positive

end Qatlib.Tests.AmplitudePureQueryPositiveRegression
