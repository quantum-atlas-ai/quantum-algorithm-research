import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeLowerProtocol
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonPromiseEvents
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedQueryBudget
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Positive structural query cost for pure original-amplitude estimation

A single pure finite adaptive estimator, with the same input and decoder for
every promised original oracle, has positive structural query budget. The
published full-space hard pair and its ordinary identity-workspace lifts give
two separated targets. At budget zero the complete raw trace lists coincide,
which contradicts the upper and lower bounds for their common report event.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open scoped Classical

/-- Budget zero makes every raw history independent of the oracle, including
zero-weight histories and empty measurement families. This local helper uses
neither physical validity nor normalization. -/
private theorem amplitude_zero_query_traces {I : Type*} [Fintype I] [DecidableEq I]
    (P : ObservedCircuit I) (O V : Matrix I I ℂ) :
    observedQueryBudget P = 0 →
      ∀ psi : Qatlib.Foundations.PureStateMath.QState I, observedTraces O P psi = observedTraces V P psi := by
  induction P with
  | halt accepted =>
    intro _ psi
    rfl
  | step s next ih =>
    cases s with
    | gate U =>
      intro hzero psi
      change observedQueryBudget next = 0 at hzero
      simp only [observedTraces, ih hzero]
    | query =>
      intro hzero _
      change observedQueryBudget next + 1 = 0 at hzero
      omega
  | measure n label next ih =>
    intro hzero psi
    change Finset.univ.sup (fun o : Fin n => observedQueryBudget (next o)) = 0 at hzero
    have hchild : ∀ o : Fin n, observedQueryBudget (next o) = 0 := by
      intro o
      have hle : observedQueryBudget (next o) ≤
          Finset.univ.sup (fun j : Fin n => observedQueryBudget (next j)) :=
        Finset.le_sup (f := fun j : Fin n => observedQueryBudget (next j))
          (Finset.mem_univ o)
      rw [hzero] at hle
      exact Nat.eq_zero_of_le_zero hle
    simp only [observedTraces]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext o
    rw [ih o (hchild o)]
  | project Q onFalse onTrue ihFalse ihTrue =>
    intro hzero psi
    change max (observedQueryBudget onFalse) (observedQueryBudget onTrue) = 0 at hzero
    have hfalse : observedQueryBudget onFalse = 0 :=
      Nat.eq_zero_of_le_zero (by
        calc
          observedQueryBudget onFalse ≤
              max (observedQueryBudget onFalse) (observedQueryBudget onTrue) :=
            le_max_left _ _
          _ = 0 := hzero)
    have htrue : observedQueryBudget onTrue = 0 :=
      Nat.eq_zero_of_le_zero (by
        calc
          observedQueryBudget onTrue ≤
              max (observedQueryBudget onFalse) (observedQueryBudget onTrue) :=
            le_max_right _ _
          _ = 0 := hzero)
    simp only [observedTraces, ihFalse hfalse, ihTrue htrue]

/-- Any pure finite adaptive estimator for an arbitrary nontrivial original
projector has at least one structural oracle query. The auxiliary dimension
is unrestricted, and every query accesses the actual oracle `U ⊗ I`. -/
theorem amplitude_pure_query_positive {d : ℕ} (Pi : Operator d)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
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
    1 ≤ observedQueryBudget P := by
  by_contra hpositive
  have hzero : observedQueryBudget P = 0 := by omega
  obtain ⟨U, V, hU, hV, hlU, huU, hlV, huV, hgap, _hdist⟩ :=
    amplitude_original_hard_pair Pi v zero hPi h0 h1 hv alpha beta epsilon
      ha hab hb he0 he
  let a := localBaseAmplitude Pi U v
  let b := localBaseAmplitude Pi V v
  let m := (a + b) / 2
  have hlow : a + epsilon < m := by
    dsimp [m, a, b]
    linarith only [hgap, he0]
  have hhigh : m < b - epsilon := by
    dsimp [m, a, b]
    linarith only [hgap, he0]
  have hupper := poisson_report_event_upper
    (amplitudeOracleLift k U) (amplitude_oracle_lift_unitary k U hU)
    P hP psi hpsi decode a epsilon m (2 / 3) hlow (hsuccess U hU hlU huU)
  have hlower := poisson_report_event_lower
    (amplitudeOracleLift k V) P psi decode b epsilon m (2 / 3)
    hhigh (hsuccess V hV hlV huV)
  have hevent :
      observedEventMass (amplitudeOracleLift k U) P psi
          (fun t => decide (m < decode t.outcomes)) =
        observedEventMass (amplitudeOracleLift k V) P psi
          (fun t => decide (m < decode t.outcomes)) := by
    unfold observedEventMass
    rw [amplitude_zero_query_traces P (amplitudeOracleLift k U)
      (amplitudeOracleLift k V) hzero psi]
  rw [← hevent] at hlower
  linarith only [hupper, hlower]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
