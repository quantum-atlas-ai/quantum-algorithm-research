import Qatlib.Concepts.AdversaryBounds.AdvDuality.VariableKrausStatistics
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KrausFeedbackLower
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.Execution.CircuitCompile
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! # Promise-only expected lower bound with varying instrument arities
A single finite memory width is computed from all known control trees. Padding
introduces only zero Kraus branches, and the original arity-tagged histories
are reconstructed from known syntax. No maximum query bound is assumed.
This still requires explicit complete square Kraus families on a fixed space.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder

/-- All finite outcome arities and seed-dependent inputs, without a caller memory cap. -/
theorem variable_kraus_expected_combined_lower {d r : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (P : Fin r → VariableKrausCircuit (d*k))
    (hP : ∀ j, variableKrausWellFormed (P j))
    (rho : Fin r → Operator (d*k)) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin r → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ ∑ j, p.prob j * variableKrausEventMass (amplitudeOracleLift k U)
        (P j) (rho j) (fun _ rec => decide (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (Q : ℝ)
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (∑ j, p.prob j * variableKrausExpectedQueries (amplitudeOracleLift k U) (P j) (rho j)) ≤ Q) :
    max ((1-beta)/(12*epsilon))
      ((poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2)) ≤ Q := by
  let S : ℕ := (Finset.univ.sup (fun j : Fin r => variableKrausWidth (P j))) + 1
  have hfit (j : Fin r) : variableKrausFits S (P j) := by
    apply variableKraus_fits_of_width_le
    exact (Finset.le_sup (f := fun j : Fin r => variableKrausWidth (P j))
      (Finset.mem_univ j)).trans (Nat.le_succ _)
  let R := fun j => padVariableKraus S (P j)
  have hR : ∀ j, krausCircuitWellFormed (R j) := fun j =>
    padVariableKraus_wellFormed (P j) S (hfit j) (hP j)
  apply kraus_feedback_expected_combined_lower Pi hPi h0 h1
    alpha beta epsilon ha hab hb he hew v hv k (⟨0, by dsimp [S]; omega⟩ : Fin S)
    p R hR rho hrho (fun j rec => decode j (restoreVariableKrausRecord (P j) rec)) ?_ Q ?_
  · intro U hU hlo hhi
    have hevent (j : Fin r) : krausCircuitEventMass (amplitudeOracleLift k U)
        (R j) (rho j) (fun _ rec => decide
          (|decode j (restoreVariableKrausRecord (P j) rec)-poissonBlockAmplitude Pi v U| ≤ epsilon)) =
        variableKrausEventMass (amplitudeOracleLift k U) (P j) (rho j)
          (fun _ rec => decide (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)) :=
      variableKraus_padding_event (amplitudeOracleLift k U) (P j) S (hfit j) (rho j)
        (fun _ rec => decide (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon))
    simp_rw [hevent]
    exact hsuccess U hU hlo hhi
  · intro U hU hlo hhi
    have hcost (j : Fin r) : krausCircuitExpectedQueries (amplitudeOracleLift k U)
        (R j) (rho j) = variableKrausExpectedQueries (amplitudeOracleLift k U) (P j) (rho j) :=
      variableKraus_padding_expected _ (P j) S (hfit j) (rho j)
    simp_rw [hcost]
    exact hQ U hU hlo hhi

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
