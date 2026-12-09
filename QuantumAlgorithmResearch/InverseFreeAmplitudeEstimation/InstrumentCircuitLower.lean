import Qatlib.Concepts.Execution.CircuitCompile.InstrumentCircuitTransport
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.VariableKrausLower
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.Execution.CircuitCompile
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-!
# Promise-only expected lower bound for finite abstract CP feedback

The same original native program, original reports and seed-dependent density
inputs are transported by the proved compiler. G139 supplies the lower bound;
its constants and promised-only resource conditions are unchanged. The register
is fixed and finite; neither effective CP extraction nor unbounded stopping is
claimed.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix
open scoped Classical ComplexOrder

/-- Existing finite abstract CP instruments require no caller Kraus certificate. -/
theorem instrument_circuit_expected_combined_lower {d r : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (P : Fin r → InstrumentCircuit (d*k))
    (hP : ∀ j, instrumentCircuitWellFormed (P j))
    (rho : Fin r → Operator (d*k)) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin r → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ ∑ j, p.prob j * instrumentCircuitEventMass (amplitudeOracleLift k U)
        (P j) (rho j) (fun _ rec => decide
          (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (Q : ℝ)
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (∑ j, p.prob j * instrumentCircuitExpectedQueries
        (amplitudeOracleLift k U) (P j) (rho j)) ≤ Q) :
    max ((1-beta)/(12*epsilon))
      ((poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2)) ≤ Q := by
  apply variable_kraus_expected_combined_lower Pi hPi h0 h1
    alpha beta epsilon ha hab hb he hew v hv k p (fun j => compileInstrumentCircuit (P j))
    (fun j => compileInstrumentCircuit_wellFormed (P j) (hP j)) rho hrho
    (fun j rec => decode j (restoreInstrumentRecord (P j) rec)) ?_ Q ?_
  · intro U hU hlo hhi
    have hevent (j : Fin r) : variableKrausEventMass (amplitudeOracleLift k U)
        (compileInstrumentCircuit (P j)) (rho j) (fun _ rec => decide
          (|decode j (restoreInstrumentRecord (P j) rec)-poissonBlockAmplitude Pi v U| ≤ epsilon)) =
        instrumentCircuitEventMass (amplitudeOracleLift k U) (P j) (rho j)
          (fun _ rec => decide (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)) :=
      instrumentCircuit_compile_event _ (P j) (rho j)
        (fun _ rec => decide (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon))
    simp_rw [hevent]
    exact hsuccess U hU hlo hhi
  · intro U hU hlo hhi
    simpa only [instrumentCircuit_compile_expected] using hQ U hU hlo hhi

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
