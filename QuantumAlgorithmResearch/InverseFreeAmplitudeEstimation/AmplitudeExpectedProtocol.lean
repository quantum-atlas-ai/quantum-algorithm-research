import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeLowerProtocol
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeExpectedLower
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! # Expected-query lower bound on the original interior amplitude

The hard oracles are produced from the original projector and known anchor.
Each pays in expectation under its own actual execution; there is no syntactic
cap input, truncation, or conditional-on-success cost. Execution remains finite.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- Two actual promised oracles each require inverse-precision expected cost. -/
theorem interior_amplitude_expected_witnesses
    (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta-alpha)/8)
    (k : ℕ) (p : FinDist J) (P : J → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j))
    (rho : Operator (d*k)) (hrho : rho.PosSemidef) (htrace : (trace rho).re=1)
    (decode : J → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j record => |decode j record-localBaseAmplitude Pi U v| ≤ epsilon)) :
    ∃ (U V : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
      (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ),
      alpha ≤ localBaseAmplitude Pi U v ∧ localBaseAmplitude Pi U v ≤ beta ∧
      alpha ≤ localBaseAmplitude Pi V v ∧ localBaseAmplitude Pi V v ≤ beta ∧
      localBaseAmplitude Pi V v-localBaseAmplitude Pi U v=4*epsilon ∧
      (1-beta)/(12*epsilon) ≤ amplitudeSeedExpectedQueries p P hP
        (amplitudeOracleLift k U) (amplitude_oracle_lift_unitary k U hU) rho ∧
      (1-beta)/(12*epsilon) ≤ amplitudeSeedExpectedQueries p P hP
        (amplitudeOracleLift k V) (amplitude_oracle_lift_unitary k V hV) rho := by
  obtain ⟨U,V,hU,hV,hlU,huU,hlV,huV,hgap,hdist⟩ :=
    amplitude_original_hard_pair Pi v zero hPi h0 h1 hv alpha beta epsilon ha hab hb he0 he
  have hsep : 2*epsilon < localBaseAmplitude Pi V v-localBaseAmplitude Pi U v := by
    rw [hgap]; linarith
  have hh := amplitude_seed_two_point_expected_lower p P hP
    (amplitudeOracleLift k U) (amplitudeOracleLift k V)
    (amplitude_oracle_lift_unitary k U hU) (amplitude_oracle_lift_unitary k V hV)
    rho hrho htrace decode (localBaseAmplitude Pi U v) (localBaseAmplitude Pi V v)
    epsilon hsep (hsuccess U hU hlU huU) (hsuccess V hV hlV huV)
  have hd : ‖amplitudeOracleLift k U-amplitudeOracleLift k V‖ ≤ 4*epsilon/(1-beta) :=
    (amplitude_oracle_lift_distance k U V).trans hdist
  have cost_lower (q : ℝ) (hq : 0 ≤ q)
      (h : (1/3:ℝ) ≤ ‖amplitudeOracleLift k U-amplitudeOracleLift k V‖*q) :
      (1-beta)/(12*epsilon) ≤ q := by
    have hbound := h.trans (mul_le_mul_of_nonneg_right hd hq)
    have hmult : (1/3:ℝ) ≤ q*(4*epsilon)/(1-beta) := by
      calc
        _ ≤ (4*epsilon/(1-beta))*q := hbound
        _ = _ := by ring
    have hc := (le_div_iff₀ (by linarith : 0 < 1-beta)).mp hmult
    apply (div_le_iff₀ (by positivity : 0 < 12*epsilon)).mpr
    nlinarith
  exact ⟨U,V,hU,hV,hlU,huU,hlV,huV,hgap,
    cost_lower _ (amplitude_seed_expected_nonneg p P hP _
      (amplitude_oracle_lift_unitary k U hU) rho hrho) hh.1,
    cost_lower _ (amplitude_seed_expected_nonneg p P hP _
      (amplitude_oracle_lift_unitary k V hV) rho hrho) hh.2⟩

/-- A uniform actual expected-cost upper bound must pay inverse precision. -/
theorem interior_amplitude_expected_lower
    (Pi : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he0 : 0 < epsilon) (he : epsilon ≤ (beta-alpha)/8)
    (k : ℕ) (p : FinDist J) (P : J → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j))
    (rho : Operator (d*k)) (hrho : rho.PosSemidef) (htrace : (trace rho).re=1)
    (decode : J → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j record => |decode j record-localBaseAmplitude Pi U v| ≤ epsilon))
    (Q : ℝ)
    (hQ : ∀ (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ),
      alpha ≤ localBaseAmplitude Pi U v → localBaseAmplitude Pi U v ≤ beta →
      amplitudeSeedExpectedQueries p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho ≤ Q) :
    (1-beta)/(12*epsilon) ≤ Q := by
  obtain ⟨U,V,hU,hV,hlU,huU,hlV,huV,hgap,hcostU,hcostV⟩ :=
    interior_amplitude_expected_witnesses Pi v zero hPi h0 h1 hv alpha beta epsilon
      ha hab hb he0 he k p P hP rho hrho htrace decode hsuccess
  exact hcostU.trans (hQ U hU hlU huU)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
