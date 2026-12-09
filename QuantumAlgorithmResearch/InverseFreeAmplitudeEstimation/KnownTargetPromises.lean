import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetIdentity
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.ProjectiveCalibration
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # The original interior promise supplies the known construction guard

Calibration transports the original amplitude interval to the known reference.
No baseline amplitude, frame, complete basis, or visibility certificate is added
to the original-data phase consumer. The calibration itself is still paid elsewhere.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

/-- Original promises and projective error derive the known nondegenerate guard. -/
theorem known_target_original_guard (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta delta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (hd : delta ≤ min alpha (1-beta)/2)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    0 < localBaseAmplitude Pi U0 v ∧ localBaseAmplitude Pi U0 v < 1 := by
  obtain ⟨z, hz, hclose⟩ := hc
  have he := abs_le.mp ((local_amplitude_projective_lipschitz d Pi U U0 v hPi hv z hz).trans hclose)
  have hminA := min_le_left alpha (1-beta)
  have hminB := min_le_right alpha (1-beta)
  constructor <;> linarith

/-- One complete actually executed phase estimate, now from the original amplitude promise.
The same observable data choose all known gates; the unknown U enters only the oracle law. -/
theorem promised_target_axis_success_and_queries
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (j : Fin 3) (delta tau : ℝ)
    (hd : delta ≤ 1/32) (hinterior : delta ≤ min alpha (1-beta)/2)
    (hc : ∃ zeta : ℂ, ‖zeta‖=1 ∧ ‖U-zeta•U0‖ ≤ delta)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) :
    let B := knownTargetAxisBasis Pi U0 v p m j
    let z := polarAxisProduct (knownResidualCompression Pi U U0 v) j
    (253/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : FiveRepeatedRecord 3 delta tau => |fiveConfidentEstimate delta tau omega-z.arg| ≤ tau),
      fiveRepeatedMass B U U0 p m zero hpm 3 delta tau omega) ∧
    (∀ r : FiveFreshCoins (fiveRepeatedPower 3 delta tau),
      (freshDataQueries (fiveRepeatedProgram B U0 p m zero 3 delta tau r) : ℝ) ≤
        600000*(1/tau+delta^2/tau^2)) := by
  obtain ⟨h0,h1⟩ := known_target_original_guard Pi U U0 v hPi hv alpha beta delta ha hb hl hu hinterior hc
  exact known_target_axis_success_and_queries Pi U U0 v hPi hU hU0 hv h0 h1
    p m zero hpm j delta tau hd hc ht0 ht1

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
