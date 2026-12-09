import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetGuardedObservations
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
namespace Qatlib.Tests.GuardedRawCompatibilityRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

-- Expected wider-domain type from the independently preserved pre-integration endpoint.
-- Only the record and probability names are adapted to the canonical physical program.
example
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau kappa : ℝ)
    (hd : delta ≤ 1/32) (hi : delta ≤ min alpha (1-beta)/2)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) (hk : 0 < kappa)
    (hc : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U-z•U0‖ ≤ delta) :
    let n := rareLeakageSamples delta kappa
    let F := knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v
    (239/256 ≤ ∑ out ∈ Finset.univ.filter (fun out : KnownGuardedJointRecord delta tau n =>
      match knownGuardedJointData delta tau out with
      | none => False
      | some (phases, gram, fifth) =>
        (∀ j, |phases j-(polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau) ∧
        ‖gram-F.conjTranspose*F‖ ≤ 4*kappa ∧
        |fifth-knownLeakageProbability Pi U U0 v zero 4| ≤ kappa),
      knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n out) ∧
    (∀ r : KnownPhaseLeakageCoins delta tau,
      (freshDataQueries (knownGuardedJointProgram Pi U0 v p m zero delta tau n r) : ℝ) ≤
        1800000*(1/tau+delta^2/tau^2)+5+800*delta^2/kappa^2) :=
  promised_guarded_joint_observations Pi U U0 v hPi hU hU0 hv alpha beta ha hb hl hu
    p m zero hpm delta tau kappa hd hi ht0 ht1 hk hc

example (delta tau : ℝ) (N : ℕ) :
    knownGuardedJointData delta tau (none : KnownGuardedJointRecord delta tau N) = none := rfl

example (delta tau : ℝ) (N : ℕ) (omega : KnownPhaseLeakageRecord delta tau N) :
    knownGuardedJointData delta tau (some omega) =
      some ((fun j => fiveConfidentEstimate delta tau (omega.1 j)),
        knownLeakageGram omega.2, knownLeakageReport omega.2 4) := rfl

#print axioms promised_guarded_joint_observations
end Qatlib.Tests.GuardedRawCompatibilityRegression
