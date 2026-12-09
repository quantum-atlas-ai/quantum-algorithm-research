import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetGuardedRecovery
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LeakageRepairBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
namespace Qatlib.Tests.GuardedPhaseRootRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder
variable {d : ℕ}

-- Full original-input endpoint, independent of the proof body's local assumptions.
example
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau kappa : ℝ)
    (hd : delta ≤ 1/64) (hi : delta ≤ min alpha (1-beta)/2)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) (hk : 0 < kappa)
    (hc : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U-z•U0‖ ≤ delta) :
    let n := rareLeakageSamples delta kappa
    (239/256 ≤ ∑ out ∈ Finset.univ.filter (fun out : KnownGuardedJointRecord delta tau n =>
      match knownGuardedPhaseRootData delta tau out with
      | none => False
      | some (phases, root, fifth) =>
        (∀ j, |phases j-(polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau) ∧
        ‖root-knownReferenceRoot Pi U U0 v delta‖ ≤ 3*kappa ∧
        |fifth-knownLeakageProbability Pi U U0 v zero 4| ≤ kappa),
      knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n out) ∧
    (∀ r : KnownPhaseLeakageCoins delta tau,
      (freshDataQueries (knownGuardedJointProgram Pi U0 v p m zero delta tau n r) : ℝ) ≤
        1800000*(1/tau+delta^2/tau^2)+5+800*delta^2/kappa^2) :=
  promised_guarded_phase_root_success_and_queries Pi U U0 v hPi hU hU0 hv
    alpha beta ha hb hl hu p m zero hpm delta tau kappa hd hi ht0 ht1 hk hc

example (T : Operator 2) (hT : T.IsHermitian) (delta : ℝ)
    (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) :
    leakageRoot delta T hT = positiveComplementSqrt (leakageRepair delta T hT) :=
  leakage_root_eq_positive_complement T hT delta hd0 hd

example (delta tau : ℝ) (n : ℕ) :
    knownGuardedPhaseRootData delta tau (none : KnownGuardedJointRecord delta tau n) = none := rfl

example (delta tau : ℝ) (n : ℕ) (omega : KnownPhaseLeakageRecord delta tau n) :
    knownGuardedPhaseRootData delta tau (some omega) =
      some ((fun j => fiveConfidentEstimate delta tau (omega.1 j)),
        knownLeakageRoot delta omega.2, knownLeakageReport omega.2 4) := rfl

-- Independent complete types for every root bridge, including the original true map.
example {N : ℕ} (omega : Fin 5 → Fin N → Bool) (delta : ℝ)
    (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) :
    knownLeakageRoot delta omega = positiveComplementSqrt (knownLeakageRepair delta omega) :=
  known_leakage_root_eq_positive_complement omega delta hd0 hd

example {N : ℕ} (omega : Fin 5 → Fin N → Bool) (delta kappa : ℝ) (hk : 0 < kappa) :
    (knownLeakageAffineRepair delta kappa omega).PosSemidef ∧
    (delta^2 • (1 : Operator 2)-knownLeakageAffineRepair delta kappa omega).PosSemidef :=
  known_leakage_affine_repair_mem omega delta kappa hk

example (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (delta : ℝ) (hd : delta ≤ 1/64)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    knownReferenceRoot Pi U U0 v delta = positiveComplementSqrt
      ((knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v).conjTranspose *
       (knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v)) :=
  known_reference_root_eq_positive_complement Pi U U0 v hPi hU0 hv ha ha1 delta hd hc

example (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (p m zero : Fin d) (hpm : p ≠ m)
    (delta tau : ℝ) (n : ℕ) (hg : knownCalibrationValid Pi U0 v)
    (E : KnownPhaseLeakageRecord delta tau n → Prop) :
    (∑ out ∈ Finset.univ.filter (fun out : KnownGuardedJointRecord delta tau n =>
      match out with | none => False | some omega => E omega),
      knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n out) =
      ∑ omega ∈ Finset.univ.filter E, knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau n omega :=
  known_guarded_joint_event_mass Pi U U0 v p m zero hpm delta tau n hg E

#print axioms promised_guarded_phase_root_success_and_queries
#print axioms leakage_root_eq_positive_complement
#print axioms known_reference_root_eq_positive_complement
end Qatlib.Tests.GuardedPhaseRootRegression
