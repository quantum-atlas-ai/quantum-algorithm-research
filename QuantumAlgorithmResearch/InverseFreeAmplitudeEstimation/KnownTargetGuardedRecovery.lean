import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetGuardExecution
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageRecovery
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # Total guarded acquisition using the canonical spectral recovery

This ports the preserved calibration-guard instrument to the previously formalized
mixed program. The spectral root and its sharper three-kappa guarantee are
retained; no second sampling experiment or conditional normalization is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

noncomputable def knownGuardedPhaseRootData (delta tau : ℝ) {n : ℕ}
    (out : KnownGuardedJointRecord delta tau n) : Option ((Fin 3 → ℝ) × Operator 2 × ℝ) :=
  out.map (fun omega => ((fun j => fiveConfidentEstimate delta tau (omega.1 j)),
    knownLeakageRoot delta omega.2, knownLeakageReport omega.2 4))

/-- Every event on a valid guard has the same mass as the canonical physical experiment. -/
theorem known_guarded_joint_event_mass (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (hg : knownCalibrationValid Pi U0 v) (E : KnownPhaseLeakageRecord delta tau n → Prop) :
    (∑ out ∈ Finset.univ.filter (fun out : KnownGuardedJointRecord delta tau n =>
      match out with | none => False | some omega => E omega),
      knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n out) =
      ∑ omega ∈ Finset.univ.filter E, knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau n omega := by
  simp only [Finset.sum_filter, Fintype.sum_option, if_false, zero_add]
  simp_rw [known_guarded_joint_mass_some, if_pos hg]

/-- Same-record phase/root/fifth success, with an unconditional finite query cap. -/
theorem promised_guarded_phase_root_success_and_queries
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
        1800000*(1/tau+delta^2/tau^2)+5+800*delta^2/kappa^2) := by
  dsimp only
  have hg : knownCalibrationValid Pi U0 v :=
    known_target_original_guard Pi U U0 v hPi hv alpha beta delta ha hb hl hu hi hc
  have hd0 : 0 ≤ delta := by obtain ⟨z, _, hz⟩ := hc; exact (norm_nonneg _).trans hz
  have h := known_phase_root_success_and_queries Pi U U0 v hPi hU hU0 hv alpha beta ha hb hl hu
    p m zero hpm delta tau kappa hd ht0 ht1 hk hi hc
  constructor
  · have hm := known_guarded_joint_event_mass Pi U U0 v p m zero hpm delta tau
      (rareLeakageSamples delta kappa) hg (fun omega =>
        (∀ j, |fiveConfidentEstimate delta tau (omega.1 j) -
          (polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau) ∧
        ‖knownLeakageRoot delta omega.2-knownReferenceRoot Pi U U0 v delta‖ ≤ 3*kappa ∧
        |knownLeakageReport omega.2 4-knownLeakageProbability Pi U U0 v zero 4| ≤ kappa)
    apply h.1.trans_eq
    convert hm.symm using 1
    · congr 3
    · apply Finset.sum_congr
      · ext out
        cases out <;> simp [knownGuardedPhaseRootData]
      · intro out _
        rfl
  · intro r
    exact known_guarded_joint_query_bound Pi U0 v p m zero delta tau kappa hd0
      (by linarith) ht0 ht1 r

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
