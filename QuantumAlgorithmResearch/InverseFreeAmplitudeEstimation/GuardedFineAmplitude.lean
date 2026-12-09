import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownFineAmplitudeProtocol
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetGuardedRecovery
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # Total original-amplitude refinement on every known calibration label

The existing complete Option/Kraus execution is unchanged. An actual halt
reports zero; acquired records use the canonical finite decoder. Success is
conditional on good calibration, while physicality and cost are not.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

noncomputable def knownGuardedFineAmplitudeReport {N : ℕ}
    (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (delta tau h : ℝ)
    (out : KnownGuardedJointRecord delta tau N) : ℝ :=
  match out with
  | none => 0
  | some omega => knownFineAmplitudeReport Pi U0 v delta tau h omega

/-- Every record has a bounded report without any physical or accuracy premise. -/
theorem known_guarded_fine_amplitude_report_total {N : ℕ}
    (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (delta tau h : ℝ)
    (out : KnownGuardedJointRecord delta tau N) :
    0 ≤ knownGuardedFineAmplitudeReport Pi U0 v delta tau h out ∧
    knownGuardedFineAmplitudeReport Pi U0 v delta tau h out ≤ 1 := by
  cases out with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some omega => exact known_fine_amplitude_report_total Pi U0 v delta tau h omega

/-- Pure worst-case cost, including arbitrary bad known calibration labels. -/
theorem known_guarded_fine_query_bound
    (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (p m zero : Fin d)
    (alpha epsilon delta : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (he : 0 < epsilon) (he1 : epsilon < 1/4)
    (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64)
    (r : KnownPhaseLeakageCoins delta (alpha*epsilon/96)) :
    (freshDataQueries (knownGuardedJointProgram Pi U0 v p m zero delta (alpha*epsilon/96)
      (rareLeakageSamples delta (alpha*epsilon/960)) r) : ℝ) ≤
      18000000000*(1/(alpha*epsilon)+delta^2/(alpha^2*epsilon^2))+5 := by
  have ht0 : 0 < alpha*epsilon/96 := by positivity
  have ht1 : alpha*epsilon/96 < 1/4 := by
    have hp : alpha*epsilon ≤ epsilon := by nlinarith
    linarith
  exact (known_guarded_joint_query_bound Pi U0 v p m zero delta
    (alpha*epsilon/96) (alpha*epsilon/960) hd0 (by linarith) ht0 ht1 r).trans
      (known_fine_query_precision_cap alpha epsilon delta ha he)

/-- Original Hilbert amplitude accuracy for the same total physical program.
No independent learner or postselected good record is an input to the report. -/
theorem known_guarded_fine_amplitude_success_and_queries
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (delta epsilon : ℝ)
    (hd : delta ≤ 1/64) (he0 : 0 < epsilon) (he1 : epsilon < (beta-alpha)/4)
    (hinterior : delta ≤ min alpha (1-beta)/2)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    let tau := alpha*epsilon/96
    let kappa := alpha*epsilon/960
    let h := alpha*epsilon/60
    let N := rareLeakageSamples delta kappa
    (239/256 ≤ ∑ out ∈ Finset.univ.filter
      (fun out : KnownGuardedJointRecord delta tau N =>
        |knownGuardedFineAmplitudeReport Pi U0 v delta tau h out-localBaseAmplitude Pi U v| ≤ epsilon),
      knownGuardedJointMass Pi U U0 v p m zero hpm delta tau N out) ∧
    (∀ r : KnownPhaseLeakageCoins delta tau,
      (freshDataQueries (knownGuardedJointProgram Pi U0 v p m zero delta tau N r) : ℝ) ≤
        18000000000*(1/(alpha*epsilon)+delta^2/(alpha^2*epsilon^2))+5) := by
  dsimp only
  let tau := alpha*epsilon/96
  let kappa := alpha*epsilon/960
  let h := alpha*epsilon/60
  let N := rareLeakageSamples delta kappa
  let E : KnownPhaseLeakageRecord delta tau N → Prop := fun omega =>
    |knownFineAmplitudeReport Pi U0 v delta tau h omega-localBaseAmplitude Pi U v| ≤ epsilon
  have hg : knownCalibrationValid Pi U0 v :=
    known_target_original_guard Pi U U0 v hPi hv alpha beta delta ha hb hl hu hinterior hc
  have hs := (known_fine_amplitude_success_and_queries Pi U U0 v hPi hU hU0 hv
    alpha beta ha hb hl hu p m zero hpm delta epsilon hd he0 he1 hinterior hc).1
  have hm := known_guarded_joint_event_mass Pi U U0 v p m zero hpm delta tau N hg E
  constructor
  · have hgood : 239/256 ≤ ∑ out ∈ Finset.univ.filter
        (fun out : KnownGuardedJointRecord delta tau N =>
          match out with | none => False | some omega => E omega),
        knownGuardedJointMass Pi U U0 v p m zero hpm delta tau N out := by
      apply le_trans hs
      apply le_of_eq
      convert hm.symm using 1
    apply hgood.trans
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro out ho
      have hevent := (Finset.mem_filter.mp ho).2
      cases out with
      | none => exact False.elim hevent
      | some omega => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hevent⟩
    · intro out _ _
      exact known_guarded_joint_mass_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  · intro r
    have ha1 : alpha < 1 := (hl.trans hu).trans_lt hb
    have heps : epsilon < 1/4 := by linarith
    have hd0 : 0 ≤ delta := by obtain ⟨z, _, hz⟩ := hc; exact (norm_nonneg _).trans hz
    exact known_guarded_fine_query_bound Pi U0 v p m zero alpha epsilon delta ha ha1.le
      he0 heps hd0 hd r

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
