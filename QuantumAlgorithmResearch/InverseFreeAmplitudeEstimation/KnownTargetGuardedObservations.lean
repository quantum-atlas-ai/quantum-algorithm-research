import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetGuardedRecovery
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # The wider guarded raw-Gram endpoint

The phase and raw-Gram stage retains delta <= 1/32; only the subsequent
canonical spectral-root inverse needs the smaller radius. Both endpoints
use the same physical guarded program, not duplicate sampling.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

noncomputable def knownGuardedJointData (delta tau : ℝ) {n : ℕ}
    (out : KnownGuardedJointRecord delta tau n) : Option ((Fin 3 → ℝ) × Operator 2 × ℝ) :=
  out.map (fun omega => ((fun j => fiveConfidentEstimate delta tau (omega.1 j)),
    knownLeakageGram omega.2, knownLeakageReport omega.2 4))

/-- The preserved wider-domain raw data guarantee uses the canonical physical record. -/
theorem promised_guarded_joint_observations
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
    let F := knownLeakageMap Pi U U0 v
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
        1800000*(1/tau+delta^2/tau^2)+5+800*delta^2/kappa^2) := by
  dsimp only
  let n := rareLeakageSamples delta kappa
  let F := knownLeakageMap Pi U U0 v
  let E : KnownPhaseLeakageRecord delta tau n → Prop := fun omega =>
    (∀ j, |fiveConfidentEstimate delta tau (omega.1 j)-
      (polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau) ∧
    ‖knownLeakageGram omega.2-F.conjTranspose*F‖ ≤ 4*kappa ∧
    |knownLeakageReport omega.2 4-knownLeakageProbability Pi U U0 v zero 4| ≤ kappa
  have hg : knownCalibrationValid Pi U0 v :=
    known_target_original_guard Pi U U0 v hPi hv alpha beta delta ha hb hl hu hi hc
  have hd0 : 0 ≤ delta := by obtain ⟨z, _, hz⟩ := hc; exact (norm_nonneg _).trans hz
  have h := known_phase_gram_success_and_queries Pi U U0 v hPi hU hU0 hv
    alpha beta ha hb hl hu p m zero hpm delta tau kappa hd ht0 ht1 hk hi hc
  have hraw : 239/256 ≤ ∑ omega ∈ Finset.univ.filter E,
      knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau n omega := by
    apply h.1.trans
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro omega ho
      obtain ⟨hp, _hf, hop, h5⟩ := (Finset.mem_filter.mp ho).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hop, h5⟩
    · intro omega _ _
      exact known_phase_leakage_mass_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · have hm := known_guarded_joint_event_mass Pi U U0 v p m zero hpm delta tau n hg E
    apply hraw.trans_eq
    convert hm.symm using 1
    · congr 3
    · apply Finset.sum_congr
      · ext out
        cases out <;> simp [knownGuardedJointData, E, F]
      · intro out _
        rfl
  · intro r
    exact known_guarded_joint_query_bound Pi U0 v p m zero delta tau kappa hd0 hd ht0 ht1 r

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
