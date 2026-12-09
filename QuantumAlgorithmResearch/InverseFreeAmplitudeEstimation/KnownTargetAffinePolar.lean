import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetCompatibility
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetGuardedObservations

/-! # Affine polar readout for guarded inverse-free observations

The same measured record supplies the phases, Gram estimate, and fifth
frequency. The affine repair and the positive root are classical postprocessing
of that record, also defined for reports outside the accuracy event.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open scoped Classical BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Affine Gram and its positive complement root, computed from the same bits. -/
noncomputable def knownLeakageAffineRoot {n : ℕ} (delta kappa : ℝ)
    (omega : Fin 5 → Fin n → Bool) : Operator 2 :=
  positiveComplementSqrt (knownLeakageAffineRepair delta kappa omega)

/-- At zero calibrated radius, even an arbitrary bit record repairs to zero. -/
theorem known_leakage_affine_repair_zero {n : ℕ} (kappa : ℝ)
    (omega : Fin 5 → Fin n → Bool) : knownLeakageAffineRepair 0 kappa omega = 0 := by
  simpa only [knownLeakageAffineRepair, zero_pow (by decide : 2 ≠ 0)] using
    positive_interval_repair_zero (knownLeakageGram omega) (4*kappa)

/-- The repaired Gram and root have their spectral bounds on every report. -/
theorem known_leakage_affine_root_bounds {n : ℕ} (delta kappa : ℝ)
    (hd : delta^2 < 1) (hk : 0 < kappa) (omega : Fin 5 → Fin n → Bool) :
    let root := knownLeakageAffineRoot delta kappa omega
    root.PosSemidef ∧ root*root=1-knownLeakageAffineRepair delta kappa omega ∧
    (root-Real.sqrt (1-delta^2) • (1 : Operator 2)).PosSemidef ∧
    (1-root).PosSemidef ∧ ‖root-1‖ ≤ delta^2 := by
  have h := known_leakage_affine_repair_mem omega delta kappa hk
  exact positive_complement_sqrt_bounds _ (delta^2) (sq_nonneg delta) hd h.1 h.2

/-- The accuracy event for the raw Gram controls the affine Gram and root. -/
theorem known_leakage_affine_polar_error {n : ℕ} (delta kappa : ℝ)
    (hd : delta^2 ≤ 3/4) (hk : 0 < kappa) (omega : Fin 5 → Fin n → Bool)
    (G : Operator 2) (hG : G.PosSemidef) (hcap : (delta^2 • (1 : Operator 2)-G).PosSemidef)
    (hraw : ‖knownLeakageGram omega-G‖ ≤ 4*kappa) :
    ‖knownLeakageAffineRepair delta kappa omega-G‖ ≤ 8*kappa ∧
    ‖knownLeakageAffineRoot delta kappa omega-positiveComplementSqrt G‖ ≤ 8*kappa := by
  have hR := known_leakage_affine_repair_mem omega delta kappa hk
  have hherm : (knownLeakageGram omega).IsHermitian :=
    polar_leakage_reconstruct_hermitian _
  have herr := (positive_interval_repair_error (knownLeakageGram omega) G
    (delta^2) (4*kappa) (sq_nonneg delta) (by positivity) hherm hG hcap hraw).2
  have he : ‖knownLeakageAffineRepair delta kappa omega-G‖ ≤ 8*kappa :=
    herr.trans (by linarith)
  exact ⟨he, (positive_complement_sqrt_stability_small
    (knownLeakageAffineRepair delta kappa omega) G (delta^2) (sq_nonneg delta)
      hd hR.1 hR.2 hG hcap).trans he⟩

/-- The guard's halt record is retained. Successful records use no extra queries. -/
noncomputable def knownGuardedAffinePolarData (delta tau kappa : ℝ) {n : ℕ}
    (out : KnownGuardedJointRecord delta tau n) :
    Option ((Fin 3 → ℝ) × Operator 2 × Operator 2 × ℝ) :=
  out.map fun omega =>
    ((fun j => fiveConfidentEstimate delta tau (omega.1 j)),
      knownLeakageAffineRepair delta kappa omega.2,
      knownLeakageAffineRoot delta kappa omega.2, knownLeakageReport omega.2 4)

/-- All non-halt reports give a valid positive factor and bounded Gram. -/
theorem known_guarded_affine_polar_data_valid (delta tau kappa : ℝ) {n : ℕ}
    (hd : delta^2 < 1) (hk : 0 < kappa) (out : KnownGuardedJointRecord delta tau n) :
    match knownGuardedAffinePolarData delta tau kappa out with
    | none => True
    | some (_, gram, root, _) =>
      gram.PosSemidef ∧ (delta^2 • (1 : Operator 2)-gram).PosSemidef ∧
      root.PosSemidef ∧ root*root=1-gram ∧
      (root-Real.sqrt (1-delta^2) • (1 : Operator 2)).PosSemidef ∧
      (1-root).PosSemidef ∧ ‖root-1‖ ≤ delta^2 := by
  cases out with
  | none => trivial
  | some omega =>
    have hG := known_leakage_affine_repair_mem omega.2 delta kappa hk
    have hS := known_leakage_affine_root_bounds delta kappa hd hk omega.2
    exact ⟨hG.1, hG.2, hS⟩

/-- The original promised input yields affine polar data on the guarded event
through radius 1/32, with the same mass and all-path query cap as the raw data. -/
theorem promised_guarded_affine_polar_observations {d : ℕ}
    (Pi U U0 : Operator d) (v : QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau kappa : ℝ)
    (hd : delta ≤ 1/32) (hi : delta ≤ min alpha (1-beta)/2)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) (hk : 0 < kappa)
    (hc : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U-z•U0‖ ≤ delta) :
    let n := rareLeakageSamples delta kappa
    let G := knownTargetLeakageGram Pi U U0 v
    (239/256 ≤ ∑ out ∈ Finset.univ.filter (fun out : KnownGuardedJointRecord delta tau n =>
      match knownGuardedAffinePolarData delta tau kappa out with
      | none => False
      | some (phases, gram, root, fifth) =>
        (∀ j, |phases j-(polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau) ∧
        ‖gram-G‖ ≤ 8*kappa ∧ ‖root-positiveComplementSqrt G‖ ≤ 8*kappa ∧
        |fifth-knownLeakageProbability Pi U U0 v zero 4| ≤ kappa),
      knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n out) ∧
    (∀ r : KnownPhaseLeakageCoins delta tau,
      (freshDataQueries (knownGuardedJointProgram Pi U0 v p m zero delta tau n r) : ℝ) ≤
        1800000*(1/tau+delta^2/tau^2)+5+800*delta^2/kappa^2) := by
  dsimp only
  have hg := known_target_original_guard Pi U U0 v hPi hv alpha beta delta ha hb hl hu hi hc
  have hG := known_target_gram_interval Pi U U0 v hPi hU0 hv hg.1 hg.2 delta hc
  have hd0 : 0 ≤ delta := by obtain ⟨z, _, hz⟩ := hc; exact (norm_nonneg _).trans hz
  have hdsq : delta^2 ≤ 3/4 := by nlinarith
  have h := promised_guarded_joint_observations Pi U U0 v hPi hU hU0 hv
    alpha beta ha hb hl hu p m zero hpm delta tau kappa hd hi ht0 ht1 hk hc
  refine ⟨h.1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_), h.2⟩
  · intro out hout
    have ho := (Finset.mem_filter.mp hout).2
    cases out with
    | none => simp [knownGuardedJointData] at ho
    | some omega =>
      change (∀ j, |fiveConfidentEstimate delta tau (omega.1 j)-
        (polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau) ∧
        ‖knownLeakageGram omega.2-knownTargetLeakageGram Pi U U0 v‖ ≤ 4*kappa ∧
        |knownLeakageReport omega.2 4-knownLeakageProbability Pi U U0 v zero 4| ≤ kappa at ho
      have he := known_leakage_affine_polar_error delta kappa hdsq hk omega.2
        (knownTargetLeakageGram Pi U U0 v) hG.1 hG.2 ho.2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho.1, he.1, he.2, ho.2.2⟩
  · intro out _ _
    exact known_guarded_joint_mass_nonneg Pi U U0 v p m zero hpm delta tau _ out

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
