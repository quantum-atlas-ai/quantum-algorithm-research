import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageGram
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LeakageSpectralRepair
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageSpectrum
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.HhlAlgorithms.Postselection

/-! # Same-record leakage recovery from original calibration

The repair and root read only the observed finite record and known radius.
The reference root contains the unknown oracle only as an analysis object.
All raw records have positive, invertible roots; accuracy uses the original
calibration and the actual measured probabilities, without new samples.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator

noncomputable def knownLeakageMap {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    Matrix (Fin d) (Fin 2) ℂ :=
  knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v

noncomputable def knownLeakageRepair {N : ℕ} (delta : ℝ) (omega : Fin 5 → Fin N → Bool) :
    Operator 2 := leakageRepair delta (knownLeakageGram omega)
      (polar_leakage_reconstruct_hermitian _)

noncomputable def knownLeakageRoot {N : ℕ} (delta : ℝ) (omega : Fin 5 → Fin N → Bool) :
    Operator 2 := leakageRoot delta (knownLeakageGram omega)
      (polar_leakage_reconstruct_hermitian _)

noncomputable def knownReferenceRoot {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (delta : ℝ) : Operator 2 :=
  leakageRoot delta ((knownLeakageMap Pi U U0 v).conjTranspose * knownLeakageMap Pi U U0 v)
    (Matrix.isHermitian_conjTranspose_mul_self _)

/-- Total guarantees for every observed record, including inaccurate and empty records. -/
theorem known_leakage_root_total {N : ℕ} (omega : Fin 5 → Fin N → Bool)
    (delta : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) :
    (knownLeakageRepair delta omega).PosSemidef ∧
    (((delta^2 : ℝ) : ℂ) • (1 : Operator 2)-knownLeakageRepair delta omega).PosSemidef ∧
    (knownLeakageRoot delta omega).PosSemidef ∧
    knownLeakageRoot delta omega * knownLeakageRoot delta omega = 1-knownLeakageRepair delta omega ∧
    IsUnit (knownLeakageRoot delta omega) ∧
    ‖knownLeakageRoot delta omega-1‖ ≤ delta^2 :=
  ⟨leakageRepair_posSemidef _ _ _,leakageRepair_upper_posSemidef _ _ _,
    leakageRoot_posSemidef _ _ _,leakageRoot_mul_self _ _ _ hd0 hd,
    leakageRoot_isUnit _ _ _ hd0 hd,leakageRoot_near_one _ _ _ hd0 hd⟩

private theorem leakage_root_error_constant (delta kappa : ℝ)
    (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) (hk : 0 ≤ kappa) :
    (1/(2*Real.sqrt (1-delta^2)))*(3*Real.sqrt 2*kappa) ≤ 3*kappa := by
  have hsmall : delta^2 ≤ 1/2 := by nlinarith
  have hs : 0 < Real.sqrt (1-delta^2) := Real.sqrt_pos.mpr (by linarith)
  have hbound : Real.sqrt 2 ≤ 2*Real.sqrt (1-delta^2) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),
      Real.sq_sqrt (show 0 ≤ 1-delta^2 by linarith),Real.sqrt_nonneg 2]
  calc
    _ = (3*Real.sqrt 2*kappa)/(2*Real.sqrt (1-delta^2)) := by ring
    _ ≤ 3*kappa := (div_le_iff₀ (by positivity)).mpr (by nlinarith)

/-- Four accurate measured reports recover the true Gram and its root stably. -/
theorem known_leakage_root_accuracy {d N : ℕ}
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1)
    (omega : Fin 5 → Fin N → Bool) (delta kappa : ℝ)
    (hd : delta ≤ 1/64) (hk : 0 ≤ kappa)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta)
    (hreport : ∀ k : Fin 4,
      |knownLeakageReport omega k.castSucc-
        knownLeakageProbability Pi U U0 v zero k.castSucc| ≤ kappa) :
    spectralFrobenius (knownLeakageRepair delta omega-
      (knownLeakageMap Pi U U0 v).conjTranspose * knownLeakageMap Pi U U0 v) ≤ 3*Real.sqrt 2*kappa ∧
    ‖knownLeakageRoot delta omega-knownReferenceRoot Pi U U0 v delta‖ ≤ 3*kappa := by
  have hspec := known_leakage_spectrum_bounds Pi U U0 v hPi hU0 hv ha ha1 delta hc
  have hd0 : 0 ≤ delta := (norm_nonneg _).trans hspec.1
  have hg := known_leakage_gram_accuracy Pi U U0 v zero omega kappa hk hreport
  have hclip := leakageRepair_frobenius_stability _ _
    (Matrix.isHermitian_conjTranspose_mul_self (knownLeakageMap Pi U U0 v)) hg.1 delta
    (fun i => (hspec.2.2.2 i).1) (fun i => (hspec.2.2.2 i).2)
  have hroot := leakageRoot_operator_stability _ _
    (Matrix.isHermitian_conjTranspose_mul_self (knownLeakageMap Pi U U0 v)) hg.1 delta hd0 hd
  refine ⟨hclip.trans hg.2.1, hroot.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hg.2.1 (by positivity)).trans
    (leakage_root_error_constant delta kappa hd0 hd hk)

/-- Original unitarity identifies the true repaired root with the compression's Gram root. -/
theorem known_reference_root_gram {d : ℕ}
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (delta : ℝ) (hd : delta ≤ 1/64)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    (knownReferenceRoot Pi U U0 v delta).PosSemidef ∧
    IsUnit (knownReferenceRoot Pi U U0 v delta) ∧
    knownReferenceRoot Pi U U0 v delta * knownReferenceRoot Pi U U0 v delta =
      (knownResidualCompression Pi U U0 v).conjTranspose * knownResidualCompression Pi U U0 v ∧
    ‖knownReferenceRoot Pi U U0 v delta-1‖ ≤ delta^2 := by
  have hspec := known_leakage_spectrum_bounds Pi U U0 v hPi hU0 hv ha ha1 delta hc
  have hd0 : 0 ≤ delta := (norm_nonneg _).trans hspec.1
  have hE := Matrix.isHermitian_conjTranspose_mul_self (knownLeakageMap Pi U U0 v)
  have hclip := leakageRepair_eq_self _ hE delta
    (fun i => (hspec.2.2.2 i).1) (fun i => (hspec.2.2.2 i).2)
  refine ⟨leakageRoot_posSemidef _ _ _,leakageRoot_isUnit _ _ _ hd0 hd,?_,
    leakageRoot_near_one _ _ _ hd0 hd⟩
  change leakageRoot delta _ hE * leakageRoot delta _ hE = _
  rw [leakageRoot_mul_self _ _ _ hd0 hd,hclip]
  have hmass :
      (knownResidualCompression Pi U U0 v).conjTranspose * knownResidualCompression Pi U U0 v +
      (knownLeakageMap Pi U U0 v).conjTranspose * knownLeakageMap Pi U U0 v = 1 := by
    simpa only [knownLeakageMap,Matrix.mul_assoc] using
      known_target_residual_gram Pi U U0 v hPi hU0 hv ha ha1 hU
  exact (eq_sub_of_add_eq hmass).symm

/-- Same executed record, same event probability and query budget, now with a recovered root. -/
theorem known_phase_root_success_and_queries
    {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau kappa : ℝ)
    (hd : delta ≤ 1/64) (ht0 : 0 < tau) (ht1 : tau < 1/4) (hk : 0 < kappa)
    (hinterior : delta ≤ min alpha (1-beta)/2)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    let N := rareLeakageSamples delta kappa
    (239/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : KnownPhaseLeakageRecord delta tau N =>
        (∀ j, |fiveConfidentEstimate delta tau (omega.1 j)-
          (polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau) ∧
        ‖knownLeakageRoot delta omega.2-knownReferenceRoot Pi U U0 v delta‖ ≤ 3*kappa ∧
        |knownLeakageReport omega.2 4-knownLeakageProbability Pi U U0 v zero 4| ≤ kappa),
      knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega) ∧
    (∀ r : KnownPhaseLeakageCoins delta tau,
      (freshDataQueries (knownPhaseLeakageProgram Pi U0 v p m zero delta tau N r) : ℝ)
        ≤ 1800000*(1/tau+delta^2/tau^2)+5+800*delta^2/kappa^2) := by
  obtain ⟨h0,h1⟩ := known_target_original_guard Pi U U0 v hPi hv alpha beta delta ha hb hl hu hinterior hc
  obtain ⟨hs,hq⟩ := known_phase_leakage_success_and_queries Pi U U0 v hPi hU hU0 hv
    alpha beta ha hb hl hu p m zero hpm delta tau kappa (by linarith) ht0 ht1 hk hinterior hc
  dsimp only
  constructor
  · apply hs.trans
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro omega hw
      obtain ⟨hphase,hrare⟩ := (Finset.mem_filter.mp hw).2
      have hr := known_leakage_root_accuracy Pi U U0 v zero hPi hU0 hv h0 h1
        omega.2 delta kappa hd hk.le hc (fun k => hrare k.castSucc)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hphase,hr.2,hrare 4⟩
    · intro omega _ _
      exact known_phase_leakage_mass_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  · exact hq

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
