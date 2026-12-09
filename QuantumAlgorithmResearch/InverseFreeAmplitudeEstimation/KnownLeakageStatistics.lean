import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetPromises
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarLeakageFresh
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Concepts.AmplitudeCore.InvFreeSampling.BernoulliTail
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing

/-! # Five observed rare-leakage statistics from the original known data

The four Gram probes and the distinct fifth target probe run on one family
of fresh registers. Their law is defined by full execution before factoring.
Counts are chosen in advance, including zero leakage, and every record is kept.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

noncomputable def knownLeakageProjector (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (k : Fin 5) : Operator d :=
  if k.val < 4 then knownTargetComplement Pi U0 v else knownFifthProjector Pi U0 v

def knownLeakageProbeIndex (k : Fin 5) : Fin 4 :=
  if h : k.val < 4 then ⟨k.val,h⟩ else 0

noncomputable def knownLeakageProbability (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (zero : Fin d) (k : Fin 5) : ℝ :=
  polarLeakageProbability (knownLeakageProjector Pi U0 v k) U U0
    (knownTargetFrame Pi U0 v) zero (knownLeakageProbeIndex k) true

/-- A total report from precisely the observed bits, without stopping at first success. -/
noncomputable def knownLeakageReport {N : ℕ} (omega : Fin 5 → Fin N → Bool)
    (k : Fin 5) : ℝ := Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg boolIndicator (omega k)

/-- The known shot count remains positive when calibration has zero error. -/
noncomputable def rareLeakageSamples (delta kappa : ℝ) : ℕ :=
  max 1 (Nat.ceil (160*delta^2/kappa^2))

theorem rare_leakage_samples_pos (delta kappa : ℝ) :
    0 < rareLeakageSamples delta kappa := by
  unfold rareLeakageSamples
  omega

theorem rare_leakage_samples_radius (delta kappa : ℝ) (hk : 0 < kappa) :
    delta^2 / ((rareLeakageSamples delta kappa : ℝ)*kappa^2) ≤ 1/160 := by
  have hn : (0 : ℝ) < rareLeakageSamples delta kappa :=
    Nat.cast_pos.mpr (rare_leakage_samples_pos delta kappa)
  have hc := (Nat.le_ceil (160*delta^2/kappa^2)).trans
    (Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (160*delta^2/kappa^2))))
  have hb := (div_le_iff₀ (sq_pos_of_pos hk)).mp hc
  apply (div_le_iff₀ (show 0 < (rareLeakageSamples delta kappa : ℝ)*kappa^2 by positivity)).mpr
  change 160*delta^2 ≤ (rareLeakageSamples delta kappa : ℝ)*kappa^2 at hb
  nlinarith

theorem rare_leakage_samples_cap (delta kappa : ℝ) :
    (rareLeakageSamples delta kappa : ℝ) ≤ 1+160*delta^2/kappa^2 := by
  have hx : 0 ≤ 160*delta^2/kappa^2 := by positivity
  have hc := (Nat.ceil_lt_add_one hx).le
  unfold rareLeakageSamples
  rw [Nat.cast_max]
  exact max_le (by norm_num; linarith) (by linarith)

/-- The flat register record and the five full sample records cover each other exactly. -/
noncomputable def knownLeakageRecordsEquiv (N : ℕ) :
    (Fin 5 → Fin N → Bool) ≃ (Fin (5*N) → Bool) where
  toFun omega i := omega (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun omega k j := omega (finProdFinEquiv (k,j))
  left_inv omega := by funext k j; simp
  right_inv omega := by
    funext i
    change omega (finProdFinEquiv (finProdFinEquiv.symm i)) = omega i
    rw [Equiv.apply_symm_apply]

noncomputable def knownLeakageBatchProgram (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (zero : Fin d) (N : ℕ) :=
  polarLeakageFreshProgram U0 (knownTargetFrame Pi U0 v) zero
    (fun i : Fin (5*N) => knownLeakageProbeIndex (finProdFinEquiv.symm i).1)

/-- One actual whole-register Kraus/Born execution, with all five observables. -/
noncomputable def knownLeakageBatchMass (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (zero : Fin d) (N : ℕ) (omega : Fin 5 → Fin N → Bool) : ℝ :=
  polarLeakageFreshMass (fun i : Fin (5*N) =>
    knownLeakageProjector Pi U0 v (finProdFinEquiv.symm i).1)
    U U0 (knownTargetFrame Pi U0 v) zero
    (fun i => knownLeakageProbeIndex (finProdFinEquiv.symm i).1)
    (knownLeakageRecordsEquiv N omega)

/-- The observed five-block product follows from actual tensor execution. -/
theorem known_leakage_batch_mass_product (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (zero : Fin d) (N : ℕ) (omega : Fin 5 → Fin N → Bool) :
    knownLeakageBatchMass Pi U U0 v zero N omega =
      ∏ k : Fin 5, ∏ j : Fin N, polarLeakageProbability
        (knownLeakageProjector Pi U0 v k) U U0 (knownTargetFrame Pi U0 v) zero
        (knownLeakageProbeIndex k) (omega k j) := by
  rw [knownLeakageBatchMass, polar_leakage_fresh_mass_product]
  change (∏ i : Fin (5*N), polarLeakageProbability
    (knownLeakageProjector Pi U0 v (finProdFinEquiv.symm i).1) U U0
    (knownTargetFrame Pi U0 v) zero (knownLeakageProbeIndex (finProdFinEquiv.symm i).1)
    (omega (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) = _
  rw [finProdFinEquiv.symm.prod_comp (fun t : Fin 5 × Fin N =>
    polarLeakageProbability (knownLeakageProjector Pi U0 v t.1) U U0
      (knownTargetFrame Pi U0 v) zero (knownLeakageProbeIndex t.1) (omega t.1 t.2)),
    Fintype.prod_prod_type]

/-- All outcomes, including every zero-weight record, are retained. -/
theorem known_leakage_batch_mass_nonneg (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (zero : Fin d) (N : ℕ) (omega : Fin 5 → Fin N → Bool) :
    0 ≤ knownLeakageBatchMass Pi U U0 v zero N omega :=
  polar_leakage_fresh_mass_nonneg _ _ _ _ _ _ _

/-- The same program has exactly five single-query experiments per repetition. -/
theorem known_leakage_batch_counts (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (zero : Fin d) (N : ℕ) :
    freshDataQueries (knownLeakageBatchProgram Pi U0 v zero N) = 5*N ∧
    freshInputQueries (knownLeakageBatchProgram Pi U0 v zero N) = 0 ∧
    freshFixedGates (knownLeakageBatchProgram Pi U0 v zero N) = 10*N := by
  have h := polar_leakage_fresh_program_counts U0 (knownTargetFrame Pi U0 v) zero
    (fun i : Fin (5*N) => knownLeakageProbeIndex (finProdFinEquiv.symm i).1)
  simpa only [knownLeakageBatchProgram, ← Nat.mul_assoc, Nat.reduceMul] using h

section Physical
variable (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (zero : Fin d)

include hPi hU0 hv ha ha1 in
/-- Each observable is generated from the original known data, including the fifth. -/
theorem known_leakage_projector_valid (k : Fin 5) :
    IsOrthogonalProjector (knownLeakageProjector Pi U0 v k) := by
  unfold knownLeakageProjector
  split_ifs
  · exact known_target_complement_valid Pi U0 v hPi hU0 hv ha ha1
  · exact known_fifth_projector_valid Pi U0 v hPi hU0 hv ha ha1

include hPi hU0 hv ha ha1 in
theorem known_leakage_projector_kills (k : Fin 5) :
    knownLeakageProjector Pi U0 v k * knownTargetFrame Pi U0 v = 0 := by
  unfold knownLeakageProjector
  split_ifs
  · exact known_target_complement_kills Pi U0 v hPi hU0 hv ha ha1
  · exact known_fifth_projector_kills Pi U0 v hPi hU0 hv ha ha1

/-- Actual one-trial laws, whose probabilities are measured Born weights. -/
noncomputable def knownLeakageClassLaw (k : Fin 5) : FinDist Bool :=
  polarLeakageLaw (knownLeakageProjector Pi U0 v k) U U0 (knownTargetFrame Pi U0 v) zero
    (knownLeakageProbeIndex k) (known_leakage_projector_valid Pi U0 v hPi hU0 hv ha ha1 k)
    hU hU0 (known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1)

include hPi hU hU0 hv ha ha1 in
/-- The same actual whole-register experiment has complete total probability. -/
theorem known_leakage_batch_mass_sum (N : ℕ) :
    (∑ omega, knownLeakageBatchMass Pi U U0 v zero N omega) = 1 := by
  let p := knownLeakageClassLaw Pi U U0 v hPi hU hU0 hv ha ha1 zero
  simp_rw [known_leakage_batch_mass_product]
  change (∑ omega : Fin 5 → Fin N → Bool, ∏ k, (p k).probOf (omega k)) = 1
  rw [← Fintype.prod_sum]
  simp_rw [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.sum_probOf]
  simp

include hPi hU hU0 hv ha ha1 in
/-- Summing the other four observed blocks gives the actual one-class sampling event. -/
theorem known_leakage_batch_marginal (N : ℕ) (k : Fin 5)
    (event : (Fin N → Bool) → Prop) [DecidablePred event] :
    (∑ omega ∈ Finset.univ.filter (fun omega : Fin 5 → Fin N → Bool => event (omega k)),
      knownLeakageBatchMass Pi U U0 v zero N omega) =
    (knownLeakageClassLaw Pi U U0 v hPi hU hU0 hv ha ha1 zero k).probEvent event := by
  let p := knownLeakageClassLaw Pi U U0 v hPi hU hU0 hv ha ha1 zero
  let blocks := fun j : Fin 5 => independentSampleLaw (fun _ : Fin N => p j)
  have hm := independentSampleLaw_expect_coord blocks k
    (fun omega => if event omega then (1 : ℝ) else 0)
  simp_rw [known_leakage_batch_mass_product]
  simpa only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect, independentSampleLaw, blocks, Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent,
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probOf, p, knownLeakageClassLaw,
    polarLeakageLaw, mul_ite, mul_one, mul_zero, Finset.sum_filter] using hm

include hPi hU hU0 hv ha ha1 in
/-- Physical legality is about the same located program used in the mass definition. -/
theorem known_leakage_batch_unitary (N : ℕ) :
    evaluateFresh U 1 (knownLeakageBatchProgram Pi U0 v zero N) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (5*N)) ℂ :=
  polar_leakage_fresh_program_unitary U U0 _ zero _ hU hU0
    (known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1)

include hPi hU0 hv ha ha1 in
theorem known_leakage_batch_readout_complete (N : ℕ) :
    let P := fun i : Fin (5*N) => knownLeakageProjector Pi U0 v (finProdFinEquiv.symm i).1
    ∑ os, (freshFamilyKraus (5*N) (fun i => leakageKraus (P i)) os).conjTranspose *
      freshFamilyKraus (5*N) (fun i => leakageKraus (P i)) os = 1 :=
  polar_leakage_fresh_readout_complete _ (fun i =>
    known_leakage_projector_valid Pi U0 v hPi hU0 hv ha ha1 (finProdFinEquiv.symm i).1)

include hPi hU hU0 hv ha ha1 in
/-- A class's strict failure probability uses its actual rare true-outcome mass. -/
theorem known_leakage_class_tail (delta kappa : ℝ) (hk : 0 < kappa)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) (k : Fin 5) :
    (knownLeakageClassLaw Pi U U0 v hPi hU hU0 hv ha ha1 zero k).probEvent
      (fun omega : Fin (rareLeakageSamples delta kappa) → Bool =>
        kappa < |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg boolIndicator omega-knownLeakageProbability Pi U U0 v zero k|) ≤ 1/160 := by
  have ht := chebyshev_avg_boolIndicator_rare
    (knownLeakageClassLaw Pi U U0 v hPi hU hU0 hv ha ha1 zero k)
    (rare_leakage_samples_pos delta kappa) kappa (delta^2) hk
    (polar_leakage_probability_rare _ U U0 _ zero _
      (known_leakage_projector_valid Pi U0 v hPi hU0 hv ha ha1 k) hU0
      (known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1)
      (known_leakage_projector_kills Pi U0 v hPi hU0 hv ha ha1 k) delta hc)
  exact ht.trans (rare_leakage_samples_radius delta kappa hk)

include hPi hU hU0 hv ha ha1 in
/-- A failure event in the original whole batch has the same proved rare tail. -/
theorem known_leakage_batch_class_tail (delta kappa : ℝ) (hk : 0 < kappa)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) (k : Fin 5) :
    (∑ omega ∈ Finset.univ.filter
      (fun omega : Fin 5 → Fin (rareLeakageSamples delta kappa) → Bool =>
        kappa < |knownLeakageReport omega k-knownLeakageProbability Pi U U0 v zero k|),
      knownLeakageBatchMass Pi U U0 v zero (rareLeakageSamples delta kappa) omega) ≤ 1/160 := by
  change (∑ omega ∈ Finset.univ.filter
      (fun omega : Fin 5 → Fin (rareLeakageSamples delta kappa) → Bool =>
        (fun bits => kappa < |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg boolIndicator bits-
          knownLeakageProbability Pi U U0 v zero k|) (omega k)),
      knownLeakageBatchMass Pi U U0 v zero (rareLeakageSamples delta kappa) omega) ≤ 1/160
  rw [known_leakage_batch_marginal Pi U U0 v hPi hU hU0 hv ha ha1 zero
    (rareLeakageSamples delta kappa) k (fun bits =>
      kappa < |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg boolIndicator bits-knownLeakageProbability Pi U U0 v zero k|)]
  exact known_leakage_class_tail Pi U U0 v hPi hU hU0 hv ha ha1 zero delta kappa hk hc k

include hPi hU hU0 hv ha ha1 in
/-- Five rare statistics succeed simultaneously in the same full physical record. -/
theorem known_leakage_statistics_success_and_queries
    (delta kappa : ℝ) (hk : 0 < kappa)
    (hc : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U - z • U0‖ ≤ delta) :
    let N := rareLeakageSamples delta kappa
    (31 / 32 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : Fin 5 → Fin N → Bool => ∀ k,
        |knownLeakageReport omega k-knownLeakageProbability Pi U U0 v zero k| ≤ kappa),
      knownLeakageBatchMass Pi U U0 v zero N omega) ∧
    freshDataQueries (knownLeakageBatchProgram Pi U0 v zero N) = 5*N ∧
    ((freshDataQueries (knownLeakageBatchProgram Pi U0 v zero N) : ℝ)
      ≤ 5+800*delta^2/kappa^2) := by
  let N := rareLeakageSamples delta kappa
  let p := knownLeakageClassLaw Pi U U0 v hPi hU hU0 hv ha ha1 zero
  let good := fun (k : Fin 5) (omega : Fin N → Bool) =>
    |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg boolIndicator omega-knownLeakageProbability Pi U U0 v zero k| ≤ kappa
  have hgood (k : Fin 5) : 159/160 ≤ (p k).probEvent (good k) := by
    have ht := known_leakage_class_tail Pi U U0 v hPi hU hU0 hv ha ha1 zero delta kappa hk hc k
    have hs := probEvent_compl (p k) (good k)
    have he : (p k).probEvent (fun omega => ¬good k omega) =
        (p k).probEvent (fun omega : Fin N → Bool =>
          kappa < |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg boolIndicator omega-knownLeakageProbability Pi U U0 v zero k|) := by
      apply probEvent_congr
      intro omega
      exact not_le
    rw [he] at hs
    linarith
  have hf : (∑ omega ∈ Finset.univ.filter
      (fun omega : Fin 5 → Fin N → Bool => ∀ k, good k (omega k)),
      knownLeakageBatchMass Pi U U0 v zero N omega) =
      ∏ k : Fin 5, (p k).probEvent (good k) := by
    simp_rw [known_leakage_batch_mass_product]
    change (∑ omega ∈ Finset.univ.filter (fun omega : Fin 5 → Fin N → Bool =>
      ∀ k, good k (omega k)), ∏ k, (p k).probOf (omega k)) = _
    simp only [Finset.sum_filter]
    rw [show (∑ omega : Fin 5 → Fin N → Bool,
        if ∀ k, good k (omega k) then ∏ k, (p k).probOf (omega k) else 0) =
        ∑ omega : Fin 5 → Fin N → Bool, ∏ k, if good k (omega k) then (p k).probOf (omega k) else 0 by
      apply Finset.sum_congr rfl
      intro omega _
      rw [Fintype.prod_ite_zero]
      by_cases hg : ∀ k, good k (omega k) <;> simp [hg]]
    simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent, Finset.sum_filter]
    exact (Fintype.prod_sum (fun (k : Fin 5) (omega : Fin N → Bool) =>
      if good k omega then (p k).probOf omega else 0)).symm
  have hp : (159/160 : ℝ)^5 ≤ ∏ k : Fin 5, (p k).probEvent (good k) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ)
      (fun (_ : Fin 5) _ => by norm_num : ∀ k ∈ (Finset.univ : Finset (Fin 5)), (0 : ℝ) ≤ 159/160)
      (fun k _ => hgood k)
  dsimp only
  refine ⟨?_, (known_leakage_batch_counts Pi U0 v zero N).1, ?_⟩
  · change 31/32 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : Fin 5 → Fin N → Bool => ∀ k, good k (omega k)),
      knownLeakageBatchMass Pi U U0 v zero N omega
    rw [hf]
    exact le_trans (by norm_num : (31/32 : ℝ) ≤ (159/160 : ℝ)^5) hp
  · rw [(known_leakage_batch_counts Pi U0 v zero N).1, Nat.cast_mul, Nat.cast_ofNat]
    have hm := mul_le_mul_of_nonneg_left (rare_leakage_samples_cap delta kappa)
      (by norm_num : (0 : ℝ) ≤ 5)
    change 5*(N : ℝ) ≤ 5*(1+160*delta^2/kappa^2) at hm
    convert hm using 1
    ring

end Physical

/-- The original amplitude interval derives the known guard for the actual rare-statistics batch. -/
theorem promised_target_leakage_success_and_queries
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (zero : Fin d) (delta kappa : ℝ) (hk : 0 < kappa)
    (hinterior : delta ≤ min alpha (1-beta)/2)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    let N := rareLeakageSamples delta kappa
    (31/32 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : Fin 5 → Fin N → Bool => ∀ k,
        |knownLeakageReport omega k-knownLeakageProbability Pi U U0 v zero k| ≤ kappa),
      knownLeakageBatchMass Pi U U0 v zero N omega) ∧
    freshDataQueries (knownLeakageBatchProgram Pi U0 v zero N) = 5*N ∧
    ((freshDataQueries (knownLeakageBatchProgram Pi U0 v zero N) : ℝ)
      ≤ 5+800*delta^2/kappa^2) := by
  obtain ⟨h0,h1⟩ := known_target_original_guard Pi U U0 v hPi hv alpha beta delta
    ha hb hl hu hinterior hc
  exact known_leakage_statistics_success_and_queries Pi U U0 v hPi hU hU0 hv h0 h1
    zero delta kappa hk hc

/-- No inverse or input oracle is hidden by the five-class placement. -/
theorem known_leakage_batch_forward (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (zero : Fin d) (N : ℕ) :
    ∀ s ∈ knownLeakageBatchProgram Pi U0 v zero N,
      s.source = .dataForward ∨ ∃ V, s.source = .gate V :=
  polar_leakage_fresh_program_forward _ _ _ _

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
