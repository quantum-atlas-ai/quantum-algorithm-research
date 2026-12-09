import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownPhaseLeakageJoint
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Papers.ExactSimon97.MainResults.AmplificationState
open Qatlib.Papers.ExactSimon97.MainResults
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing

/-! # Joint accuracy and cost of the original-data phase/leakage experiment

All conclusions concern the single mixed fresh program, retaining bad records.
The phase precision is separate from the final amplitude precision. A random
calibration is analyzed conditional on its observed classical coarse record.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

/-- The exact ordinary-U ledger adds three complete paid phase protocols and five rare blocks. -/
theorem known_phase_leakage_queries (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (N : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    freshDataQueries (knownPhaseLeakageProgram Pi U0 v p m zero delta tau N r) =
      (∑ j : Fin 3, freshDataQueries (fiveRepeatedProgram (knownTargetAxisBasis Pi U0 v p m j)
        U0 p m zero 3 delta tau (r j))) + 5*N := by
  rw [knownPhaseLeakageProgram, (compileFreshFamily_counts _ _).1]
  simp only [knownPhaseLeakageTrials]
  rw [(knownPhaseLeakageIndex delta tau N).symm.sum_comp (fun t =>
    preparedDataQueries (knownPhaseLeakageSlotTrial Pi U0 v p m zero delta tau N r t)),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro j _
    exact (compileFreshFamily_counts (fiveRepeatedSize 3 delta tau)
      (fiveFreshTrials (fun _ => knownTargetAxisBasis Pi U0 v p m j) U0 p m zero
        (fiveRepeatedPower 3 delta tau) (r j))).1.symm
  · exact (compileFreshFamily_counts (5*N)
      (polarLeakageFreshTrials U0 (knownTargetFrame Pi U0 v) zero
        (fun i : Fin (5*N) => knownLeakageProbeIndex (finProdFinEquiv.symm i).1))).1.symm.trans
        (known_leakage_batch_counts Pi U0 v zero N).1

/-- Placement on fresh registers introduces no input oracle. -/
theorem known_phase_leakage_input_queries (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (N : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    freshInputQueries (knownPhaseLeakageProgram Pi U0 v p m zero delta tau N r) = 0 := by
  rw [knownPhaseLeakageProgram, (compileFreshFamily_counts _ _).2.1]
  apply Finset.sum_eq_zero
  intro i _
  unfold knownPhaseLeakageTrials knownPhaseLeakageSlotTrial
  cases he : (knownPhaseLeakageIndex delta tau N).symm i with
  | inl t => exact (five_fresh_prepared_counts _).2.1
  | inr t => exact (five_fresh_prepared_counts _).2.1

/-- The literal mixed program still uses only known gates and ordinary forward calls. -/
theorem known_phase_leakage_forward (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (N : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    ∀ s ∈ knownPhaseLeakageProgram Pi U0 v p m zero delta tau N r,
      s.source = .dataForward ∨ ∃ V, s.source = .gate V := by
  intro s hs
  obtain ⟨i,hi⟩ := compileFreshFamily_source _ _ s hs
  unfold knownPhaseLeakageTrials knownPhaseLeakageSlotTrial at hi
  cases he : (knownPhaseLeakageIndex delta tau N).symm i with
  | inl t =>
    rw [he] at hi
    exact five_fresh_prepared_forward _ s.source hi
  | inr t =>
    rw [he] at hi
    exact five_fresh_prepared_forward _ s.source hi

section Physical
variable (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (p m zero : Fin d) (hpm : p ≠ m)

include hPi hU hU0 hv ha ha1 hpm in
/-- Both measurement kinds and every classical coin path contribute total probability one. -/
theorem known_phase_leakage_mass_sum (delta tau : ℝ) (N : ℕ) :
    (∑ omega, knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega) = 1 := by
  simp_rw [known_phase_leakage_mass_product]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,
    known_leakage_batch_mass_sum Pi U U0 v hPi hU hU0 hv ha ha1 zero N, mul_one]
  rw [← Fintype.prod_sum]
  have hs (j : Fin 3) := five_repeated_mass_sum (knownTargetAxisBasis Pi U0 v p m j) U U0
    (known_target_axis_unitary Pi U0 v hPi hU0 hv ha ha1 p m hpm j) hU hU0
    p m zero hpm 3 delta tau
  simp_rw [hs]
  simp

include hPi hU hU0 hv ha ha1 hpm in
/-- Every mixed preparation is physically unitary, including all bad records. -/
theorem known_phase_leakage_unitary (delta tau : ℝ) (N : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    evaluateFresh U 1 (knownPhaseLeakageProgram Pi U0 v p m zero delta tau N r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (knownPhaseLeakageSize delta tau N)) ℂ := by
  apply evaluateFreshFamily_unitary hU (Matrix.unitaryGroup _ _).one_mem
  intro i
  unfold knownPhaseLeakageTrials knownPhaseLeakageSlotTrial
  cases he : (knownPhaseLeakageIndex delta tau N).symm i with
  | inl t =>
    exact five_fresh_prepared_valid _
      (five_basis_prepared_unitary (knownTargetAxisBasis Pi U0 v p m t.1) U0
        (known_target_axis_unitary Pi U0 v hPi hU0 hv ha ha1 p m hpm t.1) hU0
        p m zero _ (five_phase_input_normalized p m hpm) _ _)
  | inr t =>
    exact five_fresh_prepared_valid _ (polar_leakage_circuit_unitary U0 _ zero _ hU0
      (known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1))

include hPi hU0 hv ha ha1 hpm in
/-- The combined Ramsey/projective instrument is complete on the full register space. -/
theorem known_phase_leakage_readout_complete (delta tau : ℝ) (N : ℕ) :
    ∑ os, (freshFamilyKraus (knownPhaseLeakageSize delta tau N)
      (knownPhaseLeakageKraus Pi U0 v p m hpm delta tau N) os).conjTranspose *
      freshFamilyKraus (knownPhaseLeakageSize delta tau N)
        (knownPhaseLeakageKraus Pi U0 v p m hpm delta tau N) os = 1 := by
  apply freshFamilyKraus_complete
  intro i
  unfold knownPhaseLeakageKraus knownPhaseLeakageSlotKraus
  cases he : (knownPhaseLeakageIndex delta tau N).symm i with
  | inl t => exact ramseyReadoutKraus_complete _ _ _ _ _ _
  | inr t =>
    exact leakage_kraus_complete _
      (known_leakage_projector_valid Pi U0 v hPi hU0 hv ha ha1 _)

end Physical

/-- Arbitrary events factor only after the actual whole-register execution has been proved. -/
theorem known_phase_leakage_event_factor (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (N : ℕ)
    (phaseGood : Fin 3 → FiveRepeatedRecord 3 delta tau → Prop)
    (rareGood : (Fin 5 → Fin N → Bool) → Prop)
    [∀ j, DecidablePred (phaseGood j)] [DecidablePred rareGood] :
    (∑ omega ∈ Finset.univ.filter (fun omega : KnownPhaseLeakageRecord delta tau N =>
      (∀ j, phaseGood j (omega.1 j)) ∧ rareGood omega.2),
      knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega) =
    (∏ j : Fin 3, ∑ omega ∈ Finset.univ.filter (phaseGood j),
      fiveRepeatedMass (knownTargetAxisBasis Pi U0 v p m j) U U0 p m zero hpm 3 delta tau omega) *
    (∑ omega ∈ Finset.univ.filter rareGood, knownLeakageBatchMass Pi U U0 v zero N omega) := by
  let f := fun j => fiveRepeatedMass (knownTargetAxisBasis Pi U0 v p m j)
    U U0 p m zero hpm 3 delta tau
  let g := knownLeakageBatchMass Pi U U0 v zero N
  simp_rw [known_phase_leakage_mass_product]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  have he (phase : Fin 3 → FiveRepeatedRecord 3 delta tau) (rare : Fin 5 → Fin N → Bool) :
      (if (∀ j, phaseGood j (phase j)) ∧ rareGood rare then (∏ j, f j (phase j))*g rare else 0) =
      (∏ j, if phaseGood j (phase j) then f j (phase j) else 0)*
        (if rareGood rare then g rare else 0) := by
    rw [Fintype.prod_ite_zero]
    by_cases hphase : ∀ j, phaseGood j (phase j) <;> by_cases hrare : rareGood rare <;> simp [hphase,hrare]
  change (∑ phase : Fin 3 → FiveRepeatedRecord 3 delta tau, ∑ rare : Fin 5 → Fin N → Bool,
    if (∀ j, phaseGood j (phase j)) ∧ rareGood rare then (∏ j, f j (phase j))*g rare else 0) = _
  simp_rw [he]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  apply congrArg (fun x : ℝ => x * ∑ rare, if rareGood rare then g rare else 0)
  exact (Fintype.prod_sum (fun (j : Fin 3) (omega : FiveRepeatedRecord 3 delta tau) =>
    if phaseGood j omega then f j omega else 0)).symm

/-- Original promises give simultaneous three-phase/five-frequency accuracy and every-path cost. -/
theorem known_phase_leakage_success_and_queries
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau kappa : ℝ)
    (hd : delta ≤ 1/32) (ht0 : 0 < tau) (ht1 : tau < 1/4) (hk : 0 < kappa)
    (hinterior : delta ≤ min alpha (1-beta)/2)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    let N := rareLeakageSamples delta kappa
    (239/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : KnownPhaseLeakageRecord delta tau N =>
        (∀ j, |fiveConfidentEstimate delta tau (omega.1 j)-
          (polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau) ∧
        (∀ k, |knownLeakageReport omega.2 k-knownLeakageProbability Pi U U0 v zero k| ≤ kappa)),
      knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega) ∧
    (∀ r : KnownPhaseLeakageCoins delta tau,
      (freshDataQueries (knownPhaseLeakageProgram Pi U0 v p m zero delta tau N r) : ℝ)
        ≤ 1800000*(1/tau+delta^2/tau^2)+5+800*delta^2/kappa^2) := by
  obtain ⟨h0,h1⟩ := known_target_original_guard Pi U U0 v hPi hv alpha beta delta
    ha hb hl hu hinterior hc
  let N := rareLeakageSamples delta kappa
  let pg := fun (j : Fin 3) (omega : FiveRepeatedRecord 3 delta tau) =>
    |fiveConfidentEstimate delta tau omega-(polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau
  let rg := fun omega : Fin 5 → Fin N → Bool => ∀ k,
    |knownLeakageReport omega k-knownLeakageProbability Pi U U0 v zero k| ≤ kappa
  let goodMass := fun j : Fin 3 => ∑ omega ∈ Finset.univ.filter (pg j),
    fiveRepeatedMass (knownTargetAxisBasis Pi U0 v p m j) U U0 p m zero hpm 3 delta tau omega
  have phase (j : Fin 3) := known_target_axis_success_and_queries Pi U U0 v hPi hU hU0 hv h0 h1
    p m zero hpm j delta tau hd hc ht0 ht1
  have rare := known_leakage_statistics_success_and_queries Pi U U0 v hPi hU hU0 hv h0 h1
    zero delta kappa hk hc
  have hg (j : Fin 3) : 253/256 ≤ goodMass j := (phase j).1
  have hprod : (253/256 : ℝ)^3 ≤ ∏ j : Fin 3, goodMass j := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ)
        (fun (_ : Fin 3) _ => by norm_num : ∀ j ∈ (Finset.univ : Finset (Fin 3)), (0 : ℝ) ≤ 253/256)
        (fun j _ => hg j)
  dsimp only
  constructor
  · change 239/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : KnownPhaseLeakageRecord delta tau N =>
        (∀ j, pg j (omega.1 j)) ∧ rg omega.2),
      knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega
    rw [known_phase_leakage_event_factor Pi U U0 v p m zero hpm delta tau N pg rg]
    exact le_trans (by norm_num : (239/256 : ℝ) ≤ (253/256 : ℝ)^3*(31/32))
      (mul_le_mul hprod rare.1 (by norm_num) (Finset.prod_nonneg fun j _ =>
        le_trans (by norm_num : (0 : ℝ) ≤ 253/256) (hg j)))
  · intro r
    rw [known_phase_leakage_queries, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat]
    have hp := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
      (fun j _ => (phase j).2 (r j))
    have hr : (5 : ℝ)*N ≤ 5+800*delta^2/kappa^2 := by
      have hh := rare.2.2
      rw [rare.2.1, Nat.cast_mul, Nat.cast_ofNat] at hh
      exact hh
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
    nlinarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
