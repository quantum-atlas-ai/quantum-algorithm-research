import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetGuardModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing

/-! # Total physical execution of guarded joint acquisition

The guard chooses the frozen mixed-family program or the empty program.
All identities below are derived from its actual full-register Kraus/Born
mass, including all preselected pulse coins on the halted branch. Physical
legality and the deterministic query cap require no calibration event.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {d : ℕ}

/-- The complete finite pulse table has mass one, also when no pulse is run. -/
theorem known_joint_coin_weight_sum (delta tau : ℝ) :
    (∑ _r : KnownPhaseLeakageCoins delta tau, knownPhaseLeakageCoinWeight delta tau) = 1 := by
  have hrecord (q : ℕ) : (∑ _r : FivePhaseRecord q, ((5 : ℝ)⁻¹)^q) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, five_phase_record_card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  have hcoins :
      (∑ _r : FiveFreshCoins (fiveRepeatedPower 3 delta tau),
        ∏ k : Fin (fiveRepeatedSize 3 delta tau),
          ((5 : ℝ)⁻¹)^(fiveRepeatedPower 3 delta tau k)) = 1 := by
    rw [← Fintype.prod_sum (fun (k : Fin (fiveRepeatedSize 3 delta tau))
      (_r : FivePhaseRecord (fiveRepeatedPower 3 delta tau k)) =>
      ((5 : ℝ)⁻¹)^(fiveRepeatedPower 3 delta tau k))]
    simp only [hrecord, Finset.prod_const_one]
  unfold knownPhaseLeakageCoinWeight
  rw [← Fintype.prod_sum (fun (_j : Fin 3)
    (_r : FiveFreshCoins (fiveRepeatedPower 3 delta tau)) =>
    ∏ k : Fin (fiveRepeatedSize 3 delta tau),
      ((5 : ℝ)⁻¹)^(fiveRepeatedPower 3 delta tau k))]
  simp only [hcoins, Finset.prod_const_one]

/-- The actual some-branch Born mass is the original joint acquisition mass
when the known guard holds; a failed guard assigns it zero mass. -/
theorem known_guarded_joint_mass_some
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (omega : KnownPhaseLeakageRecord delta tau n) :
    knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n (some omega) =
      if knownCalibrationValid Pi U0 v then
        knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau n omega else 0 := by
  by_cases hg : knownCalibrationValid Pi U0 v
  · simp only [if_pos hg]
    unfold knownGuardedJointMass knownPhaseLeakageMass
    apply Finset.sum_congr rfl
    intro r _
    simp only [knownGuardedJointCoinMass, knownGuardedJointKraus,
      knownGuardedJointProgram, if_pos hg, knownPhaseLeakageJointMass,
      freshFamilyMass, knownPhaseLeakageProgram]
  · simp [knownGuardedJointMass, knownGuardedJointCoinMass,
      knownGuardedJointKraus, knownGuardedJointProgram, hg,
      ApplyGate, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

/-- The halted branch has mass one from its initialized basis state and
identity Kraus operator, after marginalizing the full finite pulse table. -/
theorem known_guarded_joint_mass_none
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ) :
    knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n none =
      if knownCalibrationValid Pi U0 v then 0 else 1 := by
  by_cases hg : knownCalibrationValid Pi U0 v
  · simp [knownGuardedJointMass, knownGuardedJointCoinMass,
      knownGuardedJointKraus, hg, ApplyGate, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]
  · simp only [knownGuardedJointMass, knownGuardedJointCoinMass,
      knownGuardedJointKraus, knownGuardedJointProgram, if_neg hg,
      evaluateFresh, applyGate_one,
      measureProb_univ (normalized_ket (freshZero zero (knownPhaseLeakageSize delta tau n))),
      mul_one]
    exact known_joint_coin_weight_sum delta tau

/-- Every actual branch is nonnegative even for raw nonphysical input data. -/
theorem known_guarded_joint_mass_nonneg
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (out : KnownGuardedJointRecord delta tau n) :
    0 ≤ knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n out := by
  unfold knownGuardedJointMass
  apply Finset.sum_nonneg
  intro r _
  unfold knownGuardedJointCoinMass
  refine mul_nonneg ?_ (measureProb_nonneg _ _)
  unfold knownPhaseLeakageCoinWeight
  exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity

/-- All outcomes, including the halted record, contribute total mass one.
No baseline nondegeneracy or unknown-oracle calibration premise is needed. -/
theorem known_guarded_joint_mass_sum
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ) :
    (∑ out : KnownGuardedJointRecord delta tau n,
      knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n out) = 1 := by
  rw [Fintype.sum_option, known_guarded_joint_mass_none]
  simp_rw [known_guarded_joint_mass_some]
  by_cases hg : knownCalibrationValid Pi U0 v
  · simp only [if_pos hg, zero_add]
    exact known_phase_leakage_mass_sum Pi U U0 v hPi hU hU0 hv hg.1 hg.2
      p m zero hpm delta tau n
  · simp only [if_neg hg, Finset.sum_const_zero, add_zero]

/-- The complete Option-indexed Kraus family is a physical measurement on
every known calibration record, including the identity halt outcome. -/
theorem known_guarded_joint_readout_complete
    (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (p m : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ) :
    (∑ out : KnownGuardedJointRecord delta tau n,
      (knownGuardedJointKraus Pi U0 v p m hpm delta tau n out).conjTranspose *
        knownGuardedJointKraus Pi U0 v p m hpm delta tau n out) = 1 := by
  by_cases hg : knownCalibrationValid Pi U0 v
  · simp only [Fintype.sum_option, knownGuardedJointKraus, if_pos hg,
      Matrix.conjTranspose_zero, zero_mul, zero_add]
    let f := fun os : FreshOutcomes (knownPhaseLeakageSize delta tau n) =>
      (freshFamilyKraus (knownPhaseLeakageSize delta tau n)
        (knownPhaseLeakageKraus Pi U0 v p m hpm delta tau n) os).conjTranspose *
      freshFamilyKraus (knownPhaseLeakageSize delta tau n)
        (knownPhaseLeakageKraus Pi U0 v p m hpm delta tau n) os
    calc
      _ = ∑ os : FreshOutcomes (knownPhaseLeakageSize delta tau n), f os := by
        simpa only [Equiv.trans_apply, freshOutcomesEquiv_apply] using
          ((knownPhaseLeakageRecordsEquiv delta tau n).trans
            (freshOutcomesEquiv (knownPhaseLeakageSize delta tau n))).sum_comp f
      _ = 1 := known_phase_leakage_readout_complete Pi U0 v hPi hU0 hv hg.1 hg.2
        p m hpm delta tau n
  · simp [Fintype.sum_option, knownGuardedJointKraus, hg]

/-- Every preselected coin path executes a unitary matrix, even when its
known calibration is degenerate and the chosen program is empty. -/
theorem known_guarded_joint_unitary
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (r : KnownPhaseLeakageCoins delta tau) :
    evaluateFresh U 1 (knownGuardedJointProgram Pi U0 v p m zero delta tau n r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (knownPhaseLeakageSize delta tau n)) ℂ := by
  by_cases hg : knownCalibrationValid Pi U0 v
  · simpa only [knownGuardedJointProgram, if_pos hg] using
      known_phase_leakage_unitary Pi U U0 v hPi hU hU0 hv hg.1 hg.2
        p m zero hpm delta tau n r
  · simp only [knownGuardedJointProgram, if_neg hg, evaluateFresh]
    exact (Matrix.unitaryGroup _ _).one_mem

/-- Every executed source is an ordinary forward query or a known gate. -/
theorem known_guarded_joint_forward
    (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (n : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    ∀ s ∈ knownGuardedJointProgram Pi U0 v p m zero delta tau n r,
      s.source = .dataForward ∨ ∃ V, s.source = .gate V := by
  by_cases hg : knownCalibrationValid Pi U0 v
  · simpa only [knownGuardedJointProgram, if_pos hg] using
      known_phase_leakage_forward Pi U0 v p m zero delta tau n r
  · simp [knownGuardedJointProgram, hg]

/-- Neither the physical mixed acquisition nor its halt branch calls an
input-preparation oracle. -/
theorem known_guarded_joint_input_queries
    (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (n : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    freshInputQueries (knownGuardedJointProgram Pi U0 v p m zero delta tau n r) = 0 := by
  by_cases hg : knownCalibrationValid Pi U0 v
  · simpa only [knownGuardedJointProgram, if_pos hg] using
      known_phase_leakage_input_queries Pi U0 v p m zero delta tau n r
  · simp [knownGuardedJointProgram, hg, freshInputQueries, preparedInputQueries]

private theorem guarded_repeated_query_bound
    (B U0 : Operator d) (p m zero : Fin d) (delta tau : ℝ)
    (hd0 : 0 ≤ delta) (hd : delta ≤ 1/32) (ht0 : 0 < tau) (ht1 : tau < 1/4)
    (r : FiveFreshCoins (fiveRepeatedPower 3 delta tau)) :
    (freshDataQueries (fiveRepeatedProgram B U0 p m zero 3 delta tau r) : ℝ) ≤
      600000 * (1/tau + delta^2/tau^2) := by
  let r0 : FiveFreshCoins
      (fiveCombinedPower (fiveCoherenceLevel delta tau) (fivePrecisionShots delta tau)) :=
    fun _ => fiveZeroRecord _
  have hp := five_precision_query_bound B U0 p m zero delta tau hd0 hd ht0 ht1 r0
  have hq : freshDataQueries (fiveRepeatedProgram B U0 p m zero 3 delta tau r) =
      3 * freshDataQueries (fivePrecisionProgram B U0 p m zero delta tau r0) := by
    rw [five_repeated_queries, fivePrecisionProgram, five_combined_queries]
  rw [hq, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ 3 * (200000 * (1/tau + delta^2/tau^2)) :=
      mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = _ := by ring

/-- A deterministic syntactic cap for every known calibration, pulse path
and measurement record. It also holds at zero tolerance under total division. -/
theorem known_guarded_joint_query_bound
    (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (p m zero : Fin d)
    (delta tau kappa : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/32)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) (r : KnownPhaseLeakageCoins delta tau) :
    (freshDataQueries (knownGuardedJointProgram Pi U0 v p m zero delta tau
      (rareLeakageSamples delta kappa) r) : ℝ) ≤
      1800000 * (1/tau + delta^2/tau^2) + 5 + 800*delta^2/kappa^2 := by
  by_cases hg : knownCalibrationValid Pi U0 v
  · rw [knownGuardedJointProgram, if_pos hg, known_phase_leakage_queries,
      Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat]
    have hphase :
        (∑ j : Fin 3,
          (freshDataQueries (fiveRepeatedProgram (knownTargetAxisBasis Pi U0 v p m j)
            U0 p m zero 3 delta tau (r j)) : ℝ)) ≤
          1800000 * (1/tau + delta^2/tau^2) := by
      calc
        _ ≤ ∑ _j : Fin 3, 600000 * (1/tau + delta^2/tau^2) :=
          Finset.sum_le_sum fun j _ => guarded_repeated_query_bound
            (knownTargetAxisBasis Pi U0 v p m j) U0 p m zero delta tau hd0 hd ht0 ht1 (r j)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    have hleak : 5 * (rareLeakageSamples delta kappa : ℝ) ≤
        5 + 800*delta^2/kappa^2 := by
      calc
        _ ≤ 5 * (1 + 160*delta^2/kappa^2) :=
          mul_le_mul_of_nonneg_left (rare_leakage_samples_cap delta kappa) (by norm_num)
        _ = _ := by ring
    linarith
  · simp only [knownGuardedJointProgram, if_neg hg, freshDataQueries,
      List.map_nil, preparedDataQueries, Nat.cast_zero]
    positivity

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
