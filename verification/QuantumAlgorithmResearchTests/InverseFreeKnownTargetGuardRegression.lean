import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetGuardExecution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace Qatlib.Tests.InverseFreeKnownTargetGuardRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- Independent complete types retain actual coin weights and Born semantics.
example (delta tau : ℝ) :
    (∑ _r : KnownPhaseLeakageCoins delta tau,
      ∏ _j : Fin 3, ∏ k : Fin (fiveRepeatedSize 3 delta tau),
        ((5 : ℝ)⁻¹)^(fiveRepeatedPower 3 delta tau k)) = 1 :=
  known_joint_coin_weight_sum delta tau

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (r : KnownPhaseLeakageCoins delta tau) (out : Option (KnownPhaseLeakageRecord delta tau n)) :
    knownGuardedJointCoinMass Pi U U0 v p m zero hpm delta tau n r out =
      knownPhaseLeakageCoinWeight delta tau *
        Qatlib.Foundations.PureStateMath.MeasureProb (ApplyGate (knownGuardedJointKraus Pi U0 v p m hpm delta tau n out)
          (ApplyGate (evaluateFresh U 1
            (knownGuardedJointProgram Pi U0 v p m zero delta tau n r))
            (Qatlib.Foundations.PureStateMath.Ket (freshZero zero (knownPhaseLeakageSize delta tau n))))) Finset.univ := rfl

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (omega : KnownPhaseLeakageRecord delta tau n) :
    knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n (some omega) =
      if knownCalibrationValid Pi U0 v then
        knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau n omega else 0 :=
  known_guarded_joint_mass_some Pi U U0 v p m zero hpm delta tau n omega

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ) :
    knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n none =
      if knownCalibrationValid Pi U0 v then 0 else 1 :=
  known_guarded_joint_mass_none Pi U U0 v p m zero hpm delta tau n

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (out : Option (KnownPhaseLeakageRecord delta tau n)) :
    0 ≤ knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n out :=
  known_guarded_joint_mass_nonneg Pi U U0 v p m zero hpm delta tau n out

-- Total normalization and legality have no ha, ha1 or hc premise.
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ) :
    (∑ out : Option (KnownPhaseLeakageRecord delta tau n),
      knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n out) = 1 :=
  known_guarded_joint_mass_sum Pi U U0 v hPi hU hU0 hv p m zero hpm delta tau n

example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (p m : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ) :
    (∑ out : Option (KnownPhaseLeakageRecord delta tau n),
      (knownGuardedJointKraus Pi U0 v p m hpm delta tau n out).conjTranspose *
        knownGuardedJointKraus Pi U0 v p m hpm delta tau n out) =
      (1 : Matrix (FreshRegister (Fin d) (knownPhaseLeakageSize delta tau n))
        (FreshRegister (Fin d) (knownPhaseLeakageSize delta tau n)) ℂ) :=
  known_guarded_joint_readout_complete Pi U0 v hPi hU0 hv p m hpm delta tau n

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (r : KnownPhaseLeakageCoins delta tau) :
    evaluateFresh U 1 (knownGuardedJointProgram Pi U0 v p m zero delta tau n r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (knownPhaseLeakageSize delta tau n)) ℂ :=
  known_guarded_joint_unitary Pi U U0 v hPi hU hU0 hv p m zero hpm delta tau n r

example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (n : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    ∀ s ∈ knownGuardedJointProgram Pi U0 v p m zero delta tau n r,
      s.source = .dataForward ∨ ∃ V, s.source = .gate V :=
  known_guarded_joint_forward Pi U0 v p m zero delta tau n r

example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (n : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    freshInputQueries (knownGuardedJointProgram Pi U0 v p m zero delta tau n r) = 0 :=
  known_guarded_joint_input_queries Pi U0 v p m zero delta tau n r

-- This complete cost type has no physical, guard, calibration or kappa-positive input.
example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (p m zero : Fin d)
    (delta tau kappa : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/32)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) (r : KnownPhaseLeakageCoins delta tau) :
    (freshDataQueries (knownGuardedJointProgram Pi U0 v p m zero delta tau
      (max 1 (Nat.ceil (160*delta^2/kappa^2))) r) : ℝ) ≤
      1800000 * (1/tau + delta^2/tau^2) + 5 + 800*delta^2/kappa^2 :=
  known_guarded_joint_query_bound Pi U0 v p m zero delta tau kappa hd0 hd ht0 ht1 r

-- A valid known guard preserves the original physical joint mass, without
-- an independent-product assertion or unknown calibration certificate.
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hg : knownCalibrationValid Pi U0 v)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (n : ℕ)
    (omega : KnownPhaseLeakageRecord delta tau n) :
    knownGuardedJointMass Pi U U0 v p m zero hpm delta tau n (some omega) =
      knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau n omega := by
  rw [known_guarded_joint_mass_some, ite_eq_left hg]

private theorem bad_guard :
    ¬ knownCalibrationValid (0 : Operator 2) 1 (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) := by
  simp [knownCalibrationValid, localBaseAmplitude]

-- Concrete bad known calibration: Pi=0, U=U0=I, v=|0>, p=0, m=1.
-- The actual mass retains all preselected coins even though no query executes.
example (delta tau : ℝ) (n : ℕ) (r : KnownPhaseLeakageCoins delta tau)
    (omega : KnownPhaseLeakageRecord delta tau n) :
    knownGuardedJointMass (0 : Operator 2) 1 1 (Qatlib.Foundations.PureStateMath.Ket 0) 0 1 0
      (by norm_num) delta tau n none = 1 ∧
    knownGuardedJointMass (0 : Operator 2) 1 1 (Qatlib.Foundations.PureStateMath.Ket 0) 0 1 0
      (by norm_num) delta tau n (some omega) = 0 ∧
    freshDataQueries (knownGuardedJointProgram (0 : Operator 2) 1 (Qatlib.Foundations.PureStateMath.Ket 0)
      0 1 0 delta tau n r) = 0 := by
  constructor
  · rw [known_guarded_joint_mass_none, ite_eq_right bad_guard]
  · constructor
    · rw [known_guarded_joint_mass_some, ite_eq_right bad_guard]
    · simp [knownGuardedJointProgram, bad_guard, freshDataQueries, preparedDataQueries]

example (delta tau : ℝ) (n : ℕ) (omega : KnownPhaseLeakageRecord delta tau n) :
    knownGuardedJointKraus (0 : Operator 2) 1 (Qatlib.Foundations.PureStateMath.Ket 0) 0 1
      (by norm_num) delta tau n none = 1 ∧
    knownGuardedJointKraus (0 : Operator 2) 1 (Qatlib.Foundations.PureStateMath.Ket 0) 0 1
      (by norm_num) delta tau n (some omega) = 0 := by
  simp [knownGuardedJointKraus, bad_guard]

-- Zero tolerance is included in the deterministic ceiling cap.
example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (p m zero : Fin d)
    (delta tau : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/32)
    (ht0 : 0 < tau) (ht1 : tau < 1/4) (r : KnownPhaseLeakageCoins delta tau) :
    (freshDataQueries (knownGuardedJointProgram Pi U0 v p m zero delta tau
      (rareLeakageSamples delta 0) r) : ℝ) ≤
      1800000 * (1/tau + delta^2/tau^2) + 5 := by
  simpa only [zero_pow (by decide : 2 ≠ 0), div_zero, add_zero] using
    known_guarded_joint_query_bound Pi U0 v p m zero delta tau 0 hd0 hd ht0 ht1 r

-- A nontrivial original target can receive a degenerate, inaccurate calibration.
private noncomputable def originalPi : Operator 2 := !![1,0;0,0]
private noncomputable def originalU : Operator 2 := !![4/5,3/5;-3/5,4/5]
private theorem originalPi_valid : IsOrthogonalProjector originalPi := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [originalPi, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
private theorem originalU_unitary : originalU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [originalU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, map_ofNat]
private theorem original_amplitude : localBaseAmplitude originalPi originalU (Qatlib.Foundations.PureStateMath.Ket (1:Fin 2)) = 3/5 := by
  have hs : (localBaseAmplitude originalPi originalU (Qatlib.Foundations.PureStateMath.Ket (1:Fin 2)))^2 = (9/25:ℝ) := by
    rw [localBaseAmplitude, Qatlib.Concepts.BlockEncoding.Postselection.stateVector_norm_sq]
    norm_num [Qatlib.Foundations.PureStateMath.MeasureProb, BornProb, originalPi, originalU, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
  have hn : 0 ≤ localBaseAmplitude originalPi originalU (Qatlib.Foundations.PureStateMath.Ket (1:Fin 2)) := norm_nonneg _
  nlinarith
private theorem original_bad_calibration :
    ¬ knownCalibrationValid originalPi 1 (Qatlib.Foundations.PureStateMath.Ket (1:Fin 2)) := by
  have hz : originalPi *ᵥ Qatlib.Foundations.PureStateMath.Ket (1:Fin 2) = 0 := by
    funext i
    fin_cases i <;> norm_num [originalPi, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp [knownCalibrationValid, localBaseAmplitude, hz]

example (delta tau : ℝ) (n : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    IsOrthogonalProjector originalPi ∧
    originalU ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ((1/2:ℝ) ≤ localBaseAmplitude originalPi originalU (Qatlib.Foundations.PureStateMath.Ket (1:Fin 2)) ∧
      localBaseAmplitude originalPi originalU (Qatlib.Foundations.PureStateMath.Ket (1:Fin 2)) ≤ (3/4:ℝ)) ∧
    knownGuardedJointMass originalPi originalU 1 (Qatlib.Foundations.PureStateMath.Ket 1) 0 1 0
      (by norm_num) delta tau n none = 1 ∧
    freshDataQueries (knownGuardedJointProgram originalPi 1 (Qatlib.Foundations.PureStateMath.Ket 1)
      0 1 0 delta tau n r) = 0 := by
  refine ⟨originalPi_valid, originalU_unitary, ?_, ?_, ?_⟩
  · rw [original_amplitude]
    norm_num
  · rw [known_guarded_joint_mass_none, ite_eq_right original_bad_calibration]
  · simp [knownGuardedJointProgram, original_bad_calibration, freshDataQueries, preparedDataQueries]

#print axioms known_joint_coin_weight_sum
#print axioms known_guarded_joint_mass_some
#print axioms known_guarded_joint_mass_none
#print axioms known_guarded_joint_mass_nonneg
#print axioms known_guarded_joint_mass_sum
#print axioms known_guarded_joint_readout_complete
#print axioms known_guarded_joint_unitary
#print axioms known_guarded_joint_forward
#print axioms known_guarded_joint_input_queries
#print axioms known_guarded_joint_query_bound

end Qatlib.Tests.InverseFreeKnownTargetGuardRegression
