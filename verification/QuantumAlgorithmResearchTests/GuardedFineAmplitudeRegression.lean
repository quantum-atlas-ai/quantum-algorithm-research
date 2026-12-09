import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.GuardedFineAmplitude
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
namespace Qatlib.Tests.GuardedFineAmplitudeRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- Independent expectations adapt both released G56 types to the complete Option program. The
-- estimator receives known data only and targets the original Hilbert amplitude.
example {d N : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (delta tau h : ℝ)
    (omega : KnownGuardedJointRecord delta tau N) :
    0 ≤ knownGuardedFineAmplitudeReport Pi U0 v delta tau h omega ∧
    knownGuardedFineAmplitudeReport Pi U0 v delta tau h omega ≤ 1 :=
  known_guarded_fine_amplitude_report_total Pi U0 v delta tau h omega

example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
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
    (239/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : KnownGuardedJointRecord delta tau N =>
        |knownGuardedFineAmplitudeReport Pi U0 v delta tau h omega-localBaseAmplitude Pi U v| ≤ epsilon),
      knownGuardedJointMass Pi U U0 v p m zero hpm delta tau N omega) ∧
    (∀ r : KnownPhaseLeakageCoins delta tau,
      (freshDataQueries (knownGuardedJointProgram Pi U0 v p m zero delta tau N r) : ℝ) ≤
        18000000000*(1/(alpha*epsilon)+delta^2/(alpha^2*epsilon^2))+5) :=
  known_guarded_fine_amplitude_success_and_queries Pi U U0 v hPi hU hU0 hv alpha beta ha hb hl hu
    p m zero hpm delta epsilon hd he0 he1 hinterior hc

-- Degenerate known operators, a nonpositive mesh, and an empty rare block
-- retain a bounded report without any physical or calibration hypothesis.
example {d : ℕ} (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (omega : KnownGuardedJointRecord (-1) 0 0) :
    0 ≤ knownGuardedFineAmplitudeReport (0 : Operator d) 0 v (-1) 0 (-1) omega ∧
    knownGuardedFineAmplitudeReport (0 : Operator d) 0 v (-1) 0 (-1) omega ≤ 1 :=
  known_guarded_fine_amplitude_report_total 0 0 v (-1) 0 (-1) omega

-- The finite decoder and the original target transport both tolerate an
-- actual imaginary global phase, rather than a real sign alone.
example (C B : Operator 2) :
    fineCompressedProbability C (Complex.I • B)=fineCompressedProbability C B :=
  fine_compressed_probability_phase C B Complex.I (by simp)

-- A full success-and-cost consumer at zero calibration error. It keeps the
-- literal original amplitude of I • U0, and derives the one-shot rare block.
set_option maxHeartbeats 1000000 in
example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi (Complex.I • U0) v)
    (hu : localBaseAmplitude Pi (Complex.I • U0) v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (epsilon : ℝ)
    (he0 : 0 < epsilon) (he1 : epsilon < (beta-alpha)/4) :
    let tau := alpha*epsilon/96
    let h := alpha*epsilon/60
    (239/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : KnownGuardedJointRecord 0 tau 1 =>
        |knownGuardedFineAmplitudeReport Pi U0 v 0 tau h omega-
          localBaseAmplitude Pi (Complex.I • U0) v| ≤ epsilon),
      knownGuardedJointMass Pi (Complex.I • U0) U0 v p m zero hpm 0 tau 1 omega) ∧
    (∀ r : KnownPhaseLeakageCoins 0 tau,
      (freshDataQueries (knownGuardedJointProgram Pi U0 v p m zero 0 tau 1 r) : ℝ) ≤
        18000000000/(alpha*epsilon)+5) := by
  have hphase : Complex.I ∈ unitary ℂ := by
    change star Complex.I*Complex.I=1 ∧ Complex.I*star Complex.I=1
    norm_num
  have hU : (Complex.I • U0) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Unitary.smul_mem ⟨Complex.I,hphase⟩ hU0
  have hinterior : (0 : ℝ) ≤ min alpha (1-beta)/2 :=
    div_nonneg (le_min ha.le (by linarith)) (by norm_num)
  have hresult := known_guarded_fine_amplitude_success_and_queries Pi (Complex.I • U0) U0 v
    hPi hU hU0 hv alpha beta ha hb hl hu p m zero hpm 0 epsilon (by norm_num) he0 he1
    hinterior ⟨Complex.I,by simp,by simp⟩
  have hn : rareLeakageSamples 0 (alpha*epsilon/960)=1 := by
    simp [rareLeakageSamples]
  dsimp only at hresult ⊢
  rw [hn] at hresult
  simpa only [zero_pow (by omega : 2 ≠ 0), zero_div, add_zero, mul_one_div] using hresult

-- The cost type has no U, physical, guard or calibration-goodness hypothesis.
example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (p m zero : Fin d)
    (alpha epsilon delta : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (he : 0 < epsilon) (he1 : epsilon < 1/4) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64)
    (r : KnownPhaseLeakageCoins delta (alpha*epsilon/96)) :
    (freshDataQueries (knownGuardedJointProgram Pi U0 v p m zero delta (alpha*epsilon/96)
      (max 1 (Nat.ceil (160*delta^2/(alpha*epsilon/960)^2))) r) : ℝ) ≤
      18000000000*(1/(alpha*epsilon)+delta^2/(alpha^2*epsilon^2))+5 :=
  known_guarded_fine_query_bound Pi U0 v p m zero alpha epsilon delta ha ha1 he he1 hd0 hd r

example (delta tau h : ℝ) (N : ℕ) (r : KnownPhaseLeakageCoins delta tau) :
    knownGuardedFineAmplitudeReport (0 : Operator 2) 1 (Qatlib.Foundations.PureStateMath.Ket 0) delta tau h
      (none : KnownGuardedJointRecord delta tau N) = 0 ∧
    knownGuardedJointMass (0 : Operator 2) 1 1 (Qatlib.Foundations.PureStateMath.Ket 0) 0 1 0 (by decide) delta tau N none = 1 ∧
    freshDataQueries (knownGuardedJointProgram (0 : Operator 2) 1 (Qatlib.Foundations.PureStateMath.Ket 0) 0 1 0 delta tau N r) = 0 := by
  have hg : ¬ knownCalibrationValid (0 : Operator 2) 1 (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) := by
    simp [knownCalibrationValid, localBaseAmplitude]
  refine ⟨rfl, ?_, ?_⟩
  · rw [known_guarded_joint_mass_none, ite_eq_right hg]
  · simp [knownGuardedJointProgram, hg, freshDataQueries, preparedDataQueries]

#print axioms known_guarded_fine_query_bound
#print axioms known_guarded_fine_amplitude_report_total
#print axioms known_fine_report_accuracy
#print axioms known_guarded_fine_amplitude_success_and_queries

end Qatlib.Tests.GuardedFineAmplitudeRegression
