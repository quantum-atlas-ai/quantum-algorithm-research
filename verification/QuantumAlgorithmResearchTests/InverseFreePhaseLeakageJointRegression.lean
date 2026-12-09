import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarFiniteDecoder
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarPhaseInverse
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarPhaseArgument
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownPolarFactor
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageRecovery
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownPhaseLeakageProtocol
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageGram
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.HhlAlgorithms.Postselection

set_option autoImplicit false
namespace Qatlib.Tests.InverseFreePhaseLeakageJointRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- Complete frozen original-promise type: all three phases, all five actual measurements,
-- the same whole-register Born law, and maximum cost on every classical coin path.
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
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
        ≤ 1800000*(1/tau+delta^2/tau^2)+5+800*delta^2/kappa^2) :=
  known_phase_leakage_success_and_queries Pi U U0 v hPi hU hU0 hv alpha beta ha hb hl hu
    p m zero hpm delta tau kappa hd ht0 ht1 hk hinterior hc

-- The joint experiment is physically normalized and unitary for every coin path.
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (N : ℕ)
    (r : KnownPhaseLeakageCoins delta tau) :
    (∑ omega, knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega) = 1 ∧
    evaluateFresh U 1 (knownPhaseLeakageProgram Pi U0 v p m zero delta tau N r) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (knownPhaseLeakageSize delta tau N)) ℂ :=
  ⟨known_phase_leakage_mass_sum Pi U U0 v hPi hU hU0 hv ha ha1 p m zero hpm delta tau N,
    known_phase_leakage_unitary Pi U U0 v hPi hU hU0 hv ha ha1 p m zero hpm delta tau N r⟩

-- Raw coin/readout factorization is a theorem for arbitrary U, not a calibration input.
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (N : ℕ)
    (omega : KnownPhaseLeakageRecord delta tau N) :
    knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega =
      (∏ j : Fin 3, fiveRepeatedMass (knownTargetAxisBasis Pi U0 v p m j)
        U U0 p m zero hpm 3 delta tau (omega.1 j)) *
      knownLeakageBatchMass Pi U U0 v zero N omega.2 :=
  known_phase_leakage_mass_product Pi U U0 v p m zero hpm delta tau N omega

-- Empty rare blocks and every bad/impossible complete record are still represented.
example (delta tau : ℝ) (omega : KnownPhaseLeakageRecord delta tau 0) :
    (knownPhaseLeakageRecordsEquiv delta tau 0).symm
      (knownPhaseLeakageRecordsEquiv delta tau 0 omega) = omega := Equiv.symm_apply_apply _ _
example (delta tau : ℝ) (N : ℕ)
    (omega : Fin (knownPhaseLeakageSize delta tau N) → Bool) :
    knownPhaseLeakageRecordsEquiv delta tau N
      ((knownPhaseLeakageRecordsEquiv delta tau N).symm omega) = omega := Equiv.apply_symm_apply _ _

-- The mixed instrumentation retains the distinct fifth projector, rather than a Ramsey effect.
example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m : Fin d) (hpm : p ≠ m) (delta tau : ℝ) (b : Bool) :
    knownPhaseLeakageSlotKraus Pi U0 v p m hpm delta tau 1
      (.inr (finProdFinEquiv ((4 : Fin 5),(0 : Fin 1)))) b =
      leakageKraus (knownFifthProjector Pi U0 v) b := by
  simp [knownPhaseLeakageSlotKraus, knownLeakageProjector]

-- Increasing only rare repetitions changes the literal whole-program ledger by exactly five per shot.
example {d : ℕ} (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m zero : Fin d) (delta tau : ℝ) (r : KnownPhaseLeakageCoins delta tau) (N : ℕ) :
    freshDataQueries (knownPhaseLeakageProgram Pi U0 v p m zero delta tau (N+1) r) =
      freshDataQueries (knownPhaseLeakageProgram Pi U0 v p m zero delta tau N r)+5 := by
  rw [known_phase_leakage_queries, known_phase_leakage_queries]
  omega

#print axioms known_phase_leakage_mass_product
#print axioms known_phase_leakage_success_and_queries
#print axioms known_phase_leakage_readout_complete
-- Independently bind the full frozen G48 same-record Gram/fifth contract.
example
    {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : beta < 1)
    (hl : alpha ≤ localBaseAmplitude Pi U v) (hu : localBaseAmplitude Pi U v ≤ beta)
    (p m zero : Fin d) (hpm : p ≠ m) (delta tau kappa : ℝ)
    (hd : delta ≤ 1/32) (ht0 : 0 < tau) (ht1 : tau < 1/4) (hk : 0 < kappa)
    (hinterior : delta ≤ min alpha (1-beta)/2)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    let N := rareLeakageSamples delta kappa
    let F := knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v
    (239/256 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : KnownPhaseLeakageRecord delta tau N =>
        (∀ j, |fiveConfidentEstimate delta tau (omega.1 j)-
          (polarAxisProduct (knownResidualCompression Pi U U0 v) j).arg| ≤ tau) ∧
        spectralFrobenius (knownLeakageGram omega.2-F.conjTranspose*F) ≤ 3*Real.sqrt 2*kappa ∧
        ‖knownLeakageGram omega.2-F.conjTranspose*F‖ ≤ 4*kappa ∧
        |knownLeakageReport omega.2 4-knownLeakageProbability Pi U U0 v zero 4| ≤ kappa),
      knownPhaseLeakageMass Pi U U0 v p m zero hpm delta tau N omega) ∧
    (∀ r : KnownPhaseLeakageCoins delta tau,
      (freshDataQueries (knownPhaseLeakageProgram Pi U0 v p m zero delta tau N r) : ℝ)
        ≤ 1800000*(1/tau+delta^2/tau^2)+5+800*delta^2/kappa^2) :=
  known_phase_gram_success_and_queries Pi U U0 v hPi hU hU0 hv alpha beta ha hb hl hu
    p m zero hpm delta tau kappa hd ht0 ht1 hk hinterior hc

#print axioms known_phase_gram_success_and_queries

-- Independently bind the pre-implementation G53 contracts.
example {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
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
        ≤ 1800000*(1/tau+delta^2/tau^2)+5+800*delta^2/kappa^2) :=
  known_phase_root_success_and_queries Pi U U0 v hPi hU hU0 hv alpha beta ha hb hl hu p m zero hpm delta tau kappa hd ht0 ht1 hk hinterior hc

#print axioms known_phase_root_success_and_queries


-- Full frozen production contracts: coordinates are derived from original inputs.
example {d : ℕ}
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (z : ℂ) (delta : ℝ)
    (hc : ‖U-z•U0‖ ≤ delta) :
    ‖knownResidualCompression Pi U U0 v-z•(1 : Operator 2)‖ ≤ delta :=
  known_residual_compression_close Pi U U0 v hPi hU0 hv ha ha1 z delta hc

#print axioms known_residual_compression_close

example {d : ℕ}
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (delta : ℝ) (hd : delta ≤ 1/64)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    let V := knownPolarFactor Pi U U0 v delta
    let S := knownReferenceRoot Pi U U0 v delta
    V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    V*S = knownResidualCompression Pi U U0 v ∧
    ‖V-knownResidualCompression Pi U U0 v‖ ≤ delta^2 ∧
    (∃ z : ℂ, ‖z‖=1 ∧ ‖V-z•(1 : Operator 2)‖ ≤ delta+delta^2) :=
  known_polar_factor_contract Pi U U0 v hPi hU hU0 hv ha ha1 delta hd hc

#print axioms known_polar_factor_contract

example (V : Operator 2)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (rho : ℝ) (hr : rho ≤ 1/60)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖V-z•(1 : Operator 2)‖ ≤ rho) :
    ∃ (phase : ℂ) (x : Fin 3 → ℝ),
      ‖phase‖=1 ∧ polarVectorSq x ≤ 1/64 ∧
      V = phase • polarQuaternion (Real.sqrt (1-polarVectorSq x)) x :=
  polar_quaternion_of_projective_close V hV rho hr hc

#print axioms polar_quaternion_of_projective_close

example {d : ℕ}
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (delta : ℝ) (hd : delta ≤ 1/64)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    ∃ (phase : ℂ) (x : Fin 3 → ℝ),
      ‖phase‖=1 ∧ polarVectorSq x ≤ 1/64 ∧
      knownResidualCompression Pi U U0 v = phase •
        (polarQuaternion (Real.sqrt (1-polarVectorSq x)) x * knownReferenceRoot Pi U U0 v delta) ∧
      (∀ j, polarAxisProduct (knownResidualCompression Pi U U0 v) j =
        polarAxisProduct
          (polarQuaternion (Real.sqrt (1-polarVectorSq x)) x * knownReferenceRoot Pi U U0 v delta) j) :=
  known_polar_coordinates Pi U U0 v hPi hU hU0 hv ha ha1 delta hd hc

#print axioms known_polar_coordinates


-- A non-real global phase is allowed at zero calibration error.
private theorem phaseI_unitary : (Complex.I • (1 : Operator 2)) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  simp [smul_smul]

example : ∃ (phase : ℂ) (x : Fin 3 → ℝ),
    ‖phase‖=1 ∧ polarVectorSq x ≤ 1/64 ∧
    Complex.I • (1 : Operator 2) = phase • polarQuaternion (Real.sqrt (1-polarVectorSq x)) x := by
  exact polar_quaternion_of_projective_close _ phaseI_unitary 0 (by norm_num)
    ⟨Complex.I,by simp,by simp⟩

private noncomputable def smallAxisVector (j k : Fin 3) : ℝ := if k=j then 256/16385 else 0

-- A genuine nonzero rotation about each physical Pauli axis, with an imaginary global phase.
example (j : Fin 3) : ∃ (phase : ℂ) (x : Fin 3 → ℝ),
    ‖phase‖=1 ∧ polarVectorSq x ≤ 1/64 ∧
    Complex.I • polarQuaternion (16383/16385) (smallAxisVector j) =
      phase • polarQuaternion (Real.sqrt (1-polarVectorSq x)) x := by
  have hnorm : (16383/16385 : ℝ)^2+polarVectorSq (smallAxisVector j)=1 := by
    fin_cases j <;> norm_num [polarVectorSq,smallAxisVector,Fin.sum_univ_succ]
  have hQ := polar_quaternion_unitary (16383/16385) (smallAxisVector j) hnorm
  have hphase : Complex.I ∈ unitary ℂ := by
    change star Complex.I*Complex.I=1 ∧ Complex.I*star Complex.I=1
    norm_num
  have hV : (Complex.I • polarQuaternion (16383/16385) (smallAxisVector j)) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := Unitary.smul_mem ⟨Complex.I,hphase⟩ hQ
  have hP : pauliMatrix j ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose,pauliMatrix_conjTranspose,pauliMatrix_mul_self]
  have hPn := l2_norm_unitary_le_one hP
  have ho : pauliObservable 0 (smallAxisVector j)=(256/16385 : ℂ) • pauliMatrix j := by
    simp [pauliObservable,smallAxisVector,ite_smul]
    ext i k
    norm_num [Matrix.smul_apply,smul_eq_mul]
  have he : polarQuaternion (16383/16385) (smallAxisVector j)-1 =
      ((16383/16385 : ℂ)-1) • (1 : Operator 2)+Complex.I • ((256/16385 : ℂ) • pauliMatrix j) := by
    rw [polarQuaternion,ho,sub_smul,one_smul]
    push_cast
    abel
  have hclose : ‖polarQuaternion (16383/16385) (smallAxisVector j)-1‖ ≤ (1/60 : ℝ) := by
    rw [he]
    calc
      _ ≤ ‖((16383/16385 : ℂ)-1) • (1 : Operator 2)‖+
          ‖Complex.I • ((256/16385 : ℂ) • pauliMatrix j)‖ := norm_add_le _ _
      _ = 2/16385+(256/16385)*‖pauliMatrix j‖ := by norm_num [norm_smul]
      _ ≤ 1/60 := by linarith
  apply polar_quaternion_of_projective_close _ hV (1/60) le_rfl
  refine ⟨Complex.I,by simp,?_⟩
  rw [← smul_sub,norm_smul,Complex.norm_I,one_mul]
  exact hclose


-- G51 foundations use the Euclidean norm, including simultaneous nonzero coordinates.
example : ‖WithLp.toLp 2 (![1,1,1] : Fin 3 → ℝ)‖^2 = (3 : ℝ) := by
  norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]

example : ‖polarQuaternion 0 ![1,1,1]‖^2 = (3 : ℝ) := by
  rw [polar_quaternion_norm_sq]
  norm_num [polarVectorSq,Fin.sum_univ_succ]

example (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    |Real.sqrt (1-‖x‖^2)-Real.sqrt (1-‖y‖^2)| ≤ (1/7)*‖x-y‖ ∧
    ‖polarCoordinateUnitary x-polarCoordinateUnitary y‖ ≤ (8/7)*‖x-y‖ :=
  ⟨polar_coordinate_sqrt_lipschitz x y hx hy,polar_coordinate_unitary_lipschitz x y hx hy⟩

example : |(Real.arctan (1/7)-1/7)-(Real.arctan (-(1/7))+(1/7))| ≤ (1/49)*|1/7+(1/7 : ℝ)| := by
  simpa only [sub_neg_eq_add] using
    polar_arctan_remainder_lipschitz (1/7) (-(1/7)) (by norm_num) (by norm_num)

example : ((1+Complex.I)/(1-Complex.I)).arg=(1+Complex.I).arg-(1-Complex.I).arg :=
  polar_arg_div_right_half _ _ (by norm_num) (by norm_num)

example (z w : ℂ) (hz : ‖z-1‖ ≤ 1/56) (hw : ‖w-1‖ ≤ 1/56) :
    |z.arg-w.arg| ≤ (3136/3025)*‖z-w‖ := polar_arg_lipschitz_near_one z w hz hw

#print axioms polar_quaternion_norm_sq
#print axioms polar_coordinate_unitary_lipschitz
#print axioms polar_arctan_remainder_lipschitz
#print axioms polar_arg_div_right_half
#print axioms polar_arg_lipschitz_near_one


-- Independently bind all three complete G51 contracts frozen before implementation.
example (S : Operator 2) (hS : S.IsHermitian)
    (hs : ‖S-1‖ ≤ 1/64) (x y : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    (3/2)*‖x-y‖ ≤ ‖polarPhaseMap S x-polarPhaseMap S y‖ ∧
    ‖polarPhaseMap S x-polarPhaseMap S y‖ ≤ (5/2)*‖x-y‖ :=
  polar_phase_local_bilipschitz S hS hs x y hx hy

#print axioms polar_phase_local_bilipschitz

example (S T : Operator 2)
    (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hs : ‖S-1‖ ≤ 1/64) (ht : ‖T-1‖ ≤ 1/64)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) :
    ‖polarPhaseMap S x-polarPhaseMap T x‖ ≤ 5*‖S-T‖ :=
  polar_phase_root_perturbation S T hS hT hs ht x hx

#print axioms polar_phase_root_perturbation

example (S T : Operator 2)
    (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hs : ‖S-1‖ ≤ 1/64) (ht : ‖T-1‖ ≤ 1/64)
    (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    ‖polarCoordinateUnitary x*S-polarCoordinateUnitary y*T‖ ≤
      ‖polarPhaseMap S x-polarPhaseMap T y‖+5*‖S-T‖ :=
  polar_phase_matrix_inverse S T hS hT hs ht x y hx hy

#print axioms polar_phase_matrix_inverse


private noncomputable def perturbedRoot (j : Fin 3) : Operator 2 :=
  1+(1/128 : ℂ) • pauliMatrix j
private theorem perturbedRootHermitian (j : Fin 3) : (perturbedRoot j).IsHermitian := by
  change (perturbedRoot j).conjTranspose=perturbedRoot j
  norm_num [perturbedRoot,pauliMatrix_conjTranspose]
private theorem perturbedRootNear (j : Fin 3) : ‖perturbedRoot j-1‖ ≤ (1/64 : ℝ) := by
  have hp : pauliMatrix j ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose,pauliMatrix_conjTranspose,pauliMatrix_mul_self]
  have hn := l2_norm_unitary_le_one hp
  have he : ‖perturbedRoot j-1‖=(1/128)*‖pauliMatrix j‖ := by
    norm_num [perturbedRoot,norm_smul]
  rw [he]
  linarith

-- Near-identity roots with X and imaginary Y entries actually fail to commute.
example : ¬ Commute (perturbedRoot 0) (perturbedRoot 1) := by
  intro h
  have he := congrArg (fun A : Operator 2 => (A 0 0).im) h.eq
  norm_num [perturbedRoot,Matrix.mul_apply,Fin.sum_univ_two,pauliMatrix,pauliX,pauliY] at he

example (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) :
    ‖polarCoordinateUnitary x*perturbedRoot 0-polarCoordinateUnitary y*perturbedRoot 1‖ ≤
      ‖polarPhaseMap (perturbedRoot 0) x-polarPhaseMap (perturbedRoot 1) y‖+
        5*‖perturbedRoot 0-perturbedRoot 1‖ :=
  polar_phase_matrix_inverse _ _ (perturbedRootHermitian 0) (perturbedRootHermitian 1)
    (perturbedRootNear 0) (perturbedRootNear 1) x y hx hy

-- The lower bound gives actual injectivity on the entire closed ball.
example (S : Operator 2) (hS : S.IsHermitian) (hs : ‖S-1‖ ≤ 1/64)
    (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8)
    (he : polarPhaseMap S x=polarPhaseMap S y) : x=y := by
  have h := (polar_phase_local_bilipschitz S hS hs x y hx hy).1
  rw [he,sub_self,norm_zero] at h
  have hn : ‖x-y‖=0 := by nlinarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)


-- Full G52 types: the fixed net and first argmin are produced internally.
example (T : Operator 2) (theta : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    ‖polarFiniteCoordinate T theta h‖ ≤ 1/8 ∧
    (∀ i : Fin (polarNet h).card,
      ‖polarPhaseMap T (polarFiniteCoordinate T theta h)-theta‖ ≤
        ‖polarPhaseMap T (polarNetPoint h i)-theta‖) ∧
    (∀ i : Fin (polarNet h).card,
      ‖polarPhaseMap T (polarNetPoint h i)-theta‖ =
        ‖polarPhaseMap T (polarFiniteCoordinate T theta h)-theta‖ →
      polarDecoderIndex T theta h ≤ i) :=
  polar_finite_decoder_total T theta h

#print axioms polar_finite_decoder_total

example (S T : Operator 2)
    (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hs : ‖S-1‖ ≤ 1/64) (ht : ‖T-1‖ ≤ 1/64)
    (x theta : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8)
    (h sigma nu : ℝ) (hh : 0 < h) (hsigma : 0 ≤ sigma) (hnu : 0 ≤ nu)
    (hroot : ‖S-T‖ ≤ sigma) (hphase : ‖theta-polarPhaseMap S x‖ ≤ nu) :
    ‖polarFiniteDecoder T theta h-polarCoordinateUnitary x*S‖ ≤
      (5/2)*h+10*sigma+2*nu :=
  polar_finite_decoder_accuracy S T hS hT hs ht x theta hx h sigma nu hh hsigma hnu hroot hphase

#print axioms polar_finite_decoder_accuracy


-- Nonpositive precision and arbitrary bad data still give the specified fixed output.
example (T : Operator 2) (theta : EuclideanSpace ℝ (Fin 3)) (h : ℝ) (hh : h ≤ 0) :
    polarFiniteDecoder T theta h=T := by
  rw [polarFiniteDecoder,polar_finite_coordinate_nonpos T theta h hh]
  simp [polarCoordinateUnitary,polarQuaternion,pauliObservable]

private theorem zero_phase_map (x : EuclideanSpace ℝ (Fin 3)) : polarPhaseMap 0 x=0 := by
  ext j
  simp [polarPhaseMap,polarAxisProduct]

-- A zero root makes every candidate tie: even here the actual decoder selects index zero.
example (theta : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    polarDecoderIndex 0 theta h=⟨0,polar_net_card_pos h⟩ := by
  have hfirst := (polar_finite_decoder_total 0 theta h).2.2 ⟨0,polar_net_card_pos h⟩
    (by simp only [zero_phase_map])
  exact le_antisymm hfirst (Nat.zero_le _)

-- Noncommuting known roots and exact phase data leave only net and root errors.
example (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 1/8) (h : ℝ) (hh : 0 < h) :
    ‖polarFiniteDecoder (perturbedRoot 1) (polarPhaseMap (perturbedRoot 0) x) h-
      polarCoordinateUnitary x*perturbedRoot 0‖ ≤
      (5/2)*h+10*‖perturbedRoot 0-perturbedRoot 1‖ := by
  simpa only [mul_zero,add_zero] using polar_finite_decoder_accuracy _ _
    (perturbedRootHermitian 0) (perturbedRootHermitian 1) (perturbedRootNear 0) (perturbedRootNear 1)
    x (polarPhaseMap (perturbedRoot 0) x) hx h ‖perturbedRoot 0-perturbedRoot 1‖ 0
    hh (norm_nonneg _) (by norm_num) le_rfl (by simp)

end Qatlib.Tests.InverseFreePhaseLeakageJointRegression
