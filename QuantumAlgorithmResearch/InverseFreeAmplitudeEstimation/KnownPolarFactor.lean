import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarQuaternionProduction
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageRecovery
import Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw.RationalPreparedLCU
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # The actual polar factor of the original calibrated compression

The reference root is the already produced positive root of B†B. Its proved
invertibility makes B S⁻¹ unitary. These are analysis objects, not oracle gates
or free inputs to the observed-record decoder.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

noncomputable def knownPolarFactor {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (delta : ℝ) : Operator 2 :=
  knownResidualCompression Pi U U0 v * (knownReferenceRoot Pi U U0 v delta)⁻¹

/-- Isometric compression preserves the same original projective calibration error. -/
theorem known_residual_compression_close {d : ℕ}
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (z : ℂ) (delta : ℝ)
    (hc : ‖U-z•U0‖ ≤ delta) :
    ‖knownResidualCompression Pi U U0 v-z•(1 : Operator 2)‖ ≤ delta := by
  let E := knownTargetFrame Pi U0 v
  have hE : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry E := known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1
  have hEE : E.conjTranspose*E = 1 := hE
  have hc0 : compress E (z • (1 : Operator d)) E = z • (1 : Operator 2) := by
    simp only [compress,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hEE]
  have hUleft : U0.conjTranspose*U0 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU0
  have hdiff : U0.conjTranspose*U-z•(1 : Operator d) = U0.conjTranspose*(U-z•U0) := by
    rw [Matrix.mul_sub,Matrix.mul_smul,hUleft]
  have hbound := weight_compress_error E hE (U0.conjTranspose*U) (z•1)
  rw [hc0,hdiff] at hbound
  apply hbound.trans
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one (adjoint_unitary hU0))).trans hc)

/-- The positive root gives an actual unitary polar factor, close to the original phase. -/
theorem known_polar_factor_contract {d : ℕ}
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
    (∃ z : ℂ, ‖z‖=1 ∧ ‖V-z•(1 : Operator 2)‖ ≤ delta+delta^2) := by
  let B := knownResidualCompression Pi U U0 v
  let S := knownReferenceRoot Pi U U0 v delta
  let V := knownPolarFactor Pi U U0 v delta
  have hs := known_reference_root_gram Pi U U0 v hPi hU hU0 hv ha ha1 delta hd hc
  have hS : S.IsHermitian := hs.1.isHermitian
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hs.2.1
  have hSS : S*S = B.conjTranspose*B := hs.2.2.1
  have hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (B*S⁻¹).conjTranspose*(B*S⁻¹)=1
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_nonsing_inv,hS.eq]
    calc
      _ = S⁻¹*(B.conjTranspose*B)*S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹*(S*S)*S⁻¹ := by rw [hSS]
      _ = 1 := by rw [← Matrix.mul_assoc S⁻¹,Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mul,Matrix.mul_nonsing_inv _ hdet]
  have hVS : V*S=B := Matrix.nonsing_inv_mul_cancel_right S B hdet
  have hdiff : V-B=V*(1-S) := by rw [Matrix.mul_sub,Matrix.mul_one,hVS]
  have hnear : ‖V-B‖ ≤ delta^2 := by
    rw [hdiff]
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one hV)).trans
    simpa only [norm_sub_rev] using hs.2.2.2
  refine ⟨hV,hVS,hnear,?_⟩
  obtain ⟨z,hz,hclose⟩ := hc
  refine ⟨z,hz,?_⟩
  calc
    ‖V-z•(1 : Operator 2)‖ ≤ ‖V-B‖+‖B-z•(1 : Operator 2)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ delta^2+delta := add_le_add hnear
      (known_residual_compression_close Pi U U0 v hPi hU0 hv ha ha1 z delta hclose)
    _ = delta+delta^2 := add_comm _ _


/-- Original calibration supplies the exact local coordinates, and the observable phases agree. -/
theorem known_polar_coordinates {d : ℕ}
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
          (polarQuaternion (Real.sqrt (1-polarVectorSq x)) x * knownReferenceRoot Pi U U0 v delta) j) := by
  have hpol := known_polar_factor_contract Pi U U0 v hPi hU hU0 hv ha ha1 delta hd hc
  have hd0 : 0 ≤ delta := (norm_nonneg _).trans hc.choose_spec.2
  have hr : delta+delta^2 ≤ 1/60 := by nlinarith
  obtain ⟨phase,x,hphase,hx,hV⟩ := polar_quaternion_of_projective_close
    (knownPolarFactor Pi U U0 v delta) hpol.1 (delta+delta^2) hr hpol.2.2.2
  have hB := hpol.2.1
  rw [hV,Matrix.smul_mul] at hB
  refine ⟨phase,x,hphase,hx,hB.symm,?_⟩
  intro j
  rw [← hB,polar_axis_product_phase_invariant _ _ _ hphase]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
