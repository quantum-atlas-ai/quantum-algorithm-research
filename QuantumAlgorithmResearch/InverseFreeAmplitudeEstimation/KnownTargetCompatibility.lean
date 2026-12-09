import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownPolarFactor
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LeakageRepairBridge
import Qatlib.Concepts.MpsAdaptation.MpsTransfer.PositivePolarFactor
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MpsAdaptation.MpsTransfer

/-! # The original residual compression has its produced polar unitary

This is analysis, not a new callable gate: the unknown compression and its
inverse factor are never passed to the physical acquisition program.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {d : ℕ}

noncomputable local instance compatibilityMatrixCStar : CStarAlgebra (Operator 2) where

/-- Compatibility names reuse the canonical physical map, not a second experiment. -/
noncomputable abbrev knownTargetLeakageMap (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :=
  knownLeakageMap Pi U U0 v

noncomputable def knownTargetLeakageGram (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) : Operator 2 :=
  (knownTargetLeakageMap Pi U U0 v).conjTranspose * knownTargetLeakageMap Pi U U0 v

/-- The entire preserved calibration range uses the canonical full-map spectrum bound. -/
theorem known_target_gram_interval (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (delta : ℝ)
    (hc : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U-z•U0‖ ≤ delta) :
    (knownTargetLeakageGram Pi U U0 v).PosSemidef ∧
    (delta^2 • (1 : Operator 2)-knownTargetLeakageGram Pi U U0 v).PosSemidef := by
  have hs := known_leakage_spectrum_bounds Pi U U0 v hPi hU0 hv ha ha1 delta hc
  have hG : (knownTargetLeakageGram Pi U U0 v).PosSemidef := hs.2.1
  have hnorm : ‖knownTargetLeakageGram Pi U U0 v‖ ≤ delta^2 := hs.2.2.1
  have hb := (CStarAlgebra.norm_le_iff_le_algebraMap
    (knownTargetLeakageGram Pi U U0 v) (sq_nonneg delta) hG.nonneg).mp hnorm
  refine ⟨hG, ?_⟩
  change knownTargetLeakageGram Pi U U0 v ≤ delta^2 • (1 : Operator 2)
  simpa only [Algebra.algebraMap_eq_smul_one] using hb


/-- The analysis root squares to the actual compression Gram, not a substitute matrix. -/
theorem known_target_positive_factor (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (delta : ℝ) (hd : delta^2 < 1)
    (hc : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U-z•U0‖ ≤ delta) :
    let S := positiveComplementSqrt (knownTargetLeakageGram Pi U U0 v)
    S.PosSemidef ∧
    S*S=(knownResidualCompression Pi U U0 v).conjTranspose * knownResidualCompression Pi U U0 v ∧
    (S-Real.sqrt (1-delta^2) • (1 : Operator 2)).PosSemidef ∧ ‖S-1‖ ≤ delta^2 := by
  have hG := known_target_gram_interval Pi U U0 v hPi hU0 hv ha ha1 delta hc
  have hS := positive_complement_sqrt_bounds _ (delta^2) (sq_nonneg delta) hd hG.1 hG.2
  have hB := known_target_residual_gram Pi U U0 v hPi hU0 hv ha ha1 hU
  have hB' : (knownResidualCompression Pi U U0 v).conjTranspose * knownResidualCompression Pi U U0 v +
      knownTargetLeakageGram Pi U U0 v = 1 := by
    simpa only [knownTargetLeakageGram, knownTargetLeakageMap, knownLeakageMap, Matrix.mul_assoc] using hB
  exact ⟨hS.1, hS.2.1.trans (by rw [← hB']; abel), hS.2.2.1, hS.2.2.2.2⟩


/-- Original physical data discharge every factorization and invertibility premise. -/
theorem known_target_polar_factor (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (delta : ℝ) (hd : delta^2 < 1)
    (hc : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U-z•U0‖ ≤ delta) :
    let B := knownResidualCompression Pi U U0 v
    let G := knownTargetLeakageGram Pi U U0 v
    let S := positiveComplementSqrt G
    let V := polarUnitaryFromGram B G
    V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V*S=B ∧ ‖S⁻¹‖ ≤ 1/(1-delta^2) := by
  have hG := known_target_gram_interval Pi U U0 v hPi hU0 hv ha ha1 delta hc
  have hS := known_target_positive_factor Pi U U0 v hPi hU hU0 hv ha ha1 delta hd hc
  have hs := positive_complement_sqrt_bounds _ (delta^2) (sq_nonneg delta) hd hG.1 hG.2
  have hp := positive_polar_factor (knownResidualCompression Pi U U0 v)
    (knownTargetLeakageGram Pi U U0 v) (delta^2) (sq_nonneg delta) hd hG.1 hG.2
    (hS.2.1.symm.trans hs.2.1)
  exact ⟨hp.1, hp.2, (positive_complement_sqrt_inverse _ (delta^2)
    (sq_nonneg delta) hd hG.1 hG.2).2⟩


/-- The same full-space error controls the compression on the produced frame. -/
theorem known_target_compression_error (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (z : ℂ) :
    ‖knownResidualCompression Pi U U0 v-z • (1 : Operator 2)‖ ≤ ‖U-z•U0‖ :=
  known_residual_compression_close Pi U U0 v hPi hU0 hv ha ha1 z ‖U-z•U0‖ le_rfl


/-- Projective locality of the produced polar unitary follows from the original
calibration and its positive factor, without an unknown-coordinate promise. -/
theorem known_target_polar_locality (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1)
    (delta : ℝ) (hd : delta^2 < 1)
    (hc : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U-z•U0‖ ≤ delta) :
    let B := knownResidualCompression Pi U U0 v
    let V := polarUnitaryFromGram B (knownTargetLeakageGram Pi U U0 v)
    ∃ z : ℂ, ‖z‖=1 ∧ ‖B-z • (1 : Operator 2)‖ ≤ delta ∧
      ‖V-z • (1 : Operator 2)‖ ≤ delta+delta^2 := by
  let B := knownResidualCompression Pi U U0 v
  let S := positiveComplementSqrt (knownTargetLeakageGram Pi U U0 v)
  let V := polarUnitaryFromGram B (knownTargetLeakageGram Pi U U0 v)
  have hp := known_target_polar_factor Pi U U0 v hPi hU hU0 hv ha ha1 delta hd hc
  have hs := known_target_positive_factor Pi U U0 v hPi hU hU0 hv ha ha1 delta hd hc
  have he : V-B=V*(1-S) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    exact congrArg (fun A : Operator 2 => V-A) hp.2.1.symm
  have hVB : ‖V-B‖ ≤ delta^2 := by
    rw [he]
    exact ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one hp.1))).trans
      (by simpa only [norm_sub_rev] using hs.2.2.2)
  obtain ⟨z, hz, hclose⟩ := hc
  have hB : ‖B-z • (1 : Operator 2)‖ ≤ delta :=
    (known_target_compression_error Pi U U0 v hPi hU0 hv ha ha1 z).trans hclose
  refine ⟨z, hz, hB, ?_⟩
  calc
    _ = ‖(V-B)+(B-z • (1 : Operator 2))‖ := by congr 1; abel
    _ ≤ ‖V-B‖+‖B-z • (1 : Operator 2)‖ := norm_add_le _ _
    _ ≤ delta^2+delta := add_le_add hVB hB
    _ = _ := add_comm _ _

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
