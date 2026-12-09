import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownLeakageRecovery
import Qatlib.Concepts.MpsAdaptation.MpsTransfer.PositiveComplementSqrt
import Qatlib.Concepts.MpsAdaptation.MpsTransfer.PositiveIntervalRepair
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MpsAdaptation.MpsTransfer

/-! # Compatibility of the spectral and positive-functional-calculus roots

The canonical spectral estimator is unchanged. Its exact positive square
identity identifies it with the preserved CFC construction. This is a bridge
between proved producers, not an assumed root-correctness certificate.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Spectral construction and the actual CFC positive root agree on every raw report. -/
theorem leakage_root_eq_positive_complement (T : Operator 2) (hT : T.IsHermitian)
    (delta : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) :
    leakageRoot delta T hT = positiveComplementSqrt (leakageRepair delta T hT) := by
  symm
  exact CFC.sqrt_unique (leakageRoot_mul_self T hT delta hd0 hd)
    (leakageRoot_posSemidef T hT delta).nonneg

/-- In particular the observed spectral root is the CFC root of the same repaired Gram. -/
theorem known_leakage_root_eq_positive_complement {N : ℕ}
    (omega : Fin 5 → Fin N → Bool) (delta : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) :
    knownLeakageRoot delta omega = positiveComplementSqrt (knownLeakageRepair delta omega) :=
  leakage_root_eq_positive_complement _ _ delta hd0 hd

/-- On the original calibration event, the reference is the true untruncated Gram root. -/
theorem known_reference_root_eq_positive_complement {d : ℕ}
    (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (delta : ℝ) (hd : delta ≤ 1/64)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    knownReferenceRoot Pi U U0 v delta = positiveComplementSqrt
      ((knownLeakageMap Pi U U0 v).conjTranspose * knownLeakageMap Pi U U0 v) := by
  have hs := known_leakage_spectrum_bounds Pi U U0 v hPi hU0 hv ha ha1 delta hc
  have hd0 : 0 ≤ delta := (norm_nonneg _).trans hs.1
  unfold knownReferenceRoot
  rw [leakage_root_eq_positive_complement _ _ delta hd0 hd]
  congr 1
  exact leakageRepair_eq_self _ _ delta (fun i => (hs.2.2.2 i).1) (fun i => (hs.2.2.2 i).2)

/-- The alternative affine repair consumes the same canonical observed bits. -/
noncomputable def knownLeakageAffineRepair {N : ℕ} (delta kappa : ℝ)
    (omega : Fin 5 → Fin N → Bool) : Operator 2 :=
  positiveIntervalRepair (knownLeakageGram omega) (delta^2) (4*kappa)

/-- Bad observations also give a bounded positive matrix; no accuracy premise is needed. -/
theorem known_leakage_affine_repair_mem {N : ℕ} (omega : Fin 5 → Fin N → Bool)
    (delta kappa : ℝ) (hk : 0 < kappa) :
    (knownLeakageAffineRepair delta kappa omega).PosSemidef ∧
    (delta^2 • (1 : Operator 2)-knownLeakageAffineRepair delta kappa omega).PosSemidef :=
  positive_interval_repair_mem _ _ _ (sq_nonneg delta) (by positivity)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
