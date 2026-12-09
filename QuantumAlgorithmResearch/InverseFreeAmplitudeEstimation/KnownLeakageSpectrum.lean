import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownTargetLeakage
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation
import Mathlib.Analysis.Matrix.PosDef
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Spectral bounds for the original target's actual leakage Gram

The known target frame and its complement are produced from `Pi`, `U0`, and
`v`. Their isometry and annihilation identities transport projective
calibration to the rectangular leakage map. Positivity and spectral bounds
then concern its actual Gram, without assuming that the unknown `U` is
unitary or supplying any frame, norm, or spectral certificate.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

/-- The actual leakage Gram has spectrum in the calibration interval.
The bound is derived from original known data, including the nondegenerate
guard required to produce the isometric frame. -/
theorem known_leakage_spectrum_bounds
    {d : ℕ} (Pi U U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (delta : ℝ)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z•U0‖ ≤ delta) :
    let F := knownTargetComplement Pi U0 v * U0.conjTranspose * U * knownTargetFrame Pi U0 v
    ‖F‖ ≤ delta ∧ (F.conjTranspose*F).PosSemidef ∧
    ‖F.conjTranspose*F‖ ≤ delta^2 ∧
    (∀ i,
      0 ≤ orderedHermitianValues (Matrix.isHermitian_conjTranspose_mul_self F) i ∧
      orderedHermitianValues (Matrix.isHermitian_conjTranspose_mul_self F) i ≤ delta^2) := by
  let E := knownTargetFrame Pi U0 v
  let P0 := knownTargetComplement Pi U0 v
  let F := P0 * U0.conjTranspose * U * E
  change ‖F‖ ≤ delta ∧ (F.conjTranspose*F).PosSemidef ∧
    ‖F.conjTranspose*F‖ ≤ delta^2 ∧
    (∀ i, 0 ≤ orderedHermitianValues (Matrix.isHermitian_conjTranspose_mul_self F) i ∧
      orderedHermitianValues (Matrix.isHermitian_conjTranspose_mul_self F) i ≤ delta^2)
  have hE : E.conjTranspose*E = 1 :=
    known_target_frame_isometry Pi U0 v hPi hU0 hv ha ha1
  have hP : IsOrthogonalProjector P0 :=
    known_target_complement_valid Pi U0 v hPi hU0 hv ha ha1
  have hPE : P0*E = 0 :=
    known_target_complement_kills Pi U0 v hPi hU0 hv ha ha1
  have hleft : U0.conjTranspose*U0 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU0
  obtain ⟨z, _, hc⟩ := hc
  have hzero : P0*U0.conjTranspose*(z•U0)*E = 0 := by
    calc
      P0*U0.conjTranspose*(z•U0)*E = z • (P0*(U0.conjTranspose*U0)*E) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hleft, Matrix.mul_one, hPE, smul_zero]
  have hresidual : P0*U0.conjTranspose*(U-z•U0)*E = F := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hzero, sub_zero]
  have hPnorm : ‖P0‖ ≤ 1 := IsStarProjection.norm_le P0 hP
  have hUnorm : ‖U0.conjTranspose‖ ≤ 1 :=
    l2_norm_unitary_le_one (Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0)
  have hEnorm : ‖E‖ ≤ 1 := isometry_norm_le hE
  have hFnorm : ‖F‖ ≤ delta := by
    rw [← hresidual]
    calc
      ‖P0*U0.conjTranspose*(U-z•U0)*E‖ ≤
          ‖P0*U0.conjTranspose*(U-z•U0)‖*‖E‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖P0*U0.conjTranspose*(U-z•U0)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hEnorm
      _ ≤ ‖P0*U0.conjTranspose‖*‖U-z•U0‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖P0‖*‖U0.conjTranspose‖)*‖U-z•U0‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1*1)*‖U-z•U0‖ := by gcongr
      _ ≤ delta := by simpa only [one_mul] using hc
  have hPSD : (F.conjTranspose*F).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self F
  have hGramnorm : ‖F.conjTranspose*F‖ ≤ delta^2 := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg F) hFnorm 2
  refine ⟨hFnorm, hPSD, hGramnorm, ?_⟩
  intro i
  let hH := Matrix.isHermitian_conjTranspose_mul_self F
  have hlo : 0 ≤ orderedHermitianValues hH i := by
    simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply,
      orderedHermitianValues] using
      Matrix.eigenvalues_conjTranspose_mul_self_nonneg F
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))) :
          Fin (Fintype.card (Fin 2)) ≃ Fin 2) i)
  have hbound : ‖(F.conjTranspose*F).toEuclideanLin (orderedHermitianBasis hH i)‖ ≤
      ‖F.conjTranspose*F‖*‖orderedHermitianBasis hH i‖ :=
    Matrix.l2_opNorm_mulVec (F.conjTranspose*F) (orderedHermitianBasis hH i)
  rw [orderedHermitianBasis_action hH] at hbound
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, OrthonormalBasis.norm_eq_one,
    mul_one] at hbound
  exact ⟨hlo, (le_abs_self _).trans (hbound.trans hGramnorm)⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
