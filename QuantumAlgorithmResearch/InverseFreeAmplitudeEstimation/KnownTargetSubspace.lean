import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.KnownGradientFrame
import QuantumAlgorithmResearch.InvFreeAmpRate.PhaseEstimation.PairPrepare
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open QuantumAlgorithmResearch.InvFreeAmpRate.PhaseEstimation

/-! # The known two-dimensional invariant target space

The frame and compressed observable are computed only from Pi, U0 and v.
Nondegeneracy is the known classical guard. Invariance and the complementary
leakage projector are derived, not supplied as certificates by a caller.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

noncomputable def knownTargetOperator (Pi U0 : Operator d) : Operator d :=
  U0.conjTranspose * Pi * U0
noncomputable def knownTargetFrame (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    Matrix (Fin d) (Fin 2) ℂ :=
  fun i j => if j = 0 then v i else localGradientDirection Pi U0 v i
noncomputable def knownTargetCompression (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) : Operator 2 :=
  let a : ℂ := localBaseAmplitude Pi U0 v
  let s : ℂ := Real.sqrt (1-(localBaseAmplitude Pi U0 v)^2)
  !![a^2, a*s; a*s, s^2]
noncomputable def knownTargetBasis (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (p m : Fin d) : Operator d :=
  QuantumAlgorithmResearch.InvFreeAmpRate.PhaseEstimation.pairPrepare v (localGradientDirection Pi U0 v) p m

/-- The pulled-back original observable is a genuine orthogonal projector. -/
theorem known_target_operator_projector (Pi U0 : Operator d)
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsOrthogonalProjector (knownTargetOperator Pi U0) := by
  have hU : U0 * U0.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hU0
  constructor
  · calc
      _ = U0.conjTranspose * (Pi * (U0 * U0.conjTranspose) * Pi) * U0 := by
        simp only [knownTargetOperator, Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, hPi.1]; rfl
  · change (U0.conjTranspose * Pi * U0).conjTranspose = U0.conjTranspose * Pi * U0
    have hP : Pi.conjTranspose = Pi := hPi.2
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP, Matrix.mul_assoc]

/-- Normalized input columns are derived from the original known data. -/
theorem known_target_frame_isometry (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) :
    (knownTargetFrame Pi U0 v).conjTranspose * knownTargetFrame Pi U0 v = 1 := by
  obtain ⟨hw, hvw⟩ := local_gradient_direction_geometry d Pi U0 v hPi hU0 hv ha ha1
  have hvv := (normalized_iff_inner_self v).mp hv
  have hww := (normalized_iff_inner_self _).mp hw
  have hwv : Qatlib.Foundations.PureStateMath.Inner (localGradientDirection Pi U0 v) v = 0 := by
    rw [Qatlib.Foundations.PureStateMath.BornBridge.inner_conj_symm, hvw, map_zero]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [knownTargetFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, Qatlib.Foundations.PureStateMath.Inner, dotProduct] using hvv
  · simpa [knownTargetFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, Qatlib.Foundations.PureStateMath.Inner, dotProduct] using hvw
  · simpa [knownTargetFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, Qatlib.Foundations.PureStateMath.Inner, dotProduct] using hwv
  · simpa [knownTargetFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, Qatlib.Foundations.PureStateMath.Inner, dotProduct] using hww

/-- A full known unitary with the two desired columns, not an assumed extension. -/
theorem known_target_basis_columns (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (ha : 0 < localBaseAmplitude Pi U0 v)
    (ha1 : localBaseAmplitude Pi U0 v < 1) (p m : Fin d) (hpm : p ≠ m) :
    knownTargetBasis Pi U0 v p m ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
    knownTargetBasis Pi U0 v p m *ᵥ Qatlib.Foundations.PureStateMath.Ket p = v ∧
    knownTargetBasis Pi U0 v p m *ᵥ Qatlib.Foundations.PureStateMath.Ket m = localGradientDirection Pi U0 v := by
  obtain ⟨hw, horth⟩ := local_gradient_direction_geometry d Pi U0 v hPi hU0 hv ha ha1
  exact ⟨QuantumAlgorithmResearch.InvFreeAmpRate.PhaseEstimation.pairPrepare_unitary _ _ p m hv hw,
    QuantumAlgorithmResearch.InvFreeAmpRate.PhaseEstimation.pairPrepare_columns _ _ p m hpm hv horth⟩

/-- The normalized projected direction reconstructs from the orthonormal pair. -/
theorem known_target_reconstruct (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1) :
    localGradientVector Pi U0 v =
      (localBaseAmplitude Pi U0 v : ℂ) • v +
      (Real.sqrt (1-(localBaseAmplitude Pi U0 v)^2) : ℂ) • localGradientDirection Pi U0 v := by
  have hs : (Real.sqrt (1-(localBaseAmplitude Pi U0 v)^2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by nlinarith : 0 < 1-(localBaseAmplitude Pi U0 v)^2)).ne'
  simp only [localGradientDirection, smul_smul, mul_inv_cancel₀ hs, one_smul]
  abel

/-- Both images under A0 are calculated from its idempotence. -/
theorem known_target_images (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1) :
    let a : ℂ := localBaseAmplitude Pi U0 v
    let s : ℂ := Real.sqrt (1-(localBaseAmplitude Pi U0 v)^2)
    let w := localGradientDirection Pi U0 v
    (knownTargetOperator Pi U0 *ᵥ v = (a^2) • v + (a*s) • w) ∧
    (knownTargetOperator Pi U0 *ᵥ w = (a*s) • v + (s^2) • w) := by
  let a : ℂ := localBaseAmplitude Pi U0 v
  let s : ℂ := Real.sqrt (1-(localBaseAmplitude Pi U0 v)^2)
  let w := localGradientDirection Pi U0 v
  let phi := localGradientVector Pi U0 v
  let A := knownTargetOperator Pi U0
  have ha0 : a ≠ 0 := by dsimp [a]; exact_mod_cast ha.ne'
  have hs0 : s ≠ 0 := by
    dsimp [s]
    exact_mod_cast (Real.sqrt_pos.mpr (by nlinarith : 0 < 1-(localBaseAmplitude Pi U0 v)^2)).ne'
  have hs2 : s^2 = 1-a^2 := by
    dsimp [s, a]
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1-(localBaseAmplitude Pi U0 v)^2 by nlinarith)
  have hphi : phi = a⁻¹ • (A *ᵥ v) := by
    simp only [phi, localGradientVector, A, knownTargetOperator, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, a]
  have hAv : A *ᵥ v = a • phi := by
    rw [hphi, smul_smul, mul_inv_cancel₀ ha0, one_smul]
  have hAp : A *ᵥ phi = phi := by
    rw [hphi, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      (known_target_operator_projector Pi U0 hPi hU0).1]
  have hrec : phi = a • v + s • w := known_target_reconstruct Pi U0 v ha ha1
  have hAw : A *ᵥ w = s • phi := by
    change A *ᵥ (s⁻¹ • (phi-a•v)) = s•phi
    have he : phi-(a*a)•phi = (1-a^2)•phi := by rw [sub_smul, one_smul, pow_two]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hAp, hAv,
      smul_smul, he, ← hs2, smul_smul]
    congr 1
    field_simp
  change A *ᵥ v = _ ∧ A *ᵥ w = _
  constructor
  · rw [hAv, hrec, smul_add, smul_smul, smul_smul, ← pow_two]
  · rw [hAw, hrec, smul_add, smul_smul, smul_smul, ← pow_two, mul_comm s a]

/-- The original known observable maps the actual two columns by the explicit 2x2 matrix. -/
theorem known_target_frame_invariant (Pi U0 : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (ha : 0 < localBaseAmplitude Pi U0 v) (ha1 : localBaseAmplitude Pi U0 v < 1) :
    knownTargetOperator Pi U0 * knownTargetFrame Pi U0 v =
      knownTargetFrame Pi U0 v * knownTargetCompression Pi U0 v := by
  obtain ⟨hv, hw⟩ := known_target_images Pi U0 v hPi hU0 ha ha1
  ext i j
  fin_cases j
  · simpa [knownTargetFrame, knownTargetCompression, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct, mul_comm] using congrFun hv i
  · simpa [knownTargetFrame, knownTargetCompression, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct, mul_comm] using congrFun hw i

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
