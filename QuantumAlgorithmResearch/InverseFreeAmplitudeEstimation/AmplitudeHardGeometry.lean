import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Concepts.AmplitudeCore.InvFreePhase.SubspaceUnitary
import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Concepts.AmplitudeCore.InvFreePhase.Qubitization
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalGradient
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Accepted and rejected directions for every nontrivial projector

These are witnesses used to construct a pair of unknown input oracles, not
advice supplied to the estimator. Normalization uses the Hilbert norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
variable {d : ℕ}

private noncomputable def hardNormalize (x : Qatlib.Foundations.PureStateMath.QState (Fin d)) : Qatlib.Foundations.PureStateMath.QState (Fin d) :=
  (‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector x‖⁻¹ : ℂ) • x

private theorem hard_normalized (x : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hx : x ≠ 0) :
    Qatlib.Foundations.PureStateMath.Normalized (hardNormalize x) := by
  have hn : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector x‖ ≠ 0 := by
    intro h
    have hz := norm_eq_zero.mp h
    apply hx
    exact congrArg WithLp.ofLp hz
  rw [Qatlib.Concepts.BlockEncoding.Postselection.normalized_iff_stateVector_norm]
  change ‖(‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector x‖⁻¹ : ℂ) • Qatlib.Concepts.BlockEncoding.Postselection.stateVector x‖ = 1
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]

private theorem hard_nonzero_column (M : Operator d) (hM : M ≠ 0) :
    ∃ j : Fin d, M *ᵥ Qatlib.Foundations.PureStateMath.Ket j ≠ 0 := by
  by_contra h
  push Not at h
  apply hM
  ext i j
  have hh := congrFun (h j) i
  simpa [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket] using hh

/-- Every nontrivial orthogonal projector supplies normalized orthogonal
accepted/rejected directions, for any rank and dimension. -/
theorem amplitude_projector_directions (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) :
    ∃ u w : Qatlib.Foundations.PureStateMath.QState (Fin d), Qatlib.Foundations.PureStateMath.Normalized u ∧ Qatlib.Foundations.PureStateMath.Normalized w ∧
      Pi *ᵥ u = u ∧ Pi *ᵥ w = 0 ∧ Qatlib.Foundations.PureStateMath.Inner u w = 0 := by
  obtain ⟨j,hj⟩ := hard_nonzero_column Pi h0
  have hcomp : (1:Operator d)-Pi ≠ 0 := by
    intro h
    exact h1 (sub_eq_zero.mp h).symm
  obtain ⟨k,hk⟩ := hard_nonzero_column (1-Pi) hcomp
  let x := Pi *ᵥ Qatlib.Foundations.PureStateMath.Ket j
  let y := (1-Pi) *ᵥ Qatlib.Foundations.PureStateMath.Ket k
  let u := hardNormalize x
  let w := hardNormalize y
  have hu : Qatlib.Foundations.PureStateMath.Normalized u := hard_normalized x hj
  have hw : Qatlib.Foundations.PureStateMath.Normalized w := hard_normalized y hk
  have hpu : Pi *ᵥ u = u := by
    dsimp [u,hardNormalize,x]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,hPi.1]
  have hpw : Pi *ᵥ w = 0 := by
    dsimp [w,hardNormalize,y]
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_sub,
      Matrix.mul_one,hPi.1,sub_self,Matrix.zero_mulVec,smul_zero]
  refine ⟨u,w,hu,hw,hpu,hpw,?_⟩
  have h := inner_mulVec_left Pi u w
  have hPih : Pi.conjTranspose=Pi := hPi.2
  rw [hpu,hPih,hpw] at h
  simpa [Qatlib.Foundations.PureStateMath.Inner,dotProduct] using h

/-- The two columns retain their relative phase. -/
noncomputable def amplitudePlaneFrame (u w : Qatlib.Foundations.PureStateMath.QState (Fin d)) : Matrix (Fin d) (Fin 2) ℂ :=
  fun i j => if j=0 then u i else w i

theorem amplitude_plane_isometry (u w : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hu : Qatlib.Foundations.PureStateMath.Normalized u) (hw : Qatlib.Foundations.PureStateMath.Normalized w) (huw : Qatlib.Foundations.PureStateMath.Inner u w=0) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (amplitudePlaneFrame u w) := by
  have huu := (normalized_iff_inner_self u).mp hu
  have hww := (normalized_iff_inner_self w).mp hw
  have hwu : Qatlib.Foundations.PureStateMath.Inner w u = 0 := by
    rw [inner_conj_symm w u,huw]
    simp
  change (amplitudePlaneFrame u w).conjTranspose*amplitudePlaneFrame u w=1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simpa [amplitudePlaneFrame,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Qatlib.Foundations.PureStateMath.Inner,dotProduct,Matrix.one_apply] using (by first | exact huu | exact hww | exact huw | exact hwu)

noncomputable def amplitudePlaneOracle (v u w : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (T : Operator 2) : Operator d :=
  frameUnitary (amplitudePlaneFrame u w) T *
    complexPrepare u zero * (complexPrepare v zero).conjTranspose

/-- The full hard oracle is a genuine unitary, not a two-dimensional corner. -/
theorem amplitude_plane_oracle_unitary (v u w : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (hw : Qatlib.Foundations.PureStateMath.Normalized w) (huw : Qatlib.Foundations.PureStateMath.Inner u w=0)
    (T : Operator 2) (hT : T ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    amplitudePlaneOracle v u w zero T ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem
    ((Matrix.unitaryGroup _ _).mul_mem
      (frameUnitary_unitary _ (amplitude_plane_isometry u w hu hw huw) T hT)
      (complexPrepare_unitary u zero hu))
    (adjoint_unitary (complexPrepare_unitary v zero hv))

/-- The complete oracle maps the original known anchor into the chosen plane. -/
theorem amplitude_plane_oracle_action (v u w : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (hw : Qatlib.Foundations.PureStateMath.Normalized w) (huw : Qatlib.Foundations.PureStateMath.Inner u w=0)
    (T : Operator 2) :
    amplitudePlaneOracle v u w zero T *ᵥ v =
      amplitudePlaneFrame u w *ᵥ (T *ᵥ Qatlib.Foundations.PureStateMath.Ket (0:Fin 2)) := by
  have hinv : (complexPrepare v zero).conjTranspose *ᵥ v = Qatlib.Foundations.PureStateMath.Ket zero := by
    calc
      _ = (complexPrepare v zero).conjTranspose *ᵥ (complexPrepare v zero *ᵥ Qatlib.Foundations.PureStateMath.Ket zero) :=
        congrArg (fun x => (complexPrepare v zero).conjTranspose *ᵥ x)
          (complexPrepare_mulVec_ket v zero).symm
      _ = _ := by
        have hh : (complexPrepare v zero).conjTranspose*complexPrepare v zero=1 :=
          Matrix.mem_unitaryGroup_iff'.mp (complexPrepare_unitary v zero hv)
        rw [Matrix.mulVec_mulVec,hh,Matrix.one_mulVec]
  have hfirst : amplitudePlaneFrame u w *ᵥ Qatlib.Foundations.PureStateMath.Ket (0:Fin 2)=u := by
    ext i
    simp [amplitudePlaneFrame,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
  rw [amplitudePlaneOracle,← Matrix.mulVec_mulVec,hinv,← Matrix.mulVec_mulVec,
    complexPrepare_mulVec_ket]
  calc
    _ = frameUnitary (amplitudePlaneFrame u w) T *ᵥ
        (amplitudePlaneFrame u w *ᵥ Qatlib.Foundations.PureStateMath.Ket (0:Fin 2)) := congrArg _ hfirst.symm
    _ = _ := by rw [Matrix.mulVec_mulVec,
      frameUnitary_frame _ (amplitude_plane_isometry u w hu hw huw),← Matrix.mulVec_mulVec]

/-- Exact original Hilbert amplitude for any projector rank and any known anchor. -/
theorem amplitude_plane_oracle_target (Pi : Operator d) (v u w : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (hw : Qatlib.Foundations.PureStateMath.Normalized w) (huw : Qatlib.Foundations.PureStateMath.Inner u w=0)
    (hpu : Pi *ᵥ u=u) (hpw : Pi *ᵥ w=0) (T : Operator 2) :
    localBaseAmplitude Pi (amplitudePlaneOracle v u w zero T) v = ‖T 0 0‖ := by
  have hcoeff : amplitudePlaneFrame u w *ᵥ (T *ᵥ Qatlib.Foundations.PureStateMath.Ket (0:Fin 2)) =
      T 0 0 • u + T 1 0 • w := by
    ext i
    simp [amplitudePlaneFrame,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,Fin.sum_univ_two,mul_comm]
  rw [localBaseAmplitude,amplitude_plane_oracle_action v u w zero hv hu hw huw,
    hcoeff,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hpu,hpw,smul_zero,add_zero]
  change ‖T 0 0 • Qatlib.Concepts.BlockEncoding.Postselection.stateVector u‖ = ‖T 0 0‖
  rw [norm_smul,(Qatlib.Concepts.BlockEncoding.Postselection.normalized_iff_stateVector_norm u).mp hu,mul_one]

/-- A common physical change of input and output frames cannot amplify the
hard pair's operator distance. No commutativity is used. -/
theorem amplitude_plane_oracle_distance (v u w : Qatlib.Foundations.PureStateMath.QState (Fin d)) (zero : Fin d)
    (hv : Qatlib.Foundations.PureStateMath.Normalized v) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (hw : Qatlib.Foundations.PureStateMath.Normalized w) (huw : Qatlib.Foundations.PureStateMath.Inner u w=0)
    (T S : Operator 2) :
    ‖amplitudePlaneOracle v u w zero T-amplitudePlaneOracle v u w zero S‖ ≤ ‖T-S‖ := by
  let J := amplitudePlaneFrame u w
  have hJ : J.conjTranspose*J=1 := amplitude_plane_isometry u w hu hw huw
  have hj : ‖J‖ ≤ 1 := by
    have hn := Matrix.l2_opNorm_conjTranspose_mul_self J
    rw [hJ,CStarRing.norm_one] at hn
    nlinarith [norm_nonneg J]
  have hja : ‖J.conjTranspose‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hj
  have hu' : ‖complexPrepare u zero‖ ≤ 1 := l2_norm_unitary_le_one (complexPrepare_unitary u zero hu)
  have hv' : ‖(complexPrepare v zero).conjTranspose‖ ≤ 1 :=
    l2_norm_unitary_le_one (adjoint_unitary (complexPrepare_unitary v zero hv))
  have hf : frameUnitary J T-frameUnitary J S=J*(T-S)*J.conjTranspose := by
    simp only [frameUnitary,Matrix.mul_sub,Matrix.sub_mul]
    abel
  have hfn : ‖frameUnitary J T-frameUnitary J S‖ ≤ ‖T-S‖ := by
    rw [hf]
    calc
      _ ≤ ‖J*(T-S)‖*‖J.conjTranspose‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖J*(T-S)‖ := mul_le_of_le_one_right (norm_nonneg _) hja
      _ ≤ ‖J‖*‖T-S‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖T-S‖ := mul_le_of_le_one_left (norm_nonneg _) hj
  change ‖frameUnitary J T*complexPrepare u zero*(complexPrepare v zero).conjTranspose-
    frameUnitary J S*complexPrepare u zero*(complexPrepare v zero).conjTranspose‖ ≤ _
  rw [← Matrix.sub_mul,← Matrix.sub_mul]
  calc
    _ ≤ ‖(frameUnitary J T-frameUnitary J S)*complexPrepare u zero‖*
      ‖(complexPrepare v zero).conjTranspose‖ := norm_mul_le _ _
    _ ≤ ‖(frameUnitary J T-frameUnitary J S)*complexPrepare u zero‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hv'
    _ ≤ ‖frameUnitary J T-frameUnitary J S‖*‖complexPrepare u zero‖ := norm_mul_le _ _
    _ ≤ ‖frameUnitary J T-frameUnitary J S‖ := mul_le_of_le_one_right (norm_nonneg _) hu'
    _ ≤ _ := hfn

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
