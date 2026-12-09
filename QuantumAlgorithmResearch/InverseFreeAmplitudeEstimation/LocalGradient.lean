import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-! # The actual matrix gradient of the local amplitude

This file proves the trace identity rather than assuming a gradient certificate.
The calibrated frame is a supplied known matrix; its learning cost is not free.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

noncomputable def localBaseAmplitude {I : Type} [Fintype I]
    (P U0 : Matrix I I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I) : ℝ :=
  ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P *ᵥ (U0 *ᵥ v))‖
noncomputable def localGradientVector {I : Type} [Fintype I]
    (P U0 : Matrix I I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.QState I :=
  ((localBaseAmplitude P U0 v : ℂ)⁻¹) •
    (U0.conjTranspose *ᵥ (P *ᵥ (U0 *ᵥ v)))
noncomputable def localAmplitudeGradient {I : Type} [Fintype I]
    (P U0 : Matrix I I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I) : Matrix I I ℂ :=
  (-Complex.I / 2) •
    (Matrix.vecMulVec (localGradientVector P U0 v) (star v) -
      Matrix.vecMulVec v (star (localGradientVector P U0 v)))

private theorem inner_move {I : Type} [Fintype I]
    (A : Matrix I I ℂ) (x y : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.Inner (A *ᵥ x) y = Qatlib.Foundations.PureStateMath.Inner x (A.conjTranspose *ᵥ y) := by
  simp only [Qatlib.Foundations.PureStateMath.Inner, Matrix.star_mulVec, Matrix.dotProduct_mulVec]

private theorem inner_symm {I : Type} [Fintype I] [DecidableEq I]
    (x y : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.Inner x y = star (Qatlib.Foundations.PureStateMath.Inner y x) := by
  rw [← inner_euclidean_fromVec, ← inner_euclidean_fromVec]
  exact (_root_.inner_conj_symm (𝕜 := ℂ) (toEuclidean_fromVec x) (toEuclidean_fromVec y)).symm

private theorem inner_smul_l {I : Type} [Fintype I] [DecidableEq I]
    (x y : Qatlib.Foundations.PureStateMath.QState I) (z : ℂ) : Qatlib.Foundations.PureStateMath.Inner (z • x) y = star z * Qatlib.Foundations.PureStateMath.Inner x y := by
  rw [← inner_euclidean_fromVec, ← inner_euclidean_fromVec]
  change inner ℂ (z • toEuclidean_fromVec x) (toEuclidean_fromVec y) = _
  exact _root_.inner_smul_left _ _ z

private theorem inner_smul_r {I : Type} [Fintype I] [DecidableEq I]
    (x y : Qatlib.Foundations.PureStateMath.QState I) (z : ℂ) : Qatlib.Foundations.PureStateMath.Inner x (z • y) = z * Qatlib.Foundations.PureStateMath.Inner x y := by
  rw [← inner_euclidean_fromVec, ← inner_euclidean_fromVec]
  change inner ℂ (toEuclidean_fromVec x) (z • toEuclidean_fromVec y) = _
  exact _root_.inner_smul_right _ _ z

private theorem trace_cross {I : Type} [Fintype I]
    (H : Matrix I I ℂ) (x y : Qatlib.Foundations.PureStateMath.QState I) :
    Matrix.trace (Matrix.vecMulVec x (star y) * H) = Qatlib.Foundations.PureStateMath.Inner y (H *ᵥ x) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
    ← Matrix.dotProduct_mulVec]
  rfl

/-- The rank-two matrix trace equals the actual norm-linearization term. -/
theorem local_gradient_trace_eq
    {I : Type} [Fintype I] [DecidableEq I]
    (P U0 H : Matrix I I ℂ) (v : Qatlib.Foundations.PureStateMath.QState I)
    (hP : IsOrthogonalProjector P) (hH : H.IsHermitian)
    (ha : 0 < localBaseAmplitude P U0 v) :
    (Matrix.trace (localAmplitudeGradient P U0 v * H)).re =
      (inner ℂ (Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P *ᵥ (U0 *ᵥ v)))
        (Qatlib.Concepts.BlockEncoding.Postselection.stateVector
          (Complex.I • (P *ᵥ (U0 *ᵥ (H *ᵥ v)))))).re /
        localBaseAmplitude P U0 v := by
  let φ := localGradientVector P U0 v
  have hPh : P.conjTranspose = P := hP.2
  have hherm : Qatlib.Foundations.PureStateMath.Inner v (H *ᵥ φ) = star (Qatlib.Foundations.PureStateMath.Inner φ (H *ᵥ v)) := by
    have hh := inner_move H v φ
    rw [hH.eq] at hh
    rw [← hh]
    exact inner_symm _ _
  have hbase :
      Qatlib.Foundations.PureStateMath.Inner (U0.conjTranspose *ᵥ (P *ᵥ (U0 *ᵥ v))) (H *ᵥ v) =
        Qatlib.Foundations.PureStateMath.Inner (P *ᵥ (U0 *ᵥ v)) (P *ᵥ (U0 *ᵥ (H *ᵥ v))) := by
    rw [inner_move, Matrix.conjTranspose_conjTranspose]
    conv_rhs => rw [inner_move, hPh, Matrix.mulVec_mulVec, hP.1]
    rw [inner_move, hPh]
  have hphi : Qatlib.Foundations.PureStateMath.Inner φ (H *ᵥ v) =
      (localBaseAmplitude P U0 v : ℂ)⁻¹ *
        Qatlib.Foundations.PureStateMath.Inner (P *ᵥ (U0 *ᵥ v)) (P *ᵥ (U0 *ᵥ (H *ᵥ v))) := by
    dsimp only [φ, localGradientVector]
    rw [inner_smul_l, hbase]
    simp
  have hnum :
      (inner ℂ (Qatlib.Concepts.BlockEncoding.Postselection.stateVector (P *ᵥ (U0 *ᵥ v)))
        (Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Complex.I • (P *ᵥ (U0 *ᵥ (H *ᵥ v)))))).re =
      (Complex.I * Qatlib.Foundations.PureStateMath.Inner (P *ᵥ (U0 *ᵥ v)) (P *ᵥ (U0 *ᵥ (H *ᵥ v)))).re := by
    change (inner ℂ (toEuclidean_fromVec _) (toEuclidean_fromVec _)).re = _
    rw [inner_euclidean_fromVec, inner_smul_r]
  unfold localAmplitudeGradient
  rw [smul_mul_assoc, Matrix.trace_smul, sub_mul, Matrix.trace_sub, trace_cross, trace_cross]
  change ((-Complex.I / 2) * (Qatlib.Foundations.PureStateMath.Inner v (H *ᵥ φ) - Qatlib.Foundations.PureStateMath.Inner φ (H *ᵥ v))).re = _
  rw [hherm, hphi, hnum]
  simp [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.inv_re, Complex.inv_im]
  <;> field_simp <;> ring

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
