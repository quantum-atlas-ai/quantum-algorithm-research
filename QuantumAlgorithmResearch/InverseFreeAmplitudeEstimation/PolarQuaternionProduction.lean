import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarPhaseCoordinates
import QuantumAlgorithmResearch.InvFreeAmpRate.PhaseEstimation.PairPrepare
import Qatlib.Concepts.BlockEncoding.Postselection
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.BlockEncoding.Postselection

/-! # Local quaternion coordinates produced from an actual unitary

Center the calibration phase, then remove the principal square root of the
actual determinant. The special unitary entries determine the three real
coordinates. No coordinate, determinant, or phase certificate is an input.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem coordinate_entry_norm (A : Operator 2) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  have hn : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Qatlib.Foundations.PureStateMath.Ket j)‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_ket j)
  have he := PiLp.norm_apply_le (Qatlib.Concepts.BlockEncoding.Postselection.stateVector (A *ᵥ Qatlib.Foundations.PureStateMath.Ket j)) i
  have hm := Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le A (Qatlib.Foundations.PureStateMath.Ket j)
  rw [hn,mul_one] at hm
  have hv : (Qatlib.Concepts.BlockEncoding.Postselection.stateVector (A *ᵥ Qatlib.Foundations.PureStateMath.Ket j)) i = A i j := by
    simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
  rw [hv] at he
  exact he.trans hm

/-- A coordinate entry is controlled by the actual operator norm. -/
theorem polar_entry_norm (A : Operator 2) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ :=
  coordinate_entry_norm A i j

private theorem coordinate_phase_unitary (z : ℂ) (hz : ‖z‖=1) : z ∈ unitary ℂ := by
  have h : z*star z=1 := by
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  change star z*z=1 ∧ z*star z=1
  exact ⟨by simpa only [mul_comm] using h,h⟩

private theorem coordinate_det_close (R : Operator 2)
    (hR : R ∈ Matrix.unitaryGroup (Fin 2) ℂ) (rho : ℝ) (hc : ‖R-1‖ ≤ rho) :
    ‖R.det-1‖ ≤ 3*rho := by
  have h00 : ‖R 0 0-1‖ ≤ rho := by
    simpa using (coordinate_entry_norm (R-1) 0 0).trans hc
  have h11 : ‖R 1 1-1‖ ≤ rho := by
    simpa using (coordinate_entry_norm (R-1) 1 1).trans hc
  have h01 : ‖R 0 1‖ ≤ rho := by
    simpa using (coordinate_entry_norm (R-1) 0 1).trans hc
  have hfirst : ‖(R 0 0-1)*R 1 1‖ ≤ rho :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (entry_norm_bound_of_unitary hR 1 1)).trans h00)
  have hlast : ‖R 0 1*R 1 0‖ ≤ rho :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (entry_norm_bound_of_unitary hR 1 0)).trans h01)
  have he : R.det-1=(R 0 0-1)*R 1 1+(R 1 1-1)-R 0 1*R 1 0 := by
    rw [Matrix.det_fin_two]
    ring
  rw [he]
  have htri := (norm_sub_le ((R 0 0-1)*R 1 1+(R 1 1-1)) (R 0 1*R 1 0)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private theorem coordinate_special_unitary (W : Operator 2)
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : W.det=1)
    (rho : ℝ) (hr0 : 0 ≤ rho) (hr : rho ≤ 1/60) (hc : ‖W-1‖ ≤ 4*rho) :
    ∃ x : Fin 3 → ℝ, polarVectorSq x ≤ 1/64 ∧
      W=polarQuaternion (Real.sqrt (1-polarVectorSq x)) x := by
  have hadj : W.adjugate=W.conjTranspose := Matrix.left_inv_eq_left_inv
    (by rw [Matrix.adjugate_mul,hdet,one_smul]) (Matrix.mem_unitaryGroup_iff'.mp hW)
  have h11 : W 1 1=star (W 0 0) := by
    simpa [Matrix.adjugate_fin_two,Matrix.conjTranspose_apply] using
      congrArg (fun A : Operator 2 => A 0 0) hadj
  have h10 : W 1 0= -star (W 0 1) := by
    have h := congrArg (fun A : Operator 2 => A 0 1) hadj
    simpa [Matrix.adjugate_fin_two,Matrix.conjTranspose_apply] using (congrArg star h).symm
  let a := (W 0 0).re
  let x : Fin 3 → ℝ := ![(W 0 1).im,(W 0 1).re,(W 0 0).im]
  have hQ : W=polarQuaternion a x := by
    rw [polar_quaternion_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a,x,h11,h10,Complex.ext_iff]
  have hrow := congrArg (fun A : Operator 2 => (A 0 0).re) (Matrix.mem_unitaryGroup_iff.mp hW)
  simp [Matrix.mul_apply,Fin.sum_univ_two] at hrow
  have hunit : a^2+polarVectorSq x=1 := by
    simp [a,x,polarVectorSq,Fin.sum_univ_succ]
    nlinarith
  have h01 : ‖W 0 1‖ ≤ 4*rho := by
    simpa using (coordinate_entry_norm (W-1) 0 1).trans hc
  have h00 : ‖W 0 0-1‖ ≤ 4*rho := by
    simpa using (coordinate_entry_norm (W-1) 0 0).trans hc
  have hx (j : Fin 3) : |x j| ≤ 4*rho := by
    fin_cases j
    · exact (Complex.abs_im_le_norm _).trans h01
    · exact (Complex.abs_re_le_norm _).trans h01
    · simpa only [Complex.sub_im,Complex.one_im,sub_zero] using!
        (Complex.abs_im_le_norm (W 0 0-1)).trans h00
  have hx2 (j : Fin 3) : (x j)^2 ≤ (4*rho)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hx j)
  have hr2 : rho^2 ≤ (1/60 : ℝ)^2 :=
    (sq_le_sq₀ hr0 (by norm_num)).mpr hr
  have hsmall : polarVectorSq x ≤ 1/64 := by
    have he : polarVectorSq x=(x 0)^2+(x 1)^2+(x 2)^2 := by
      simp [polarVectorSq,Fin.sum_univ_succ,add_assoc]
    rw [he]
    nlinarith [hx2 0,hx2 1,hx2 2]
  have ha : 0 < a := by
    have h := (Complex.abs_re_le_norm (W 0 0-1)).trans h00
    simp only [Complex.sub_re,Complex.one_re] at h
    have hl := (abs_le.mp h).1
    dsimp [a]
    linarith
  have hasqrt : Real.sqrt (1-polarVectorSq x)=a := by
    rw [show 1-polarVectorSq x=a^2 by linarith,Real.sqrt_sq ha.le]
  exact ⟨x,hsmall,by rw [hasqrt]; exact hQ⟩

/-- Every sufficiently phase-close two-dimensional unitary supplies the actual local coordinates. -/
theorem polar_quaternion_of_projective_close (V : Operator 2)
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (rho : ℝ) (hr : rho ≤ 1/60)
    (hc : ∃ z : ℂ, ‖z‖=1 ∧ ‖V-z•(1 : Operator 2)‖ ≤ rho) :
    ∃ (phase : ℂ) (x : Fin 3 → ℝ),
      ‖phase‖=1 ∧ polarVectorSq x ≤ 1/64 ∧
      V = phase • polarQuaternion (Real.sqrt (1-polarVectorSq x)) x := by
  obtain ⟨z,hz,hclose⟩ := hc
  have hr0 : 0 ≤ rho := (norm_nonneg _).trans hclose
  have hzstar : z*star z=1 := (coordinate_phase_unitary z hz).2
  have hstarz : star z*z=1 := (coordinate_phase_unitary z hz).1
  let R := star z • V
  have hR : R ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Unitary.smul_mem ⟨star z,coordinate_phase_unitary _ (by simpa)⟩ hV
  have hRclose : ‖R-1‖ ≤ rho := by
    have he : R-1=star z • (V-z•(1 : Operator 2)) := by
      simp only [smul_sub,smul_smul,hstarz,one_smul,R]
    rw [he,norm_smul,norm_star,hz,one_mul]
    exact hclose
  let w := Complex.sqrt R.det
  have hw2 : w^2=R.det := by
    simpa only [w,Complex.sqrt] using Complex.cpow_ofNat_inv_pow R.det 2
  have hdNorm : ‖R.det‖=1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hR)
  have hw : ‖w‖=1 := by
    have hs : ‖w‖^2=1 := by rw [← norm_pow,hw2,hdNorm]
    nlinarith [norm_nonneg w]
  have hwre : 0 ≤ w.re := by
    dsimp only [w,Complex.sqrt]
    rw [Complex.cpow_inv_two_re]
    positivity
  have hwstar : w*star w=1 := (coordinate_phase_unitary w hw).2
  have hstarw : star w*w=1 := (coordinate_phase_unitary w hw).1
  have hwclose : ‖w-1‖ ≤ 3*rho := by
    have hden : 1 ≤ ‖w+1‖ := by
      have h := Complex.re_le_norm (w+1)
      simp only [Complex.add_re,Complex.one_re] at h
      linarith
    calc
      ‖w-1‖ ≤ ‖w-1‖*‖w+1‖ := le_mul_of_one_le_right (norm_nonneg _) hden
      _ = ‖R.det-1‖ := by rw [← norm_mul,show (w-1)*(w+1)=R.det-1 by linear_combination hw2]
      _ ≤ 3*rho := coordinate_det_close R hR rho hRclose
  let W := star w • R
  have hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Unitary.smul_mem ⟨star w,coordinate_phase_unitary _ (by simpa)⟩ hR
  have hWdet : W.det=1 := by
    dsimp only [W]
    rw [Matrix.det_smul,Fintype.card_fin,← hw2,← mul_pow,hstarw,one_pow]
  have hWclose : ‖W-1‖ ≤ 4*rho := by
    have he : W-1=star w • (R-w•(1 : Operator 2)) := by
      simp only [smul_sub,smul_smul,hstarw,one_smul,W]
    rw [he,norm_smul,norm_star,hw,one_mul]
    have hid : (1 : Operator 2)-w•1=(1-w)•(1 : Operator 2) := by rw [sub_smul,one_smul]
    have hd : ‖(1 : Operator 2)-w•1‖ ≤ 3*rho := by
      rw [hid,norm_smul,norm_one,mul_one,norm_sub_rev]
      exact hwclose
    have ht : ‖R-w•(1 : Operator 2)‖ ≤ ‖R-1‖+‖(1 : Operator 2)-w•1‖ := by
      simpa only [dist_eq_norm] using dist_triangle R 1 (w•1)
    linarith
  obtain ⟨x,hx,hQ⟩ := coordinate_special_unitary W hW hWdet rho hr0 hr hWclose
  refine ⟨z*w,x,by rw [norm_mul,hz,hw,mul_one],hx,?_⟩
  have hRrec : w • W=R := by simp only [W,smul_smul,hwstar,one_smul]
  have hVrec : z • R=V := by simp only [R,smul_smul,hzstar,one_smul]
  calc
    V = z • R := hVrec.symm
    _ = (z*w) • W := by rw [← hRrec,smul_smul]
    _ = _ := by rw [hQ]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
