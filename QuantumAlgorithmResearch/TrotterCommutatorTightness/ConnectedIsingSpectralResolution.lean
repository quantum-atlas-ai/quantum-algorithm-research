import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSignedSpectrum
import Qatlib.Concepts.WalkSearch.RankOneSpectralSearch
import Mathlib.LinearAlgebra.Matrix.PosDef
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! Complete resolution on the same full register. The explicit frame and
angles remain inputs; no quantitative logarithm of the original word is hidden. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

theorem jointSignProjectors_sum_one {n : ℕ} (Q : SingleParticle n)
    (hQ : Qᵀ * Q = 1) :
    (∑ e : Fin n → Bool, jointSignProjector Q e) = 1 := by
  let P := jointSignProjector Q
  let S := ∑ e : Fin n → Bool, P e
  have hP (e : Fin n → Bool) : (P e)ᴴ = P e ∧ P e * P e = P e :=
    signProduct_projection Q hQ e _
  have hp (e f : Fin n → Bool) : P e * P f = if e=f then P e else 0 := by
    by_cases h : e=f
    · subst f; simpa using (hP e).2
    · simpa [h] using jointSignProjector_orthogonal Q hQ e f h
  have hs : Sᴴ = S := by simp only [S, Matrix.conjTranspose_sum, (hP _).1]
  have hss : S*S = S := by
    simp only [S, Finset.sum_mul, Finset.mul_sum, hp]
    simp
  have ht : Matrix.trace (1-S) = 0 := by
    simp [S, P, Matrix.trace_sub, Matrix.trace_sum, jointSignProjector_trace Q hQ,
      Matrix.trace_one]
  have hc : (1-S)ᴴ * (1-S) = 1-S := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hs]
    calc
      _ = 1-S-S+S*S := by noncomm_ring
      _ = 1-S := by rw [hss]; noncomm_ring
  have hz : (1-S : Register n) = 0 :=
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hc]; exact ht)
  exact (sub_eq_zero.mp hz).symm

/-- The full matrix has its signed spectral resolution, not just inclusion. -/
theorem rho_frameNormal_resolution {n : ℕ} (Q : SingleParticle n)
    (hQ : Qᵀ * Q = 1) (angles : Fin n → ℝ) :
    rho (frameNormal Q angles) =
      ∑ e : Fin n → Bool,
        ((-Complex.I / 2 : ℂ) * (signedAngle angles e : ℂ)) • jointSignProjector Q e := by
  calc
    _ = rho (frameNormal Q angles) * 1 := by rw [mul_one]
    _ = rho (frameNormal Q angles) * ∑ e, jointSignProjector Q e := by
      rw [jointSignProjectors_sum_one Q hQ]
    _ = _ := by simp only [Finset.mul_sum, rho_frameNormal_projector Q hQ]

/-- Reuse the pinned eigenvector exponential theorem on each actual column. -/
theorem exp_right_eigenmatrix {n : ℕ} (A P : Register n) (z : ℂ)
    (h : A*P = z • P) : NormedSpace.exp A * P = Complex.exp z • P := by
  ext x y
  have hv : A.mulVec (fun w => P w y) = z • (fun w => P w y) := by
    funext w
    exact congrArg (fun M : Register n => M w y) h
  have he := Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch.matrix_exp_mulVec_of_eigen A (fun w => P w y) z hv
  exact congrFun he x

theorem exp_rho_frameNormal_projector {n : ℕ} (Q : SingleParticle n)
    (hQ : Qᵀ * Q = 1) (angles : Fin n → ℝ) (e : Fin n → Bool) :
    NormedSpace.exp (rho (frameNormal Q angles)) * jointSignProjector Q e =
      Complex.exp ((-Complex.I / 2 : ℂ) * (signedAngle angles e : ℂ)) •
        jointSignProjector Q e :=
  exp_right_eigenmatrix _ _ _ (rho_frameNormal_projector Q hQ angles e)

theorem exp_rho_frameNormal_resolution {n : ℕ} (Q : SingleParticle n)
    (hQ : Qᵀ * Q = 1) (angles : Fin n → ℝ) :
    NormedSpace.exp (rho (frameNormal Q angles)) =
      ∑ e : Fin n → Bool,
        Complex.exp ((-Complex.I / 2 : ℂ) * (signedAngle angles e : ℂ)) •
          jointSignProjector Q e := by
  calc
    _ = NormedSpace.exp (rho (frameNormal Q angles)) * 1 := by rw [mul_one]
    _ = NormedSpace.exp (rho (frameNormal Q angles)) * ∑ e, jointSignProjector Q e := by
      rw [jointSignProjectors_sum_one Q hQ]
    _ = _ := by simp only [Finset.mul_sum, exp_rho_frameNormal_projector Q hQ]


/-- Every actual Hermitian sign involution has norm one, including n=0's
vacuous family; the register itself is always nonempty. -/
theorem frameSign_norm {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (j : Fin n) : ‖frameSign Q j‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (frameSign Q j)
  rw [frameSign_hermitian Q hQ j, frameSign_square Q hQ j, norm_one] at h
  nlinarith [norm_nonneg (frameSign Q j)]

/-- A nonzero actual eigenmatrix lower-bounds the same Hilbert operator norm. -/
theorem eigenmatrix_scalar_norm_le {n : ℕ} (A P : Register n) (z : ℂ)
    (hp : P ≠ 0) (he : A*P = z • P) : ‖z‖ ≤ ‖A‖ := by
  have h := norm_mul_le A P
  rw [he, norm_smul] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hp)).mp (by simpa only [mul_comm] using h)

theorem rho_frameNormal_norm {n : ℕ} (Q : SingleParticle n)
    (hQ : Qᵀ * Q = 1) (angles : Fin n → ℝ) :
    ‖rho (frameNormal Q angles)‖ = (1/2 : ℝ) * ∑ j, |angles j| := by
  apply le_antisymm
  · rw [rho_frameNormal Q hQ]
    calc
      _ ≤ ∑ j, ‖angles j • ((-Complex.I / 2 : ℂ) • frameSign Q j)‖ := norm_sum_le _ _
      _ = (1/2 : ℝ) * ∑ j, |angles j| := by
        simp only [norm_smul, Real.norm_eq_abs, frameSign_norm Q hQ,
          norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat, mul_one,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  · let e : Fin n → Bool := fun j => if angles j < 0 then true else false
    have he : signedAngle angles e = ∑ j, |angles j| := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : angles j < 0
      · simp [e, signValue, hj, abs_of_neg hj]
      · simp [e, signValue, hj, abs_of_nonneg (le_of_not_gt hj)]
    have h := eigenmatrix_scalar_norm_le _ _ _ (jointSignProjector_nonzero Q hQ e)
      (rho_frameNormal_projector Q hQ angles e)
    rw [he] at h
    have ha : 0 ≤ ∑ j, |angles j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
    simpa only [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] using h

#print axioms jointSignProjectors_sum_one
#print axioms rho_frameNormal_resolution
#print axioms exp_right_eigenmatrix
#print axioms exp_rho_frameNormal_projector
#print axioms exp_rho_frameNormal_resolution
#print axioms frameSign_norm
#print axioms eigenmatrix_scalar_norm_le
#print axioms rho_frameNormal_norm
end TrotterConnectedIsingResearch
