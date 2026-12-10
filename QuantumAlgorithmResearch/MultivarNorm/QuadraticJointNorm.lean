module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticRaw
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticCertificate
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
public import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Sharp xy norm on the unchanged original joint domain -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem quadratic_corner_norm {S : Type} [Fintype S] [DecidableEq S]
    (M : Matrix (QuadraticPort × S) (QuadraticPort × S) ℂ) (hM : ‖M‖ ≤ 1)
    (p q : QuadraticPort) : ‖M.submatrix (fun i => (p,i)) (fun j => (q,j))‖ ≤ 1 := by
  let L := Qatlib.Concepts.BlockEncoding.EncodingCore.encodingFiber (I := S) p
  let R := Qatlib.Concepts.BlockEncoding.EncodingCore.encodingFiber (I := S) q
  have hL : ‖Lᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact Qatlib.Concepts.BlockEncoding.EncodingCore.isometry_norm_le (Qatlib.Concepts.BlockEncoding.EncodingCore.encodingFiber_isIsometry p)
  have hR : ‖R‖ ≤ 1 :=
    Qatlib.Concepts.BlockEncoding.EncodingCore.isometry_norm_le (Qatlib.Concepts.BlockEncoding.EncodingCore.encodingFiber_isIsometry q)
  have hleft : ‖Lᴴ*M‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul _ _).trans (by
      simpa using mul_le_mul hL hM (norm_nonneg M) zero_le_one)
  have hfull : ‖Lᴴ*M*R‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul _ _).trans (by
      simpa using mul_le_mul hleft hR (norm_nonneg R) zero_le_one)
  have he : Lᴴ*M*R = M.submatrix (fun i => (p,i)) (fun j => (q,j)) := by
    ext i j
    simp [L, R, Matrix.mul_apply, Qatlib.Concepts.BlockEncoding.EncodingCore.encodingFiber_apply, Matrix.submatrix_apply]
  rw [← he]
  exact hfull

/-- The supplied joint block bounds the two original letters with different weights. -/
theorem quadratic_letter_bounds {S : Type} [Fintype S] [DecidableEq S]
    (A : Bool → Matrix S S ℂ) (hM : ‖packingJointBlock quadraticF A‖ ≤ 1) :
    ‖A false‖ ≤ 1 ∧ ‖A true‖ ≤ 1/2 := by
  have hx := quadratic_corner_norm (packingJointBlock quadraticF A) hM (Sum.inl 1) (Sum.inl 0)
  have hy := quadratic_corner_norm (packingJointBlock quadraticF A) hM (Sum.inl 0) (Sum.inl 1)
  have ex : (packingJointBlock quadraticF A).submatrix
      (fun i => (Sum.inl 1,i)) (fun j => (Sum.inl 0,j)) = A false := by
    ext i j
    simp [Matrix.submatrix_apply, packingJointBlock, quadraticF]
  have ey : (packingJointBlock quadraticF A).submatrix
      (fun i => (Sum.inl 0,i)) (fun j => (Sum.inl 1,j)) = (2 : ℂ) • A true := by
    ext i j
    simp [Matrix.submatrix_apply, packingJointBlock, quadraticF]
  rw [ex] at hx
  rw [ey] at hy
  change ‖((2 : ℂ) • A true : Matrix S S ℂ)‖ ≤ 1 at hy
  norm_num [norm_smul] at hy
  exact ⟨hx, by linarith only [hy]⟩

/-- The pure xy polynomial is bounded by 1/2 at every finite matrix level. -/
theorem quadratic_xy_norm_bound {S : Type} [Fintype S] [DecidableEq S]
    (A : Bool → Matrix S S ℂ) (hM : ‖packingJointBlock quadraticF A‖ ≤ 1) :
    ‖A false * A true‖ ≤ 1/2 := by
  obtain ⟨hx,hy⟩ := quadratic_letter_bounds A hM
  exact (Matrix.l2_opNorm_mul _ _).trans (by
    simpa using mul_le_mul hx hy (norm_nonneg (A true)) zero_le_one)

/-- The norm domain is exactly the physical original-raw access domain. -/
theorem quadratic_raw_domain_iff {S : Type} [Fintype S] [DecidableEq S]
    (A : Bool → Matrix S S ℂ) :
    (∃ U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ,
      U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ ∧
      (quadraticFrame.kronecker (1 : Matrix S S ℂ))ᴴ * U *
        quadraticFrame.kronecker (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) ↔
      ‖packingJointBlock quadraticF A‖ ≤ 1 := by
  constructor
  · rintro ⟨U,hU,hs⟩
    have hf : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (quadraticFrame.kronecker (1 : Matrix S S ℂ)) := by
      unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
      dsimp only [Matrix.kronecker]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, show quadraticFrameᴴ * quadraticFrame = 1 from quadratic_frame_isometry,
        Matrix.one_mul, Matrix.one_kronecker_one]
    have hn := Qatlib.Concepts.BlockEncoding.EncodingCore.l2_norm_compress_le_one hf hU hf
    simpa only [compress, hs] using hn
  · exact quadratic_raw_of_contraction A

end QuantumAlgorithmResearch.MultivarNorm
