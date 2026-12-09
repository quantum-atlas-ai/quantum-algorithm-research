import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeSchurData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeSchurFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeSchurInverse
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitz
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
set_option autoImplicit false

private noncomputable def ssF (N : ℕ) := QFTMatrix N ⊗ₖ QFTMatrix N
private noncomputable def ssMu (N : ℕ) (k : Fin N × Fin N) : ℝ :=
  (2/3 : ℝ)*(4-q1PeriodicCos N k.1-q1PeriodicCos N k.2-
    2*q1PeriodicCos N k.1*q1PeriodicCos N k.2)
private theorem ss_stiffness_fourier (N : ℕ) [NeZero N] :
    (ssF N)ᴴ*q1PeriodicStiffness2D N*ssF N=Matrix.diagonal (fun k => (ssMu N k:ℂ)) := by
  have h := q1_grid_fourier_diagonal N
  simp only [ssF,q1PeriodicStiffness2D,Matrix.mul_add,Matrix.add_mul,
    Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,h.1,h.2.1]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.add_apply,Matrix.kroneckerMap_apply,Matrix.diagonal_apply,
    Prod.mk.injEq]
  by_cases hi : i=k <;> by_cases hj : j=l
  · subst k;subst l
    simp only [and_self,ite_true]
    unfold q1PeriodicStiffnessSymbol q1PeriodicMassSymbol ssMu
    push_cast
    have hn : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
    field_simp
    ring
  · simp [hi,hj]
  · simp [hi,hj]
  · simp [hi,hj]
private theorem ss_pull {I J K : Type*} [Fintype I]
    (F : Matrix I J ℂ) (B : Matrix I I ℂ) (e : K → J) :
    (F.submatrix id e)ᴴ * B * F.submatrix id e =
      (Fᴴ * B * F).submatrix e e := by ext i j; rfl
private theorem ss_alias_cos (N : ℕ) [NeZero N] (e : Fin 2) (k : Fin N) :
    q1PeriodicCos (2*N) (q1AliasIndex N e k) = q1NodalSignedCos (q1AliasCos N k) e := by
  fin_cases e <;> simp [q1NodalSignedCos,q1_alias_cos_low,q1_alias_cos_high]
private theorem ss_fine_mu (N : ℕ) [NeZero N] (e : Fin 2 × Fin 2) (k : Fin N × Fin N) :
    ssMu (2*N) (q1NodalAliasIndex2D N (e,k)) =
      q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e := by
  change (2/3:ℝ)*(4-q1PeriodicCos (2*N) (q1AliasIndex N e.1 k.1)-
    q1PeriodicCos (2*N) (q1AliasIndex N e.2 k.2)-
    2*q1PeriodicCos (2*N) (q1AliasIndex N e.1 k.1)*
      q1PeriodicCos (2*N) (q1AliasIndex N e.2 k.2)) = _
  rw [ss_alias_cos,ss_alias_cos]
  rfl
private theorem ss_alias_stiffness (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ*q1PeriodicStiffness2D (2*N)*q1NodalAliasFourier2D N =
      Matrix.diagonal (fun a : Q1AliasCoords N =>
        (q1NodalAliasMu (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1:ℂ)) := by
  change ((ssF (2*N)).submatrix id (q1NodalAliasIndex2D N))ᴴ *
    q1PeriodicStiffness2D (2*N) *
    (ssF (2*N)).submatrix id (q1NodalAliasIndex2D N) = _
  rw [ss_pull,ss_stiffness_fourier]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.diagonal_apply,
    (q1NodalAliasIndex2D N).injective.eq_iff]
  by_cases h : a=b
  · subst b; simp only [ite_true]; rw [ss_fine_mu]
  · simp [h]
private theorem ss_original_fine_stiffness (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeFineStiffness N*q1NodalAliasFourier2D N =
      (((2*N:ℕ):ℂ)^2) • Matrix.diagonal (fun a : Q1AliasCoords N =>
        (q1NodalAliasMu (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1:ℂ)) := by
  unfold q1NodalNewNodeFineStiffness
  rw [Matrix.mul_smul,Matrix.smul_mul,ss_alias_stiffness]



private noncomputable def ssH : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  fun e d => (q1NodalNewNodeParitySign e d/2 : ℝ)

private theorem ssH_iso : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry ssH := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ssH,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two,q1NodalNewNodeParitySign,q1DetailIndex]

private theorem ss_phase_norm (N : ℕ) (k : Fin N × Fin N) :
    ‖Matrix.diagonal (q1NodalNewNodeColumnPhase N k)‖≤1 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro d
  simp only [q1NodalNewNodeColumnPhase,Complex.norm_exp_ofReal_mul_I,le_refl]

private theorem ss_mask_norm :
    ‖Matrix.diagonal (fun e : Fin 2 × Fin 2 => if e=(0,0) then (0:ℂ) else 1)‖≤1 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro e
  split_ifs <;> norm_num

private theorem ss_block_diagonal_slice {A I K : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (B : K → Matrix A I ℂ) (v : Qatlib.Foundations.PureStateMath.QState (I × K)) (a : A) (k : K) :
    (Matrix.blockDiagonal B *ᵥ v) (a,k) =
      (B k *ᵥ (fun b => v (b,k))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  simp [ite_mul]

private theorem ss_block_diagonal_norm_le {A I K : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (B : K → Matrix A I ℂ) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C) :
    ‖Matrix.blockDiagonal B‖ ≤ C := by
  refine l2_opNorm_le_of_mulVec_le hC (Matrix.blockDiagonal B) fun v => ?_
  have hs : (∑ r, ‖(Matrix.blockDiagonal B *ᵥ v) r‖ ^ 2) ≤
      C ^ 2 * ∑ r, ‖v r‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hb := (l2_norm_mulVec_fromVec_le (B k) (fun a => v (a,k))).trans
      (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow, norm_toEuclidean_fromVec_sq, norm_toEuclidean_fromVec_sq] at hsq
    simpa only [ss_block_diagonal_slice] using hsq
  rw [← norm_toEuclidean_fromVec_sq, ← norm_toEuclidean_fromVec_sq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa only [mul_pow] using hs


private theorem ss_coarse_unitary (N : ℕ) [NeZero N] :
    (q1NodalNewNodeCoarseFourier N)ᴴ*q1NodalNewNodeCoarseFourier N=1 ∧
      q1NodalNewNodeCoarseFourier N*(q1NodalNewNodeCoarseFourier N)ᴴ=1 := by
  have he : q1NodalNewNodeCoarseFourier N=
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (QFTMatrix N ⊗ₖ QFTMatrix N) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [q1NodalNewNodeCoarseFourier,Matrix.kronecker_apply,Matrix.one_apply]
    split_ifs <;> simp
  have hq := q1_grid_fourier_unitary N
  constructor <;> simp only [he,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ←Matrix.mul_kronecker_mul,hq.1,hq.2,Matrix.one_mul,Matrix.one_kronecker_one]



private theorem ss_mu_bounds (x y : ℝ) (hx : -1 ≤ x ∧ x ≤ 1)
    (hy : -1 ≤ y ∧ y ≤ 1) :
    0 ≤ (2/3:ℝ)*(4-x-y-2*x*y) ∧ (2/3:ℝ)*(4-x-y-2*x*y) ≤ 4 := by
  have h1 := mul_nonneg (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ 1-y)
  have h2 := mul_nonneg (by linarith : 0 ≤ 1-x) (by linarith : 0 ≤ 1+y)
  have h3 := mul_nonneg (by linarith : 0 ≤ 1-x) (by linarith : 0 ≤ 1-y)
  have h4 := mul_nonneg (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ 1+y)
  constructor <;> nlinarith

private theorem ss_alias_mu_bounds (N : ℕ) (k : Fin N × Fin N)
    (e : Fin 2 × Fin 2) :
    0 ≤ q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e ∧
    q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e ≤ 4 := by
  apply ss_mu_bounds
  · have h := q1_alias_cos_bounds N k.1
    unfold q1NodalSignedCos
    split_ifs <;> constructor <;> linarith
  · have h := q1_alias_cos_bounds N k.2
    unfold q1NodalSignedCos
    split_ifs <;> constructor <;> linarith

private noncomputable def ssA (N : ℕ) : Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.diagonal (fun a => (q1NodalAliasMu (q1AliasCos N a.2.1)
    (q1AliasCos N a.2.2) a.1 : ℂ))

private theorem ssA_psd (N : ℕ) : (ssA N).PosSemidef := by
  rw [ssA, Matrix.posSemidef_diagonal_iff]
  intro a
  exact_mod_cast (ss_alias_mu_bounds N a.2 a.1).1

private theorem ssA_norm (N : ℕ) : ‖ssA N‖ ≤ 4 := by
  rw [ssA, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤4)).mpr
  intro a
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ss_alias_mu_bounds N a.2 a.1).1]
  exact (ss_alias_mu_bounds N a.2 a.1).2

private theorem ss_green_psd (N : ℕ) [NeZero N] :
    (q1PeriodicReducedGreen2D N).PosSemidef := by
  have he : (q1PeriodicEnergyGreen2D N).PosSemidef := by
    rw [q1PeriodicEnergyGreen2D, Matrix.posSemidef_diagonal_iff]
    intro k
    split_ifs
    · exact le_rfl
    · rw [← Complex.ofReal_inv]
      exact_mod_cast inv_nonneg.mpr (add_nonneg
        (q1_periodic_energy_nonneg N k.1) (q1_periodic_energy_nonneg N k.2))
  have hg := he.mul_mul_conjTranspose_same (q1PeriodicFrame2D N)
  change (((((1/(N:ℝ))^2:ℝ):ℂ) • q1PeriodicGreen2D N)).PosSemidef
  exact hg.smul (by exact_mod_cast (sq_nonneg (1/(N:ℝ))))

private theorem ss_frame_block_norm (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    ‖q1NodalNewNodeFrameFourierBlock N k‖ ≤ 1 := by
  have hh : ‖ssH‖ ≤ 1 := isometry_norm_le ssH_iso
  let D := Matrix.diagonal (q1NodalNewNodeColumnPhase N k)
  have hd : ‖D‖ ≤ 1 := ss_phase_norm N k
  by_cases hz : k=(0,0)
  · let Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.diagonal (fun e => if e=(0,0) then 0 else 1)
    have he : q1NodalNewNodeFrameFourierBlock N k = Q * ssH * D := by
      ext e d
      simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Q,D,
        q1NodalNewNodeFrameFourierBlock,q1NodalNewNodeRawFourierBlock,ssH,hz,true_and]
      split_ifs <;> simp
    rw [he]
    calc
      _ ≤ (‖Q‖*‖ssH‖)*‖D‖ := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1*1)*1 := mul_le_mul (mul_le_mul (ss_mask_norm) hh (norm_nonneg _) (by norm_num))
        hd (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  · have he : q1NodalNewNodeFrameFourierBlock N k = ssH * D := by
      ext e d
      simp [Matrix.mul_diagonal,D,q1NodalNewNodeFrameFourierBlock,hz,
        q1NodalNewNodeRawFourierBlock,ssH]
    rw [he]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hh hd (norm_nonneg _) (by norm_num)).trans (by norm_num))

private theorem ss_frame_family_norm (N : ℕ) [NeZero N] :
    ‖q1NodalNewNodeFrameFourierFamily N‖ ≤ 1 := by
  have he : q1NodalNewNodeFrameFourierFamily N =
      Matrix.blockDiagonal (q1NodalNewNodeFrameFourierBlock N) := by
    ext a b
    simp only [q1NodalNewNodeFrameFourierFamily,Matrix.blockDiagonal_apply]
  rw [he]
  exact ss_block_diagonal_norm_le _ 1 (by norm_num) (ss_frame_block_norm N)


private theorem ss_fine_psd (N : ℕ) [NeZero N] :
    (q1NodalNewNodeFineStiffness N).PosSemidef := by
  let W := q1NodalAliasFourier2D N
  have hu := (q1_nodal_alias_fourier_2d_unitary N).2
  have hd := (ssA_psd N).smul
    (show (0:ℂ) ≤ (((2*N:ℕ):ℂ)^2) by exact_mod_cast sq_nonneg (((2*N:ℕ):ℝ)))
  have ht := hd.mul_mul_conjTranspose_same W
  change (W * ((((2*N:ℕ):ℂ)^2) • ssA N) * Wᴴ).PosSemidef at ht
  change (W * ((((2*N:ℕ):ℂ)^2) • Matrix.diagonal (fun a : Q1AliasCoords N =>
    (q1NodalAliasMu (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1:ℂ))) * Wᴴ).PosSemidef at ht
  rw [←ss_original_fine_stiffness] at ht
  have hr : W*(Wᴴ*q1NodalNewNodeFineStiffness N*W)*Wᴴ = q1NodalNewNodeFineStiffness N := by
    calc
      _ = (W*Wᴴ)*q1NodalNewNodeFineStiffness N*(W*Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu,Matrix.one_mul,Matrix.mul_one]
  exact hr ▸ ht

private noncomputable def ssB (N : ℕ) :
    Matrix (Q1NodalNewNodeCoords N) (Q1NodalNewNodeCoords N) ℂ :=
  (q1NodalNewNodeFrame N)ᴴ * q1NodalNewNodeFineStiffness N * q1NodalNewNodeFrame N

private theorem ss_B_fourier (N : ℕ) [NeZero N] :
    (q1NodalNewNodeCoarseFourier N)ᴴ * ssB N * q1NodalNewNodeCoarseFourier N =
      (q1NodalNewNodeFrameFourierFamily N)ᴴ * ssA N * q1NodalNewNodeFrameFourierFamily N := by
  let W := q1NodalAliasFourier2D N
  let F := q1NodalNewNodeCoarseFourier N
  let B := q1NodalNewNodeFrame N
  let A := q1NodalNewNodeFineStiffness N
  have hu : W*Wᴴ=1 := (q1_nodal_alias_fourier_2d_unitary N).2
  have ht : Fᴴ*(Bᴴ*A*B)*F = (Wᴴ*B*F)ᴴ*(Wᴴ*A*W)*(Wᴴ*B*F) := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    simp only [←Matrix.mul_assoc W Wᴴ,hu,Matrix.one_mul]
  change Fᴴ*(Bᴴ*A*B)*F = _
  rw [ht]
  change (Wᴴ*q1NodalNewNodeFrame N*F)ᴴ *
    (Wᴴ*q1NodalNewNodeFineStiffness N*W) * (Wᴴ*q1NodalNewNodeFrame N*F) = _
  rw [q1_nodal_new_node_frame_fourier,ss_original_fine_stiffness]
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs : (q1NodalNewNodeMesh N:ℂ) *
      ((((2*N:ℕ):ℂ)^2) * star (q1NodalNewNodeMesh N:ℂ)) = 1 := by
    have hstar : star (q1NodalNewNodeMesh N:ℂ) = (q1NodalNewNodeMesh N:ℂ) := by simp
    rw [hstar]
    unfold q1NodalNewNodeMesh
    push_cast
    field_simp [hN]
  rw [hs,one_smul]
  rfl

private theorem ss_B_norm (N : ℕ) [NeZero N] : ‖ssB N‖ ≤ 4 := by
  let F := q1NodalNewNodeCoarseFourier N
  let B := q1NodalNewNodeFrameFourierFamily N
  have hu : F*Fᴴ=1 := (ss_coarse_unitary N).2
  have hf : ‖F‖≤1 := isometry_norm_le (ss_coarse_unitary N).1
  have hfh : ‖Fᴴ‖≤1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hf
  have he : ssB N = F*(Bᴴ*ssA N*B)*Fᴴ := by
    have hx : Fᴴ*ssB N*F = Bᴴ*ssA N*B := ss_B_fourier N
    rw [←hx]
    symm
    calc
      _ = (F*Fᴴ)*ssB N*(F*Fᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu,Matrix.one_mul,Matrix.mul_one]
  have hb : ‖B‖≤1 := ss_frame_family_norm N
  have hbh : ‖Bᴴ‖≤1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hb
  have hgram : ‖Bᴴ*ssA N*B‖ ≤ 4 := by
    calc
      _ ≤ (‖Bᴴ‖*‖ssA N‖)*‖B‖ := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1*4)*1 := mul_le_mul
        (mul_le_mul hbh (ssA_norm N) (norm_nonneg _) (by norm_num)) hb (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  rw [he]
  calc
    _ ≤ (‖F‖*‖Bᴴ*ssA N*B‖)*‖Fᴴ‖ := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1*4)*1 := mul_le_mul
      (mul_le_mul hf hgram (norm_nonneg _) (by norm_num)) hfh (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

private theorem ss_schur_le_B (N : ℕ) [NeZero N] : q1NodalNewNodeSchur N ≤ ssB N := by
  rw [Matrix.le_iff]
  have he : ssB N - q1NodalNewNodeSchur N =
      (q1NodalNewNodeCoupling N)ᴴ * q1PeriodicReducedGreen2D N * q1NodalNewNodeCoupling N := by
    simp only [ssB,q1NodalNewNodeSchur,sub_sub_cancel]
  rw [he]
  exact (ss_green_psd N).conjTranspose_mul_mul_same _


private theorem ss_L_blocks (N : ℕ) : q1NodalNewNodeLeftInverseFamily N =
    Matrix.blockDiagonal (q1NodalNewNodeLeftInverseBlock N) := by
  ext a b
  simp only [q1NodalNewNodeLeftInverseFamily,Matrix.blockDiagonal_apply]

private theorem ss_R_blocks (N : ℕ) [NeZero N] : q1NodalNewNodeLiftFourierFamily N =
    Matrix.blockDiagonal (q1NodalNewNodeLiftFourierBlock N) := by
  ext a b
  simp only [q1NodalNewNodeLiftFourierFamily,Matrix.blockDiagonal_apply]

private theorem ss_S_blocks (N : ℕ) [NeZero N] : q1NodalNewNodeSchurFourierFamily N =
    Matrix.blockDiagonal (q1NodalNewNodeSchurFourierBlock N) := by
  ext a b
  simp only [q1NodalNewNodeSchurFourierFamily,Matrix.blockDiagonal_apply]

private theorem ss_X_blocks (N : ℕ) [NeZero N] : q1NodalNewNodeSchurInverseFamily N =
    Matrix.blockDiagonal (q1NodalNewNodeSchurInverseBlock N) := by
  ext a b
  simp only [q1NodalNewNodeSchurInverseFamily,Matrix.blockDiagonal_apply]

private theorem ss_X_factor (N : ℕ) [NeZero N] :
    q1NodalNewNodeSchurInverseFamily N =
      q1NodalNewNodeLeftInverseFamily N * q1NodalRationalRitzFamily N *
        (q1NodalNewNodeLeftInverseFamily N)ᴴ := by
  rw [ss_X_blocks,ss_L_blocks,q1NodalRationalRitzFamily,
    Matrix.blockDiagonal_conjTranspose,←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_mul]
  rfl

private theorem ss_X_norm (N : ℕ) [NeZero N]
    (hL : ‖q1NodalNewNodeLeftInverseFamily N‖ ≤ 3) :
    ‖q1NodalNewNodeSchurInverseFamily N‖ ≤ 108 := by
  let L := q1NodalNewNodeLeftInverseFamily N
  have hLh : ‖Lᴴ‖≤3 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hL
  rw [ss_X_factor]
  calc
    _ ≤ (‖L‖*‖q1NodalRationalRitzFamily N‖)*‖Lᴴ‖ := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (3*12)*3 := mul_le_mul
      (mul_le_mul hL (q1_nodal_rational_ritz_family_norm N) (norm_nonneg _) (by norm_num))
      hLh (norm_nonneg _) (by norm_num)
    _ = 108 := by norm_num

private theorem ss_candidate_norm (N : ℕ) [NeZero N]
    (hL : ‖q1NodalNewNodeLeftInverseFamily N‖ ≤ 3) :
    ‖q1NodalNewNodeSchurInverseCandidate N‖ ≤ 108 := by
  let F := q1NodalNewNodeCoarseFourier N
  have hf : ‖F‖≤1 := isometry_norm_le (ss_coarse_unitary N).1
  have hfh : ‖Fᴴ‖≤1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hf
  unfold q1NodalNewNodeSchurInverseCandidate
  calc
    _ ≤ (‖F‖*‖q1NodalNewNodeSchurInverseFamily N‖)*‖Fᴴ‖ := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1*108)*1 := mul_le_mul
      (mul_le_mul hf (ss_X_norm N hL) (norm_nonneg _) (by norm_num)) hfh
      (norm_nonneg _) (by norm_num)
    _ = 108 := by norm_num

private theorem ss_family_inverse (N : ℕ) [NeZero N]
    (hi : ∀ k : Fin N × Fin N,
      q1NodalNewNodeSchurFourierBlock N k * q1NodalNewNodeSchurInverseBlock N k = 1 ∧
      q1NodalNewNodeSchurInverseBlock N k * q1NodalNewNodeSchurFourierBlock N k = 1) :
    q1NodalNewNodeSchurFourierFamily N * q1NodalNewNodeSchurInverseFamily N = 1 ∧
    q1NodalNewNodeSchurInverseFamily N * q1NodalNewNodeSchurFourierFamily N = 1 := by
  rw [ss_S_blocks,ss_X_blocks]
  constructor
  · rw [←Matrix.blockDiagonal_mul]
    simp only [(hi _).1]
    exact Matrix.blockDiagonal_one
  · rw [←Matrix.blockDiagonal_mul]
    simp only [(hi _).2]
    exact Matrix.blockDiagonal_one

private theorem ss_family_factor (N : ℕ) [NeZero N]
    (hi : ∀ k : Fin N × Fin N,
      q1NodalRationalRitzBlock N k =
        q1NodalNewNodeLiftFourierBlock N k * q1NodalNewNodeSchurInverseBlock N k *
          (q1NodalNewNodeLiftFourierBlock N k)ᴴ) :
    q1NodalRationalRitzFamily N =
      q1NodalNewNodeLiftFourierFamily N * q1NodalNewNodeSchurInverseFamily N *
        (q1NodalNewNodeLiftFourierFamily N)ᴴ := by
  rw [q1NodalRationalRitzFamily,ss_R_blocks,ss_X_blocks,
    Matrix.blockDiagonal_conjTranspose,←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_mul]
  congr 1
  funext k
  exact hi k


private theorem ss_candidate_inverse (N : ℕ) [NeZero N]
    (hS : (q1NodalNewNodeCoarseFourier N)ᴴ * q1NodalNewNodeSchur N *
      q1NodalNewNodeCoarseFourier N = q1NodalNewNodeSchurFourierFamily N)
    (hi : q1NodalNewNodeSchurFourierFamily N * q1NodalNewNodeSchurInverseFamily N = 1 ∧
      q1NodalNewNodeSchurInverseFamily N * q1NodalNewNodeSchurFourierFamily N = 1) :
    q1NodalNewNodeSchur N * q1NodalNewNodeSchurInverseCandidate N = 1 ∧
    q1NodalNewNodeSchurInverseCandidate N * q1NodalNewNodeSchur N = 1 := by
  let F := q1NodalNewNodeCoarseFourier N
  let S := q1NodalNewNodeSchurFourierFamily N
  let X := q1NodalNewNodeSchurInverseFamily N
  have hu : F*Fᴴ=1 := (ss_coarse_unitary N).2
  have hv : Fᴴ*F=1 := (ss_coarse_unitary N).1
  have he : q1NodalNewNodeSchur N = F*S*Fᴴ := by
    change Fᴴ*q1NodalNewNodeSchur N*F=S at hS
    rw [←hS]
    symm
    calc
      _ = (F*Fᴴ)*q1NodalNewNodeSchur N*(F*Fᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu,Matrix.one_mul,Matrix.mul_one]
  change q1NodalNewNodeSchur N*(F*X*Fᴴ)=1 ∧ (F*X*Fᴴ)*q1NodalNewNodeSchur N=1
  rw [he]
  constructor
  · calc
      _ = F*(S*X)*Fᴴ := by
        simp only [Matrix.mul_assoc]
        rw [←Matrix.mul_assoc Fᴴ F,hv,Matrix.one_mul]
      _ = 1 := by rw [hi.1,Matrix.mul_one,hu]
  · calc
      _ = F*(X*S)*Fᴴ := by
        simp only [Matrix.mul_assoc]
        rw [←Matrix.mul_assoc Fᴴ F,hv,Matrix.one_mul]
      _ = 1 := by rw [hi.2,Matrix.mul_one,hu]


private theorem ss_alias_conjugation_injective (N : ℕ) [NeZero N]
    {A B : Matrix (Fin (2*N) × Fin (2*N)) (Fin (2*N) × Fin (2*N)) ℂ}
    (he : (q1NodalAliasFourier2D N)ᴴ*A*q1NodalAliasFourier2D N =
      (q1NodalAliasFourier2D N)ᴴ*B*q1NodalAliasFourier2D N) : A=B := by
  let W := q1NodalAliasFourier2D N
  have hu : W*Wᴴ=1 := (q1_nodal_alias_fourier_2d_unitary N).2
  have hc (M : Matrix (Fin (2*N) × Fin (2*N)) (Fin (2*N) × Fin (2*N)) ℂ) :
      W*(Wᴴ*M*W)*Wᴴ=M := by
    calc
      _ = (W*Wᴴ)*M*(W*Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu,Matrix.one_mul,Matrix.mul_one]
  have ht := congrArg (fun M => W*M*Wᴴ) he
  change W*(Wᴴ*A*W)*Wᴴ = W*(Wᴴ*B*W)*Wᴴ at ht
  simpa only [hc] using ht

private theorem ss_factor_transport (N : ℕ) [NeZero N]
    (hinv : (q1NodalNewNodeSchur N)⁻¹ = q1NodalNewNodeSchurInverseCandidate N)
    (hfac : q1NodalRationalRitzFamily N =
      q1NodalNewNodeLiftFourierFamily N * q1NodalNewNodeSchurInverseFamily N *
        (q1NodalNewNodeLiftFourierFamily N)ᴴ) :
    q1PeriodicReducedRitz2D N =
      q1NodalNewNodeRitzLift N * (q1NodalNewNodeSchur N)⁻¹ *
        (q1NodalNewNodeRitzLift N)ᴴ := by
  apply ss_alias_conjugation_injective N
  rw [q1_periodic_reduced_ritz_unrotated_alias]
  symm
  let W := q1NodalAliasFourier2D N
  let F := q1NodalNewNodeCoarseFourier N
  let J := q1NodalNewNodeRitzLift N
  let X := q1NodalNewNodeSchurInverseFamily N
  let R := q1NodalNewNodeLiftFourierFamily N
  rw [hinv]
  change Wᴴ*(J*(F*X*Fᴴ)*Jᴴ)*W = (q1RitzMeshScale N:ℂ) • q1NodalRationalRitzFamily N
  have ht : Wᴴ*(J*(F*X*Fᴴ)*Jᴴ)*W = (Wᴴ*J*F)*X*(Wᴴ*J*F)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [ht]
  change (Wᴴ*q1NodalNewNodeRitzLift N*F)*X*(Wᴴ*q1NodalNewNodeRitzLift N*F)ᴴ = _
  rw [q1_nodal_new_node_lift_fourier]
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hs : star (q1NodalNewNodeMesh N:ℂ)*(q1NodalNewNodeMesh N:ℂ) =
      (q1RitzMeshScale N:ℂ) := by
    have hstar : star (q1NodalNewNodeMesh N:ℂ) = (q1NodalNewNodeMesh N:ℂ) := by simp
    rw [hstar]
    simp only [q1NodalNewNodeMesh,q1RitzMeshScale]
    push_cast
    ring
  rw [hs,←hfac]


private theorem ss_stability_transport (N : ℕ) [NeZero N]
    (hS : (q1NodalNewNodeCoarseFourier N)ᴴ * q1NodalNewNodeSchur N *
      q1NodalNewNodeCoarseFourier N = q1NodalNewNodeSchurFourierFamily N)
    (hGram : q1NodalNewNodeSchur N =
      (q1NodalNewNodeRitzLift N)ᴴ * q1NodalNewNodeFineStiffness N * q1NodalNewNodeRitzLift N)
    (hL : ‖q1NodalNewNodeLeftInverseFamily N‖ ≤ 3)
    (hi : q1NodalNewNodeSchurFourierFamily N * q1NodalNewNodeSchurInverseFamily N = 1 ∧
      q1NodalNewNodeSchurInverseFamily N * q1NodalNewNodeSchurFourierFamily N = 1) :
    (q1NodalNewNodeSchur N).PosDef ∧
    IsUnit (q1NodalNewNodeSchur N) ∧
    q1NodalNewNodeSchur N * (q1NodalNewNodeSchur N)⁻¹ = 1 ∧
    (q1NodalNewNodeSchur N)⁻¹ * q1NodalNewNodeSchur N = 1 ∧
    (q1NodalNewNodeSchur N)⁻¹ = q1NodalNewNodeSchurInverseCandidate N ∧
    ‖q1NodalNewNodeSchur N‖ ≤ (4 : ℝ) ∧
    ‖(q1NodalNewNodeSchur N)⁻¹‖ ≤ (108 : ℝ) := by
  have hpsd : (q1NodalNewNodeSchur N).PosSemidef := by
    rw [hGram]
    exact (ss_fine_psd N).conjTranspose_mul_mul_same _
  have hc := ss_candidate_inverse N hS hi
  have hu : IsUnit (q1NodalNewNodeSchur N) := IsUnit.of_mul_eq_one _ hc.1
  have hpd := hpsd.posDef_iff_isUnit.mpr hu
  have he : (q1NodalNewNodeSchur N)⁻¹ = q1NodalNewNodeSchurInverseCandidate N :=
    Matrix.inv_eq_right_inv hc.1
  have hn : ‖q1NodalNewNodeSchur N‖ ≤ 4 := by
    letI : CStarAlgebra (Matrix (Q1NodalNewNodeCoords N) (Q1NodalNewNodeCoords N) ℂ) := {}
    letI : NonUnitalCStarAlgebra (Matrix (Q1NodalNewNodeCoords N) (Q1NodalNewNodeCoords N) ℂ) :=
      CStarAlgebra.toNonUnitalCStarAlgebra _
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg (ss_schur_le_B N) hpsd.nonneg).trans
      (ss_B_norm N)
  refine ⟨hpd,hu,?_,?_,he,hn,?_⟩
  · rw [he]
    exact hc.1
  · rw [he]
    exact hc.2
  · rw [he]
    exact ss_candidate_norm N hL


/-- The original assembled nodal Schur matrix is genuinely invertible and uniformly stable. -/
theorem q1_nodal_new_node_schur_stability :
    ∀ (N : ℕ) [NeZero N],
    (q1NodalNewNodeSchur N).PosDef ∧
    IsUnit (q1NodalNewNodeSchur N) ∧
    q1NodalNewNodeSchur N * (q1NodalNewNodeSchur N)⁻¹ = 1 ∧
    (q1NodalNewNodeSchur N)⁻¹ * q1NodalNewNodeSchur N = 1 ∧
    (q1NodalNewNodeSchur N)⁻¹ = q1NodalNewNodeSchurInverseCandidate N ∧
    ‖q1NodalNewNodeSchur N‖ ≤ (4 : ℝ) ∧
    ‖(q1NodalNewNodeSchur N)⁻¹‖ ≤ (108 : ℝ) := by
  intro N _
  have hf := q1_nodal_new_node_schur_fourier N
  have hi := q1_nodal_new_node_schur_block_inverse N
  exact ss_stability_transport N hf.1 hf.2 hi.1 (ss_family_inverse N
    (fun k => ⟨(hi.2 k).2.2.2.1,(hi.2 k).2.2.2.2.1⟩))

/-- Original reduced nodal Ritz correction through the original new-node Schur inverse. -/
theorem q1_periodic_reduced_ritz_new_node_schur :
    ∀ (N : ℕ) [NeZero N],
    q1PeriodicReducedRitz2D N =
      q1NodalNewNodeRitzLift N * (q1NodalNewNodeSchur N)⁻¹ *
        (q1NodalNewNodeRitzLift N)ᴴ := by
  intro N _
  have hs := q1_nodal_new_node_schur_stability N
  have hi := q1_nodal_new_node_schur_block_inverse N
  exact ss_factor_transport N hs.2.2.2.2.1 (ss_family_factor N
    (fun k => (hi.2 k).2.2.2.2.2))

end QuantumAlgorithmResearch.RitzQuantumAccess
