import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeSchurData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-! Exact Fourier and Gram identities for the original assembled new-node Schur matrix. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private noncomputable def sfF (N : ℕ) := QFTMatrix N ⊗ₖ QFTMatrix N
private noncomputable def sfMu (N : ℕ) (k : Fin N × Fin N) : ℝ :=
  (2/3 : ℝ)*(4-q1PeriodicCos N k.1-q1PeriodicCos N k.2-
    2*q1PeriodicCos N k.1*q1PeriodicCos N k.2)
private theorem sf_stiffness_fourier (N : ℕ) [NeZero N] :
    (sfF N)ᴴ*q1PeriodicStiffness2D N*sfF N=Matrix.diagonal (fun k => (sfMu N k:ℂ)) := by
  have h := q1_grid_fourier_diagonal N
  simp only [sfF,q1PeriodicStiffness2D,Matrix.mul_add,Matrix.add_mul,
    Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,h.1,h.2.1]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.add_apply,Matrix.kroneckerMap_apply,Matrix.diagonal_apply,
    Prod.mk.injEq]
  by_cases hi : i=k <;> by_cases hj : j=l
  · subst k;subst l
    simp only [and_self,ite_true]
    unfold q1PeriodicStiffnessSymbol q1PeriodicMassSymbol sfMu
    push_cast
    have hn : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
    field_simp
    ring
  · simp [hi,hj]
  · simp [hi,hj]
  · simp [hi,hj]
private theorem sf_pull {I J K : Type*} [Fintype I]
    (F : Matrix I J ℂ) (B : Matrix I I ℂ) (e : K → J) :
    (F.submatrix id e)ᴴ * B * F.submatrix id e =
      (Fᴴ * B * F).submatrix e e := by ext i j; rfl
private theorem sf_alias_cos (N : ℕ) [NeZero N] (e : Fin 2) (k : Fin N) :
    q1PeriodicCos (2*N) (q1AliasIndex N e k) = q1NodalSignedCos (q1AliasCos N k) e := by
  fin_cases e <;> simp [q1NodalSignedCos,q1_alias_cos_low,q1_alias_cos_high]
private theorem sf_fine_mu (N : ℕ) [NeZero N] (e : Fin 2 × Fin 2) (k : Fin N × Fin N) :
    sfMu (2*N) (q1NodalAliasIndex2D N (e,k)) =
      q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e := by
  change (2/3:ℝ)*(4-q1PeriodicCos (2*N) (q1AliasIndex N e.1 k.1)-
    q1PeriodicCos (2*N) (q1AliasIndex N e.2 k.2)-
    2*q1PeriodicCos (2*N) (q1AliasIndex N e.1 k.1)*
      q1PeriodicCos (2*N) (q1AliasIndex N e.2 k.2)) = _
  rw [sf_alias_cos,sf_alias_cos]
  rfl
private theorem sf_alias_stiffness (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ*q1PeriodicStiffness2D (2*N)*q1NodalAliasFourier2D N =
      Matrix.diagonal (fun a : Q1AliasCoords N =>
        (q1NodalAliasMu (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1:ℂ)) := by
  change ((sfF (2*N)).submatrix id (q1NodalAliasIndex2D N))ᴴ *
    q1PeriodicStiffness2D (2*N) *
    (sfF (2*N)).submatrix id (q1NodalAliasIndex2D N) = _
  rw [sf_pull,sf_stiffness_fourier]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.diagonal_apply,
    (q1NodalAliasIndex2D N).injective.eq_iff]
  by_cases h : a=b
  · subst b; simp only [ite_true]; rw [sf_fine_mu]
  · simp [h]
private theorem sf_original_fine_stiffness (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeFineStiffness N*q1NodalAliasFourier2D N =
      (((2*N:ℕ):ℂ)^2) • Matrix.diagonal (fun a : Q1AliasCoords N =>
        (q1NodalAliasMu (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1:ℂ)) := by
  unfold q1NodalNewNodeFineStiffness
  rw [Matrix.mul_smul,Matrix.smul_mul,sf_alias_stiffness]



private theorem sf_coarse_unitary (N : ℕ) [NeZero N] :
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



private theorem sf_g_pos (N : ℕ) [NeZero N] (k : Fin N × Fin N) (hk : k≠(0,0)) :
    0 < q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2) := by
  let A := 1-(q1AliasCos N k.1)^2
  let B := 1-(q1AliasCos N k.2)^2
  have hA : 0 ≤ A ∧ A ≤ 1 := by
    have h := q1_alias_cos_bounds N k.1
    dsimp only [A]
    constructor <;> nlinarith [sq_nonneg (q1AliasCos N k.1)]
  have hB : 0 ≤ B ∧ B ≤ 1 := by
    have h := q1_alias_cos_bounds N k.2
    dsimp only [B]
    constructor <;> nlinarith [sq_nonneg (q1AliasCos N k.2)]
  have hp : 0 < A+B := by
    by_cases hj : k.1=0
    · have hl : k.2≠0 := by intro hl; exact hk (Prod.ext hj hl)
      have h := q1_alias_cos_sq_lt_one N k.2 hl
      dsimp only [A,B] at *
      linarith
    · have h := q1_alias_cos_sq_lt_one N k.1 hj
      dsimp only [A,B] at *
      linarith
  have h1 := mul_nonneg hA.1 (sub_nonneg.mpr hB.2)
  have h2 := mul_nonneg hB.1 (sub_nonneg.mpr hA.2)
  change 0 < A+B-(4/3:ℝ)*A*B
  nlinarith

private theorem sf_weighted_lift (N : ℕ) [NeZero N] (k : Fin N × Fin N) (d : Fin 3) :
    (∑ e : Fin 2 × Fin 2,
      (q1NodalAliasV (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ)*
      (q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ)*
      q1NodalNewNodeLiftFourierBlock N k e d)=0 := by
  by_cases hk : k=(0,0)
  · subst k
    fin_cases d <;>
      norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,q1NodalNewNodeLiftFourierBlock,
        q1NodalNewNodeRationalLiftBlock,q1NodalNewNodeParitySign,q1DetailIndex,
        q1NodalAliasV,q1NodalAliasMu,q1NodalSignedCos,q1AliasCos]
  · have hg : (q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2):ℂ)≠0 := by
      exact_mod_cast ne_of_gt (sf_g_pos N k hk)
    fin_cases d <;>
      norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,q1NodalNewNodeLiftFourierBlock,
        q1NodalNewNodeRationalLiftBlock,hk,q1NodalNewNodeParitySign,q1DetailIndex,
        q1NodalAliasV,q1NodalAliasMu,q1NodalSignedCos,q1NodalNewNodeCouplingNumerator]
    all_goals
      push_cast
      field_simp [hg]
      try dsimp only [q1NodalAliasG]
      push_cast
      ring

private theorem sf_block_orthogonal (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    (q1NodalNewNodeFrameFourierBlock N k)ᴴ * q1NodalNewNodeFineSymbolBlock N k *
      q1NodalNewNodeLiftFourierBlock N k =
    (q1NodalNewNodeLiftFourierBlock N k)ᴴ * q1NodalNewNodeFineSymbolBlock N k *
      q1NodalNewNodeLiftFourierBlock N k := by
  have hz : (q1NodalNewNodeFrameFourierBlock N k-q1NodalNewNodeLiftFourierBlock N k)ᴴ *
      q1NodalNewNodeFineSymbolBlock N k * q1NodalNewNodeLiftFourierBlock N k=0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [q1NodalNewNodeFineSymbolBlock,Matrix.mul_diagonal,Matrix.conjTranspose_apply,
      Matrix.sub_apply,Matrix.zero_apply]
    by_cases hk : k=(0,0)
    · have he : q1NodalNewNodeFrameFourierBlock N k=q1NodalNewNodeLiftFourierBlock N k := by
        ext e d
        simp [q1NodalNewNodeFrameFourierBlock,q1NodalNewNodeLiftFourierBlock,
          q1NodalNewNodeRationalLiftBlock,q1NodalNewNodeRawFourierBlock,hk]
        split_ifs <;> simp
      simp [he]
    · let z : ℂ :=
        (q1NodalNewNodeCouplingNumerator (q1AliasCos N k.1) (q1AliasCos N k.2) i /
          q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2):ℝ) *
            star (q1NodalNewNodeColumnPhase N k i)
      calc
        _ = z * (∑ e : Fin 2 × Fin 2,
          (q1NodalAliasV (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ)*
          (q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ)*
          q1NodalNewNodeLiftFourierBlock N k e j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          have hd : q1NodalNewNodeFrameFourierBlock N k e i-
              q1NodalNewNodeLiftFourierBlock N k e i =
            ((q1NodalAliasV (q1AliasCos N k.1) (q1AliasCos N k.2) e *
              q1NodalNewNodeCouplingNumerator (q1AliasCos N k.1) (q1AliasCos N k.2) i /
              q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2):ℝ):ℂ) *
              q1NodalNewNodeColumnPhase N k i := by
            simp only [q1NodalNewNodeFrameFourierBlock,hk,false_and,if_false,
              q1NodalNewNodeRawFourierBlock,q1NodalNewNodeLiftFourierBlock,
              q1NodalNewNodeRationalLiftBlock]
            push_cast
            ring
          rw [hd,star_mul]
          have hr (x : ℝ) : star (x:ℂ)=(x:ℂ) := by simp
          rw [hr]
          dsimp only [z]
          push_cast
          ring
        _ = 0 := by rw [sf_weighted_lift,mul_zero]
  rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul] at hz
  exact sub_eq_zero.mp hz


private noncomputable def sfD (N : ℕ) : Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  Matrix.diagonal (fun a =>
    (q1NodalAliasMu (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1:ℂ))

private theorem sf_frame_blocks (N : ℕ) [NeZero N] :
    q1NodalNewNodeFrameFourierFamily N=Matrix.blockDiagonal (q1NodalNewNodeFrameFourierBlock N) := by
  ext a b
  simp only [q1NodalNewNodeFrameFourierFamily,Matrix.blockDiagonal_apply]

private theorem sf_lift_blocks (N : ℕ) [NeZero N] :
    q1NodalNewNodeLiftFourierFamily N=Matrix.blockDiagonal (q1NodalNewNodeLiftFourierBlock N) := by
  ext a b
  simp only [q1NodalNewNodeLiftFourierFamily,Matrix.blockDiagonal_apply]

private theorem sf_symbol_blocks (N : ℕ) :
    sfD N=Matrix.blockDiagonal (q1NodalNewNodeFineSymbolBlock N) := by
  ext ⟨e,k⟩ ⟨f,l⟩
  by_cases hk : k=l
  · subst l
    simp only [sfD,Matrix.diagonal_apply,Matrix.blockDiagonal_apply,
      q1NodalNewNodeFineSymbolBlock,Prod.mk.injEq,and_true,ite_true]
  · simp [sfD,Matrix.blockDiagonal_apply,Prod.mk.injEq,hk]

private theorem sf_family_gram (N : ℕ) [NeZero N] :
    (q1NodalNewNodeLiftFourierFamily N)ᴴ * sfD N * q1NodalNewNodeLiftFourierFamily N =
      q1NodalNewNodeSchurFourierFamily N := by
  rw [sf_lift_blocks,sf_symbol_blocks,Matrix.blockDiagonal_conjTranspose,
    ←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_mul]
  ext a b
  simp only [Matrix.blockDiagonal_apply,q1NodalNewNodeSchurFourierFamily,
    q1NodalNewNodeSchurFourierBlock]

private theorem sf_family_orthogonal (N : ℕ) [NeZero N] :
    (q1NodalNewNodeFrameFourierFamily N)ᴴ * sfD N * q1NodalNewNodeLiftFourierFamily N =
    (q1NodalNewNodeLiftFourierFamily N)ᴴ * sfD N * q1NodalNewNodeLiftFourierFamily N := by
  rw [sf_frame_blocks,sf_lift_blocks,sf_symbol_blocks,Matrix.blockDiagonal_conjTranspose,
    Matrix.blockDiagonal_conjTranspose,←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_mul,
    ←Matrix.blockDiagonal_mul,←Matrix.blockDiagonal_mul]
  congr 1
  funext k
  exact sf_block_orthogonal N k

private theorem sf_compress_product (N : ℕ) [NeZero N]
    (B J : Matrix (Fin (2*N) × Fin (2*N)) (Q1NodalNewNodeCoords N) ℂ) :
    (q1NodalNewNodeCoarseFourier N)ᴴ * (Bᴴ*q1NodalNewNodeFineStiffness N*J) *
      q1NodalNewNodeCoarseFourier N =
    ((q1NodalAliasFourier2D N)ᴴ*B*q1NodalNewNodeCoarseFourier N)ᴴ *
      ((q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeFineStiffness N*q1NodalAliasFourier2D N) *
      ((q1NodalAliasFourier2D N)ᴴ*J*q1NodalNewNodeCoarseFourier N) := by
  let W := q1NodalAliasFourier2D N
  have hu : W*Wᴴ=1 := (q1_nodal_alias_fourier_2d_unitary N).2
  change _ = (Wᴴ*B*_)ᴴ*(Wᴴ*_*W)*(Wᴴ*J*_)
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  simp only [←Matrix.mul_assoc W Wᴴ,hu,Matrix.one_mul]

private theorem sf_scaled_form (N : ℕ) [NeZero N]
    (B R : Matrix (Q1AliasCoords N) (Q1NodalNewNodeCoords N) ℂ) :
    ((q1NodalNewNodeMesh N:ℂ) • B)ᴴ * ((((2*N:ℕ):ℂ)^2) • sfD N) *
      ((q1NodalNewNodeMesh N:ℂ) • R) = Bᴴ*sfD N*R := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  have hs : (q1NodalNewNodeMesh N:ℂ)*((((2*N:ℕ):ℂ)^2)*
      star (q1NodalNewNodeMesh N:ℂ))=1 := by
    unfold q1NodalNewNodeMesh
    push_cast
    simp only [star_div₀,star_one,star_mul,star_ofNat,star_natCast]
    field_simp [hn]
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [hs,one_smul]

private theorem sf_fine_hermitian (N : ℕ) [NeZero N] :
    (q1NodalNewNodeFineStiffness N)ᴴ=q1NodalNewNodeFineStiffness N := by
  let W := q1NodalAliasFourier2D N
  let A := q1NodalNewNodeFineStiffness N
  have hu : W*Wᴴ=1 := (q1_nodal_alias_fourier_2d_unitary N).2
  have hc : (Wᴴ*A*W)ᴴ=Wᴴ*A*W := by
    change ((q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeFineStiffness N*
      q1NodalAliasFourier2D N)ᴴ = _
    rw [sf_original_fine_stiffness]
    ext i j
    by_cases h : i=j
    · subst j
      simp
    · simp [h,Ne.symm h]
  have h := congrArg (fun X => W*X*Wᴴ) hc
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] at h
  simpa only [←Matrix.mul_assoc W Wᴴ,hu,Matrix.one_mul,Matrix.mul_one] using h

private theorem sf_schur_left (N : ℕ) [NeZero N] :
    q1NodalNewNodeSchur N=(q1NodalNewNodeFrame N)ᴴ*q1NodalNewNodeFineStiffness N*
      q1NodalNewNodeRitzLift N := by
  unfold q1NodalNewNodeSchur q1NodalNewNodeRitzLift q1NodalNewNodeCoupling
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,sf_fine_hermitian,
    Matrix.mul_sub,Matrix.mul_assoc]

/-- The original assembled Schur matrix has the exact independent Fourier Gram family. -/
theorem q1_nodal_new_node_schur_fourier :
    ∀ (N : ℕ) [NeZero N],
    (q1NodalNewNodeCoarseFourier N)ᴴ * q1NodalNewNodeSchur N *
      q1NodalNewNodeCoarseFourier N = q1NodalNewNodeSchurFourierFamily N ∧
    q1NodalNewNodeSchur N =
      (q1NodalNewNodeRitzLift N)ᴴ * q1NodalNewNodeFineStiffness N *
        q1NodalNewNodeRitzLift N := by
  intro N _
  have hj := sf_compress_product N (q1NodalNewNodeRitzLift N) (q1NodalNewNodeRitzLift N)
  rw [q1_nodal_new_node_lift_fourier,sf_original_fine_stiffness] at hj
  change _ = ((q1NodalNewNodeMesh N:ℂ) • q1NodalNewNodeLiftFourierFamily N)ᴴ *
    ((((2*N:ℕ):ℂ)^2) • sfD N) *
    ((q1NodalNewNodeMesh N:ℂ) • q1NodalNewNodeLiftFourierFamily N) at hj
  rw [sf_scaled_form,sf_family_gram] at hj
  have hb := sf_compress_product N (q1NodalNewNodeFrame N) (q1NodalNewNodeRitzLift N)
  rw [q1_nodal_new_node_frame_fourier,q1_nodal_new_node_lift_fourier,
    sf_original_fine_stiffness] at hb
  change _ = ((q1NodalNewNodeMesh N:ℂ) • q1NodalNewNodeFrameFourierFamily N)ᴴ *
    ((((2*N:ℕ):ℂ)^2) • sfD N) *
    ((q1NodalNewNodeMesh N:ℂ) • q1NodalNewNodeLiftFourierFamily N) at hb
  rw [sf_scaled_form,sf_family_orthogonal,sf_family_gram] at hb
  have hs : (q1NodalNewNodeCoarseFourier N)ᴴ*q1NodalNewNodeSchur N*
      q1NodalNewNodeCoarseFourier N=q1NodalNewNodeSchurFourierFamily N := by
    rw [sf_schur_left]
    exact hb
  refine ⟨hs,?_⟩
  have he := hs.trans hj.symm
  let F := q1NodalNewNodeCoarseFourier N
  have hu : F*Fᴴ=1 := (sf_coarse_unitary N).2
  have h := congrArg (fun X => F*X*Fᴴ) he
  change F*(Fᴴ*q1NodalNewNodeSchur N*F)*Fᴴ =
    F*(Fᴴ*((q1NodalNewNodeRitzLift N)ᴴ*q1NodalNewNodeFineStiffness N*
      q1NodalNewNodeRitzLift N)*F)*Fᴴ at h
  simp only [Matrix.mul_assoc] at h
  simp only [←Matrix.mul_assoc F Fᴴ,hu,Matrix.one_mul,Matrix.mul_one] at h
  simpa only [Matrix.mul_assoc] using h

end QuantumAlgorithmResearch.RitzQuantumAccess
