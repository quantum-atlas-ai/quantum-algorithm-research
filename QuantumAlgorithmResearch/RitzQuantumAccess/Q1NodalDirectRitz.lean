import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitzData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicReducedBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-! Original reduced Ritz in its complete unrotated nodal Fourier basis. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private noncomputable def ndF (N : ℕ) := QFTMatrix N ⊗ₖ QFTMatrix N
private noncomputable def ndMu (N : ℕ) (k : Fin N × Fin N) : ℝ :=
  (2/3 : ℝ)*(4-q1PeriodicCos N k.1-q1PeriodicCos N k.2-
    2*q1PeriodicCos N k.1*q1PeriodicCos N k.2)
private noncomputable def ndS (N : ℕ) (k : Fin N × Fin N) : ℂ :=
  (Real.sqrt (q1PeriodicMassSymbol N k.1) : ℂ)⁻¹ *
    (Real.sqrt (q1PeriodicMassSymbol N k.2) : ℂ)⁻¹
private noncomputable def ndG (N : ℕ) [NeZero N] (k : Fin N × Fin N) : ℂ :=
  if k=(0,0) then 0 else (ndMu N k : ℂ)⁻¹

private theorem ndF_unitary (N : ℕ) [NeZero N] :
    (ndF N)ᴴ * ndF N = 1 ∧ ndF N * (ndF N)ᴴ = 1 := by
  have h := q1_grid_fourier_unitary N
  constructor <;> simp only [ndF,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,h.1,h.2,Matrix.one_kronecker_one]

/-- Every original fine nodal mode is represented by this unrotated Fourier basis. -/
theorem q1_nodal_alias_fourier_2d_unitary (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ * q1NodalAliasFourier2D N = 1 ∧
      q1NodalAliasFourier2D N * (q1NodalAliasFourier2D N)ᴴ = 1 := by
  have h := ndF_unitary (2*N)
  change ((ndF (2*N)).submatrix id (q1NodalAliasIndex2D N))ᴴ *
    (ndF (2*N)).submatrix id (q1NodalAliasIndex2D N) = 1 ∧
    (ndF (2*N)).submatrix id (q1NodalAliasIndex2D N) *
      ((ndF (2*N)).submatrix id (q1NodalAliasIndex2D N))ᴴ = 1
  constructor
  · rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,h.1,
      Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,h.2]
    rfl

private theorem nd_mass_energy (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1PeriodicMassSymbol N k.1 * q1PeriodicMassSymbol N k.2 *
      q1PeriodicEnergySymbol2D N k = ndMu N k := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hc (j : Fin N) : 2+q1PeriodicCos N j ≠ 0 := by
    have h := Real.neg_one_le_cos (q1PeriodicAngle N j)
    change 2+Real.cos (q1PeriodicAngle N j) ≠ 0
    linarith
  unfold q1PeriodicMassSymbol q1PeriodicEnergySymbol2D q1PeriodicEnergySymbol q1Lambda ndMu
  field_simp [hn,hc k.1,hc k.2]
  ring

private theorem ndS_square (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    ndS N k * ndS N k =
      ((q1PeriodicMassSymbol N k.1 * q1PeriodicMassSymbol N k.2 : ℝ) : ℂ)⁻¹ := by
  have hs (j : Fin N) : (Real.sqrt (q1PeriodicMassSymbol N j) : ℂ) *
      (Real.sqrt (q1PeriodicMassSymbol N j) : ℂ) = (q1PeriodicMassSymbol N j : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (q1_periodic_mass_symbol_pos N j).le
  unfold ndS
  rw [← mul_inv,← mul_inv]
  congr 1
  push_cast
  calc
    _ = ((Real.sqrt (q1PeriodicMassSymbol N k.1) : ℂ)*
      (Real.sqrt (q1PeriodicMassSymbol N k.1) : ℂ))*
      ((Real.sqrt (q1PeriodicMassSymbol N k.2) : ℂ)*
      (Real.sqrt (q1PeriodicMassSymbol N k.2) : ℂ)) := by ring
    _ = _ := by rw [hs,hs]

private theorem nd_frame (N : ℕ) :
    q1PeriodicFrame2D N = ndF N * Matrix.diagonal (ndS N) := by
  unfold q1PeriodicFrame2D q1PeriodicFrame ndF
  rw [Matrix.mul_kronecker_mul]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [q1PeriodicNormalizer,Matrix.kroneckerMap_apply,Matrix.diagonal_apply,
    ndS,Prod.mk.injEq]
  by_cases h : i=k <;> by_cases h' : j=l <;> simp [h,h']

private theorem nd_green_fourier (N : ℕ) [NeZero N] :
    (ndF N)ᴴ * q1PeriodicGreen2D N * ndF N = Matrix.diagonal (ndG N) := by
  have hu := ndF_unitary N
  unfold q1PeriodicGreen2D
  rw [nd_frame,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ndF N)ᴴ,hu.1,Matrix.one_mul]
  simp only [Matrix.mul_one,← Matrix.mul_assoc]
  simp only [q1PeriodicEnergyGreen2D,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  have hstar : star (ndS N k) = ndS N k := by simp [ndS]
  simp only [Pi.star_apply]
  rw [hstar]
  by_cases hk : k=(0,0)
  · simp [ndG,hk]
  · simp only [ndG,if_neg hk]
    calc
      _ = (ndS N k * ndS N k) * (q1PeriodicEnergySymbol2D N k : ℂ)⁻¹ := by ring
      _ = _ := by rw [ndS_square,← mul_inv,← Complex.ofReal_mul,nd_mass_energy]

private theorem nd_pull {I J K : Type*} [Fintype I]
    (F : Matrix I J ℂ) (B : Matrix I I ℂ) (e : K → J) :
    (F.submatrix id e)ᴴ * B * F.submatrix id e =
      (Fᴴ * B * F).submatrix e e := by
  ext i j
  rfl

private theorem nd_left_pull {I J K L A : Type*} [Fintype I] [Fintype L]
    (F : Matrix I J ℂ) (B : Matrix I L ℂ) (C : Matrix L K ℂ) (e : A → J) :
    (F.submatrix id e)ᴴ * B * C = (Fᴴ * B * C).submatrix e id := by
  ext i j
  rfl

private theorem nd_green_reconstruct (N : ℕ) [NeZero N] :
    q1PeriodicGreen2D N = ndF N * Matrix.diagonal (ndG N) * (ndF N)ᴴ := by
  rw [← nd_green_fourier]
  have h := (ndF_unitary N).2
  calc
    _ = (ndF N * (ndF N)ᴴ) * q1PeriodicGreen2D N *
      (ndF N * (ndF N)ᴴ) := by rw [h,Matrix.one_mul,Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem nd_alias_green (N : ℕ) [NeZero N] (a b : Q1AliasCoords N) :
    ((q1NodalAliasFourier2D N)ᴴ * q1PeriodicGreen2D (2*N) *
      q1NodalAliasFourier2D N) a b =
      if a=b then ndG (2*N) (q1NodalAliasIndex2D N a) else 0 := by
  change (((ndF (2*N)).submatrix id (q1NodalAliasIndex2D N))ᴴ * q1PeriodicGreen2D (2*N) *
    (ndF (2*N)).submatrix id (q1NodalAliasIndex2D N)) a b = _
  rw [nd_pull,nd_green_fourier]
  simp only [Matrix.submatrix_apply,Matrix.diagonal_apply,
    (q1NodalAliasIndex2D N).injective.eq_iff]

private noncomputable def ndT (N : ℕ) :
    Matrix (Q1AliasCoords N) (Fin N × Fin N) ℂ := fun a k =>
  if a.2=k then (2*q1NodalAliasV (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1 : ℝ) else 0

private theorem nd_transfer_entry (N : ℕ) (e : Fin 2) (k l : Fin N) :
    q1PeriodicFourierTransfer N (q1AliasIndex N e k) l =
      if k=l then (((1+q1NodalSignedCos (q1AliasCos N k) e)/Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  by_cases h : k=l
  · subst l
    fin_cases e <;> simp [q1PeriodicFourierTransfer,q1_alias_index_eq_iff,q1NodalSignedCos,sub_eq_add_neg]
  · fin_cases e <;> simp [q1PeriodicFourierTransfer,q1_alias_index_eq_iff,h]

private theorem nd_interpolation (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ * q1PeriodicInterpolation2D N * ndF N = ndT N := by
  have hi : q1PeriodicInterpolation2D N * ndF N =
      ndF (2*N) * (q1PeriodicFourierTransfer N ⊗ₖ q1PeriodicFourierTransfer N) := by
    unfold q1PeriodicInterpolation2D ndF
    rw [← Matrix.mul_kronecker_mul,q1_grid_interpolation_fourier_matrix,
      Matrix.mul_kronecker_mul]
  have ht : (ndF (2*N))ᴴ * q1PeriodicInterpolation2D N * ndF N =
      q1PeriodicFourierTransfer N ⊗ₖ q1PeriodicFourierTransfer N := by
    rw [Matrix.mul_assoc,hi,← Matrix.mul_assoc,(ndF_unitary (2*N)).1,Matrix.one_mul]
  change ((ndF (2*N)).submatrix id (q1NodalAliasIndex2D N))ᴴ *
    q1PeriodicInterpolation2D N * ndF N = ndT N
  rw [nd_left_pull,ht]
  ext ⟨⟨e,f⟩,⟨k,l⟩⟩ ⟨i,j⟩
  change q1PeriodicFourierTransfer N (q1AliasIndex N e k) i *
    q1PeriodicFourierTransfer N (q1AliasIndex N f l) j = _
  rw [nd_transfer_entry,nd_transfer_entry]
  by_cases hk : k=i <;> by_cases hl : l=j
  · subst i; subst j
    simp only [ndT,ite_true]
    have hs : (Real.sqrt 2 : ℂ)*(Real.sqrt 2 : ℂ)=2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)
    unfold q1NodalAliasV
    push_cast
    rw [div_mul_div_comm,hs]
    ring
  · simp [ndT,hk,hl]
  · simp [ndT,hk,hl]
  · simp [ndT,hk,hl]

private theorem nd_alias_cos (N : ℕ) [NeZero N] (e : Fin 2) (k : Fin N) :
    q1PeriodicCos (2*N) (q1AliasIndex N e k) = q1NodalSignedCos (q1AliasCos N k) e := by
  fin_cases e <;> simp [q1NodalSignedCos,q1_alias_cos_low,q1_alias_cos_high]

private theorem nd_fine_mu (N : ℕ) [NeZero N] (e : Fin 2 × Fin 2) (k : Fin N × Fin N) :
    ndMu (2*N) (q1NodalAliasIndex2D N (e,k)) =
      q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e := by
  change (2/3:ℝ)*(4-q1PeriodicCos (2*N) (q1AliasIndex N e.1 k.1)-
    q1PeriodicCos (2*N) (q1AliasIndex N e.2 k.2)-
    2*q1PeriodicCos (2*N) (q1AliasIndex N e.1 k.1)*
      q1PeriodicCos (2*N) (q1AliasIndex N e.2 k.2)) = _
  rw [nd_alias_cos,nd_alias_cos]
  rfl

private theorem nd_coarse_mu (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    ndMu N k = 4*q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2) := by
  unfold ndMu q1NodalAliasG
  rw [q1_alias_cos_coarse,q1_alias_cos_coarse]
  ring

private theorem nd_fine_zero (N : ℕ) [NeZero N]
    (e : Fin 2 × Fin 2) (k : Fin N × Fin N) :
    q1NodalAliasIndex2D N (e,k) = (0,0) ↔ e=(0,0) ∧ k=(0,0) := by
  change q1NodalAliasIndex2D N (e,k) =
    q1NodalAliasIndex2D N ((0,0),(0,0)) ↔ _
  rw [(q1NodalAliasIndex2D N).injective.eq_iff,Prod.mk.injEq]

private theorem nd_coarse_entry (N : ℕ) [NeZero N] (a b : Q1AliasCoords N) :
    (ndT N * Matrix.diagonal (ndG N) * (ndT N)ᴴ) a b =
      if a.2=b.2 then
        (2*q1NodalAliasV (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1 : ℝ) *
          ndG N a.2 *
        (2*q1NodalAliasV (q1AliasCos N b.2.1) (q1AliasCos N b.2.2) b.1 : ℝ) else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single a.2]
  · simp only [Matrix.mul_diagonal,ndT,ite_true,Matrix.conjTranspose_apply]
    by_cases h : a.2=b.2
    · simp [h]
    · simp [h,Ne.symm h]
  · intro j _ hj
    simp [Matrix.mul_diagonal,ndT,Ne.symm hj]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem nd_raw_decompose (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ * q1PeriodicNodalRitz2D N *
      q1NodalAliasFourier2D N =
      (q1NodalAliasFourier2D N)ᴴ * q1PeriodicGreen2D (2*N) *
        q1NodalAliasFourier2D N -
        ndT N * Matrix.diagonal (ndG N) * (ndT N)ᴴ := by
  unfold q1PeriodicNodalRitz2D
  rw [Matrix.mul_sub,Matrix.sub_mul]
  congr 1
  rw [nd_green_reconstruct]
  have he :
      (q1NodalAliasFourier2D N)ᴴ *
        (q1PeriodicInterpolation2D N * (ndF N * Matrix.diagonal (ndG N) * (ndF N)ᴴ) *
          (q1PeriodicInterpolation2D N)ᴴ) * q1NodalAliasFourier2D N =
      ((q1NodalAliasFourier2D N)ᴴ * q1PeriodicInterpolation2D N * ndF N) *
        Matrix.diagonal (ndG N) *
        ((q1NodalAliasFourier2D N)ᴴ * q1PeriodicInterpolation2D N * ndF N)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [he,nd_interpolation]

private theorem nd_raw_identity (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ * q1PeriodicNodalRitz2D N *
      q1NodalAliasFourier2D N = q1NodalRationalRitzFamily N := by
  rw [nd_raw_decompose]
  ext ⟨e,k⟩ ⟨f,l⟩
  simp only [Matrix.sub_apply,nd_alias_green,nd_coarse_entry,
    q1NodalRationalRitzFamily,Matrix.blockDiagonal_apply]
  by_cases hkl : k=l
  · subst l
    simp only [ite_true,Prod.mk.injEq,and_true]
    by_cases hk : k=(0,0)
    · subst k
      simp only [ndG,ite_true,mul_zero,zero_mul,sub_zero,
        q1NodalRationalRitzBlock,ite_true]
      have hc : q1AliasCos N 0=1 := by simp [q1AliasCos]
      rw [nd_fine_mu]
      simp only [hc]
      rcases e with ⟨e1,e2⟩
      rcases f with ⟨f1,f2⟩
      fin_cases e1 <;> fin_cases e2 <;> fin_cases f1 <;> fin_cases f2 <;>
        norm_num [nd_fine_zero,q1NodalAliasMu,q1NodalSignedCos,q1NodalRitzZeroBlock2D]
    · have hf : q1NodalAliasIndex2D N (e,k) ≠ (0,0) := by
        intro h
        exact hk ((nd_fine_zero N e k).mp h).2
      simp only [ndG,if_neg hk,if_neg hf]
      rw [nd_fine_mu,nd_coarse_mu]
      simp only [q1NodalRationalRitzBlock,if_neg hk,Matrix.sub_apply,
        Matrix.diagonal_apply,Matrix.of_apply]
      push_cast
      rw [mul_inv]
      norm_num
      ring
  · have hab : (e,k) ≠ (f,l) := by
      intro h
      exact hkl (congrArg Prod.snd h)
    simp [hkl,hab]

/-- The original reduced-grid Ritz operator has its full rational Fourier family. -/
theorem q1_periodic_reduced_ritz_unrotated_alias (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ * q1PeriodicReducedRitz2D N *
      q1NodalAliasFourier2D N =
      (q1RitzMeshScale N : ℂ) • q1NodalRationalRitzFamily N := by
  unfold q1PeriodicReducedRitz2D q1RitzMeshScale
  rw [Matrix.mul_smul,Matrix.smul_mul,nd_raw_identity]

/-- The complete signed rational family inherits the original raw-grid bound. -/
theorem q1_nodal_rational_ritz_family_norm (N : ℕ) [NeZero N] :
    ‖q1NodalRationalRitzFamily N‖ ≤ 12 := by
  have hu := q1_nodal_alias_fourier_2d_unitary N
  have hw : ‖q1NodalAliasFourier2D N‖ ≤ 1 := isometry_norm_le hu.1
  have hh : ‖(q1NodalAliasFourier2D N)ᴴ‖ ≤ 1 := isometry_norm_le (by
    change ((q1NodalAliasFourier2D N)ᴴ)ᴴ * (q1NodalAliasFourier2D N)ᴴ = 1
    simpa only [Matrix.conjTranspose_conjTranspose] using hu.2)
  rw [← nd_raw_identity]
  calc
    _ ≤ ‖(q1NodalAliasFourier2D N)ᴴ * q1PeriodicNodalRitz2D N‖ *
      ‖q1NodalAliasFourier2D N‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(q1NodalAliasFourier2D N)ᴴ‖ * ‖q1PeriodicNodalRitz2D N‖) *
      ‖q1NodalAliasFourier2D N‖ := mul_le_mul_of_nonneg_right
        (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1*12)*1 := mul_le_mul
      (mul_le_mul hh (q1_periodic_reduced_and_nodal_ritz_norm_bounds N).2
        (norm_nonneg _) (by norm_num)) hw (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

end QuantumAlgorithmResearch.RitzQuantumAccess
