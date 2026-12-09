import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenEntryData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReducedTransferData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicReducedBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-! Original assembled reduced Green in its full unrotated fine Fourier basis. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private noncomputable def ngF (N : ℕ) := QFTMatrix N ⊗ₖ QFTMatrix N
private noncomputable def ngMu (N : ℕ) (k : Fin N × Fin N) : ℝ :=
  (2/3 : ℝ)*(4-q1PeriodicCos N k.1-q1PeriodicCos N k.2-
    2*q1PeriodicCos N k.1*q1PeriodicCos N k.2)
private noncomputable def ngS (N : ℕ) (k : Fin N × Fin N) : ℂ :=
  (Real.sqrt (q1PeriodicMassSymbol N k.1) : ℂ)⁻¹ *
    (Real.sqrt (q1PeriodicMassSymbol N k.2) : ℂ)⁻¹
private noncomputable def ngG (N : ℕ) [NeZero N] (k : Fin N × Fin N) : ℂ :=
  if k=(0,0) then 0 else (ngMu N k : ℂ)⁻¹

private theorem ngF_unitary (N : ℕ) [NeZero N] :
    (ngF N)ᴴ * ngF N = 1 ∧ ngF N * (ngF N)ᴴ = 1 := by
  have h := q1_grid_fourier_unitary N
  constructor <;> simp only [ngF,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,h.1,h.2,Matrix.one_kronecker_one]


private theorem ng_mass_energy (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1PeriodicMassSymbol N k.1 * q1PeriodicMassSymbol N k.2 *
      q1PeriodicEnergySymbol2D N k = ngMu N k := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hc (j : Fin N) : 2+q1PeriodicCos N j ≠ 0 := by
    have h := Real.neg_one_le_cos (q1PeriodicAngle N j)
    change 2+Real.cos (q1PeriodicAngle N j) ≠ 0
    linarith
  unfold q1PeriodicMassSymbol q1PeriodicEnergySymbol2D q1PeriodicEnergySymbol q1Lambda ngMu
  field_simp [hn,hc k.1,hc k.2]
  ring

private theorem ngS_square (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    ngS N k * ngS N k =
      ((q1PeriodicMassSymbol N k.1 * q1PeriodicMassSymbol N k.2 : ℝ) : ℂ)⁻¹ := by
  have hs (j : Fin N) : (Real.sqrt (q1PeriodicMassSymbol N j) : ℂ) *
      (Real.sqrt (q1PeriodicMassSymbol N j) : ℂ) = (q1PeriodicMassSymbol N j : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (q1_periodic_mass_symbol_pos N j).le
  unfold ngS
  rw [← mul_inv,← mul_inv]
  congr 1
  push_cast
  calc
    _ = ((Real.sqrt (q1PeriodicMassSymbol N k.1) : ℂ)*
      (Real.sqrt (q1PeriodicMassSymbol N k.1) : ℂ))*
      ((Real.sqrt (q1PeriodicMassSymbol N k.2) : ℂ)*
      (Real.sqrt (q1PeriodicMassSymbol N k.2) : ℂ)) := by ring
    _ = _ := by rw [hs,hs]

private theorem ng_frame (N : ℕ) :
    q1PeriodicFrame2D N = ngF N * Matrix.diagonal (ngS N) := by
  unfold q1PeriodicFrame2D q1PeriodicFrame ngF
  rw [Matrix.mul_kronecker_mul]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [q1PeriodicNormalizer,Matrix.kroneckerMap_apply,Matrix.diagonal_apply,
    ngS,Prod.mk.injEq]
  by_cases h : i=k <;> by_cases h' : j=l <;> simp [h,h']

private theorem ng_green_fourier (N : ℕ) [NeZero N] :
    (ngF N)ᴴ * q1PeriodicGreen2D N * ngF N = Matrix.diagonal (ngG N) := by
  have hu := ngF_unitary N
  unfold q1PeriodicGreen2D
  rw [ng_frame,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ngF N)ᴴ,hu.1,Matrix.one_mul]
  simp only [Matrix.mul_one,← Matrix.mul_assoc]
  simp only [q1PeriodicEnergyGreen2D,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  have hstar : star (ngS N k) = ngS N k := by simp [ngS]
  simp only [Pi.star_apply]
  rw [hstar]
  by_cases hk : k=(0,0)
  · simp [ngG,hk]
  · simp only [ngG,if_neg hk]
    calc
      _ = (ngS N k * ngS N k) * (q1PeriodicEnergySymbol2D N k : ℂ)⁻¹ := by ring
      _ = _ := by rw [ngS_square,← mul_inv,← Complex.ofReal_mul,ng_mass_energy]

private theorem ng_pull {I J K : Type*} [Fintype I]
    (F : Matrix I J ℂ) (B : Matrix I I ℂ) (e : K → J) :
    (F.submatrix id e)ᴴ * B * F.submatrix id e =
      (Fᴴ * B * F).submatrix e e := by
  ext i j
  rfl


private theorem ng_alias_green (N : ℕ) [NeZero N] (a b : Q1AliasCoords N) :
    ((q1NodalAliasFourier2D N)ᴴ * q1PeriodicGreen2D (2*N) *
      q1NodalAliasFourier2D N) a b =
      if a=b then ngG (2*N) (q1NodalAliasIndex2D N a) else 0 := by
  change (((ngF (2*N)).submatrix id (q1NodalAliasIndex2D N))ᴴ * q1PeriodicGreen2D (2*N) *
    (ngF (2*N)).submatrix id (q1NodalAliasIndex2D N)) a b = _
  rw [ng_pull,ng_green_fourier]
  simp only [Matrix.submatrix_apply,Matrix.diagonal_apply,
    (q1NodalAliasIndex2D N).injective.eq_iff]


private theorem ng_alias_cos (N : ℕ) [NeZero N] (e : Fin 2) (k : Fin N) :
    q1PeriodicCos (2*N) (q1AliasIndex N e k) = q1NodalSignedCos (q1AliasCos N k) e := by
  fin_cases e <;> simp [q1NodalSignedCos,q1_alias_cos_low,q1_alias_cos_high]

private theorem ng_fine_mu (N : ℕ) [NeZero N] (e : Fin 2 × Fin 2) (k : Fin N × Fin N) :
    ngMu (2*N) (q1NodalAliasIndex2D N (e,k)) =
      q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e := by
  change (2/3:ℝ)*(4-q1PeriodicCos (2*N) (q1AliasIndex N e.1 k.1)-
    q1PeriodicCos (2*N) (q1AliasIndex N e.2 k.2)-
    2*q1PeriodicCos (2*N) (q1AliasIndex N e.1 k.1)*
      q1PeriodicCos (2*N) (q1AliasIndex N e.2 k.2)) = _
  rw [ng_alias_cos,ng_alias_cos]
  rfl


private theorem ng_fine_zero (N : ℕ) [NeZero N]
    (e : Fin 2 × Fin 2) (k : Fin N × Fin N) :
    q1NodalAliasIndex2D N (e,k) = (0,0) ↔ e=(0,0) ∧ k=(0,0) := by
  change q1NodalAliasIndex2D N (e,k) =
    q1NodalAliasIndex2D N ((0,0),(0,0)) ↔ _
  rw [(q1NodalAliasIndex2D N).injective.eq_iff,Prod.mk.injEq]


/-- The original reduced Green diagonal, with its mesh factor present exactly once. -/
theorem q1_nodal_reduced_green_fourier :
    ∀ (N : ℕ) [NeZero N],
    (q1NodalAliasFourier2D N)ᴴ * q1PeriodicReducedGreen2D (2*N) *
      q1NodalAliasFourier2D N =
      Matrix.diagonal (fun a : Q1AliasCoords N =>
        (q1NodalGreenScalar N a.2.1 a.2.2 a.1 : ℂ)) := by
  intro N _
  unfold q1PeriodicReducedGreen2D
  rw [Matrix.mul_smul,Matrix.smul_mul]
  ext ⟨e,k⟩ ⟨f,l⟩
  rw [Matrix.smul_apply,ng_alias_green]
  by_cases hab : (e,k)=(f,l)
  · cases hab
    simp only [ite_true, Matrix.diagonal_apply_eq]
    simp only [ngG,ng_fine_zero,ng_fine_mu]
    unfold q1NodalGreenScalar
    by_cases hz : e=(0,0) ∧ k=(0,0)
    · simp [hz]
    · have hz' : ¬ (k=(0,0) ∧ e=(0,0)) := by tauto
      simp only [if_neg hz,if_neg hz']
      simp only [q1RitzMeshScale,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
      rfl
  · simp [hab]

end QuantumAlgorithmResearch.RitzQuantumAccess
