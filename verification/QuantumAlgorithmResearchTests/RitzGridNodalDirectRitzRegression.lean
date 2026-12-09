import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitz
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_nodal_alias_fourier_2d_unitary :
  ∀ (N : ℕ) [NeZero N],
    (q1NodalAliasFourier2D N)ᴴ * q1NodalAliasFourier2D N = 1 ∧
      q1NodalAliasFourier2D N * (q1NodalAliasFourier2D N)ᴴ = 1 :=
  q1_nodal_alias_fourier_2d_unitary

private theorem check_q1_periodic_reduced_ritz_unrotated_alias :
  ∀ (N : ℕ) [NeZero N],
    (q1NodalAliasFourier2D N)ᴴ * q1PeriodicReducedRitz2D N *
      q1NodalAliasFourier2D N =
        (q1RitzMeshScale N : ℂ) • q1NodalRationalRitzFamily N :=
  q1_periodic_reduced_ritz_unrotated_alias

private theorem check_q1_nodal_rational_ritz_family_norm :
  ∀ (N : ℕ) [NeZero N],
    ‖q1NodalRationalRitzFamily N‖ ≤ (12 : ℝ) :=
  q1_nodal_rational_ritz_family_norm

example (N : ℕ) (e f : Fin 2) (k l : Fin N) :
    q1NodalAliasIndex2D N ((e,f),(k,l)) =
      (q1AliasIndex N e k,q1AliasIndex N f l) := rfl
example : q1NodalAliasIndex2D 1 ((0,0),(0,0)) = (0,0) := rfl
example : q1NodalAliasIndex2D 1 ((0,1),(0,0)) = (0,1) := rfl
example : q1NodalAliasIndex2D 1 ((1,0),(0,0)) = (1,0) := rfl
example : q1NodalAliasIndex2D 1 ((1,1),(0,0)) = (1,1) := rfl
example (N : ℕ) [NeZero N] : q1NodalRationalRitzBlock N (0,0) =
    q1NodalRitzZeroBlock2D := by simp [q1NodalRationalRitzBlock]
example : q1NodalRitzZeroBlock2D (0,0) (0,0) = 0 := by
  norm_num [q1NodalRitzZeroBlock2D]
example : q1NodalRitzZeroBlock2D (0,1) (0,1) = (1/4 : ℂ) := by
  norm_num [q1NodalRitzZeroBlock2D]
example : q1NodalRitzZeroBlock2D (1,0) (1,0) = (1/4 : ℂ) := by
  norm_num [q1NodalRitzZeroBlock2D]
example : q1NodalRitzZeroBlock2D (1,1) (1,1) = (3/8 : ℂ) := by
  norm_num [q1NodalRitzZeroBlock2D]
example (N : ℕ) : q1RitzMeshScale N = (1/((2*N:ℕ):ℝ))^2 := rfl
example : q1NodalAliasMu 1 1 (0,0) = 0 := by
  norm_num [q1NodalAliasMu,q1NodalSignedCos]
example : q1NodalAliasMu 1 1 (0,1) = 4 := by
  norm_num [q1NodalAliasMu,q1NodalSignedCos]
example : q1NodalAliasMu 1 1 (1,0) = 4 := by
  norm_num [q1NodalAliasMu,q1NodalSignedCos]
example : q1NodalAliasMu 1 1 (1,1) = (8/3 : ℝ) := by
  norm_num [q1NodalAliasMu,q1NodalSignedCos]

private theorem nodal_cos3_neg : q1AliasCos 3 (2 : Fin 3) = -(1/2 : ℝ) := by
  change Real.cos (Real.pi*2/3) = -(1/2 : ℝ)
  rw [show Real.pi*2/3 = Real.pi-Real.pi/3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

private theorem nodal_cos3_pos : q1AliasCos 3 (1 : Fin 3) = (1/2 : ℝ) := by
  norm_num [q1AliasCos, Real.cos_pi_div_three]

-- Negative signed cosine and two different nonzero coarse frequencies.
private theorem nodal_block3_offdiag : q1NodalRationalRitzBlock 3 (2,1) (0,0) (1,0) = -(9/64 : ℂ) := by
  norm_num [q1NodalRationalRitzBlock, q1NodalAliasV, q1NodalSignedCos,
    q1NodalAliasG, nodal_cos3_neg, nodal_cos3_pos, Matrix.diagonal]

example : q1NodalRationalRitzBlock 3 (2,1) (0,0) (0,0) = (55/192 : ℂ) := by
  norm_num [q1NodalRationalRitzBlock, q1NodalAliasV, q1NodalSignedCos,
    q1NodalAliasMu, q1NodalAliasG, nodal_cos3_neg, nodal_cos3_pos, Matrix.diagonal]

-- The N=2 nonzero block has genuine alias mixing.
private theorem nodal_block2_offdiag : q1NodalRationalRitzBlock 2 (1,0) (0,0) (1,0) = -(1/4 : ℂ) := by
  norm_num [q1NodalRationalRitzBlock, q1NodalAliasV, q1NodalSignedCos,
    q1NodalAliasG, q1AliasCos, Matrix.diagonal]

-- Matrix.blockDiagonal uses (alias,coarse-frequency), matching existing Q1AliasCoords.
example : q1NodalRationalRitzFamily 3 ((0,0),(2,1)) ((1,0),(2,1)) = -(9/64 : ℂ) := by
  change q1NodalRationalRitzBlock 3 (2,1) (0,0) (1,0) = _
  norm_num [q1NodalRationalRitzBlock, q1NodalAliasV, q1NodalSignedCos,
    q1NodalAliasG, nodal_cos3_neg, nodal_cos3_pos, Matrix.diagonal]


-- These consume the actual pre-existing assembled reduced operator, not only
-- the newly named rational data. They detect sign, interpolation and mesh scale.
example : ((q1NodalAliasFourier2D 2)ᴴ * q1PeriodicReducedRitz2D 2 *
    q1NodalAliasFourier2D 2) ((0,0),(1,0)) ((1,0),(1,0)) = -(1/64 : ℂ) := by
  rw [q1_periodic_reduced_ritz_unrotated_alias]
  change (q1RitzMeshScale 2 : ℂ) * q1NodalRationalRitzBlock 2 (1,0) (0,0) (1,0) = _
  rw [nodal_block2_offdiag]
  norm_num [q1RitzMeshScale]

example : ((q1NodalAliasFourier2D 3)ᴴ * q1PeriodicReducedRitz2D 3 *
    q1NodalAliasFourier2D 3) ((0,0),(2,1)) ((1,0),(2,1)) = -(1/256 : ℂ) := by
  rw [q1_periodic_reduced_ritz_unrotated_alias]
  change (q1RitzMeshScale 3 : ℂ) * q1NodalRationalRitzBlock 3 (2,1) (0,0) (1,0) = _
  rw [nodal_block3_offdiag]
  norm_num [q1RitzMeshScale]

example : ((q1NodalAliasFourier2D 1)ᴴ * q1PeriodicReducedRitz2D 1 *
    q1NodalAliasFourier2D 1) ((1,1),(0,0)) ((1,1),(0,0)) = (3/32 : ℂ) := by
  rw [q1_periodic_reduced_ritz_unrotated_alias]
  norm_num [q1NodalRationalRitzFamily, q1NodalRationalRitzBlock,
    q1NodalRitzZeroBlock2D, q1RitzMeshScale, Matrix.blockDiagonal_apply]

#print axioms q1_nodal_alias_fourier_2d_unitary
#print axioms q1_periodic_reduced_ritz_unrotated_alias
#print axioms q1_nodal_rational_ritz_family_norm

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
