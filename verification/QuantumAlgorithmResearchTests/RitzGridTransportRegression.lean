import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalAliasGreen
set_option backward.isDefEq.respectTransparency false
open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Matrix.Norms.L2Operator

-- Frozen G23 types: every positive grid, all aliases, and the same physical objects.
example (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ * q1PeriodicAliasTransform2D N = 1 ∧
      q1PeriodicAliasTransform2D N * (q1PeriodicAliasTransform2D N)ᴴ = 1 :=
  q1_periodic_alias_transform_2d_unitary N

example (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ * q1PeriodicEnergy2D (2*N) *
      q1PeriodicAliasTransform2D N =
      (q1FineEnergyScale N : ℂ) • q1AliasBlockOperator N :=
  q1_periodic_alias_transform_2d_energy N

example (N : ℕ) [NeZero N] :
    q1PeriodicAliasTransform2D N * q1AliasCoarseInclusion N =
      q1PeriodicMassTransfer2D N := q1_periodic_alias_coarse_inclusion N

example (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ * q1PeriodicMeanZero2D (2*N) *
      q1PeriodicAliasTransform2D N = q1AliasBlockProjection N :=
  q1_periodic_alias_projection N

example (N : ℕ) [NeZero N] :
    q1PeriodicInterpolation2D N * q1PeriodicFrame2D N =
      q1PeriodicFrame2D (2*N) * q1PeriodicMassTransfer2D N :=
  q1_periodic_interpolation_2d_frame N

example (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ * q1PeriodicEnergyGreen2D (2*N) *
      q1PeriodicAliasTransform2D N =
      (q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockGreen N := q1_periodic_alias_green N

example (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ *
      (q1PeriodicMassTransfer2D N * q1PeriodicEnergyGreen2D N *
        (q1PeriodicMassTransfer2D N)ᴴ) * q1PeriodicAliasTransform2D N =
      (q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockCoarseInverse N :=
  q1_periodic_alias_coarse_green N

example (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ * q1PeriodicRitz2D N *
      q1PeriodicAliasTransform2D N =
      (q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockCorrection N := q1_periodic_alias_ritz N

example (N : ℕ) [NeZero N] :
    ‖q1PeriodicRitz2D N‖ ≤ (4/3 : ℝ) * (1 / ((2*N : ℕ) : ℝ))^2 :=
  q1_periodic_ritz_2d_norm N

example : ‖q1PeriodicRitz2D 1‖ ≤ (1/3 : ℝ) := by
  have h := q1_periodic_ritz_2d_norm 1
  norm_num at h ⊢
  exact h

example : ‖q1PeriodicRitz2D 4‖ ≤ (1/48 : ℝ) := by
  have h := q1_periodic_ritz_2d_norm 4
  norm_num at h ⊢
  exact h

-- Smallest even fine grid retains the nonconstant zero-block details.
example : q1AliasBlockProjection 1 ((0,1),(0,0)) ((0,1),(0,0)) = 1 := by
  rw [q1_alias_block_projection_diagonal]
  simp

example : q1AliasBlockProjection 1 ((0,0),(0,0)) ((0,0),(0,0)) = 0 := by
  rw [q1_alias_block_projection_diagonal]
  simp

-- Different directions, including a negative cosine, use the same complete transform.
example : q1PeriodicAliasTransform2D 4
    (q1AliasIndex 4 1 3, q1AliasIndex 4 0 2) ((0,1),(3,2)) =
    (q1Rotation (q1AliasCos 4 3) 1 0 : ℂ) *
      (q1Rotation (q1AliasCos 4 2) 0 1 : ℂ) := by
  change q1PeriodicAliasTransform 4 (q1AliasIndex 4 1 3) (0,3) *
    q1PeriodicAliasTransform 4 (q1AliasIndex 4 0 2) (1,2) = _
  rw [q1_periodic_alias_transform_apply, q1_periodic_alias_transform_apply]
  simp

#print axioms q1_periodic_alias_transform_2d_unitary
#print axioms q1_periodic_alias_transform_2d_energy
#print axioms q1_periodic_alias_coarse_inclusion
#print axioms q1_periodic_alias_projection
#print axioms q1_periodic_interpolation_2d_frame
#print axioms q1_periodic_alias_green
#print axioms q1_periodic_alias_coarse_green
#print axioms q1_periodic_alias_ritz
#print axioms q1_periodic_ritz_2d_norm
