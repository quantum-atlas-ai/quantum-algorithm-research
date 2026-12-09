import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalAliasEnergy
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalBlocks
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
set_option backward.isDefEq.respectTransparency false

/-!
# Full-grid physical Ritz transport and mesh-squared operator bound

The fine Green is identified through both range inverses and the genuine
Penrose support equations. The coarse Green uses the actual coarse symbol,
including its exact zero label. The final norm is in complete physical mass
coordinates; it does not supply a quantum access program or a nodal Euclidean
bound.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem q1_fine_scale_ne_zero (N : ℕ) [NeZero N] :
    (q1FineEnergyScale N : ℂ) ≠ 0 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs : q1FineEnergyScale N ≠ 0 := by
    simp [q1FineEnergyScale, hN]
  exact_mod_cast hs

private theorem q1_unitary_transport_mul {F A : Type*} [Fintype F] [Fintype A]
    [DecidableEq F] (V : Matrix F A ℂ) (hV : V * Vᴴ = 1)
    (X Y : Matrix F F ℂ) :
    (Vᴴ * X * V) * (Vᴴ * Y * V) = Vᴴ * (X * Y) * V := by
  calc
    _ = Vᴴ * X * (V * Vᴴ) * Y * V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]

private theorem q1_green_unique {A : Type*} [Fintype A]
    (H B C Proj : Matrix A A ℂ)
    (hHB : H * B = Proj) (hBH : B * H = Proj)
    (hHC : H * C = Proj) (hCH : C * H = Proj)
    (hBHB : B * H * B = B) (hCHC : C * H * C = C) : B = C := by
  calc
    B = B * H * B := hBHB.symm
    _ = B * (H * B) := Matrix.mul_assoc _ _ _
    _ = B * Proj := by rw [hHB]
    _ = B * (H * C) := by rw [hHC]
    _ = B * H * C := (Matrix.mul_assoc _ _ _).symm
    _ = Proj * C := by rw [hBH]
    _ = C * H * C := by rw [hCH]
    _ = C := hCHC

/-- Spectral Green transport uses its actual support certificate at the constant mode. -/
theorem q1_periodic_alias_green (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ * q1PeriodicEnergyGreen2D (2*N) *
      q1PeriodicAliasTransform2D N =
      (q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockGreen N := by
  let V := q1PeriodicAliasTransform2D N
  let E := q1PeriodicEnergy2D (2*N)
  let G := q1PeriodicEnergyGreen2D (2*N)
  let H := (q1FineEnergyScale N : ℂ) • q1AliasBlockOperator N
  let B := Vᴴ * G * V
  let C := (q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockGreen N
  let Proj := q1AliasBlockProjection N
  have hu : V * Vᴴ = 1 := (q1_periodic_alias_transform_2d_unitary N).2
  have ht (X Y : Matrix (Fin (2*N) × Fin (2*N))
      (Fin (2*N) × Fin (2*N)) ℂ) := q1_unitary_transport_mul V hu X Y
  have he : Vᴴ * E * V = H := q1_periodic_alias_transform_2d_energy N
  have hp : Vᴴ * q1PeriodicMeanZero2D (2*N) * V = Proj :=
    q1_periodic_alias_projection N
  have hg := q1_periodic_energy_green_2d (2*N)
  have hb := q1_alias_block_green_penrose N
  have hs := q1_fine_scale_ne_zero N
  apply q1_green_unique H B C Proj
  · change H * (Vᴴ * G * V) = Proj
    rw [← he, ht, hg.1, hp]
  · change (Vᴴ * G * V) * H = Proj
    rw [← he, ht, hg.2.1, hp]
  · change ((q1FineEnergyScale N : ℂ) • q1AliasBlockOperator N) *
        ((q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockGreen N) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hs, one_smul, hb.1, Proj]
  · change ((q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockGreen N) *
        ((q1FineEnergyScale N : ℂ) • q1AliasBlockOperator N) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hs, one_smul, hb.2.1, Proj]
  · change (Vᴴ * G * V) * H * (Vᴴ * G * V) = Vᴴ * G * V
    rw [← he, ht, ht, hg.2.2.2.1]
  · change ((q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockGreen N) *
        ((q1FineEnergyScale N : ℂ) • q1AliasBlockOperator N) *
        ((q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockGreen N) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hs, mul_one, hb.2.2.2.1, C]

private theorem q1_coarse_energy_scale (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1PeriodicEnergySymbol2D N k = q1FineEnergyScale N *
      q1SymbolCoarseValue (q1AliasCos N k.1) (q1AliasCos N k.2) := by
  unfold q1PeriodicEnergySymbol2D q1PeriodicEnergySymbol
  rw [q1_alias_cos_coarse, q1_alias_cos_coarse]
  unfold q1FineEnergyScale q1SymbolCoarseValue q1Lambda
  push_cast
  rw [show 2 + (2 * q1AliasCos N k.1 ^ 2 - 1) =
    1 + 2 * q1AliasCos N k.1 ^ 2 by ring,
    show 2 + (2 * q1AliasCos N k.2 ^ 2 - 1) =
    1 + 2 * q1AliasCos N k.2 ^ 2 by ring]
  ring

private theorem q1_coarse_green_entry (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    (if k = (0,0) then 0 else (q1PeriodicEnergySymbol2D N k : ℂ)⁻¹) =
      (q1FineEnergyScale N : ℂ)⁻¹ *
        (q1SymbolCoarseValue (q1AliasCos N k.1) (q1AliasCos N k.2) : ℂ)⁻¹ := by
  by_cases hk : k = (0,0)
  · subst k
    have ht := (q1_alias_coarse_value_zero_iff N (0,0)).2 rfl
    simp [ht]
  · rw [if_neg hk, q1_coarse_energy_scale]
    push_cast
    rw [_root_.mul_inv_rev, mul_comm]

private theorem q1_alias_included_coarse_green (N : ℕ) [NeZero N] :
    q1AliasCoarseInclusion N * q1PeriodicEnergyGreen2D N *
      (q1AliasCoarseInclusion N)ᴴ =
      (q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockCoarseInverse N := by
  ext ⟨e,k⟩ ⟨f,l⟩
  by_cases he : e = (0,0) <;> by_cases hf : f = (0,0) <;> by_cases hkl : k = l
  all_goals
    simp [Matrix.mul_apply, q1AliasCoarseInclusion, q1PeriodicEnergyGreen2D,
      q1AliasBlockCoarseInverse, q1SymbolCoarseInverse,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Prod.mk.injEq,
      he, hf, hkl, eq_comm, q1_coarse_green_entry]

/-- The actual coarse Green lift is the matching coarse-inverse block object. -/
theorem q1_periodic_alias_coarse_green (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ *
      (q1PeriodicMassTransfer2D N * q1PeriodicEnergyGreen2D N *
        (q1PeriodicMassTransfer2D N)ᴴ) * q1PeriodicAliasTransform2D N =
      (q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockCoarseInverse N := by
  rw [← q1_periodic_alias_coarse_inclusion N, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc, (q1_periodic_alias_transform_2d_unitary N).1,
    Matrix.mul_one]
  rw [← Matrix.mul_assoc (q1PeriodicAliasTransform2D N)ᴴ
    (q1PeriodicAliasTransform2D N), (q1_periodic_alias_transform_2d_unitary N).1,
    Matrix.one_mul]
  simpa only [Matrix.mul_assoc] using q1_alias_included_coarse_green N

/-- The original physical Ritz difference transports to the already bounded correction. -/
theorem q1_periodic_alias_ritz (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ * q1PeriodicRitz2D N *
      q1PeriodicAliasTransform2D N =
      (q1FineEnergyScale N : ℂ)⁻¹ • q1AliasBlockCorrection N := by
  unfold q1PeriodicRitz2D
  rw [Matrix.mul_sub, Matrix.sub_mul, q1_periodic_alias_green,
    q1_periodic_alias_coarse_green, ← smul_sub, q1_alias_block_ritz_difference]

/-- The complete physical mass-coordinate Ritz family has its genuine mesh-squared bound. -/
theorem q1_periodic_ritz_2d_norm (N : ℕ) [NeZero N] :
    ‖q1PeriodicRitz2D N‖ ≤ (4 / 3 : ℝ) * (1 / ((2*N : ℕ) : ℝ)) ^ 2 := by
  let V := q1PeriodicAliasTransform2D N
  let D := q1PeriodicRitz2D N
  have hu := q1_periodic_alias_transform_2d_unitary N
  have hnV : ‖V‖ ≤ 1 := Qatlib.Concepts.BlockEncoding.EncodingCore.isometry_norm_le hu.1
  have hnVH : ‖Vᴴ‖ ≤ 1 := Qatlib.Concepts.BlockEncoding.EncodingCore.isometry_norm_le (by
    change (Vᴴ)ᴴ * Vᴴ = 1
    simpa only [Matrix.conjTranspose_conjTranspose] using hu.2)
  have hd : D = V * (Vᴴ * D * V) * Vᴴ := by
    simp only [Matrix.mul_assoc]
    rw [hu.2, Matrix.mul_one, ← Matrix.mul_assoc V Vᴴ D,
      hu.2, Matrix.one_mul]
  have ht : Vᴴ * D * V = (q1FineEnergyScale N)⁻¹ • q1AliasBlockCorrection N := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change Vᴴ * D * V = Complex.ofReal ((q1FineEnergyScale N)⁻¹) • _
    rw [Complex.ofReal_inv]
    exact q1_periodic_alias_ritz N
  calc
    ‖D‖ = ‖V * (Vᴴ * D * V) * Vᴴ‖ := congrArg norm hd
    _ ≤ (‖V‖ * ‖Vᴴ * D * V‖) * ‖Vᴴ‖ :=
      (Matrix.l2_opNorm_mul (V * (Vᴴ * D * V)) Vᴴ).trans (mul_le_mul_of_nonneg_right
        (Matrix.l2_opNorm_mul V (Vᴴ * D * V)) (norm_nonneg (Vᴴ)))
    _ ≤ (1 * ‖Vᴴ * D * V‖) * 1 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hnV (norm_nonneg _)
      · exact hnVH
      · exact norm_nonneg _
      · positivity
    _ = ‖(q1FineEnergyScale N)⁻¹ • q1AliasBlockCorrection N‖ := by rw [ht]; ring
    _ ≤ _ := q1_alias_block_correction_scaled_norm N

end QuantumAlgorithmResearch.RitzQuantumAccess
