import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalAliasData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SignedSymbol
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicFrequencies
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTransfer
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTensor
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1SymbolGreen
set_option backward.isDefEq.respectTransparency false
/-!
# Complete physical alias transformations

The transformations are the frozen actual rotations and permutations of all
fine frequencies. Neither orthogonality nor coarse embedding is an input.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Kronecker

private theorem q1_rotation_complex_unitary (c : ℝ) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    ((q1Rotation c).map Complex.ofReal)ᴴ * (q1Rotation c).map Complex.ofReal = 1 ∧
      (q1Rotation c).map Complex.ofReal * ((q1Rotation c).map Complex.ofReal)ᴴ = 1 := by
  have hr := q1_rotation_orthogonal_signed c hlo hhi
  have ht : ((q1Rotation c).map Complex.ofReal)ᴴ =
      (q1Rotation c).transpose.map Complex.ofReal := by
    ext i j
    simp
  rw [ht]
  constructor
  · convert congrArg (fun A => A.map Complex.ofReal) hr.1 using 1 <;>
      ext i j <;> by_cases hij : i = j <;> simp [Matrix.mul_apply, Matrix.one_apply, hij]
  · convert congrArg (fun A => A.map Complex.ofReal) hr.2 using 1 <;>
      ext i j <;> by_cases hij : i = j <;> simp [Matrix.mul_apply, Matrix.one_apply, hij]

/-- All signed rotations are jointly unitary, without a frequency-count loss. -/
theorem q1_alias_block_rotation_unitary (N : ℕ) [NeZero N] :
    (q1AliasBlockRotation N)ᴴ * q1AliasBlockRotation N = 1 ∧
      q1AliasBlockRotation N * (q1AliasBlockRotation N)ᴴ = 1 := by
  have hr (k : Fin N) := q1_rotation_complex_unitary (q1AliasCos N k)
    (q1_alias_cos_bounds N k).1 (q1_alias_cos_bounds N k).2
  constructor
  · unfold q1AliasBlockRotation
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    simp only [(hr _).1]
    exact Matrix.blockDiagonal_one
  · unfold q1AliasBlockRotation
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    simp only [(hr _).2]
    exact Matrix.blockDiagonal_one

/-- Relabeling all fine frequencies preserves both sides of unitarity. -/
theorem q1_periodic_alias_transform_unitary (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform N)ᴴ * q1PeriodicAliasTransform N = 1 ∧
      q1PeriodicAliasTransform N * (q1PeriodicAliasTransform N)ᴴ = 1 := by
  have hr := q1_alias_block_rotation_unitary N
  constructor
  · simp only [q1PeriodicAliasTransform, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv _ _ id finProdFinEquiv.symm id, hr.1]
    rfl
  · simp only [q1PeriodicAliasTransform, Matrix.conjTranspose_submatrix]
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hr.2,
      Matrix.submatrix_one_equiv]

/-- The complete grouped two-dimensional alias frame is unitary on both sides. -/
theorem q1_periodic_alias_transform_2d_unitary (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ * q1PeriodicAliasTransform2D N = 1 ∧
      q1PeriodicAliasTransform2D N * (q1PeriodicAliasTransform2D N)ᴴ = 1 := by
  have hr := q1_periodic_alias_transform_unitary N
  constructor
  · simp only [q1PeriodicAliasTransform2D, Matrix.conjTranspose_submatrix]
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hr.1, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  · simp only [q1PeriodicAliasTransform2D, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv _ _ id (q1AliasTensorShuffle N) id,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hr.2, Matrix.one_kronecker_one]
    rfl

/-- Actual one-dimensional alias entries retain the signed rotation and label. -/
theorem q1_periodic_alias_transform_apply (N : ℕ) (e f : Fin 2) (k l : Fin N) :
    q1PeriodicAliasTransform N (q1AliasIndex N e k) (f,l) =
      if k = l then (q1Rotation (q1AliasCos N k) e f : ℂ) else 0 := by
  simp [q1PeriodicAliasTransform, q1AliasBlockRotation, q1AliasIndex,
    Matrix.blockDiagonal_apply]

private theorem q1_coarse_inclusion_mul {F : Type*} (N : ℕ)
    (A : Matrix F (Q1AliasCoords N) ℂ) (i : F) (k : Fin N × Fin N) :
    (A * q1AliasCoarseInclusion N) i k = A i ((0,0),k) := by
  simp [Matrix.mul_apply, q1AliasCoarseInclusion, mul_ite]

/-- The complete physical coarse embedding is the actual `00` column in every block. -/
theorem q1_periodic_alias_coarse_inclusion (N : ℕ) [NeZero N] :
    q1PeriodicAliasTransform2D N * q1AliasCoarseInclusion N =
      q1PeriodicMassTransfer2D N := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [q1_coarse_inclusion_mul]
  obtain ⟨⟨e,a⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := N)).surjective i
  obtain ⟨⟨f,b⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := N)).surjective j
  change q1PeriodicAliasTransform N (q1AliasIndex N e a) (0,k) *
      q1PeriodicAliasTransform N (q1AliasIndex N f b) (0,l) =
    q1PeriodicMassTransfer N (q1AliasIndex N e a) k *
      q1PeriodicMassTransfer N (q1AliasIndex N f b) l
  rw [q1_periodic_alias_transform_apply, q1_periodic_alias_transform_apply,
    q1_periodic_mass_transfer_alias, q1_periodic_mass_transfer_alias]
  by_cases ha : a = k <;> by_cases hb : b = l <;>
    fin_cases e <;> fin_cases f <;> simp [q1Rotation, ha, hb]

/-- Original nodal interpolation consumes the same complete physical alias frame. -/
theorem q1_periodic_interpolation_2d_frame (N : ℕ) [NeZero N] :
    q1PeriodicInterpolation2D N * q1PeriodicFrame2D N =
      q1PeriodicFrame2D (2*N) * q1PeriodicMassTransfer2D N := by
  simp only [q1PeriodicInterpolation2D, q1PeriodicFrame2D,
    q1PeriodicMassTransfer2D, ← Matrix.mul_kronecker_mul,
    q1_grid_interpolation_mass_matrix]

/-- The only zero coarse symbol is the actual constant coarse label. -/
theorem q1_alias_coarse_value_zero_iff (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1SymbolCoarseValue (q1AliasCos N k.1) (q1AliasCos N k.2) = 0 ↔ k = (0,0) := by
  rw [q1_symbol_coarse_zero_iff _ _
    (q1_alias_cos_bounds N k.1).1 (q1_alias_cos_bounds N k.1).2
    (q1_alias_cos_bounds N k.2).1 (q1_alias_cos_bounds N k.2).2,
    q1_alias_cos_sq_eq_one_iff, q1_alias_cos_sq_eq_one_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact Prod.ext h₁ h₂
  · intro h
    simp [h]

/-- Only one coordinate is removed, retaining all three details of the zero block. -/
theorem q1_alias_block_projection_diagonal (N : ℕ) [NeZero N] :
    q1AliasBlockProjection N = Matrix.diagonal (fun a : Q1AliasCoords N =>
      if a = ((0,0),(0,0)) then 0 else 1) := by
  have hs (k : Fin N × Fin N) :
      q1SymbolRangeProjection (q1AliasCos N k.1) (q1AliasCos N k.2) =
        Matrix.diagonal (fun e : Fin 2 × Fin 2 =>
          if (e,k) = ((0,0),(0,0)) then 0 else 1) := by
    ext i j
    by_cases hk : k = (0,0)
    · subst k
      simp [q1SymbolRangeProjection,
        (q1_alias_coarse_value_zero_iff N (0,0)).mpr rfl]
    · simp [q1SymbolRangeProjection, q1_alias_coarse_value_zero_iff, hk,
        Matrix.one_apply, Matrix.diagonal_apply]
  unfold q1AliasBlockProjection
  simp_rw [hs]
  rw [Matrix.blockDiagonal_diagonal]

private theorem q1_rotation_at_one : q1Rotation 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [q1Rotation, q1PPlus, q1PMinus, Matrix.one_apply]

private theorem q1_alias_index_zero (N : ℕ) [NeZero N] :
    q1AliasIndex N 0 0 = 0 := by
  apply Fin.ext
  simp [q1_alias_index_val]

private theorem q1_alias_transform_constant_column (N : ℕ) [NeZero N]
    (i : Fin (2*N)) :
    q1PeriodicAliasTransform N i (0,0) = if i = 0 then 1 else 0 := by
  obtain ⟨⟨e,k⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := N)).surjective i
  change q1PeriodicAliasTransform N (q1AliasIndex N e k) (0,0) =
    if q1AliasIndex N e k = 0 then 1 else 0
  rw [q1_periodic_alias_transform_apply]
  have hz : q1AliasCos N (0 : Fin N) = 1 := by simp [q1AliasCos]
  rw [← q1_alias_index_zero N]
  simp only [q1_alias_index_eq_iff]
  by_cases hk : k = 0
  · subst k
    rw [hz, q1_rotation_at_one]
    by_cases he : e = 0 <;> simp [Matrix.one_apply, he]
  · simp [hk]

private theorem q1_alias_transform_constant_row (N : ℕ) [NeZero N]
    (a : Fin 2 × Fin N) :
    q1PeriodicAliasTransform N 0 a = if a = (0,0) then 1 else 0 := by
  rcases a with ⟨e,k⟩
  rw [← q1_alias_index_zero N, q1_periodic_alias_transform_apply]
  have hz : q1AliasCos N (0 : Fin N) = 1 := by simp [q1AliasCos]
  rw [hz, q1_rotation_at_one]
  by_cases hk : k = 0 <;> by_cases he : e = 0 <;>
    simp [hk, he, Matrix.one_apply, eq_comm]

/-- The constant alias coordinate is exactly the fine Fourier constant column. -/
theorem q1_periodic_alias_constant_column (N : ℕ) [NeZero N]
    (i : Fin (2*N) × Fin (2*N)) :
    q1PeriodicAliasTransform2D N i ((0,0),(0,0)) =
      if i = (0,0) then 1 else 0 := by
  rcases i with ⟨i,j⟩
  change q1PeriodicAliasTransform N i (0,0) *
    q1PeriodicAliasTransform N j (0,0) = _
  rw [q1_alias_transform_constant_column, q1_alias_transform_constant_column]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

/-- The constant fine row has no contribution from any nonconstant alias coordinate. -/
theorem q1_periodic_alias_constant_row (N : ℕ) [NeZero N] (a : Q1AliasCoords N) :
    q1PeriodicAliasTransform2D N (0,0) a =
      if a = ((0,0),(0,0)) then 1 else 0 := by
  rcases a with ⟨⟨e,f⟩,⟨k,l⟩⟩
  change q1PeriodicAliasTransform N 0 (e,k) *
    q1PeriodicAliasTransform N 0 (f,l) = _
  rw [q1_alias_transform_constant_row, q1_alias_transform_constant_row]
  by_cases he : e = 0 <;> by_cases hf : f = 0 <;>
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;> simp [he,hf,hk,hl]

/-- The full mean-zero projection is transported without discarding the zero block details. -/
theorem q1_periodic_alias_projection (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ * q1PeriodicMeanZero2D (2*N) *
      q1PeriodicAliasTransform2D N = q1AliasBlockProjection N := by
  have hi : q1PeriodicMeanZero2D (2*N) * q1PeriodicAliasTransform2D N =
      q1PeriodicAliasTransform2D N * q1AliasBlockProjection N := by
    rw [q1_alias_block_projection_diagonal]
    ext i a
    simp only [q1PeriodicMeanZero2D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i = (0,0) <;> by_cases ha : a = ((0,0),(0,0))
    · simp [hi, ha]
    · simp [hi, ha, q1_periodic_alias_constant_row]
    · simp [hi, ha, q1_periodic_alias_constant_column]
    · simp [hi, ha]
  rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc,
    (q1_periodic_alias_transform_2d_unitary N).1, Matrix.one_mul]

end QuantumAlgorithmResearch.RitzQuantumAccess
