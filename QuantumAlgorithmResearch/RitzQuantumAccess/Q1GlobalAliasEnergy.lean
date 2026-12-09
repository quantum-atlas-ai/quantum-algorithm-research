import QuantumAlgorithmResearch.RitzQuantumAccess.Q1GlobalAlias
set_option backward.isDefEq.respectTransparency false
/-!
# Complete fine-grid energy in grouped signed alias coordinates

The actual energy is reindexed by the complete frequency equivalence, rotated
with the proved signed two-alias symbol, then tensorized and regrouped. The
fine-grid energy scale is retained throughout; no energy identity is assumed.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Kronecker

private theorem q1_rotation_complex_symbol (c : ℝ) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    ((q1Rotation c).map Complex.ofReal)ᴴ *
      Matrix.diagonal ![(q1Lambda c : ℂ), (q1Lambda (-c) : ℂ)] *
      (q1Rotation c).map Complex.ofReal = (q1RotatedSymbol c).map Complex.ofReal := by
  have hr := q1_rotation_symbol_signed c hlo hhi
  have ht : ((q1Rotation c).map Complex.ofReal)ᴴ =
      (q1Rotation c).transpose.map Complex.ofReal := by
    ext i j
    simp
  rw [ht]
  convert congrArg (fun A => A.map Complex.ofReal) hr using 1
  ext i j
  simp [Matrix.mul_apply]

private theorem q1_fine_energy_alias_reindex (N : ℕ) [NeZero N] :
    (q1PeriodicEnergy (2*N)).submatrix finProdFinEquiv finProdFinEquiv =
      (q1FineEnergyScale N : ℂ) • Matrix.blockDiagonal (fun k : Fin N =>
        Matrix.diagonal ![(q1Lambda (q1AliasCos N k) : ℂ),
          (q1Lambda (-q1AliasCos N k) : ℂ)]) := by
  ext ⟨e,k⟩ ⟨f,l⟩
  change q1PeriodicEnergy (2*N) (q1AliasIndex N e k) (q1AliasIndex N f l) = _
  simp only [q1PeriodicEnergy, Matrix.diagonal_apply, q1_alias_index_eq_iff,
    Matrix.smul_apply, Matrix.blockDiagonal_apply]
  by_cases hkl : k = l
  · subst l
    fin_cases e <;> fin_cases f <;>
      simp [q1PeriodicEnergySymbol, q1FineEnergyScale,
        q1_alias_cos_low, q1_alias_cos_high, Complex.ofReal_pow, Complex.ofReal_mul]
  · simp [hkl]

private theorem q1_alias_rotation_energy (N : ℕ) [NeZero N] :
    (q1AliasBlockRotation N)ᴴ *
      (q1PeriodicEnergy (2*N)).submatrix finProdFinEquiv finProdFinEquiv *
      q1AliasBlockRotation N =
      (q1FineEnergyScale N : ℂ) • Matrix.blockDiagonal (fun k : Fin N =>
        (q1RotatedSymbol (q1AliasCos N k)).map Complex.ofReal) := by
  rw [q1_fine_energy_alias_reindex, Matrix.mul_smul, Matrix.smul_mul]
  unfold q1AliasBlockRotation
  rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_mul]
  congr 2
  funext k
  exact q1_rotation_complex_symbol _ (q1_alias_cos_bounds N k).1
    (q1_alias_cos_bounds N k).2

/-- Complete one-dimensional energy transport, retaining both aliases. -/
theorem q1_periodic_alias_transform_energy (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform N)ᴴ * q1PeriodicEnergy (2*N) *
      q1PeriodicAliasTransform N =
      (q1FineEnergyScale N : ℂ) • Matrix.blockDiagonal (fun k : Fin N =>
        (q1RotatedSymbol (q1AliasCos N k)).map Complex.ofReal) := by
  have he : q1PeriodicEnergy (2*N) =
      ((q1PeriodicEnergy (2*N)).submatrix finProdFinEquiv finProdFinEquiv).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext i j
    change q1PeriodicEnergy (2*N) i j = q1PeriodicEnergy (2*N)
      (finProdFinEquiv (finProdFinEquiv.symm i))
      (finProdFinEquiv (finProdFinEquiv.symm j))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [q1PeriodicAliasTransform, Matrix.conjTranspose_submatrix]
  rw [he, Matrix.submatrix_mul_equiv _ _ id finProdFinEquiv.symm finProdFinEquiv.symm,
    Matrix.submatrix_mul_equiv _ _ id finProdFinEquiv.symm id]
  exact q1_alias_rotation_energy N

private theorem q1_alias_energy_tensor_shuffle (N : ℕ) :
    let B := Matrix.blockDiagonal (fun k : Fin N =>
      (q1RotatedSymbol (q1AliasCos N k)).map Complex.ofReal)
    (B ⊗ₖ (1 : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ) +
      (1 : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ) ⊗ₖ B).submatrix
        (q1AliasTensorShuffle N) (q1AliasTensorShuffle N) = q1AliasBlockOperator N := by
  dsimp only
  ext ⟨⟨e₁,e₂⟩,⟨k₁,k₂⟩⟩ ⟨⟨f₁,f₂⟩,⟨l₁,l₂⟩⟩
  by_cases h₁ : k₁ = l₁ <;> by_cases h₂ : k₂ = l₂ <;>
    simp [q1AliasTensorShuffle, Equiv.prodProdProdComm, Matrix.submatrix,
      Matrix.blockDiagonal_apply, q1AliasBlockOperator, q1SymbolOperator,
      Matrix.one_apply, Prod.mk.injEq, h₁, h₂]

/-- The full physical fine energy is the same scaled collection of signed blocks. -/
theorem q1_periodic_alias_transform_2d_energy (N : ℕ) [NeZero N] :
    (q1PeriodicAliasTransform2D N)ᴴ * q1PeriodicEnergy2D (2*N) *
      q1PeriodicAliasTransform2D N =
      (q1FineEnergyScale N : ℂ) • q1AliasBlockOperator N := by
  have hu := (q1_periodic_alias_transform_unitary N).1
  simp only [q1PeriodicAliasTransform2D, Matrix.conjTranspose_submatrix]
  change ((q1PeriodicAliasTransform N ⊗ₖ q1PeriodicAliasTransform N)ᴴ).submatrix
    (q1AliasTensorShuffle N) id * (q1PeriodicEnergy2D (2*N)).submatrix id id *
    (q1PeriodicAliasTransform N ⊗ₖ q1PeriodicAliasTransform N).submatrix id
      (q1AliasTensorShuffle N) = _
  rw [← Matrix.submatrix_mul _ _ _ id id Function.bijective_id,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rw [q1_periodic_energy_2d_kronecker]
  simp only [Matrix.conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, q1_periodic_alias_transform_energy, hu,
    Matrix.mul_one, Matrix.smul_kronecker, Matrix.kronecker_smul,
    ← smul_add]
  change (q1FineEnergyScale N : ℂ) •
    ((Matrix.blockDiagonal (fun k : Fin N =>
        (q1RotatedSymbol (q1AliasCos N k)).map Complex.ofReal) ⊗ₖ
        (1 : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ) +
      (1 : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ) ⊗ₖ
        Matrix.blockDiagonal (fun k : Fin N =>
          (q1RotatedSymbol (q1AliasCos N k)).map Complex.ofReal)).submatrix
      (q1AliasTensorShuffle N) (q1AliasTensorShuffle N)) = _
  rw [q1_alias_energy_tensor_shuffle]

end QuantumAlgorithmResearch.RitzQuantumAccess
