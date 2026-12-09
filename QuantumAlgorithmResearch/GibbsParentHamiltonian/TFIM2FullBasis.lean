module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ProductStateDomination

@[expose] public section

/-! # A complete normalized eigenbasis for the two-qubit TFIM

The four columns are the existing vectors in `tfim2V`, in the fixed order
`[-sqrt (J^2 + 4*h^2), -J, J, sqrt (J^2 + 4*h^2)]`.  Each column is divided
by its actual Euclidean norm before passing from real to complex entries.
The only nondegeneracy assumption for orthogonality and unitarity is `J ≠ 0`.
The matrix eigenvalue identity itself holds without that assumption.

This module retains all four energy levels. It neither compresses the
Hamiltonian nor identifies the older two-level assembly with a physical
full-space parent. The source-factor and proposal assembly is a separate
consumer of this basis.
-/

open Qatlib.Foundations.PureStateMath

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix

/-- The complete ordered four-level TFIM spectrum. -/
noncomputable def tfim2FullLam (J h : ℝ) : Fin 4 → ℝ :=
  ![-Real.sqrt (J ^ 2 + 4 * h ^ 2), -J, J,
    Real.sqrt (J ^ 2 + 4 * h ^ 2)]

/-- The exact squared norms of the four existing columns of `tfim2V`. -/
noncomputable def tfim2FullNormSq (J h : ℝ) : Fin 4 → ℝ :=
  ![J ^ 2 + (2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)) ^ 2,
    2, 2, J ^ 2 + (Real.sqrt (J ^ 2 + 4 * h ^ 2) - 2 * h) ^ 2]

/-- The existing real eigenvectors with each of the four columns normalized. -/
noncomputable def tfim2FullBasisReal (J h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  tfim2V J h *
    Matrix.diagonal (fun i => (Real.sqrt (tfim2FullNormSq J h i))⁻¹)

/-- The complete energy basis, as a complex operator on two qubits. -/
noncomputable def tfim2FullBasis (J h : ℝ) : Operator 4 :=
  (tfim2FullBasisReal J h).map Complex.ofReal

/-- The old diagonal matrix and the complete level function have the same order. -/
theorem tfim2D_eq_diagonal_fullLam (J h : ℝ) :
    tfim2D J h = Matrix.diagonal (tfim2FullLam J h) := rfl

/-- None of the four normalization constants vanishes when `J ≠ 0`. -/
theorem tfim2FullNormSq_pos (J h : ℝ) (hJ : J ≠ 0) (i : Fin 4) :
    0 < tfim2FullNormSq J h i := by
  have hJ2 : (0 : ℝ) < J ^ 2 := sq_pos_of_ne_zero hJ
  fin_cases i <;> norm_num [tfim2FullNormSq]
  all_goals
    nlinarith [sq_nonneg (2 * h + Real.sqrt (J ^ 2 + 4 * h ^ 2)),
      sq_nonneg (Real.sqrt (J ^ 2 + 4 * h ^ 2) - 2 * h)]

/-- The column normalization is an explicit real division. -/
theorem tfim2FullBasisReal_apply (J h : ℝ) (i j : Fin 4) :
    tfim2FullBasisReal J h i j =
      tfim2V J h i j / Real.sqrt (tfim2FullNormSq J h j) := by
  simp only [tfim2FullBasisReal, Matrix.mul_diagonal, div_eq_mul_inv]

/-- Exact entry formula, including the embedding of the real basis in `ℂ`. -/
theorem tfim2FullBasis_apply (J h : ℝ) (i j : Fin 4) :
    tfim2FullBasis J h i j =
      ((tfim2V J h i j / Real.sqrt (tfim2FullNormSq J h j) : ℝ) : ℂ) := by
  simp only [tfim2FullBasis, Matrix.map_apply, tfim2FullBasisReal_apply]

/-- Reuse the already proved full four-column Gram identity. -/
theorem tfim2V_transpose_mul_eq_fullNormSq (J h : ℝ) :
    (tfim2V J h)ᵀ * tfim2V J h = Matrix.diagonal (tfim2FullNormSq J h) :=
  tfim2V_transpose_mul_V J h

/-- Every normalized real column has norm one, and different columns are orthogonal. -/
theorem tfim2FullBasisReal_transpose_mul (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2FullBasisReal J h)ᵀ * tfim2FullBasisReal J h = 1 := by
  let N : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal (fun i => (Real.sqrt (tfim2FullNormSq J h i))⁻¹)
  have hNt : Nᵀ = N := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [N, Matrix.transpose_apply]
    · have hji : j ≠ i := Ne.symm hij
      simp [N, Matrix.transpose_apply, hij, hji]
  have hn :
      (fun i : Fin 4 =>
        (Real.sqrt (tfim2FullNormSq J h i))⁻¹ * tfim2FullNormSq J h i *
          (Real.sqrt (tfim2FullNormSq J h i))⁻¹) = fun _ => (1 : ℝ) := by
    funext i
    have hpos := tfim2FullNormSq_pos J h hJ i
    have hs : Real.sqrt (tfim2FullNormSq J h i) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hpos)
    have hsq := Real.sq_sqrt (le_of_lt hpos)
    field_simp [hs]
    nlinarith [hsq]
  change (tfim2V J h * N)ᵀ * (tfim2V J h * N) = 1
  calc
    (tfim2V J h * N)ᵀ * (tfim2V J h * N) =
        N * ((tfim2V J h)ᵀ * tfim2V J h) * N := by
      rw [Matrix.transpose_mul, hNt]
      simp only [Matrix.mul_assoc]
    _ = N * Matrix.diagonal (tfim2FullNormSq J h) * N := by
      rw [tfim2V_transpose_mul_eq_fullNormSq]
    _ = 1 := by
      dsimp only [N]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
        hn, Matrix.diagonal_one]

/-- Completeness of the real normalized basis, not just orthogonality of its columns. -/
theorem tfim2FullBasisReal_mul_transpose (J h : ℝ) (hJ : J ≠ 0) :
    tfim2FullBasisReal J h * (tfim2FullBasisReal J h)ᵀ = 1 :=
  mul_eq_one_comm.mp (tfim2FullBasisReal_transpose_mul J h hJ)

/-- Normalizing columns preserves the already proved matrix eigenvalue equation. -/
theorem tfim2H_mul_fullBasisReal (J h : ℝ) :
    tfim2H J h * tfim2FullBasisReal J h =
      tfim2FullBasisReal J h * Matrix.diagonal (tfim2FullLam J h) := by
  let N : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal (fun i => (Real.sqrt (tfim2FullNormSq J h i))⁻¹)
  have hDN : tfim2D J h * N = N * tfim2D J h := by
    dsimp only [tfim2D, N]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  change tfim2H J h * (tfim2V J h * N) =
    (tfim2V J h * N) * tfim2D J h
  calc
    tfim2H J h * (tfim2V J h * N) = (tfim2H J h * tfim2V J h) * N :=
      (Matrix.mul_assoc _ _ _).symm
    _ = (tfim2V J h * tfim2D J h) * N := by rw [tfim2H_mul_V]
    _ = tfim2V J h * (tfim2D J h * N) := Matrix.mul_assoc _ _ _
    _ = tfim2V J h * (N * tfim2D J h) := by rw [hDN]
    _ = (tfim2V J h * N) * tfim2D J h := (Matrix.mul_assoc _ _ _).symm

/- The following local transport lemmas keep the real/complex distinction
explicit and avoid assuming any additional normalization of the Pauli basis. -/

private theorem tfim2Full_map_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_four]

private theorem tfim2Full_map_one :
    (1 : Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, hij]

private theorem tfim2Full_map_diagonal (d : Fin 4 → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal =
      Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.map_apply, hij]

private theorem tfim2Full_map_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (Aᵀ).map Complex.ofReal = (A.map Complex.ofReal)ᴴ := by
  ext i j
  simp [Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]

/-- Left unitarity of the actual four-column complex basis. -/
theorem tfim2FullBasis_conjTranspose_mul (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2FullBasis J h)ᴴ * tfim2FullBasis J h = 1 := by
  have hmap := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.map Complex.ofReal)
    (tfim2FullBasisReal_transpose_mul J h hJ)
  simpa only [tfim2Full_map_mul, tfim2Full_map_transpose, tfim2Full_map_one,
    tfim2FullBasis] using hmap

/-- Right unitarity, making the coordinate change a complete basis change. -/
theorem tfim2FullBasis_mul_conjTranspose (J h : ℝ) (hJ : J ≠ 0) :
    tfim2FullBasis J h * (tfim2FullBasis J h)ᴴ = 1 :=
  mul_eq_one_comm.mp (tfim2FullBasis_conjTranspose_mul J h hJ)

/-- The actual complex Hamiltonian times the complete basis, in the fixed energy order. -/
theorem tfim2FullH_mul_basis (J h : ℝ) :
    (tfim2H J h).map Complex.ofReal * tfim2FullBasis J h =
      tfim2FullBasis J h * Matrix.diagonal (fun i => (tfim2FullLam J h i : ℂ)) := by
  have hmap := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.map Complex.ofReal)
    (tfim2H_mul_fullBasisReal J h)
  simpa only [tfim2Full_map_mul, tfim2Full_map_diagonal, tfim2FullBasis] using hmap

/-- The chosen energy coordinates diagonalize the actual full physical Hamiltonian. -/
theorem tfim2FullBasis_diagonalizes (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2FullBasis J h)ᴴ * (tfim2H J h).map Complex.ofReal * tfim2FullBasis J h =
      Matrix.diagonal (fun i => (tfim2FullLam J h i : ℂ)) := by
  rw [Matrix.mul_assoc, tfim2FullH_mul_basis, ← Matrix.mul_assoc,
    tfim2FullBasis_conjTranspose_mul J h hJ, one_mul]

/-- Reconstruction of the full Hamiltonian from its four normalized spectral columns. -/
theorem tfim2FullH_eq_basis_diagonal (J h : ℝ) (hJ : J ≠ 0) :
    (tfim2H J h).map Complex.ofReal =
      tfim2FullBasis J h * Matrix.diagonal (fun i => (tfim2FullLam J h i : ℂ)) *
        (tfim2FullBasis J h)ᴴ := by
  calc
    (tfim2H J h).map Complex.ofReal =
        (tfim2H J h).map Complex.ofReal *
          (tfim2FullBasis J h * (tfim2FullBasis J h)ᴴ) := by
      rw [tfim2FullBasis_mul_conjTranspose J h hJ, mul_one]
    _ = ((tfim2H J h).map Complex.ofReal * tfim2FullBasis J h) *
        (tfim2FullBasis J h)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [tfim2FullH_mul_basis]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
