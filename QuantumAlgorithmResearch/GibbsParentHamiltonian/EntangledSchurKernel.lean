module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.EntangledCellGeometry
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianTransfer

@[expose] public section

/-! # The actual Schmidt congruence has no extra Schur-null direction

This instantiates the three-dimensional obstruction with the exact Schmidt
antilinear coefficient matrix in any unitary basis. Transport from the physical
two-qubit filtered annihilators is established analytically in the research
draft; this file does not claim the complete physical DLL endpoint. -/

open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

set_option backward.isDefEq.respectTransparency false
namespace EntangledCellGeometry

def schmidtComplexCoefficients (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => match i.val, j.val with
    | 0, 1 => ((s * t : ℝ) : ℂ)
    | 1, 0 => ((s * t : ℝ) : ℂ)
    | 2, 2 => ((2 * s ^ 2 * t ^ 2 : ℝ) : ℂ)
    | _, _ => 0

def lastCoordinateProjector : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => match i.val, j.val with
    | 2, 2 => 1
    | _, _ => 0

noncomputable def schmidtBasisCongruence
    (s t : ℝ) (U : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  U.conjTranspose * schmidtComplexCoefficients s t * U.map (starRingEnd ℂ)

private theorem conjugate_conjTranspose (U : Matrix (Fin 3) (Fin 3) ℂ) :
    (U.map (starRingEnd ℂ)).conjTranspose = U.transpose := by
  ext i j
  simp [Matrix.conjTranspose_apply]

private theorem conjugate_unitary (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U.conjTranspose * U = 1) :
    U.map (starRingEnd ℂ) * (U.map (starRingEnd ℂ)).conjTranspose = 1 := by
  rw [conjugate_conjTranspose]
  apply mul_eq_one_comm.mpr
  have hh := congrArg Matrix.transpose hU
  have hstar : (star : ℂ → ℂ) = (starRingEnd ℂ) := Complex.star_def
  simpa only [Matrix.transpose_mul, Matrix.transpose_one,
    Matrix.conjTranspose_transpose, hstar] using hh

theorem schmidtComplexCoefficients_gram (s t : ℝ) :
    schmidtComplexCoefficients s t * (schmidtComplexCoefficients s t).conjTranspose =
      (((s * t) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        ((((s * t) ^ 2 - (2 * s ^ 2 * t ^ 2) ^ 2 : ℝ) : ℂ)) •
          lastCoordinateProjector := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schmidtComplexCoefficients, lastCoordinateProjector, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply] <;> ring_nf
  rw [show (starRingEnd ℂ) (2 : ℂ) = 2 by exact map_ofNat (starRingEnd ℂ) 2]
  ring

theorem schmidtComplexCoefficients_det (s t : ℝ) :
    (schmidtComplexCoefficients s t).det =
      -((s * t : ℝ) : ℂ) ^ 2 * ((2 * s ^ 2 * t ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]
  simp [schmidtComplexCoefficients] <;> ring <;> simp

theorem schmidtBasisCongruence_symmetric
    (s t : ℝ) (U : Matrix (Fin 3) (Fin 3) ℂ) :
    ∀ i j, schmidtBasisCongruence s t U i j = schmidtBasisCongruence s t U j i := by
  have hJ : (schmidtComplexCoefficients s t).transpose = schmidtComplexCoefficients s t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [schmidtComplexCoefficients, Matrix.transpose_apply]
  have hbar : (U.map (starRingEnd ℂ)).transpose = U.conjTranspose := rfl
  have htr : (schmidtBasisCongruence s t U).transpose = schmidtBasisCongruence s t U := by
    simp only [schmidtBasisCongruence, Matrix.transpose_mul, hJ, hbar,
      Matrix.conjTranspose_transpose, Matrix.mul_assoc]
    rfl
  intro i j
  exact (congrFun (congrFun htr i) j).symm

theorem schmidtBasisCongruence_gram
    (s t : ℝ) (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U.conjTranspose * U = 1) :
    ∀ i j,
      (schmidtBasisCongruence s t U * (schmidtBasisCongruence s t U).conjTranspose) i j =
        (if i = j then (((s * t) ^ 2 : ℝ) : ℂ) else 0) -
          ((((s * t) ^ 2 - (2 * s ^ 2 * t ^ 2) ^ 2 : ℝ) : ℂ)) *
            (starRingEnd ℂ (U 2 i)) * starRingEnd ℂ (starRingEnd ℂ (U 2 j)) := by
  have hbar := conjugate_unitary U hU
  have hgram :
      schmidtBasisCongruence s t U * (schmidtBasisCongruence s t U).conjTranspose =
        U.conjTranspose *
          (schmidtComplexCoefficients s t * (schmidtComplexCoefficients s t).conjTranspose) * U := by
    simp only [schmidtBasisCongruence, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = U.conjTranspose * (schmidtComplexCoefficients s t *
          (U.map (starRingEnd ℂ) * (U.map (starRingEnd ℂ)).conjTranspose) *
          (schmidtComplexCoefficients s t).conjTranspose) * U := by noncomm_ring
      _ = _ := by rw [hbar]; simp
  rw [hgram, schmidtComplexCoefficients_gram]
  have houter : U.conjTranspose * lastCoordinateProjector * U =
      (fun i j => starRingEnd ℂ (U 2 i) * U 2 j) := by
    ext i j
    simp [lastCoordinateProjector, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hU, houter]
  intro i j
  simp [Matrix.one_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem schmidtBasisCongruence_columns
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U.conjTranspose * U = 1) :
    ∀ j, ∃ i, schmidtBasisCongruence s t U i j ≠ 0 := by
  have hud : U.conjTranspose.det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hU
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at hh
    exact zero_ne_one hh
  have hbd : (U.map (starRingEnd ℂ)).det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det (conjugate_unitary U hU)
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at hh
    exact zero_ne_one hh
  have hjd : (schmidtComplexCoefficients s t).det ≠ 0 := by
    rw [schmidtComplexCoefficients_det]
    apply mul_ne_zero
    · apply neg_ne_zero.mpr
      apply pow_ne_zero
      exact_mod_cast (mul_pos hs ht).ne'
    · exact_mod_cast (show 0 < 2 * s ^ 2 * t ^ 2 by positivity).ne'
  have hd : (schmidtBasisCongruence s t U).det ≠ 0 := by
    rw [schmidtBasisCongruence, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hud hjd) hbd
  intro j
  by_contra! hz
  exact hd (Matrix.det_eq_zero_of_column_eq_zero j hz)

/-- The exact Schmidt antilinear matrix, after any unitary basis change,
cannot satisfy the row equations of an additional filtered null vector. -/
theorem schmidtUnitary_no_commonNull
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hn : s ^ 2 + t ^ 2 = 1)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U.conjTranspose * U = 1)
    (q : Matrix (Fin 3) (Fin 3) ℝ) (hq : ∀ i j, 0 < q i j)
    (hqs : ∀ i j, q i j = q j i)
    (v c : Fin 3 → ℂ) (hv : v ≠ 0)
    (hrow : ∀ i j, (q i j : ℂ) * v j = c i * schmidtBasisCongruence s t U i j) :
    False := by
  have hp := schmidt_singular_parameters hs ht hn
  have hd : 0 ≤ (s * t) ^ 2 - (2 * s ^ 2 * t ^ 2) ^ 2 := by
    apply sub_nonneg.mpr
    exact pow_le_pow_left₀ hp.1.le hp.2 2
  exact schmidt_schur_commonNull_impossible q hq hqs
    (schmidtBasisCongruence s t U) (schmidtBasisCongruence_symmetric s t U)
    (schmidtBasisCongruence_columns hs ht U hU) v c hv hrow
    ((s * t) ^ 2) ((s * t) ^ 2 - (2 * s ^ 2 * t ^ 2) ^ 2) hd
    (fun i => starRingEnd ℂ (U 2 i)) (schmidtBasisCongruence_gram s t U hU)


/-- Consumer for the actual centered Gaussian coefficients, with arbitrary
real energies, degeneracies and finite real inverse temperature. -/
theorem schmidtUnitary_gaussian_no_commonNull
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hn : s ^ 2 + t ^ 2 = 1)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U.conjTranspose * U = 1)
    (β : ℝ) (energy : Fin 3 → ℝ)
    (v c : Fin 3 → ℂ) (hv : v ≠ 0)
    (hrow : ∀ i j, (dllGaussianFilter β (energy i - energy j) : ℂ) * v j =
      c i * schmidtBasisCongruence s t U i j) : False := by
  apply schmidtUnitary_no_commonNull hs ht hn U hU
    (fun i j => dllGaussianFilter β (energy i - energy j))
    (fun i j => Real.exp_pos _) _ v c hv hrow
  intro i j
  change Real.exp _ = Real.exp _
  congr 1
  ring

#print axioms schmidtUnitary_gaussian_no_commonNull

#print axioms schmidtUnitary_no_commonNull

end EntangledCellGeometry
end QuantumAlgorithmResearch.GibbsParentHamiltonian
