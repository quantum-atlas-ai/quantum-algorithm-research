module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSPrecision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

# Row-space identities for a rectangular factor

The Gram inverse is supplied through algebraic left or right inverse
hypotheses. Intertwining hypotheses transport a commuting witness projector.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

noncomputable section

open scoped Matrix

namespace SumQLSRound2

variable {ι α ν : Type*} [Fintype ι]

/-- The row-space projection for a rectangular factor and its Gram inverse. -/
def rowProjection (L : Matrix ι α ℂ) (R : Matrix ι ι ℂ) : Matrix α α ℂ :=
  Lᴴ * R * L

/-- A Hermitian Gram inverse yields a Hermitian row-space projection. -/
theorem rowProjection_hermitian (L : Matrix ι α ℂ) (R : Matrix ι ι ℂ)
    (hR : Rᴴ = R) : (rowProjection L R)ᴴ = rowProjection L R := by
  simp only [rowProjection, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hR, Matrix.mul_assoc]

variable [Fintype α]

/-- A left inverse of the Gram matrix makes the row-space projection idempotent. -/
theorem rowProjection_idempotent [DecidableEq ι] (L : Matrix ι α ℂ) (R : Matrix ι ι ℂ)
    (hR : R * (L * Lᴴ) = 1) : rowProjection L R * rowProjection L R = rowProjection L R := by
  calc
    _ = Lᴴ * ((R * (L * Lᴴ)) * R) * L := by
      simp only [rowProjection, Matrix.mul_assoc]
    _ = _ := by simp only [hR, Matrix.one_mul, rowProjection]

/-- Applying the rectangular factor ignores the complementary component. -/
theorem mul_rowProjection [DecidableEq ι] (L : Matrix ι α ℂ) (R : Matrix ι ι ℂ)
    (hR : (L * Lᴴ) * R = 1) : L * rowProjection L R = L := by
  calc
    _ = ((L * Lᴴ) * R) * L := by simp only [rowProjection, Matrix.mul_assoc]
    _ = _ := by simp only [hR, Matrix.one_mul]

/-- The row-space lift of a right-hand side is exactly feasible. -/
theorem exact_lift [DecidableEq ι] (L : Matrix ι α ℂ) (R : Matrix ι ι ℂ) (b : Matrix ι ν ℂ)
    (hR : (L * Lᴴ) * R = 1) : L * (Lᴴ * (R * b)) = b := by
  calc
    _ = ((L * Lᴴ) * R) * b := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hR, Matrix.one_mul]

/-- An arbitrary feasible lift projects to the same row-space component. -/
theorem feasible_projects_to_exact (L : Matrix ι α ℂ) (R : Matrix ι ι ℂ)
    (b : Matrix ι ν ℂ) (y : Matrix α ν ℂ) (hy : L * y = b) :
    rowProjection L R * y = Lᴴ * (R * b) := by
  simp only [rowProjection, Matrix.mul_assoc, hy]

/-- Lifting any preimage by the adjoint gives projected fraction one if the lift is nonzero. -/
theorem rowProjection_mul_adjoint [DecidableEq ι] (L : Matrix ι α ℂ) (R : Matrix ι ι ℂ)
    (z : Matrix ι ν ℂ) (hR : R * (L * Lᴴ) = 1) :
    rowProjection L R * (Lᴴ * z) = Lᴴ * z := by
  calc
    _ = Lᴴ * ((R * (L * Lᴴ)) * z) := by simp only [rowProjection, Matrix.mul_assoc]
    _ = _ := by rw [hR, Matrix.one_mul]

/-- The row-space lift preserves the squared Gram norm as a matrix identity. -/
theorem rowSpace_gram (L : Matrix ι α ℂ) (z : Matrix ι ν ℂ) :
    (Lᴴ * z)ᴴ * (Lᴴ * z) = zᴴ * (L * Lᴴ) * z := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The row component of a lift is orthogonal to every vector in the kernel. -/
theorem rowSpace_kernel_orthogonal (L : Matrix ι α ℂ) (z : Matrix ι ν ℂ)
    (u : Matrix α ν ℂ) (hu : L * u = 0) : (Lᴴ * z)ᴴ * u = 0 := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    hu, Matrix.mul_zero]

/-- Intertwining the factor and its adjoint transports a commuting witness to the lift. -/
theorem witness_commutes_rowProjection (L : Matrix ι α ℂ) (R Q : Matrix ι ι ℂ)
    (M : Matrix α α ℂ) (hleft : M * Lᴴ = Lᴴ * Q)
    (hright : Q * L = L * M) (hcomm : Q * R = R * Q) :
    M * rowProjection L R = rowProjection L R * M := by
  calc
    _ = ((M * Lᴴ) * R) * L := by simp only [rowProjection, Matrix.mul_assoc]
    _ = (Lᴴ * Q) * R * L := by rw [hleft]
    _ = Lᴴ * (Q * R) * L := by rw [Matrix.mul_assoc Lᴴ Q R]
    _ = Lᴴ * (R * Q) * L := by rw [hcomm]
    _ = Lᴴ * (R * (Q * L)) := by simp only [Matrix.mul_assoc]
    _ = Lᴴ * (R * (L * M)) := by rw [hright]
    _ = _ := by simp only [rowProjection, Matrix.mul_assoc]

/-- The squared complex norm of a one-column state. For a normalized state it gives
the Born weight of a projected column. -/
def columnMass {β : Type*} [Fintype β] (y : Matrix β (Fin 1) ℂ) : ℝ :=
  ∑ i, Complex.normSq (y i 0)

/-- Column mass is the real component of the scalar Gram matrix. -/
theorem columnMass_eq_gram {β : Type*} [Fintype β] (y : Matrix β (Fin 1) ℂ) :
    columnMass y = ((yᴴ * y) 0 0).re := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  simp

/-- Every projected column carries nonnegative squared norm. -/
theorem columnMass_nonneg {β : Type*} [Fintype β] (y : Matrix β (Fin 1) ℂ) :
    0 ≤ columnMass y := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (y i 0)

/-- Orthogonal columns have additive squared norm. -/
theorem columnMass_add_of_orthogonal {β : Type*} [Fintype β]
    (x y : Matrix β (Fin 1) ℂ) (h : xᴴ * y = 0) :
    columnMass (x + y) = columnMass x + columnMass y := by
  have hstar := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] at hstar
  simp only [columnMass_eq_gram, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    h, hstar, zero_add, add_zero, Matrix.add_apply, Complex.add_re]

/-- A Hermitian idempotent splits a column into orthogonal accepted and rejected components. -/
theorem columnMass_projector_split {β : Type*} [Fintype β] (P : Matrix β β ℂ)
    (y : Matrix β (Fin 1) ℂ) (hP : Pᴴ = P) (hPP : P * P = P) :
    columnMass y = columnMass (P * y) + columnMass (y - P * y) := by
  have orthogonal : (P * y)ᴴ * (y - P * y) = 0 := by
    rw [Matrix.conjTranspose_mul, hP, Matrix.mul_sub]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P P y, hPP, sub_self]
  have hdecomp : P * y + (y - P * y) = y := by
    rw [← add_sub_assoc, add_sub_cancel_left]
  rw [← columnMass_add_of_orthogonal _ _ orthogonal, hdecomp]

/-- A witness projector intertwining the factor cannot lose Born mass to the lift kernel. -/
theorem rowWitness_le_fullWitness [DecidableEq ι]
    (L : Matrix ι α ℂ) (R Q : Matrix ι ι ℂ) (M : Matrix α α ℂ)
    (y : Matrix α (Fin 1) ℂ)
    (hR : Rᴴ = R) (hInv : R * (L * Lᴴ) = 1)
    (hleft : M * Lᴴ = Lᴴ * Q) (hright : Q * L = L * M) (hcomm : Q * R = R * Q) :
    columnMass (M * (rowProjection L R * y)) ≤ columnMass (M * y) := by
  have commutes := witness_commutes_rowProjection L R Q M hleft hright hcomm
  have eq : M * (rowProjection L R * y) = rowProjection L R * (M * y) := by
    rw [← Matrix.mul_assoc, commutes, Matrix.mul_assoc]
  rw [eq, columnMass_projector_split (rowProjection L R) (M * y)
    (rowProjection_hermitian L R hR) (rowProjection_idempotent L R hInv)]
  exact le_add_of_nonneg_right (columnMass_nonneg _)

/-- The same normalized lift gives more than two-thirds success after five independent
verifications when the allowed preparation and decoder losses are included. -/
theorem witness_five_trials [DecidableEq ι]
    (L : Matrix ι α ℂ) (R Q : Matrix ι ι ℂ) (M : Matrix α α ℂ)
    (y : Matrix α (Fin 1) ℂ) (p prepErr decodeErr : ℝ)
    (hR : Rᴴ = R) (hInv : R * (L * Lᴴ) = 1)
    (hleft : M * Lᴴ = Lᴴ * Q) (hright : Q * L = L * M) (hcomm : Q * R = R * Q)
    (hM : Mᴴ = M) (hMM : M * M = M) (unitMass : columnMass y = 1)
    (rowMass : 1 / 4 ≤ columnMass (rowProjection L R * y))
    (rejected : columnMass (rowProjection L R * y - M * (rowProjection L R * y)) ≤
      (9 / 961) * columnMass (rowProjection L R * y))
    (hprep : prepErr ≤ 1 / 64) (hdecode : decodeErr ≤ 1 / 64)
    (hactual : columnMass (M * y) / columnMass y - prepErr - decodeErr ≤ p) (hp : p ≤ 1) :
    2 / 3 < 1 - (1 - p) ^ 5 := by
  have split := columnMass_projector_split M (rowProjection L R * y) hM hMM
  have hrow : (1 - 9 / 961) * columnMass (rowProjection L R * y) ≤
      columnMass (M * (rowProjection L R * y)) := by linarith
  have hfull := hrow.trans (rowWitness_le_fullWitness L R Q M y hR hInv hleft hright hcomm)
  rw [unitMass, div_one] at hactual
  have hreadout : columnMass (rowProjection L R * y) * (1 - 9 / 961) -
      prepErr - decodeErr ≤ p := by
    rw [mul_comm]
    linarith
  have hp' : (1 / 5 : ℝ) < p := witness_probability_gt _ (1 - 9 / 961) _ _ _
    rowMass le_rfl hprep hdecode hreadout
  have hf : (1 - p) ^ 5 ≤ (4 / 5 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hp) (by linarith) 5
  norm_num at hf
  linarith

end SumQLSRound2
