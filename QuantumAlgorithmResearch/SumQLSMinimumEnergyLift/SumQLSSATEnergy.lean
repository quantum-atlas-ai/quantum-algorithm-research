module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATFactor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!

# Energy concentration for the SAT lift
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

noncomputable section

open scoped Matrix BigOperators

namespace SumQLSSat

open SumQLSRound2 (columnMass columnMass_eq_gram columnMass_nonneg rowProjection)

variable {n m : ℕ}

/-- The Euclidean norm of a complex column. -/
def columnNorm {S : Type*} [Fintype S] (v : Matrix S (Fin 1) ℂ) : ℝ :=
  Real.sqrt (columnMass v)

/-- Column norms obey the Euclidean triangle inequality. -/
theorem columnNorm_add_le {S : Type*} [Fintype S] (u v : Matrix S (Fin 1) ℂ) :
    columnNorm (u + v) ≤ columnNorm u + columnNorm v := by
  let e (a : Matrix S (Fin 1) ℂ) : EuclideanSpace ℂ S := WithLp.toLp 2 fun i => a i 0
  have decomp (a : Matrix S (Fin 1) ℂ) : ‖e a‖ = columnNorm a := by
    simp [e, EuclideanSpace.norm_eq, columnNorm, columnMass, Complex.normSq_eq_norm_sq]
  have hadd : e (u + v) = e u + e v := by ext i; rfl
  rw [← decomp, ← decomp, ← decomp, hadd]
  exact norm_add_le (e u) (e v)

/-- Squaring the Euclidean norm recovers column mass. -/
theorem columnNorm_sq {S : Type*} [Fintype S] (v : Matrix S (Fin 1) ℂ) :
    columnNorm v ^ 2 = columnMass v := Real.sq_sqrt (columnMass_nonneg v)

/-- An isometry preserves column mass. -/
theorem columnMass_isometry {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S]
    (V : Matrix T S ℂ) (h : Vᴴ * V = 1) (u : Matrix S (Fin 1) ℂ) :
    columnMass (V * u) = columnMass u := by
  rw [columnMass_eq_gram, columnMass_eq_gram, Matrix.conjTranspose_mul, Matrix.mul_assoc uᴴ,
    ← Matrix.mul_assoc Vᴴ V u, h, Matrix.one_mul]

/-- Squared energy of a system state, computed after lifting it by the adjoint. -/
def energyMass (F : Formula n m) (δ : ℝ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (v : Matrix (Assignment n) (Fin 1) ℂ) : ℝ :=
  columnMass ((factor F δ U)ᴴ * v)

/-- The energy norm of a system state. -/
def energyNorm (F : Formula n m) (δ : ℝ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (v : Matrix (Assignment n) (Fin 1) ℂ) : ℝ :=
  columnNorm ((factor F δ U)ᴴ * v)

/-- The energy norm obeys the triangle inequality. -/
theorem energyNorm_add_le (F : Formula n m) (δ : ℝ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (u v : Matrix (Assignment n) (Fin 1) ℂ) :
    energyNorm F δ U (u + v) ≤ energyNorm F δ U u + energyNorm F δ U v := by
  simp only [energyNorm, Matrix.mul_add, columnNorm_add_le]

/-- Energy is the spectral average of the squared Walsh amplitudes with the actual eigenvalues. -/
theorem energyMass_spectral (F : Formula n m) (δ : ℝ) (hδ : 0 ≤ δ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (v : Matrix (Assignment n) (Fin 1) ℂ) :
    energyMass F δ U v =
      ∑ s, eigenvalue F δ s * Complex.normSq ((walsh n * v) s 0) := by
  have gram :
      ((factor F δ U)ᴴ * v)ᴴ * ((factor F δ U)ᴴ * v) =
        (walsh n * v)ᴴ * (diag (eigenvalue F δ) * (walsh n * v)) := by
    rw [SumQLSRound2.rowSpace_gram, factor_gram F δ hδ U hU, hamiltonian_diagonal]
    simp [xDiagonal, Matrix.conjTranspose_mul, walsh_adjoint, Matrix.mul_assoc]
  rw [energyMass, columnMass_eq_gram, gram, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.conjTranspose_apply, diag, Matrix.diagonal_mul, Complex.star_def, ← mul_left_comm,
    ← Complex.normSq_eq_conj_mul_self]
  simp

/-- The promised eigenvalue endpoints constrain the Gram form on every column. -/
theorem energyMass_bounds (F : Formula n m) (δ : ℝ) (hδ : 0 ≤ δ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (v : Matrix (Assignment n) (Fin 1) ℂ) :
    (m * δ) * columnMass v ≤ energyMass F δ U v ∧
      energyMass F δ U v ≤ (m * δ + m) * columnMass v := by
  rw [energyMass_spectral F δ hδ U hU]
  have he := columnMass_isometry (walsh n) (by rw [walsh_adjoint, walsh_square]) v
  rw [← he, columnMass, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (eigenvalue_bounds F δ s).1
      (Complex.normSq_nonneg _),
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (eigenvalue_bounds F δ s).2
      (Complex.normSq_nonneg _)⟩

/-- The X-basis filter and the Walsh rotation commute after changing basis. -/
theorem walsh_witness (F : Formula n m) :
    walsh n * witness F = diag (satIndicator F) * walsh n := by
  simp [witness, xDiagonal, ← Matrix.mul_assoc, walsh_square]

/-- Rejecting the satisfying coordinates removes no mass from nonsatisfying coordinates. -/
theorem energyMass_rejection (F : Formula n m) (δ : ℝ) (hδ : 0 ≤ δ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (v : Matrix (Assignment n) (Fin 1) ℂ) :
    energyMass F δ U (v - witness F * v) =
      ∑ s, if Satisfies F s then 0 else eigenvalue F δ s * Complex.normSq ((walsh n * v) s 0) := by
  rw [energyMass_spectral F δ hδ U hU, Matrix.mul_sub, ← Matrix.mul_assoc, walsh_witness,
    Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : Satisfies F s <;>
    simp [hs, Matrix.sub_apply, diag, Matrix.diagonal_mul, satIndicator]

/-- Removing the verified coordinates is a contraction in the Gram norm. -/
theorem energyNorm_rejection_le (F : Formula n m) (δ : ℝ) (hδ : 0 ≤ δ)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (v : Matrix (Assignment n) (Fin 1) ℂ) :
    energyNorm F δ U (v - witness F * v) ≤ energyNorm F δ U v := by
  apply Real.sqrt_le_sqrt
  change energyMass F δ U (v - witness F * v) ≤ energyMass F δ U v
  rw [energyMass_rejection F δ hδ U hU, energyMass_spectral F δ hδ U hU]
  apply Finset.sum_le_sum
  intro s _
  split
  · exact mul_nonneg ((mul_nonneg (Nat.cast_nonneg _) hδ).trans
      (eigenvalue_bounds F δ s).1) (Complex.normSq_nonneg _)
  · exact le_rfl

/-- The linear-system solution has the Walsh amplitude of the right-hand side divided by the eigenvalue. -/
theorem solution_amplitude (F : Formula n m) (δ : ℝ) (s : Assignment n) :
    (walsh n * (inverse F δ * rhs n)) s 0 =
      (((eigenvalue F δ s)⁻¹ * (Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) := by
  have hw : walsh n * inverse F δ = diag (fun s => (eigenvalue F δ s)⁻¹) * walsh n := by
    simp [inverse, xDiagonal, ← Matrix.mul_assoc, walsh_square]
  rw [← Matrix.mul_assoc, hw, Matrix.mul_assoc, diag, Matrix.diagonal_mul, rhs_walsh,
    Complex.ofReal_mul]

/-- The solution's squared energy in each Walsh mode is the uniform input mass divided by its eigenvalue. -/
theorem solution_energy_mode (F : Formula n m) (δ : ℝ) (h : 0 < (m : ℝ) * δ)
    (s : Assignment n) :
    eigenvalue F δ s * Complex.normSq ((walsh n * (inverse F δ * rhs n)) s 0) =
      (2 : ℝ)⁻¹ ^ n / eigenvalue F δ s := by
  have heig : eigenvalue F δ s ≠ 0 := ne_of_gt (h.trans_le (eigenvalue_bounds F δ s).1)
  have hn : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [solution_amplitude, Complex.normSq_ofReal, ← sq, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, hn]
  field_simp

end SumQLSSat
