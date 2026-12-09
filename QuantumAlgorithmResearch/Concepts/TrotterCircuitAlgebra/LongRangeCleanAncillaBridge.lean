module

public import Qatlib.Foundations.OperatorErrors.OperatorError
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
open Qatlib.Foundations.OperatorErrors.OperatorError

/-! A full-phase, one-clean-ancilla matrix bridge. This does not construct a
finite gate compiler or satisfy the existing no-ancilla physical provider
contract. The lift `U ⊕ Uᴴ` is not a group homomorphism. The product estimate
allows leakage between steps; it does not assume exact intermediate resets. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The clean input sector, with the ancilla in its first basis state. -/
def cleanAncillaInput : Matrix (I ⊕ I) I ℂ := Matrix.fromRows 1 0

/-- An exact special-unitary extension preserving the entire input phase. -/
def cleanAncillaLift (U : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks U 0 0 Uᴴ

theorem cleanAncillaLift_unitary (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    cleanAncillaLift U ∈ Matrix.unitaryGroup (I ⊕ I) ℂ := by
  have h₁ : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using! hU.2
  have h₂ : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using! hU.1
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp [cleanAncillaLift, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, h₁, h₂, Matrix.fromBlocks_one]

theorem cleanAncillaLift_det (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    (cleanAncillaLift U).det = 1 := by
  rw [cleanAncillaLift, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_conjTranspose]
  exact (Matrix.det_of_mem_unitary hU).2

theorem cleanAncillaLift_input (U : Matrix I I ℂ) :
    cleanAncillaLift U * (cleanAncillaInput (I := I)) = (cleanAncillaInput (I := I)) * U := by
  simp [cleanAncillaLift, cleanAncillaInput, Matrix.fromBlocks_mul_fromRows,
    Matrix.fromRows_mul]

theorem cleanAncillaInput_isometry :
    (cleanAncillaInput (I := I))ᴴ * (cleanAncillaInput (I := I)) = 1 := by
  simp [cleanAncillaInput, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]

/-- Rectangular telescoping in the L2 operator norm. No exact reset is assumed
for any of the approximate factors. List products use their usual order. -/
theorem cleanAncilla_product_error_sum {α : Type*} (xs : List α)
    (C : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) (U : α → Matrix I I ℂ)
    (η : α → ℝ)
    (hC : ∀ x ∈ xs, C x ∈ Matrix.unitaryGroup (I ⊕ I) ℂ)
    (hU : ∀ x ∈ xs, U x ∈ Matrix.unitaryGroup I ℂ)
    (herr : ∀ x ∈ xs,
      ‖C x * (cleanAncillaInput (I := I)) - (cleanAncillaInput (I := I)) * U x‖ ≤ η x) :
    ‖(xs.map C).prod * (cleanAncillaInput (I := I)) - (cleanAncillaInput (I := I)) * (xs.map U).prod‖ ≤
      (xs.map η).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hCt := fun y hy => hC y (List.mem_cons_of_mem x hy)
    have hUt := fun y hy => hU y (List.mem_cons_of_mem x hy)
    have het := fun y hy => herr y (List.mem_cons_of_mem x hy)
    have hi := ih hCt hUt het
    have hCp : ‖C x‖ ≤ 1 := l2_norm_unitary_le_one (hC x (by simp))
    have hUp : ‖(xs.map U).prod‖ ≤ 1 := by
      apply l2_norm_unitary_le_one
      apply Submonoid.list_prod_mem
      intro V hV
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hV
      exact hUt y hy
    have heq : C x * (xs.map C).prod * (cleanAncillaInput (I := I)) -
        (cleanAncillaInput (I := I)) * (U x * (xs.map U).prod) =
        C x * ((xs.map C).prod * (cleanAncillaInput (I := I)) -
          (cleanAncillaInput (I := I)) * (xs.map U).prod) +
        (C x * (cleanAncillaInput (I := I)) - (cleanAncillaInput (I := I)) * U x) * (xs.map U).prod := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [heq]
    calc
      _ ≤ ‖C x * ((xs.map C).prod * (cleanAncillaInput (I := I)) -
            (cleanAncillaInput (I := I)) * (xs.map U).prod)‖ +
          ‖(C x * (cleanAncillaInput (I := I)) - (cleanAncillaInput (I := I)) * U x) * (xs.map U).prod‖ :=
        norm_add_le _ _
      _ ≤ ‖(xs.map C).prod * (cleanAncillaInput (I := I)) -
            (cleanAncillaInput (I := I)) * (xs.map U).prod‖ +
          ‖C x * (cleanAncillaInput (I := I)) - (cleanAncillaInput (I := I)) * U x‖ := by
        apply add_le_add
        · exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) hCp)
        · exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) hUp)
      _ ≤ _ := by
        simpa only [add_comm] using! add_le_add hi (herr x (by simp))

theorem cleanAncilla_product_error {α : Type*} (xs : List α)
    (C : α → Matrix (I ⊕ I) (I ⊕ I) ℂ) (U : α → Matrix I I ℂ)
    (η : ℝ)
    (hC : ∀ x ∈ xs, C x ∈ Matrix.unitaryGroup (I ⊕ I) ℂ)
    (hU : ∀ x ∈ xs, U x ∈ Matrix.unitaryGroup I ℂ)
    (herr : ∀ x ∈ xs,
      ‖C x * (cleanAncillaInput (I := I)) - (cleanAncillaInput (I := I)) * U x‖ ≤ η) :
    ‖(xs.map C).prod * (cleanAncillaInput (I := I)) - (cleanAncillaInput (I := I)) * (xs.map U).prod‖ ≤
      (xs.length : ℝ) * η := by
  simpa using! cleanAncilla_product_error_sum xs C U (fun _ => η) hC hU herr

#print axioms cleanAncillaInput
#print axioms cleanAncillaLift
#print axioms cleanAncillaLift_unitary
#print axioms cleanAncillaLift_det
#print axioms cleanAncillaLift_input
#print axioms cleanAncillaInput_isometry
#print axioms cleanAncilla_product_error_sum
#print axioms cleanAncilla_product_error
end TrotterLongRangeResearch
