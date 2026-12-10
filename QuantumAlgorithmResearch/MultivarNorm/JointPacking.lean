module

public import QuantumAlgorithmResearch.MultivarNorm.JointPackingData
public import Mathlib.Tactic.Ring

@[expose] public section

open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra

/-! # Four transfer corners from the raw specified joint block

All four identities are derived from one numerical matrix multiplication.
No macro output or target polynomial equality is an input assumption.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {X Y J S : Type} [Fintype Y] [Fintype J] [Fintype S] [DecidableEq S]

/-- The entire selected matrix before state/external corner extraction. -/
noncomputable def packingSelected (a : Matrix X Y ℂ) (b : EuclideanSpace ℂ X)
    (c : Y → ℂ) (d : ℂ) (F : J → Matrix Y X ℂ) (A : J → Matrix S S ℂ) :
    Matrix ((X ⊕ Unit) × S) ((X ⊕ Unit) × S) ℂ :=
  Matrix.kronecker (packingTransfer a b c d) (1 : Matrix S S ℂ) * packingJointBlock F A

/-- The state/state corner contains the actual ordered joint transition. -/
theorem packing_state_corner (a : Matrix X Y ℂ) (b : EuclideanSpace ℂ X)
    (c : Y → ℂ) (d : ℂ) (F : J → Matrix Y X ℂ) (A : J → Matrix S S ℂ) :
    (packingSelected a b c d F A).submatrix packingStateIndex packingStateIndex =
      ncTransition (packingTransition a F) A := by
  ext ⟨x,s⟩ ⟨z,t⟩
  simp only [packingSelected, Matrix.submatrix_apply, packingStateIndex,
    Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Matrix.kronecker, packingTransfer, packingJointBlock, Matrix.one_apply,
    ncTransition, packingTransition, Matrix.sum_apply]
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  change (∑ y : Y, ∑ u : S, (a x y * (1 : Matrix S S ℂ) s u) *
      (∑ j, F j y z * A j u t)) = ∑ j, (∑ y, a x y * F j y z) * A j s t
  simp only [Finset.mul_sum, Finset.sum_mul]
  have hs : (∑ y : Y, ∑ u : S, ∑ j : J,
      (a x y * (1 : Matrix S S ℂ) s u) * (F j y z * A j u t)) =
      ∑ j : J, ∑ y : Y, ∑ u : S,
        (a x y * (1 : Matrix S S ℂ) s u) * (F j y z * A j u t) := by
    calc
      _ = ∑ y : Y, ∑ j : J, ∑ u : S,
          (a x y * (1 : Matrix S S ℂ) s u) * (F j y z * A j u t) := by
        apply Finset.sum_congr rfl
        intro y _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hs]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y _
  have h : ∑ u : S, (a x y * (1 : Matrix S S ℂ) s u) * (F j y z * A j u t) =
      (a x y * F j y z) * ∑ u : S, (1 : Matrix S S ℂ) s u * A j u t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [h, ← Matrix.mul_apply, Matrix.one_mul]

/-- The state/external corner is the actual response injection. -/
theorem packing_injection_corner (a : Matrix X Y ℂ) (b : EuclideanSpace ℂ X)
    (c : Y → ℂ) (d : ℂ) (F : J → Matrix Y X ℂ) (A : J → Matrix S S ℂ) :
    (packingSelected a b c d F A).submatrix packingStateIndex packingExternalIndex =
      ncResponseTensor b 1 := by
  ext ⟨x,s⟩ t
  simp [packingSelected, Matrix.submatrix_apply, packingStateIndex, packingExternalIndex,
    Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Matrix.kronecker, packingTransfer, packingJointBlock, ncResponseTensor]
  change (∑ u : S, b x * (1 : Matrix S S ℂ) s u * (1 : Matrix S S ℂ) u t) =
    b x * (1 : Matrix S S ℂ) s t
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Matrix.mul_apply, Matrix.one_mul]

/-- The external/state corner retains the complex-linear leading letter. -/
theorem packing_collection_corner (a : Matrix X Y ℂ) (b : EuclideanSpace ℂ X)
    (c : Y → ℂ) (d : ℂ) (F : J → Matrix Y X ℂ) (A : J → Matrix S S ℂ) :
    (packingSelected a b c d F A).submatrix packingExternalIndex packingStateIndex =
      ncCollection (packingCollection c F) A := by
  ext s ⟨x,t⟩
  simp only [packingSelected, Matrix.submatrix_apply, packingStateIndex, packingExternalIndex,
    Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Matrix.kronecker, packingTransfer, packingJointBlock, ncCollection, packingCollection,
    Matrix.sum_apply, ncCollectTensor]
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  change (∑ y : Y, ∑ u : S, (c y * (1 : Matrix S S ℂ) s u) *
      (∑ j, F j y x * A j u t)) = ∑ j, (∑ y, c y * F j y x) * A j s t
  simp only [Finset.mul_sum, Finset.sum_mul]
  have hs : (∑ y : Y, ∑ u : S, ∑ j : J,
      (c y * (1 : Matrix S S ℂ) s u) * (F j y x * A j u t)) =
      ∑ j : J, ∑ y : Y, ∑ u : S,
        (c y * (1 : Matrix S S ℂ) s u) * (F j y x * A j u t) := by
    calc
      _ = ∑ y : Y, ∑ j : J, ∑ u : S,
          (c y * (1 : Matrix S S ℂ) s u) * (F j y x * A j u t) := by
        apply Finset.sum_congr rfl
        intro y _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hs]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y _
  have h : ∑ u : S, (c y * (1 : Matrix S S ℂ) s u) * (F j y x * A j u t) =
      (c y * F j y x) * ∑ u : S, (1 : Matrix S S ℂ) s u * A j u t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [h, ← Matrix.mul_apply, Matrix.one_mul]

/-- The external corner is the constant term, for the whole signal register. -/
theorem packing_constant_corner (a : Matrix X Y ℂ) (b : EuclideanSpace ℂ X)
    (c : Y → ℂ) (d : ℂ) (F : J → Matrix Y X ℂ) (A : J → Matrix S S ℂ) :
    (packingSelected a b c d F A).submatrix packingExternalIndex packingExternalIndex =
      d • (1 : Matrix S S ℂ) := by
  ext s t
  simp [packingSelected, Matrix.submatrix_apply, packingExternalIndex,
    Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Matrix.kronecker, packingTransfer, packingJointBlock]
  change (∑ u : S, d * (1 : Matrix S S ℂ) s u * (1 : Matrix S S ℂ) u t) =
    d * (1 : Matrix S S ℂ) s t
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Matrix.mul_apply, Matrix.one_mul]

/-- G31: the four corners follow simultaneously from the single raw block. -/
theorem packing_four_corners (a : Matrix X Y ℂ) (b : EuclideanSpace ℂ X)
    (c : Y → ℂ) (d : ℂ) (F : J → Matrix Y X ℂ) (A : J → Matrix S S ℂ) :
    let M := Matrix.kronecker (packingTransfer a b c d) (1 : Matrix S S ℂ) *
      packingJointBlock F A
    M.submatrix packingStateIndex packingStateIndex =
        ncTransition (packingTransition a F) A ∧
    M.submatrix packingStateIndex packingExternalIndex = ncResponseTensor b 1 ∧
    M.submatrix packingExternalIndex packingStateIndex = ncCollection (packingCollection c F) A ∧
    M.submatrix packingExternalIndex packingExternalIndex = d • (1 : Matrix S S ℂ) :=
  ⟨packing_state_corner a b c d F A, packing_injection_corner a b c d F A,
    packing_collection_corner a b c d F A, packing_constant_corner a b c d F A⟩

end QuantumAlgorithmResearch.MultivarNorm
