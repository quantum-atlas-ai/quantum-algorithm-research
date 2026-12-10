module

public import QuantumAlgorithmResearch.MultivarNorm.TailGradeFrameData
public import QuantumAlgorithmResearch.MultivarNorm.TailGrades
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Actual numerical frames for response grades

The frames are constructed from the known coefficient tail spaces. Their
columns span every grade, their total rank is exactly the response-span rank,
and the ordered letter zeros survive arbitrary matrix-valued signal inputs.
-/

namespace QuantumAlgorithmResearch.MultivarNorm
set_option backward.isDefEq.respectTransparency false
open Matrix

variable {X J : Type} [Fintype X]

private theorem gradeFrame_basis_apply (H : List J → EuclideanSpace ℂ X) (s : ℕ)
    (i : Fin (responseGradeRank H s)) :
    (responseGradeFrame H s).toEuclideanLin
      ((EuclideanSpace.basisFun (Fin (responseGradeRank H s)) ℂ) i) =
      ((stdOrthonormalBasis ℂ (responseGrade H s)) i).val := by
  rw [EuclideanSpace.basisFun_apply]
  apply WithLp.ofLp_injective
  change responseGradeFrame H s *ᵥ Pi.single i (1 : ℂ) =
    fun x => ((stdOrthonormalBasis ℂ (responseGrade H s)) i).val x
  rw [Matrix.mulVec_single_one]
  rfl

private theorem gradeFrame_linear_eq (H : List J → EuclideanSpace ℂ X) (s : ℕ) :
    (responseGradeFrame H s).toEuclideanLin =
      (responseGrade H s).subtype.comp
        (stdOrthonormalBasis ℂ (responseGrade H s)).repr.symm.toLinearEquiv.toLinearMap := by
  apply (EuclideanSpace.basisFun (Fin (responseGradeRank H s)) ℂ).toBasis.ext
  intro i
  change (responseGradeFrame H s).toEuclideanLin
    ((EuclideanSpace.basisFun (Fin (responseGradeRank H s)) ℂ) i) =
    ((responseGrade H s).subtype.comp
      (stdOrthonormalBasis ℂ (responseGrade H s)).repr.symm.toLinearEquiv.toLinearMap)
        ((EuclideanSpace.basisFun (Fin (responseGradeRank H s)) ℂ) i)
  rw [gradeFrame_basis_apply]
  change ((stdOrthonormalBasis ℂ (responseGrade H s)) i).val =
    ((stdOrthonormalBasis ℂ (responseGrade H s)).repr.symm
      ((EuclideanSpace.basisFun (Fin (responseGradeRank H s)) ℂ) i)).val
  rw [EuclideanSpace.basisFun_apply]
  change ((stdOrthonormalBasis ℂ (responseGrade H s)) i).val =
    ((stdOrthonormalBasis ℂ (responseGrade H s)).repr.symm
      (WithLp.toLp 2 (Pi.single i (1 : ℂ)))).val
  exact congrArg (fun v : responseGrade H s => v.val)
    ((stdOrthonormalBasis ℂ (responseGrade H s)).repr_symm_single i).symm

/-- The known grade frame has orthonormal columns, including rank zero. -/
theorem response_grade_frame_isometry (H : List J → EuclideanSpace ℂ X) (s : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (responseGradeFrame H s) := by
  let b := stdOrthonormalBasis ℂ (responseGrade H s)
  have hb : Orthonormal ℂ (fun i => (b i).val) :=
    b.orthonormal.comp_linearIsometry (responseGrade H s).subtypeₗᵢ
  change (responseGradeFrame H s)ᴴ * responseGradeFrame H s = 1
  ext i k
  have h := orthonormal_iff_ite.mp hb i k
  simpa [responseGradeFrame, b, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h

/-- Every vector of the grade is represented by actual frame coordinates. -/
theorem response_grade_frame_range (H : List J → EuclideanSpace ℂ X) (s : ℕ) :
    (responseGradeFrame H s).toEuclideanLin.range = responseGrade H s := by
  let b := stdOrthonormalBasis ℂ (responseGrade H s)
  rw [gradeFrame_linear_eq]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact (b.repr.symm u).property
  · intro hx
    refine ⟨b.repr ⟨x, hx⟩, ?_⟩
    change (b.repr.symm (b.repr ⟨x, hx⟩)).val = x
    simp

/-- Distinct grade frames are mutually orthogonal as rectangular matrices. -/
theorem response_grade_frames_cross_zero (H : List J → EuclideanSpace ℂ X)
    (s t : ℕ) (hst : s ≠ t) :
    (responseGradeFrame H s)ᴴ * responseGradeFrame H t =
      (0 : Matrix (Fin (responseGradeRank H s)) (Fin (responseGradeRank H t)) ℂ) := by
  ext i k
  have h := response_grades_inner_zero H s t hst
    ((stdOrthonormalBasis ℂ (responseGrade H s)) i).val
    ((stdOrthonormalBasis ℂ (responseGrade H t)) k).val
    ((stdOrthonormalBasis ℂ (responseGrade H s)) i).property
    ((stdOrthonormalBasis ℂ (responseGrade H t)) k).property
  simpa [responseGradeFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h

/-- Successive tail ranks split into the next tail rank and the grade rank. -/
theorem response_grade_rank_split (H : List J → EuclideanSpace ℂ X) (s : ℕ) :
    responseGradeRank H s + Module.finrank ℂ (responseTail H (s + 1)) =
      Module.finrank ℂ (responseTail H s) := by
  have hle : responseTail H (s + 1) ≤ responseTail H s :=
    response_tail_antitone H (Nat.le_succ s)
  have h := Submodule.finrank_add_inf_finrank_orthogonal hle
  rw [inf_comm] at h
  calc
    responseGradeRank H s + Module.finrank ℂ (responseTail H (s + 1)) =
        Module.finrank ℂ (responseTail H (s + 1)) + responseGradeRank H s := Nat.add_comm _ _
    _ = Module.finrank ℂ (responseTail H s) := by
      simpa only [responseGradeRank, responseGrade] using h

private theorem gradeRank_prefix (H : List J → EuclideanSpace ℂ X) (n : ℕ) :
    (∑ s ∈ Finset.range n, responseGradeRank H s) + Module.finrank ℂ (responseTail H n) =
      Module.finrank ℂ (responseTail H 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_assoc, response_grade_rank_split]
      exact ih

/-- The total frame width is exactly the response-span dimension. -/
theorem response_grade_total_rank (H : List J → EuclideanSpace ℂ X) (D : ℕ)
    (htruncate : ∀ w, D ≤ w.length → H w = 0) :
    (∑ s : Fin D, responseGradeRank H (s : ℕ)) = Module.finrank ℂ (responseTail H 0) := by
  have h := gradeRank_prefix H D
  rw [response_tail_zero H D htruncate, finrank_bot, Nat.add_zero] at h
  rw [Fin.sum_univ_eq_sum_range]
  exact h

/-- Numerical grade channels occupy at most the original state dimension. -/
theorem response_grade_total_rank_le (H : List J → EuclideanSpace ℂ X) (D : ℕ)
    (htruncate : ∀ w, D ≤ w.length → H w = 0) :
    (∑ s : Fin D, responseGradeRank H (s : ℕ)) ≤ Fintype.card X := by
  rw [response_grade_total_rank H D htruncate]
  simpa only [finrank_euclideanSpace] using (responseTail H 0).finrank_le

/-- All actual grade ranges cover the complete numerical response span. -/
theorem response_grade_frames_cover (H : List J → EuclideanSpace ℂ X) (D : ℕ)
    (htruncate : ∀ w, D ≤ w.length → H w = 0) :
    (⨆ s : Fin D, (responseGradeFrame H (s : ℕ)).toEuclideanLin.range) = responseTail H 0 := by
  simp_rw [response_grade_frame_range]
  exact (response_tail_grade_cover H D htruncate).symm

section Letters
variable [DecidableEq X]

/-- The complete response recurrence implies the ordered matrix letter zeros. -/
theorem response_grade_frame_letter_zero (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X)
    (hrec : ∀ j w, (T j).toEuclideanLin (H w) = H (j :: w))
    (j : J) (s t : ℕ) (hst : s ≤ t) :
    (responseGradeFrame H s)ᴴ * T j * responseGradeFrame H t =
      (0 : Matrix (Fin (responseGradeRank H s)) (Fin (responseGradeRank H t)) ℂ) := by
  rw [Matrix.mul_assoc]
  ext i k
  have h := response_grade_letter_zero (fun j => (T j).toEuclideanLin) H hrec j s t hst
    ((stdOrthonormalBasis ℂ (responseGrade H s)) i).val
    ((stdOrthonormalBasis ℂ (responseGrade H t)) k).val
    ((stdOrthonormalBasis ℂ (responseGrade H s)) i).property
    ((stdOrthonormalBasis ℂ (responseGrade H t)) k).property
  simpa [responseGradeFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
    Matrix.mulVec, mul_comm] using h

variable [Fintype J]

/-- The same known frames give every ordered zero for arbitrary matrix-valued
joint inputs, so the letter proof is not restricted to scalar substitutions. -/
theorem response_grade_joint_zero (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X)
    (hrec : ∀ j w, (T j).toEuclideanLin (H w) = H (j :: w))
    (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (s t : ℕ) (hst : s ≤ t) :
    (Matrix.kronecker (responseGradeFrame H s) (1 : Matrix S S ℂ))ᴴ *
      (∑ j, Matrix.kronecker (T j) (A j)) *
      Matrix.kronecker (responseGradeFrame H t) (1 : Matrix S S ℂ) =
      (0 : Matrix (Fin (responseGradeRank H s) × S) (Fin (responseGradeRank H t) × S) ℂ) := by
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro j _hj
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    response_grade_frame_letter_zero T H hrec j s t hst]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_kronecker]

/-- Constructed orthonormal grade frames have the full response coverage,
exact total rank, and ordered joint-operator zeros required by feedback. -/
theorem response_grade_frames (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X) (D : ℕ)
    (hrec : ∀ j w, (T j).toEuclideanLin (H w) = H (j :: w))
    (htruncate : ∀ w, D ≤ w.length → H w = 0) :
    (∀ s : Fin D, Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (responseGradeFrame H (s : ℕ)) ∧
      (responseGradeFrame H (s : ℕ)).toEuclideanLin.range = responseGrade H (s : ℕ)) ∧
    (∀ (s t : Fin D), s ≠ t →
      (responseGradeFrame H (s : ℕ))ᴴ * responseGradeFrame H (t : ℕ) =
        (0 : Matrix (Fin (responseGradeRank H (s : ℕ)))
          (Fin (responseGradeRank H (t : ℕ))) ℂ)) ∧
    (∀ j (s t : Fin D), s ≤ t →
      (responseGradeFrame H (s : ℕ))ᴴ * T j * responseGradeFrame H (t : ℕ) =
        (0 : Matrix (Fin (responseGradeRank H (s : ℕ)))
          (Fin (responseGradeRank H (t : ℕ))) ℂ)) ∧
    (⨆ s : Fin D, (responseGradeFrame H (s : ℕ)).toEuclideanLin.range) = responseTail H 0 ∧
    (∑ s : Fin D, responseGradeRank H (s : ℕ)) = Module.finrank ℂ (responseTail H 0) ∧
    (∑ s : Fin D, responseGradeRank H (s : ℕ)) ≤ Fintype.card X ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
      (s t : Fin D), s ≤ t →
      (Matrix.kronecker (responseGradeFrame H (s : ℕ)) (1 : Matrix S S ℂ))ᴴ *
        (∑ j, Matrix.kronecker (T j) (A j)) *
        Matrix.kronecker (responseGradeFrame H (t : ℕ)) (1 : Matrix S S ℂ) =
        (0 : Matrix (Fin (responseGradeRank H (s : ℕ)) × S)
          (Fin (responseGradeRank H (t : ℕ)) × S) ℂ)) := by
  refine ⟨?_, ?_, ?_, response_grade_frames_cover H D htruncate,
    response_grade_total_rank H D htruncate, response_grade_total_rank_le H D htruncate, ?_⟩
  · intro s
    exact ⟨response_grade_frame_isometry H s, response_grade_frame_range H s⟩
  · intro s t hst
    have hne : (s : ℕ) ≠ (t : ℕ) := fun h => hst (Fin.ext h)
    exact response_grade_frames_cross_zero H s t hne
  · intro j s t hst
    exact response_grade_frame_letter_zero T H hrec j s t hst
  · intro S _ _ A s t hst
    exact response_grade_joint_zero T H hrec S A s t hst

end Letters
end QuantumAlgorithmResearch.MultivarNorm
