module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradeData
public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticCertificate
public import QuantumAlgorithmResearch.MultivarNorm.TailGrades
/-! # The complete binomial response has two explicit orthogonal grades -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem tail_zero (t : ℝ) (u : ℂ) :
    responseTail (reenteredQuadraticH t u) 0 =
      Submodule.span ℂ {reenteredQuadraticH t u []} ⊔
      Submodule.span ℂ {reenteredQuadraticH t u [true]} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨w,_,rfl⟩
    cases w with
    | nil => exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    | cons j w =>
      cases w with
      | nil =>
        cases j
        · simp [reenteredQuadraticH]
        · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      | cons k w => cases j <;> simp [reenteredQuadraticH]
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro x (rfl : x = _)
      exact Submodule.subset_span ⟨[], by simp, rfl⟩
    · apply Submodule.span_le.mpr
      rintro x (rfl : x = _)
      exact Submodule.subset_span ⟨[true], by simp, rfl⟩

private theorem tail_one (t : ℝ) (u : ℂ) :
    responseTail (reenteredQuadraticH t u) 1 =
      Submodule.span ℂ {reenteredQuadraticH t u [true]} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨w,hw,rfl⟩
    cases w with
    | nil => simp at hw
    | cons j w =>
      cases w with
      | nil => cases j <;> simp [reenteredQuadraticH, Submodule.mem_span_singleton_self]
      | cons k w => cases j <;> simp [reenteredQuadraticH]
  · apply Submodule.span_le.mpr
    rintro x (rfl : x = _)
    exact Submodule.subset_span ⟨[true], by simp, rfl⟩

private theorem grade_zero (t : ℝ) (u : ℂ) :
    responseGrade (reenteredQuadraticH t u) 0 =
      Submodule.span ℂ {reenteredQuadraticH t u []} := by
  have ho : Submodule.span ℂ {reenteredQuadraticH t u []} ≤
      (Submodule.span ℂ {reenteredQuadraticH t u [true]})ᗮ := by
    apply Submodule.span_le.mpr
    rintro x (rfl : x = _)
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp [reenteredQuadraticH, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_succ]
  rw [responseGrade, tail_zero, tail_one, sup_inf_assoc_of_le _ ho,
    Submodule.inf_orthogonal_eq_bot, sup_bot_eq]

private theorem grade_one (t : ℝ) (u : ℂ) :
    responseGrade (reenteredQuadraticH t u) 1 =
      Submodule.span ℂ {reenteredQuadraticH t u [true]} := by
  have hz := response_tail_zero (reenteredQuadraticH t u) 2 (reentered_truncation t u)
  simp [responseGrade, tail_one, hz]

/-- G74: both chosen grades have an explicit generator, including all degenerate cases. -/
theorem binomial_grade_spaces (t : ℝ) (u : ℂ) (s : Fin 2) :
    responseGrade (reenteredQuadraticH t u) s =
      Submodule.span ℂ {binomialGradeVector t u s} := by
  fin_cases s
  · simpa [binomialGradeVector] using grade_zero t u
  · simpa [binomialGradeVector] using grade_one t u

end QuantumAlgorithmResearch.MultivarNorm
