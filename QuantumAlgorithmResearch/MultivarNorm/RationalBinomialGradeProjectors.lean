module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradeSpaces
public import QuantumAlgorithmResearch.MultivarNorm.TailGradeFrames

@[expose] public section

open Qatlib.Concepts.Execution.WorkspaceCP

/-! # The actual grade outer products do not depend on a chosen basis -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
noncomputable local instance : DecidableEq ℂ := Classical.decEq ℂ

private theorem frame_zero {R : Type} [Fintype R] [DecidableEq R]
    (F : Matrix (Fin 3) R ℂ) (hF : F.toEuclideanLin.range = ⊥) : F = 0 := by
  ext i k
  have hm : F.toEuclideanLin (WithLp.toLp 2 (Pi.single k (1 : ℂ))) ∈
      F.toEuclideanLin.range := ⟨_,rfl⟩
  rw [hF, Submodule.mem_bot] at hm
  have h := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v i) hm
  simpa [Matrix.toLpLin_apply, Matrix.mulVec_single_one] using h

private theorem frame_coordinate {R : Type} [Fintype R] [DecidableEq R]
    (F : Matrix (Fin 3) R ℂ) (i : Fin 3) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F)
    (hr : F.toEuclideanLin.range =
      Submodule.span ℂ {WithLp.toLp 2 (Pi.single i (1 : ℂ))}) :
    F*Fᴴ = binomialCoordinateProjector i := by
  have hrow (j : Fin 3) (hj : j ≠ i) (k : R) : F j k = 0 := by
    have hm : F.toEuclideanLin (WithLp.toLp 2 (Pi.single k (1 : ℂ))) ∈
        F.toEuclideanLin.range := ⟨_,rfl⟩
    rw [hr, Submodule.mem_span_singleton] at hm
    obtain ⟨c,hc⟩ := hm
    have hh := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v j) hc
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_single_one, Pi.single_apply, hj] using hh.symm
  have hm : WithLp.toLp 2 (Pi.single i (1 : ℂ)) ∈ F.toEuclideanLin.range := by
    rw [hr]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨v,hv⟩ := hm
  have hv' : F *ᵥ v.ofLp = Pi.single i 1 := congrArg WithLp.ofLp hv
  have hg : Fᴴ*F = 1 := hF
  have hfix : (F*Fᴴ) *ᵥ Pi.single i 1 = Pi.single i 1 := by
    rw [← hv', Matrix.mulVec_mulVec, Matrix.mul_assoc, hg, Matrix.mul_one]
  have hii : (F*Fᴴ) i i = 1 := by
    simpa [Matrix.mulVec_single_one] using congrArg (fun x => x i) hfix
  ext j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simpa [binomialCoordinateProjector] using hii
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hrow k hk,
        binomialCoordinateProjector, Matrix.diagonal, Pi.single_apply, Ne.symm hk]
  · simp [Matrix.mul_apply, hrow j hj, binomialCoordinateProjector,
      Matrix.diagonal, Pi.single_apply, hj]

private theorem scaled_coordinate {R : Type} [Fintype R] [DecidableEq R]
    (F : Matrix (Fin 3) R ℂ) (c : ℂ) (i : Fin 3) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F)
    (hr : F.toEuclideanLin.range =
      Submodule.span ℂ {c • WithLp.toLp 2 (Pi.single i (1 : ℂ))}) :
    F*Fᴴ = (if c = 0 then 0 else binomialCoordinateProjector i) := by
  classical
  by_cases hc : c = 0
  · subst c
    have hr0 : F.toEuclideanLin.range = ⊥ := by simpa using hr
    rw [frame_zero F hr0]
    simp
  · rw [if_neg hc]
    rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)] at hr
    exact frame_coordinate F i hF hr

/-- G75: the actual orthonormal grade frames produce explicit coordinate masks. -/
theorem binomial_grade_projectors (t : ℝ) (u : ℂ) (s : Fin 2) :
    responseGradeFrame (reenteredQuadraticH t u) s *
      (responseGradeFrame (reenteredQuadraticH t u) s)ᴴ = binomialGradeProjector t u s := by
  classical
  have hr := (response_grade_frame_range (reenteredQuadraticH t u) s).trans
    (binomial_grade_spaces t u s)
  have hi := response_grade_frame_isometry (reenteredQuadraticH t u) s
  fin_cases s
  · change (responseGradeFrame (reenteredQuadraticH t u) 0).toEuclideanLin.range =
      Submodule.span ℂ {binomialGradeVector t u 0} at hr
    have hv : binomialGradeVector t u 0 = (t : ℂ) • WithLp.toLp 2 (Pi.single (1 : Fin 3) 1) := by
      ext i
      fin_cases i <;> simp [binomialGradeVector, reenteredQuadraticH]
    rw [hv] at hr
    simpa [binomialGradeProjector] using scaled_coordinate _ (t : ℂ) 1 hi hr
  · change (responseGradeFrame (reenteredQuadraticH t u) 1).toEuclideanLin.range =
      Submodule.span ℂ {binomialGradeVector t u 1} at hr
    have hv : binomialGradeVector t u 1 = (2*(t : ℂ)*u) • WithLp.toLp 2 (Pi.single (0 : Fin 3) 1) := by
      ext i
      fin_cases i <;> simp [binomialGradeVector, reenteredQuadraticH]
    rw [hv] at hr
    simpa [binomialGradeProjector, mul_assoc] using scaled_coordinate _ (2*(t : ℂ)*u) 0 hi hr

end QuantumAlgorithmResearch.MultivarNorm
