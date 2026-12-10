module

public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticNorm
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticCertificate
public import Mathlib.Tactic.Ring

@[expose] public section

open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra

/-! # Complete responses using the original weighted corner -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The recurrence includes all words, not only the polynomial support. -/
theorem reentered_recurrence (t : ℝ) (u : ℂ) (j : Bool) (w : List Bool) :
    (packingTransition (reenteredQuadraticA u) quadraticF j).toEuclideanLin
      (reenteredQuadraticH t u w) = reenteredQuadraticH t u (j :: w) := by
  cases w with
  | nil =>
    ext i
    fin_cases i <;> cases j <;>
      norm_num [packingTransition, reenteredQuadraticA, quadraticF,
        reenteredQuadraticH, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]; ring
  | cons k w =>
    cases w with
    | nil =>
      ext i
      fin_cases i <;> cases j <;> cases k <;>
        norm_num [packingTransition, reenteredQuadraticA, quadraticF,
          reenteredQuadraticH, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]
    | cons l w => cases j <;> cases k <;> simp [reenteredQuadraticH]

/-- The generated response vanishes at every length at least two. -/
theorem reentered_truncation (t : ℝ) (u : ℂ) (w : List Bool) (hw : 2 ≤ w.length) :
    reenteredQuadraticH t u w = 0 := by
  cases w with
  | nil => simp at hw
  | cons j w =>
    cases w with
    | nil => simp at hw
    | cons k w => cases j <;> rfl

/-- The weighted y-then-x path produces 2t²u, without commuting its letters. -/
theorem reentered_coefficients (t : ℝ) (d u : ℂ) (j : Bool) (w : List Bool) :
    reenteredQuadraticPoly d (2*(t : ℂ)^2*u) (j :: w) =
      ∑ x, packingCollection (reenteredQuadraticC t) quadraticF j x *
        reenteredQuadraticH t u w x := by
  cases w with
  | nil => cases j <;> simp [reenteredQuadraticPoly, packingCollection,
      reenteredQuadraticC, quadraticF, reenteredQuadraticH, Fin.sum_univ_succ]
  | cons k w =>
    cases w with
    | nil => cases j <;> cases k <;>
        norm_num [reenteredQuadraticPoly, packingCollection, reenteredQuadraticC,
          quadraticF, reenteredQuadraticH, Fin.sum_univ_succ,
          Finsupp.single_apply, List.cons_ne_nil]; ring
    | cons l w => cases j <;> cases k <;> simp [reenteredQuadraticPoly, reenteredQuadraticH]

/-- Evaluation is the actual noncommutative binomial. -/
theorem reentered_evaluation {S : Type} [Fintype S] [DecidableEq S]
    (d z : ℂ) (A : Bool → Matrix S S ℂ) :
    ncPolyEval A (reenteredQuadraticPoly d z) = reenteredQuadraticTarget d z A := by
  simp [ncPolyEval, reenteredQuadraticPoly, ncWordEval, reenteredQuadraticTarget]

end QuantumAlgorithmResearch.MultivarNorm
