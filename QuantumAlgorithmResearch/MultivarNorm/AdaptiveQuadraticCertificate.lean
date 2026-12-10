module

public import QuantumAlgorithmResearch.MultivarNorm.AdaptiveQuadraticNorm
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticFamilyCertificate
/-! # Complete generated responses for the variable-amplitude certificate -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- All words, not just the support of the output polynomial, satisfy the recurrence. -/
theorem adaptive_quadratic_recurrence (t u v : ℚ) (j : Bool) (w : List Bool) :
    (packingTransition (adaptiveQuadraticA u v) quadraticF j).toEuclideanLin
      (adaptiveQuadraticH t u v w) = adaptiveQuadraticH t u v (j :: w) := by
  cases w with
  | nil =>
    ext i
    fin_cases i <;> cases j <;>
      norm_num [packingTransition, adaptiveQuadraticA, adaptiveQuadraticARat, quadraticF,
        adaptiveQuadraticH, adaptiveQuadraticHRat, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  | cons k w =>
    cases w with
    | nil =>
      ext i
      fin_cases i <;> cases j <;> cases k <;>
        norm_num [packingTransition, adaptiveQuadraticA, adaptiveQuadraticARat, quadraticF,
          adaptiveQuadraticH, adaptiveQuadraticHRat, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]
    | cons l w =>
      cases j <;> cases k <;> simp [adaptiveQuadraticH, adaptiveQuadraticHRat,
        Matrix.toLpLin_apply] <;> exact Matrix.mulVec_zero _

/-- The entire response family terminates at degree two. -/
theorem adaptive_quadratic_truncation (t u v : ℚ) (w : List Bool) (hw : 2 ≤ w.length) :
    adaptiveQuadraticH t u v w = 0 := by
  cases w with
  | nil => simp at hw
  | cons j w =>
    cases w with
    | nil => simp at hw
    | cons k w => cases j <;> simp [adaptiveQuadraticH, adaptiveQuadraticHRat] <;> rfl

/-- Generated injection and collection yield the declared ordered coefficients. -/
theorem adaptive_quadratic_coefficients (t d u v : ℚ) (j : Bool) (w : List Bool) :
    quadraticFamilyPoly d (t^2*v) (2*t^2*u) (j :: w) =
      ∑ x, packingCollection (adaptiveQuadraticC t) quadraticF j x *
        adaptiveQuadraticH t u v w x := by
  cases w with
  | nil => cases j <;> norm_num [quadraticFamilyPoly, packingCollection,
      adaptiveQuadraticC, adaptiveQuadraticCRat, quadraticF,
      adaptiveQuadraticH, adaptiveQuadraticHRat, Fin.sum_univ_succ]
  | cons k w =>
    cases w with
    | nil => cases j <;> cases k <;>
        norm_num [quadraticFamilyPoly, packingCollection, adaptiveQuadraticC,
          adaptiveQuadraticCRat, quadraticF, adaptiveQuadraticH, adaptiveQuadraticHRat,
          Fin.sum_univ_succ, Finsupp.single_apply, List.cons_ne_nil] <;> ring
    | cons l w => cases j <;> cases k <;>
        simp [quadraticFamilyPoly, adaptiveQuadraticH, adaptiveQuadraticHRat]

end QuantumAlgorithmResearch.MultivarNorm
