module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticFamilyData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticCertificate
public import Mathlib.Tactic.Ring
public import Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra.NCResponseData

@[expose] public section

open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

/-! # Soundness of the executable quadratic certificate generator -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Generated rational responses satisfy the complete recurrence. -/
theorem quadratic_family_recurrence (xy yx : ℚ) (j : Bool) (w : List Bool) :
    (packingTransition (quadraticFamilyA xy yx) quadraticF j).toEuclideanLin
      (quadraticFamilyH xy yx w) = quadraticFamilyH xy yx (j :: w) := by
  cases w with
  | nil =>
    ext i
    fin_cases i <;> cases j <;>
      norm_num [packingTransition, quadraticFamilyA, quadraticFamilyARat, quadraticF,
        quadraticFamilyH, quadraticFamilyHRat, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  | cons k w =>
    cases w with
    | nil =>
      ext i
      fin_cases i <;> cases j <;> cases k <;>
        norm_num [packingTransition, quadraticFamilyA, quadraticFamilyARat, quadraticF,
          quadraticFamilyH, quadraticFamilyHRat, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]
    | cons l w =>
      cases j <;> cases k <;>
        simp [quadraticFamilyH, quadraticFamilyHRat, Matrix.toLpLin_apply] <;>
          exact Matrix.mulVec_zero _

/-- The complete response vanishes after the declared degree, including signed coefficients. -/
theorem quadratic_family_truncation (xy yx : ℚ) (w : List Bool) (hw : 2 ≤ w.length) :
    quadraticFamilyH xy yx w = 0 := by
  cases w with
  | nil => simp at hw
  | cons j w =>
    cases w with
    | nil => simp at hw
    | cons k w => cases j <;> simp [quadraticFamilyH, quadraticFamilyHRat] <;> rfl

/-- All coefficients, including the zero coefficients, come from generated arrays. -/
theorem quadratic_family_coefficients (d xy yx : ℚ) (j : Bool) (w : List Bool) :
    quadraticFamilyPoly d xy yx (j :: w) =
      ∑ x, packingCollection quadraticC quadraticF j x * quadraticFamilyH xy yx w x := by
  cases w with
  | nil => cases j <;> norm_num [quadraticFamilyPoly, packingCollection, quadraticC,
      quadraticF, quadraticFamilyH, quadraticFamilyHRat, Fin.sum_univ_succ]
  | cons k w =>
    cases w with
    | nil => cases j <;> cases k <;>
        norm_num [quadraticFamilyPoly, packingCollection, quadraticC, quadraticF,
          quadraticFamilyH, quadraticFamilyHRat, Fin.sum_univ_succ,
          Finsupp.single_apply, List.cons_ne_nil] <;> ring
    | cons l w => cases j <;> cases k <;> simp [quadraticFamilyPoly, quadraticFamilyH, quadraticFamilyHRat]

/-- Evaluation retains the two distinct ordered products. -/
theorem quadratic_family_evaluation {S : Type} [Fintype S] [DecidableEq S]
    (d xy yx : ℚ) (A : Bool → Matrix S S ℂ) :
    ncPolyEval A (quadraticFamilyPoly d xy yx) = quadraticFamilyTarget d xy yx A := by
  simp [ncPolyEval, quadraticFamilyPoly, ncWordEval, quadraticFamilyTarget]

/-- The executable rational check proves a bound on the actual complex transfer matrix. -/
theorem quadratic_family_transfer_bound (d xy yx : ℚ)
    (hcheck : quadraticCertificateCheck d xy yx = true) :
    ‖packingTransfer (quadraticFamilyA xy yx) (quadraticFamilyH xy yx []) quadraticC (d : ℂ)‖ ≤ 1 := by
  have hq : 64 * yx ^ 2 + 256 * xy ^ 2 + d ^ 2 + 1/8 ≤ 1 := of_decide_eq_true hcheck
  have hr : 64 * (yx : ℝ) ^ 2 + 256 * (xy : ℝ) ^ 2 + (d : ℝ) ^ 2 + 1/8 ≤ 1 := by
    have ht := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_one] using ht
  let V := packingTransfer (quadraticFamilyA xy yx) (quadraticFamilyH xy yx []) quadraticC (d : ℂ)
  have hs : Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius V ^ 2 =
      64 * (yx : ℝ) ^ 2 + 256 * (xy : ℝ) ^ 2 + (d : ℝ) ^ 2 + 1/8 := by
    norm_num [Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, V, packingTransfer, quadraticFamilyA,
      quadraticFamilyARat, quadraticFamilyH, quadraticFamilyHRat, quadraticC,
      Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.normSq_apply, Matrix.cons_val_two,
      Matrix.fromBlocks]
    ring
  have hn := Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg V
  exact (Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectral_operator_norm_le_frobenius V).trans (by nlinarith)

end QuantumAlgorithmResearch.MultivarNorm
