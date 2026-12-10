module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticData
public import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation
public import QuantumAlgorithmResearch.MultivarNorm.OneQueryMacro
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra

/-! # The full finite certificate of the rational quadratic example -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Every response, including all arbitrarily long words, satisfies the recurrence. -/
theorem quadratic_recurrence (j : Bool) (w : List Bool) :
    (packingTransition quadraticA quadraticF j).toEuclideanLin (quadraticH w) =
      quadraticH (j :: w) := by
  cases w with
  | nil =>
    ext i
    fin_cases i <;> cases j <;>
      norm_num [packingTransition, quadraticA, quadraticF, quadraticH, quadraticB,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_succ]
  | cons k w =>
    cases w with
    | nil =>
      ext i
      fin_cases i <;> cases j <;> cases k <;>
        norm_num [packingTransition, quadraticA, quadraticF, quadraticH,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ]
    | cons l w => cases j <;> cases k <;> simp [quadraticH]

/-- Degree two truncation holds for the full response family. -/
theorem quadratic_truncation (w : List Bool) (hw : 2 ≤ w.length) : quadraticH w = 0 := by
  cases w with
  | nil => simp at hw
  | cons j w =>
    cases w with
    | nil => simp at hw
    | cons k w => cases j <;> rfl

/-- These are the actual coefficients, including zero coefficients at all other words. -/
theorem quadratic_coefficients (j : Bool) (w : List Bool) :
    quadraticPoly (j :: w) = ∑ x, packingCollection quadraticC quadraticF j x * quadraticH w x := by
  cases w with
  | nil => cases j <;> norm_num [quadraticPoly, packingCollection, quadraticC,
      quadraticF, quadraticH, quadraticB, Fin.sum_univ_succ]
  | cons k w =>
    cases w with
    | nil => cases j <;> cases k <;> norm_num [quadraticPoly, packingCollection,
        quadraticC, quadraticF, quadraticH, Fin.sum_univ_succ, Finsupp.single_apply] <;> decide
    | cons l w => cases j <;> cases k <;> simp [quadraticPoly, quadraticH]

/-- Matrix word evaluation does not commute the two letters. -/
theorem quadratic_evaluation {S : Type} [Fintype S] [DecidableEq S]
    (A : Bool → Matrix S S ℂ) : ncPolyEval A quadraticPoly = quadraticTarget A := by
  simp [ncPolyEval, quadraticPoly, ncWordEval, quadraticTarget]

/-- A rational Frobenius certificate bounds the genuine L2 operator norm. -/
theorem quadratic_transfer_bound :
    ‖packingTransfer quadraticA (quadraticH []) quadraticC (1/4)‖ ≤ 1 := by
  let V := packingTransfer quadraticA (quadraticH []) quadraticC (1/4)
  have hs : Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius V ^ 2 = 11/16 := by
    norm_num [Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, V, packingTransfer, quadraticA,
      quadraticH, quadraticB, quadraticC, Fintype.sum_sum_type, Fin.sum_univ_succ,
      Complex.normSq_apply, Matrix.cons_val_two, Matrix.fromBlocks]
  have hn := Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg V
  exact (Qatlib.Concepts.SpectralSketch.SpectrumPerturb.spectral_operator_norm_le_frobenius V).trans (by nlinarith)

/-- The original frame is known and isometric before choosing any signal tuple. -/
theorem quadratic_frame_isometry : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry quadraticFrame :=
  one_query_clean_isometry _ (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry])

end QuantumAlgorithmResearch.MultivarNorm
