module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarData
public import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Qatlib.Concepts.ReferenceError.RefTraceError

/-! # Full operator norm of scalar Julia-coordinate matrices -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable def binomialScalarMatrix (x y r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x : ℂ)+(y : ℂ)*Complex.I,(r : ℂ); (r : ℂ),-(x : ℂ)+(y : ℂ)*Complex.I]

/-- The full Gram is a scalar identity, so the bound controls all directions. -/
theorem binomial_scalar_matrix_gram (x y r : ℝ) :
    (binomialScalarMatrix x y r)ᴴ * binomialScalarMatrix x y r =
      ((x^2+y^2+r^2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [binomialScalarMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-- Exact squared operator norm, rather than an entrywise or Frobenius bound. -/
theorem binomial_scalar_matrix_norm_sq (x y r : ℝ) :
    ‖binomialScalarMatrix x y r‖^2 = x^2+y^2+r^2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (binomialScalarMatrix x y r)
  rw [binomial_scalar_matrix_gram, norm_smul, Qatlib.Concepts.ReferenceError.RefTraceError.l2_norm_one_eq,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  simpa only [pow_two] using h.symm

/-- The algebraic sphere identity certifies exact unitarity. -/
theorem binomial_scalar_matrix_unitary (x y r : ℝ) (h : x^2+y^2+r^2=1) :
    binomialScalarMatrix x y r ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    binomial_scalar_matrix_gram, h]
  simp

/-- Coordinate subtraction is subtraction of the entire matrix. -/
theorem binomial_scalar_matrix_sub (x y r a b s : ℝ) :
    binomialScalarMatrix x y r-binomialScalarMatrix a b s =
      binomialScalarMatrix (x-a) (y-b) (r-s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [binomialScalarMatrix] <;> ring

/-- Interpretation of the finite rational output. -/
theorem binomial_scalar_gate_coordinates (c : ℚ × ℚ) (N : ℕ) :
    binomialScalarGate c N = binomialScalarMatrix (binomialScalarSphere c N).1
      (binomialScalarSphere c N).2.1 (binomialScalarSphere c N).2.2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binomialScalarGate, binomialScalarTable, rationalBinomialComplex, binomialScalarMatrix]

end QuantumAlgorithmResearch.MultivarNorm
