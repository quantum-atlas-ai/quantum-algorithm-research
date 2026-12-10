import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedPhysical
import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedNorm
import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedObstruction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.Execution.WorkspaceCP

/-! Physical completion, ordered products, interference and arbitrary compression consumers. -/
namespace Tests.MultivarNormMixed
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

-- These checks fix the order independently of the witness-amplitude helper.
example : quadraticMixedTuple false false * quadraticMixedTuple false true =
    !![(0 : ℂ), 6/25; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quadraticMixedTuple, Matrix.mul_apply, Fin.sum_univ_succ]

example : quadraticMixedTuple false true * quadraticMixedTuple false false =
    !![(0 : ℂ), 9/25; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quadraticMixedTuple, Matrix.mul_apply, Fin.sum_univ_succ]

example (neg : Bool) : quadraticMixedTuple neg false * quadraticMixedTuple neg true ≠
    quadraticMixedTuple neg true * quadraticMixedTuple neg false := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  cases neg <;>
    norm_num [quadraticMixedTuple, Matrix.mul_apply, Fin.sum_univ_succ] at he

-- Anticommutator: both ordered terms contribute, exceeding max(1/2,1/2).
example : ‖quadraticMixedTuple false false * quadraticMixedTuple false true +
    quadraticMixedTuple false true * quadraticMixedTuple false false‖ = 3/5 := by
  have h := quadratic_mixed_norm false 1 1
  norm_num [quadraticMixedAmplitude] at h
  exact h

-- Commutator: the second diagonal sign is changed in the physical input.
example : ‖quadraticMixedTuple true false * quadraticMixedTuple true true -
    quadraticMixedTuple true true * quadraticMixedTuple true false‖ = 3/5 := by
  have h := quadratic_mixed_norm true 1 (-1)
  norm_num [quadraticMixedAmplitude, sub_eq_add_neg] at h ⊢
  exact h

-- The input is physically legal on the unchanged original register.
example (neg : Bool) : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    (quadraticFrame.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
      quadraticFrame.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        packingJointBlock quadraticF (quadraticMixedTuple neg) :=
  (quadratic_mixed_physical neg).2

-- Independent complex coefficients are allowed; equal imaginary phases reinforce.
example : ‖Complex.I • (quadraticMixedTuple false false * quadraticMixedTuple false true) +
    Complex.I • (quadraticMixedTuple false true * quadraticMixedTuple false false)‖ = 3/5 := by
  rw [quadratic_mixed_norm]
  have he : quadraticMixedAmplitude false Complex.I Complex.I = (3/5 : ℂ)*Complex.I := by
    simp [quadraticMixedAmplitude]
    ring
  rw [he, norm_mul]
  norm_num

-- Exact interference cancellation and the zero target are not excluded.
example : ‖(1 : ℂ) • (quadraticMixedTuple false false * quadraticMixedTuple false true) +
    (-2/3 : ℂ) • (quadraticMixedTuple false true * quadraticMixedTuple false false)‖ = 0 := by
  rw [quadratic_mixed_norm]
  norm_num [quadraticMixedAmplitude]

example (neg : Bool) : ‖(0 : ℂ) • (quadraticMixedTuple neg false * quadraticMixedTuple neg true) +
    (0 : ℂ) • (quadraticMixedTuple neg true * quadraticMixedTuple neg false)‖ = 0 := by simp

-- A real consumer quantifies over every auxiliary dimension and both isometric frames.
example (H : Type) [Fintype H] [DecidableEq H] (a : ℝ) (ha : 0 < a)
    (W : Matrix H H ℂ) (L R : Matrix H (Fin 2) ℂ)
    (he : ProjectedUnitaryEncoding ((a : ℂ)⁻¹ •
      (quadraticMixedTuple false false * quadraticMixedTuple false true +
       quadraticMixedTuple false true * quadraticMixedTuple false false)) W L R) : 3/5 ≤ a := by
  have hh := quadratic_mixed_normalization_floor false H 1 1 a ha W L R (by simpa using he)
  norm_num [quadraticMixedAmplitude] at hh
  exact hh

-- The full finite-dimensional domain cannot satisfy the proposed half bound.
example (neg : Bool) : ¬ (∀ (S : Type) [Fintype S] [DecidableEq S]
    (A : Bool → Matrix S S ℂ), ‖packingJointBlock quadraticF A‖ ≤ 1 →
    ‖A false * A true + (if neg then (-1 : ℂ) else 1) • (A true * A false)‖ ≤ 1/2) :=
  quadratic_mixed_half_bound_false neg

end Tests.MultivarNormMixed
