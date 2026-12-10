module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!

# Measured loss resonances and relative tensor amplification
-/

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Concepts.ReferenceError.RefTraceError

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFResonantRelative

/-- The loss phase with integer spectral labels is unchanged by a full
turn of its common angle, as an equality of actual diagonal matrices. -/
theorem integer_loss_diagonal_full_turn {I : Type*} [DecidableEq I]
    (loss : I → ℕ) (θ : ℝ) :
    Matrix.diagonal (fun i => Complex.exp (((-(θ + 2 * Real.pi) * (loss i : ℝ) : ℝ) : ℂ)
      * Complex.I)) =
      Matrix.diagonal (fun i => Complex.exp (((-θ * (loss i : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  apply congrArg Matrix.diagonal
  funext i
  have hsplit :
      ((-(θ + 2 * Real.pi) * (loss i : ℝ) : ℝ) : ℂ) * Complex.I =
        ((-θ * (loss i : ℝ) : ℝ) : ℂ) * Complex.I -
          (loss i : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]

/-- Mixing a tensorized shifted propagator into an invertible baseline
gives a right-relative error with the product of the local norm gains.
The coefficient multiplies the gain after taking the tensor product. -/
theorem right_relative_kronecker_mixture_lower
    {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (K₁ A₁ R₁ : Matrix I I ℂ) (K₂ A₂ R₂ : Matrix J J ℂ) (δ g₁ g₂ : ℝ)
    (hδ : 0 ≤ δ) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hK₁ : K₁ * R₁ = 1) (hK₂ : K₂ * R₂ = 1)
    (hA₁ : g₁ ≤ ‖A₁ * R₁‖) (hA₂ : g₂ ≤ ‖A₂ * R₂‖) :
    δ * (g₁ * g₂ - 1) ≤
      ‖(((1 - δ) • (K₁ ⊗ₖ K₂) + δ • (A₁ ⊗ₖ A₂)) - K₁ ⊗ₖ K₂) *
        (R₁ ⊗ₖ R₂)‖ := by
  let K := K₁ ⊗ₖ K₂
  let A := A₁ ⊗ₖ A₂
  let R := R₁ ⊗ₖ R₂
  let B := (A₁ * R₁) ⊗ₖ (A₂ * R₂)
  change δ * (g₁ * g₂ - 1) ≤ ‖(((1 - δ) • K + δ • A) - K) * R‖
  have hAR : A * R = B := by
    dsimp [A, R, B]
    rw [← Matrix.mul_kronecker_mul]
  have hKR : K * R = 1 := by
    dsimp [K, R]
    rw [← Matrix.mul_kronecker_mul, hK₁, hK₂, Matrix.one_kronecker_one]
  have hm : (1 - δ) • K + δ • A - K = δ • (A - K) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hm, smul_mul_assoc, sub_mul, hAR, hKR, norm_smul, Real.norm_of_nonneg hδ]
  have hreverse : ‖B‖ - 1 ≤ ‖B - 1‖ := by
    have h := norm_add_le (B - 1) (1 : Matrix (I × J) (I × J) ℂ)
    rw [sub_add_cancel, l2_norm_one_eq] at h
    linarith only [h]
  have hprod : g₁ * g₂ ≤ ‖B‖ := by
    dsimp [B]
    rw [l2_norm_kronecker]
    exact mul_le_mul hA₁ hA₂ hg₂ (hg₁.trans hA₁)
  exact mul_le_mul_of_nonneg_left ((sub_le_sub_right hprod 1).trans hreverse) hδ

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFResonantRelative
