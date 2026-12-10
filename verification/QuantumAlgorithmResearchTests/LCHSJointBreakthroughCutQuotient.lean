module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainderCutQuotient
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Tactic.Ring
import Qatlib.Foundations.OperatorErrors.OperatorError

public section

set_option autoImplicit false

open Set
open scoped Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- A matrix exponential viewed as a unit with its opposite-time exponential as inverse. -/
noncomputable def matrixExponentialUnit {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) : (Matrix I I ℂ)ˣ where
  val := NormedSpace.exp X
  inv := NormedSpace.exp (-X)
  val_inv := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]

/-- The transported derivative budget for the cut correction controls the
physical output-relative error of the stitched dissipative propagator. Both
propagators and both normal-form reference factors are actual exponentials. -/
theorem actual_cut_stitched_dissipative_relative_le {I : Type*} [Fintype I] [DecidableEq I]
    (L V Lcut Vcut : Matrix I I ℂ) (T : ℝ)
    (P Pcut S Scut Ω Ωcut : ℝ → Matrix I I ℂ)
    (LU LV : ℝ → Matrix I I ℂ) {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) :
    let K := fun t => matrixExponentialUnit ((-T) • (L + t • (Complex.I • V)))
    let Kcut := fun t => matrixExponentialUnit ((-T) • (Lcut + t • (Complex.I • Vcut)))
    let M := fun t => matrixExponentialUnit (Ω t) * matrixExponentialUnit (-((2 : ℝ)⁻¹ • P t)) *
      matrixExponentialUnit (-(S t))
    let Mcut := fun t => matrixExponentialUnit (Ωcut t) *
      matrixExponentialUnit (-((2 : ℝ)⁻¹ • Pcut t)) * matrixExponentialUnit (-(Scut t))
    let U := fun t => Kcut t * (Mcut t)⁻¹
    let W := fun t => K t * (M t)⁻¹
    U 0 = W 0 →
    (∀ s, HasDerivAt (fun t => (U t : Matrix I I ℂ)) ((U s : Matrix I I ℂ) * LU s) s) →
    (∀ s, HasDerivAt (fun t => (W t : Matrix I I ℂ)) ((W s : Matrix I I ℂ) * LV s) s) →
    (∀ s ∈ Ico 0 a, ‖(U s : Matrix I I ℂ) * (LU s - LV s) *
      (↑((U s)⁻¹) : Matrix I I ℂ)‖ ≤ κ) →
    ‖(((U a * M a : (Matrix I I ℂ)ˣ) : Matrix I I ℂ) - (K a : Matrix I I ℂ)) *
      (↑((K a)⁻¹) : Matrix I I ℂ)‖ ≤ Real.exp (κ * a) - 1 := by
  intro K Kcut M Mcut U W h0 hU hW hJ
  have h := QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder.norm_cut_quotient_sub_one_le
    Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le
    U W LU LV ha hκ h0 hU hW hJ
  have hi : (W a)⁻¹ = M a * (K a)⁻¹ := by simp [W, mul_inv_rev]
  rw [hi] at h
  simpa only [Units.val_mul, mul_assoc, sub_mul, Units.mul_inv] using h

/-- A quadratic generator defect transported by the exact correction yields a
cubic right-relative error for the actual dissipative exponential. The
approximation is applied to the quadratic heat reference with its two rotations. -/
theorem actual_quadratic_reference_correction_le {I : Type*} [Fintype I] [DecidableEq I]
    (L V S Q₂ Ω₁ Ω₂ : Matrix I I ℂ) (T : ℝ)
    (U : ℝ → (Matrix I I ℂ)ˣ) (LU LV : ℝ → Matrix I I ℂ)
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) :
    let K := fun t => matrixExponentialUnit ((-T) • (L + t • (Complex.I • V)))
    let P := fun (t : ℝ) => (2 * T) • L + t ^ 2 • Q₂
    let M := fun t => matrixExponentialUnit (t • Ω₁ + t ^ 2 • Ω₂) *
      matrixExponentialUnit (-((2 : ℝ)⁻¹ • P t)) *
      matrixExponentialUnit (-(Complex.I • (t • S)))
    let W := fun t => K t * (M t)⁻¹
    U 0 = W 0 →
    (∀ s, HasDerivAt (fun t => (U t : Matrix I I ℂ)) ((U s : Matrix I I ℂ) * LU s) s) →
    (∀ s, HasDerivAt (fun t => (W t : Matrix I I ℂ)) ((W s : Matrix I I ℂ) * LV s) s) →
    (∀ s ∈ Ico 0 a, ‖(W s : Matrix I I ℂ) * (LU s - LV s) *
      (↑((W s)⁻¹) : Matrix I I ℂ)‖ ≤ β * s ^ 2) →
    ‖(((U a * M a : (Matrix I I ℂ)ˣ) : Matrix I I ℂ) - (K a : Matrix I I ℂ)) *
      (↑((K a)⁻¹) : Matrix I I ℂ)‖ ≤ Real.exp (β * a ^ 3) - 1 := by
  intro K P M W h0 hU hW hJ
  have h := QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder.norm_quotient_sub_one_le_of_exact_transport
    Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le
    U W LU LV ha (mul_nonneg hβ (sq_nonneg a)) h0 hU hW
    (fun s hs => (hJ s hs).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2.le 2) hβ))
  have hi : (W a)⁻¹ = M a * (K a)⁻¹ := by simp [W, mul_inv_rev]
  rw [hi, show β * a ^ 2 * a = β * a ^ 3 by ring] at h
  simpa only [Units.val_mul, mul_assoc, sub_mul, Units.mul_inv] using h

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
