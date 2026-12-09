module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Trigonometric
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFDressedFrequency

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFDressedFrequency

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- Heat with a complex parameter in a finite diagonal loss basis. -/
noncomputable def dressedDiagonalHeat {I : Type*} [DecidableEq I]
    (d : I → ℝ) (z : ℂ) : Matrix I I ℂ :=
  Matrix.diagonal fun i => Complex.exp (-z * (d i : ℂ))

private theorem dressedDiagonalHeat_mul {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (z w : ℂ) :
    dressedDiagonalHeat d z * dressedDiagonalHeat d w = dressedDiagonalHeat d (z + w) := by
  unfold dressedDiagonalHeat
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem dressedDiagonalHeat_zero {I : Type*} [DecidableEq I]
    (d : I → ℝ) : dressedDiagonalHeat d 0 = 1 := by
  simp [dressedDiagonalHeat]

/-- For the actual complex diagonal heat of a nonnegative loss, a
dressed row on the attenuated contour pays only the norm bounds of
its two heat-conjugated residuals. The common implemented factor is
present on both sides of the relative comparison. -/
theorem actual_dressed_row_attenuated_le {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℝ) (z : ℂ) (U Ui E Ei B Bi R Ri : Matrix I I ℂ) (a b : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hz : 1 ≤ z.re)
    (hB : B * Bi = 1) (hR : R * Ri = 1)
    (hU : ‖U‖ ≤ 1) (hUi : ‖Ui‖ ≤ 1)
    (hE : ‖dressedDiagonalHeat d z * E * dressedDiagonalHeat d (-z)‖ ≤ a)
    (hEi : ‖dressedDiagonalHeat d 1 * Ei * dressedDiagonalHeat d (-1)‖ ≤ b) :
    ‖(U * dressedDiagonalHeat d z * E * B * R) *
      (Ri * Bi * Ei * dressedDiagonalHeat d (-1) * Ui)‖ ≤ a * b := by
  have hH : dressedDiagonalHeat d (-z) * dressedDiagonalHeat d z = 1 := by
    rw [dressedDiagonalHeat_mul, neg_add_cancel, dressedDiagonalHeat_zero]
  have hD : dressedDiagonalHeat d (-1) * dressedDiagonalHeat d 1 = 1 := by
    rw [dressedDiagonalHeat_mul, neg_add_cancel, dressedDiagonalHeat_zero]
  have hheat : ‖dressedDiagonalHeat d z * dressedDiagonalHeat d (-1)‖ ≤ 1 := by
    rw [dressedDiagonalHeat_mul, dressedDiagonalHeat, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
    intro i
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.neg_re, Complex.add_re, Complex.one_re]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hd i)
  exact norm_dressed_relative_product_le U Ui
    (dressedDiagonalHeat d z) (dressedDiagonalHeat d (-z))
    (dressedDiagonalHeat d (-1)) (dressedDiagonalHeat d 1)
    E Ei B Bi R Ri a b hB hR hH hD hU hUi hheat hE hEi

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
