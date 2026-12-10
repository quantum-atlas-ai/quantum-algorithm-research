module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!

# Direction projector on a clipped Gaussian record box
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- A zero-mass change of barycentric weights moves an affine endpoint
by at most the slab radius times the total modulus of the weight changes.
Together with a downstream displacement, this gives a lower bound on
the denominator of the complexified direction projector. -/
public theorem simplex_projector_denominator_norm_lower
    {ι : Type*} [Fintype ι] (step vertex : ι → ℂ) (center x y dy : ℂ) (width : ℝ)
    (hMass : ∑ i, step i = 0)
    (hSlab : ∀ i, ‖vertex i - center‖ ≤ width)
    (hBudget : width * (∑ i, ‖step i‖) + ‖dy‖ ≤
      min ‖x + y * Complex.I‖ ‖x - y * Complex.I‖) :
    let shift := ∑ i, step i * vertex i
    let budget := width * (∑ i, ‖step i‖) + ‖dy‖
    (‖x + y * Complex.I‖ - budget) * (‖x - y * Complex.I‖ - budget) ≤
      ‖(x + shift) ^ 2 + (y + dy) ^ 2‖ := by
  intro shift budget
  have hCentered : (∑ i, step i * (vertex i - center)) = shift := by
    simp only [shift, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMass,
      zero_mul, sub_zero]
  have hShift : ‖shift‖ ≤ width * ∑ i, ‖step i‖ := by
    rw [← hCentered]
    calc
      _ ≤ ∑ i, ‖step i * (vertex i - center)‖ := norm_sum_le _ _
      _ ≤ ∑ i, width * ‖step i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.norm_mul, mul_comm width]
        exact mul_le_mul_of_nonneg_left (hSlab i) (norm_nonneg _)
      _ = _ := by rw [Finset.mul_sum]
  have hImag : ‖dy * Complex.I‖ = ‖dy‖ := by
    rw [Complex.norm_mul, Complex.norm_I, mul_one]
  have lower (z perturbation : ℂ) (h : ‖perturbation‖ ≤ budget) :
      ‖z‖ - budget ≤ ‖z + perturbation‖ := by
    have hTriangle := norm_sub_le (z + perturbation) perturbation
    rw [add_sub_cancel_right] at hTriangle
    exact sub_le_iff_le_add.mpr (hTriangle.trans (add_le_add le_rfl h))
  have hPlus : ‖x + y * Complex.I‖ - budget ≤ ‖(x + shift) + (y + dy) * Complex.I‖ := by
    have h := (norm_add_le shift (dy * Complex.I)).trans (add_le_add hShift hImag.le)
    have hEq : (x + y * Complex.I) + (shift + dy * Complex.I) =
        (x + shift) + (y + dy) * Complex.I := by ring
    rw [← hEq]
    exact lower _ _ h
  have hMinus : ‖x - y * Complex.I‖ - budget ≤ ‖(x + shift) - (y + dy) * Complex.I‖ := by
    have h := (norm_sub_le shift (dy * Complex.I)).trans (add_le_add hShift hImag.le)
    have hEq : (x - y * Complex.I) + (shift - dy * Complex.I) =
        (x + shift) - (y + dy) * Complex.I := by ring
    rw [← hEq]
    exact lower _ _ h
  have hFactor : ((x + shift) + (y + dy) * Complex.I) *
      ((x + shift) - (y + dy) * Complex.I) = (x + shift) ^ 2 + (y + dy) ^ 2 := by
    rw [← sq_sub_sq, mul_pow, Complex.I_sq, mul_neg_one, sub_neg_eq_add]
  rw [← hFactor, Complex.norm_mul]
  exact mul_le_mul hPlus hMinus (sub_nonneg.mpr (hBudget.trans (min_le_right _ _)))
    (norm_nonneg _)

end QuantumAlgorithmResearch.NsdeWiener
