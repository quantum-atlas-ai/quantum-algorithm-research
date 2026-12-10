module

public import QuantumAlgorithmResearch.NsdeWiener.SimplexProjectorReadout

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumer for the tilted two-record box
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerSimplexProjectorReadoutRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- For the triangle with vertices `(0,1)`, `(1,0)` and `(1,1)` in a
two-record box, the endpoint `2(d₁ + d₂)` stays away from the projector
pole under the indicated complex weight and downstream changes. -/
theorem tilted_record_triangle_projector_denominator :
    (9 / 4 : ℝ) ≤ ‖(3 + Complex.I / 2) ^ 2 + (1 : ℂ)‖ := by
  let step : Fin 3 → ℂ := ![-(Complex.I / 4), 0, Complex.I / 4]
  let vertex : Fin 3 → ℂ := ![2, 2, 4]
  have hMass : ∑ i, step i = 0 := by
    simp [step, Fin.sum_univ_succ]
  have hSlab : ∀ i, ‖vertex i - (3 : ℂ)‖ ≤ (1 : ℝ) := by
    intro i
    fin_cases i
    · change ‖(2 : ℂ) - 3‖ ≤ (1 : ℝ)
      have h : (2 : ℂ) - 3 = -1 := by norm_num
      simpa only [h, norm_neg, norm_one] using (le_refl (1 : ℝ))
    · change ‖(2 : ℂ) - 3‖ ≤ (1 : ℝ)
      have h : (2 : ℂ) - 3 = -1 := by norm_num
      simpa only [h, norm_neg, norm_one] using (le_refl (1 : ℝ))
    · change ‖(4 : ℂ) - 3‖ ≤ (1 : ℝ)
      have h : (4 : ℂ) - 3 = 1 := by norm_num
      simpa only [h, norm_one] using (le_refl (1 : ℝ))
  have hNorm : (∑ i, ‖step i‖) = (1 / 2 : ℝ) := by
    norm_num [step, Fin.sum_univ_succ, norm_div, Complex.norm_ofNat]
  have hShift : (∑ i, step i * vertex i) = Complex.I / 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, step, vertex, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    ring
  have hBudget : (1 : ℝ) * (∑ i, ‖step i‖) + ‖(1 : ℂ)‖ ≤
      min ‖(3 : ℂ) + 0 * Complex.I‖ ‖(3 : ℂ) - 0 * Complex.I‖ := by
    rw [hNorm, norm_one, zero_mul, add_zero, sub_zero, Complex.norm_ofNat, min_self]
    norm_num
  have h := simplex_projector_denominator_norm_lower step vertex 3 3 0 1 1 hMass hSlab hBudget
  dsimp only at h
  rw [hNorm, hShift, norm_one, zero_mul, add_zero, sub_zero, Complex.norm_ofNat, zero_add, one_pow] at h
  exact (show (9 / 4 : ℝ) = (3 - (1 * (1 / 2) + 1)) * (3 - (1 * (1 / 2) + 1)) by norm_num).le.trans h

end QuantumAlgorithmResearchTests.NsdeWienerSimplexProjectorReadoutRegression
