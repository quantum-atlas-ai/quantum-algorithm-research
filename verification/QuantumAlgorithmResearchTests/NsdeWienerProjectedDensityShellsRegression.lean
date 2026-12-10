module

public import QuantumAlgorithmResearch.NsdeWiener.ProjectedDensityShells

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The outer shell contribution to a projected terminal square
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerProjectedDensityShellsRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- For the actual physical-coordinate window cap, the chart contributes
an inverse fifth power of the window square root. Summing the Gaussian
tail weighted masses gives a single quadratic bound for any finite
collection of consecutive outer amplitude shells. -/
theorem projected_terminal_outer_shell_mass_le
    (floorLength rate sliceConstant tailConstant r : ℝ) (m : ℕ)
    (hFloor : 0 < floorLength) (hRate : 0 < rate)
    (hSlice : 0 ≤ sliceConstant) (hTail : 0 ≤ tailConstant)
    (ell mass : ℕ → ℝ)
    (hEll : ∀ j : ℕ, floorLength / (40 * ((j : ℝ) + 2)) ^ 2 ≤ ell j)
    (hMass : ∀ j : ℕ, mass j ≤ (sliceConstant * tailConstant * r ^ 2) *
      (Real.exp (-(rate * ((j : ℝ) + 2) ^ 2)) / (Real.sqrt (ell j)) ^ 5)) :
    (∑ j ∈ Finset.range m, mass j) ≤
      (sliceConstant * tailConstant * r ^ 2) *
        (24 / (rate ^ 4 * (Real.sqrt floorLength / 40) ^ 5)) := by
  have hRoot (j : ℕ) :
      (Real.sqrt floorLength / 40) / ((j : ℝ) + 2) ≤ Real.sqrt (ell j) := by
    have hDenom : 0 < (40 : ℝ) * ((j : ℝ) + 2) := by positivity
    calc
      _ = Real.sqrt (floorLength / (40 * ((j : ℝ) + 2)) ^ 2) := by
        rw [Real.sqrt_div hFloor.le, Real.sqrt_sq_eq_abs, abs_of_pos hDenom,
          div_mul_eq_div_div]
      _ ≤ _ := Real.sqrt_le_sqrt (hEll j)
  have hConstant : 0 ≤ sliceConstant * tailConstant * r ^ 2 :=
    mul_nonneg (mul_nonneg hSlice hTail) (sq_nonneg r)
  calc
    _ ≤ ∑ j ∈ Finset.range m, (sliceConstant * tailConstant * r ^ 2) *
        (Real.exp (-(rate * ((j : ℝ) + 2) ^ 2)) / (Real.sqrt (ell j)) ^ 5) :=
      Finset.sum_le_sum fun j _ => hMass j
    _ = (sliceConstant * tailConstant * r ^ 2) *
        (∑ j ∈ Finset.range m,
          Real.exp (-(rate * ((j : ℝ) + 2) ^ 2)) / (Real.sqrt (ell j)) ^ 5) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (gaussian_shrinking_window_shell_sum_le rate (Real.sqrt floorLength / 40)
        hRate (div_pos (Real.sqrt_pos.2 hFloor) (by norm_num)) (fun j => Real.sqrt (ell j))
        hRoot m) hConstant

end QuantumAlgorithmResearchTests.NsdeWienerProjectedDensityShellsRegression
