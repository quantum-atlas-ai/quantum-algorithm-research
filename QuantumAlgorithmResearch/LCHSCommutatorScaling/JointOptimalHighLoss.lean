module

public import Qatlib.Papers.CommutLCHS26.MainResults.PerturbationDyson

import Mathlib.Tactic.Abel

public section

/-!

# High-loss bounds for a projected exponential
-/

set_option autoImplicit false

open Matrix
open Qatlib.Papers.CommutLCHS26.MainResults.PerturbationDyson
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalHighLoss

/-- The bounds on the actual right-ordered Dyson coefficients and the actual
terminal remainder give a high-loss norm estimate for the evolved support.
Transposing the Public left-ordered expansion changes the side on which
the exact perturbed evolution occurs. -/
theorem projected_exponential_le_of_rightDyson {I : Type} [Fintype I] [DecidableEq I]
    (A B P : Matrix I I ℂ) (n : ℕ) (T «λ» x q : ℝ) (hx : 0 ≤ x)
    (hterm : ∀ j < n, ‖(term Aᵀ Bᵀ j T)ᵀ * P‖ ≤
      Real.exp (-«λ» * T) * (x ^ j / (j.factorial : ℝ)))
    (hrem : ‖(remainder Aᵀ Bᵀ n T)ᵀ * P‖ ≤ q ^ n) :
    ‖NormedSpace.exp (T • (A + B)) * P‖ ≤ Real.exp (-«λ» * T + x) + q ^ n := by
  have hleft : NormedSpace.exp (T • (Aᵀ + Bᵀ)) =
      (∑ j ∈ Finset.range n, term Aᵀ Bᵀ j T) + remainder Aᵀ Bᵀ n T := by
    unfold remainder
    abel
  have htrans := congrArg (fun X : Matrix I I ℂ => Xᵀ) hleft
  rw [← Matrix.exp_transpose] at htrans
  have hright : NormedSpace.exp (T • (A + B)) =
      (∑ j ∈ Finset.range n, (term Aᵀ Bᵀ j T)ᵀ) + (remainder Aᵀ Bᵀ n T)ᵀ := by
    simpa only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sum,
      Matrix.transpose_transpose] using htrans
  rw [hright, Matrix.add_mul, Finset.sum_mul]
  calc
    _ ≤ (∑ j ∈ Finset.range n, ‖(term Aᵀ Bᵀ j T)ᵀ * P‖) +
        ‖(remainder Aᵀ Bᵀ n T)ᵀ * P‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ (∑ j ∈ Finset.range n, Real.exp (-«λ» * T) * (x ^ j / (j.factorial : ℝ))) + q ^ n :=
      add_le_add (Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range.mp hj)) hrem
    _ ≤ Real.exp (-«λ» * T + x) + q ^ n := by
      rw [← Finset.mul_sum, Real.exp_add]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg hx n) (Real.exp_nonneg _)) le_rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalHighLoss
