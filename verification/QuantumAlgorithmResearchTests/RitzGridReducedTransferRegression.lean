import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReducedTransfer
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReducedGreenStep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
set_option autoImplicit false

private theorem check_reduced_transfer_norm :
    ∀ (N : ℕ) [NeZero N],
      ‖q1PeriodicReducedTransfer2D N‖ ≤ 1 ∧
        ‖(q1PeriodicReducedTransfer2D N)ᴴ‖ ≤ 1 :=
  q1_periodic_reduced_transfer_2d_norm

private theorem check_reduced_transfer_constant :
    ∀ (N : ℕ) [NeZero N],
      q1PeriodicReducedTransfer2D N *ᵥ q1PeriodicReducedConstant2D N =
        q1PeriodicReducedConstant2D (2 * N) ∧
        (q1PeriodicReducedTransfer2D N)ᴴ *ᵥ q1PeriodicReducedConstant2D (2 * N) =
          q1PeriodicReducedConstant2D N :=
  q1_periodic_reduced_transfer_2d_constant

private theorem check_reduced_green_step :
    ∀ (N : ℕ) [NeZero N],
      q1PeriodicReducedGreen2D (2 * N) =
        q1PeriodicReducedRitz2D N +
          q1PeriodicReducedTransfer2D N * q1PeriodicReducedGreen2D N *
            (q1PeriodicReducedTransfer2D N)ᴴ :=
  q1_periodic_reduced_green_step

private theorem check_reduced_green_step_error :
    ∀ (N : ℕ) [NeZero N]
      (Dapprox : Matrix (Fin (2 * N) × Fin (2 * N))
        (Fin (2 * N) × Fin (2 * N)) ℂ)
      (Gapprox : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ),
      ‖(Dapprox + q1PeriodicReducedTransfer2D N * Gapprox *
          (q1PeriodicReducedTransfer2D N)ᴴ) - q1PeriodicReducedGreen2D (2 * N)‖ ≤
        ‖Dapprox - q1PeriodicReducedRitz2D N‖ +
          ‖Gapprox - q1PeriodicReducedGreen2D N‖ :=
  q1_periodic_reduced_green_step_error

-- On the one-node coarse grid both odd neighbors coincide. Their two weights
-- must add before the two-dimensional reduced factor is applied.
example (i : Fin 2 × Fin 2) (j : Fin 1 × Fin 1) :
    q1PeriodicReducedTransfer2D 1 i j = (1 / 2 : ℂ) := by
  rcases i with ⟨i, k⟩
  rcases j with ⟨j, l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    norm_num [q1PeriodicReducedTransfer2D, q1PeriodicInterpolation2D,
      q1GridInterpolation, Matrix.kronecker_apply]

-- A periodic odd node on the far side of the two-node coarse grid uses the
-- wrapped coarse neighbor, with both tensor averaging factors retained.
example : q1PeriodicReducedTransfer2D 2 (3, 3) (0, 0) = (1 / 8 : ℂ) := by
  norm_num [q1PeriodicReducedTransfer2D, q1PeriodicInterpolation2D,
    q1GridInterpolation, Matrix.kronecker_apply]

example : q1PeriodicReducedTransfer2D 2 (0, 0) (0, 0) = (1 / 2 : ℂ) := by
  norm_num [q1PeriodicReducedTransfer2D, q1PeriodicInterpolation2D,
    q1GridInterpolation, Matrix.kronecker_apply]

example : q1PeriodicReducedTransfer2D 2 (2, 2) (0, 0) = 0 := by
  norm_num [q1PeriodicReducedTransfer2D, q1PeriodicInterpolation2D,
    q1GridInterpolation, Matrix.kronecker_apply]

example :
    q1PeriodicReducedTransfer2D 1 *ᵥ q1PeriodicReducedConstant2D 1 =
      q1PeriodicReducedConstant2D 2 ∧
      (q1PeriodicReducedTransfer2D 1)ᴴ *ᵥ q1PeriodicReducedConstant2D 2 =
        q1PeriodicReducedConstant2D 1 :=
  q1_periodic_reduced_transfer_2d_constant 1

example :
    q1PeriodicReducedTransfer2D 2 *ᵥ q1PeriodicReducedConstant2D 2 =
      q1PeriodicReducedConstant2D 4 ∧
      (q1PeriodicReducedTransfer2D 2)ᴴ *ᵥ q1PeriodicReducedConstant2D 4 =
        q1PeriodicReducedConstant2D 2 :=
  q1_periodic_reduced_transfer_2d_constant 2

example :
    q1PeriodicReducedGreen2D 2 = q1PeriodicReducedRitz2D 1 +
      q1PeriodicReducedTransfer2D 1 * q1PeriodicReducedGreen2D 1 *
        (q1PeriodicReducedTransfer2D 1)ᴴ :=
  q1_periodic_reduced_green_step 1

-- The exact defect and exact coarse Green reconstruct the exact fine Green.
example (N : ℕ) [NeZero N] :
    ‖(q1PeriodicReducedRitz2D N +
        q1PeriodicReducedTransfer2D N * q1PeriodicReducedGreen2D N *
          (q1PeriodicReducedTransfer2D N)ᴴ) - q1PeriodicReducedGreen2D (2 * N)‖ = 0 := by
  rw [← q1_periodic_reduced_green_step N, sub_self, norm_zero]

-- A nonzero unit perturbation of the actual coarse Green remains bounded by
-- one at the fine level; no frame factor 3 or 9 is paid at every layer.
example (N : ℕ) [NeZero N] :
    ‖(q1PeriodicReducedRitz2D N + q1PeriodicReducedTransfer2D N *
        (q1PeriodicReducedGreen2D N + 1) * (q1PeriodicReducedTransfer2D N)ᴴ) -
      q1PeriodicReducedGreen2D (2 * N)‖ ≤ 1 := by
  have h := q1_periodic_reduced_green_step_error N
    (q1PeriodicReducedRitz2D N) (q1PeriodicReducedGreen2D N + 1)
  simpa only [sub_self, norm_zero, zero_add, add_sub_cancel_left,
    norm_one] using h

#print axioms q1_periodic_reduced_transfer_2d_norm
#print axioms q1_periodic_reduced_transfer_2d_constant
#print axioms q1_periodic_reduced_green_step
#print axioms q1_periodic_reduced_green_step_error

end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
