import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReducedTransfer
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
set_option backward.isDefEq.respectTransparency false
/-!
# The actual reduced Green recursion and one-step error propagation

The original nodal Green difference transports exactly through the half-scaled
bilinear interpolation. Its proved contraction prevents amplification of the
coarse error; the new Ritz defect error is still added at each step.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1PeriodicGreen2D q1PeriodicInterpolation2D
  q1PeriodicNodalRitz2D q1PeriodicReducedGreen2D q1PeriodicReducedTransfer2D
  q1PeriodicReducedRitz2D

private theorem matrix_green_step_error_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (P : Matrix m n ℂ)
    (D Dapprox : Matrix m m ℂ) (G Gapprox : Matrix n n ℂ)
    (hP : ‖P‖ ≤ 1 ∧ ‖Pᴴ‖ ≤ 1) :
    ‖(Dapprox + P * Gapprox * Pᴴ) - (D + P * G * Pᴴ)‖ ≤
      ‖Dapprox - D‖ + ‖Gapprox - G‖ := by
  have hleft :
      ‖P * (Gapprox - G)‖ ≤
        ‖Gapprox - G‖ := by
    calc
      _ ≤ ‖P‖ *
          ‖Gapprox - G‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖Gapprox - G‖ :=
        mul_le_mul_of_nonneg_right hP.1 (norm_nonneg _)
      _ = _ := one_mul _
  have hcoarse :
      ‖P * (Gapprox - G) *
          (P)ᴴ‖ ≤
        ‖Gapprox - G‖ := by
    calc
      _ ≤ ‖P *
          (Gapprox - G)‖ *
          ‖(P)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Gapprox - G‖ * 1 :=
        mul_le_mul hleft hP.2 (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_one _
  have hsplit :
      (Dapprox + P * Gapprox *
          (P)ᴴ) -
        (D + P *
          G * (P)ᴴ) =
      (Dapprox - D) + P *
        (Gapprox - G) *
          (P)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hsplit]
  exact (norm_add_le (Dapprox - D) (P * (Gapprox - G) * Pᴴ)).trans
    (add_le_add le_rfl hcoarse)

/-- The actual fine reduced Green is the reduced Ritz defect plus the
interpolated coarse reduced Green, with the original constant mode retained. -/
theorem q1_periodic_reduced_green_step (N : ℕ) [NeZero N] :
    q1PeriodicReducedGreen2D (2 * N) =
      q1PeriodicReducedRitz2D N +
        q1PeriodicReducedTransfer2D N * q1PeriodicReducedGreen2D N *
          (q1PeriodicReducedTransfer2D N)ᴴ := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hscale :
      q1PeriodicReducedTransfer2D N * q1PeriodicReducedGreen2D N *
          (q1PeriodicReducedTransfer2D N)ᴴ =
        (((1 / ((2 * N : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) •
          (q1PeriodicInterpolation2D N * q1PeriodicGreen2D N *
            (q1PeriodicInterpolation2D N)ᴴ) := by
    unfold q1PeriodicReducedTransfer2D q1PeriodicReducedGreen2D
    rw [Matrix.conjTranspose_smul]
    have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hstar]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    push_cast
    field_simp [hN]
  rw [hscale]
  unfold q1PeriodicReducedRitz2D q1PeriodicNodalRitz2D q1PeriodicReducedGreen2D
  rw [smul_sub, sub_add_cancel]

/-- One true reduced interpolation step does not amplify the coarse operator
error. The new defect error contributes additively. -/
theorem q1_periodic_reduced_green_step_error (N : ℕ) [NeZero N]
    (Dapprox : Matrix (Fin (2 * N) × Fin (2 * N))
      (Fin (2 * N) × Fin (2 * N)) ℂ)
    (Gapprox : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    ‖(Dapprox + q1PeriodicReducedTransfer2D N * Gapprox *
        (q1PeriodicReducedTransfer2D N)ᴴ) - q1PeriodicReducedGreen2D (2 * N)‖ ≤
      ‖Dapprox - q1PeriodicReducedRitz2D N‖ +
        ‖Gapprox - q1PeriodicReducedGreen2D N‖ := by
  rw [q1_periodic_reduced_green_step N]
  exact matrix_green_step_error_bound (q1PeriodicReducedTransfer2D N)
    (q1PeriodicReducedRitz2D N) Dapprox (q1PeriodicReducedGreen2D N) Gapprox
    (q1_periodic_reduced_transfer_2d_norm N)

end QuantumAlgorithmResearch.RitzQuantumAccess
