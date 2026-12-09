module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic.Linarith
import Qatlib.Concepts.QsvtCore.QueryLowerBound.ApproximationAlgorithms

public section

/-!

# A high-loss exact-node witness for right-relative error
-/

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.QsvtCore.QueryLowerBound

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFOuterGain

/-- A lower bound on one entry's first-field jet is amplified by the
inverse diagonal attenuation. The heat-scaled norm of the true target
controls the denominator, and the entry remainder is charged before
the exponential gain. -/
theorem right_relative_lower_of_heat_scaled_entry_jet {I : Type}
    [Fintype I] [DecidableEq I] (Q K Kinv : Matrix I I ℂ)
    (energy : I → ℝ) (y z : I) (D : ℂ) (ω mass err growth : ℝ)
    (hinv : Kinv * K = 1) (hgrowth : 0 < growth)
    (hheat : ‖K * Matrix.diagonal (fun i => (Real.exp (energy i) : ℂ))‖ ≤ growth)
    (hmass : mass ≤ ‖D‖)
    (hjet : ‖(Q - K) y z - ω • D‖ ≤ err) :
    (|ω| * mass - err) * Real.exp (energy z) / growth ≤
      ‖(Q - K) * Kinv‖ := by
  let H := Matrix.diagonal (fun i => (Real.exp (energy i) : ℂ))
  let F := Q - K
  have hjet' : ‖ω • D - F y z‖ ≤ err := by
    rw [norm_sub_rev]
    exact hjet
  have hlinear : ‖ω • D‖ = |ω| * ‖D‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hentry : |ω| * mass - err ≤ ‖F y z‖ := by
    have h := calc
      |ω| * mass ≤ |ω| * ‖D‖ := mul_le_mul_of_nonneg_left hmass (abs_nonneg ω)
      _ = ‖ω • D‖ := hlinear.symm
      _ = ‖(ω • D - F y z) + F y z‖ := by rw [sub_add_cancel]
      _ ≤ ‖ω • D - F y z‖ + ‖F y z‖ := norm_add_le _ _
      _ ≤ err + ‖F y z‖ := add_le_add hjet' le_rfl
    linarith
  have hscaled : ‖(F * H) y z‖ = ‖F y z‖ * Real.exp (energy z) := by
    dsimp only [H]
    rw [Matrix.mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hfactor : F * H = (F * Kinv) * (K * H) := by
    calc
      _ = F * ((Kinv * K) * H) := by rw [hinv, one_mul]
      _ = _ := by simp only [mul_assoc]
  apply (div_le_iff₀ hgrowth).2
  calc
    _ ≤ ‖F y z‖ * Real.exp (energy z) :=
      mul_le_mul_of_nonneg_right hentry (Real.exp_pos _).le
    _ = ‖(F * H) y z‖ := hscaled.symm
    _ ≤ ‖F * H‖ := norm_entry_le_l2_norm _ _ _
    _ = ‖(F * Kinv) * (K * H)‖ := by rw [hfactor]
    _ ≤ ‖F * Kinv‖ * ‖K * H‖ := norm_mul_le _ _
    _ ≤ ‖F * Kinv‖ * growth := mul_le_mul_of_nonneg_left hheat (norm_nonneg _)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFOuterGain
