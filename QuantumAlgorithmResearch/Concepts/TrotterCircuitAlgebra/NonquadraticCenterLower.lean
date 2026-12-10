module

public import Qatlib.Concepts.TrotterFormula.GeneralOrder.GeneralTrotterOrderConsumers
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! A quadratic remainder and a near-identity lower bound for an arbitrary
finite matrix exponential. No skewness or nonempty index hypothesis is used. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The actual exponential differs from its affine Taylor polynomial by a
quadratic term throughout the closed unit norm-time window. -/
theorem center_exp_quadratic_remainder {I : Type} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℂ) (a : ℝ) (ha : |a| * ‖D‖ ≤ 1) :
    ‖NormedSpace.exp (a • D) - 1 - a • D‖ ≤
      (3 / 2 : ℝ) * (|a| * ‖D‖)^2 := by
  have ht := general_trotter_taylor_tail [D] a 2
  have he : Real.exp (|a| * ‖D‖) ≤ 3 :=
    (Real.exp_le_exp.mpr ha).trans Real.exp_one_lt_three.le
  have ht' : ‖NormedSpace.exp (a • D) - (1 + a • D)‖ ≤
      Real.exp (|a| * ‖D‖) * (|a| * ‖D‖)^2 / 2 := by
    simpa [suzukiExponentialWord, suzukiMass, Finset.sum_range_succ,
      suzukiSeries_singleton] using! ht
  have hform : NormedSpace.exp (a • D) - 1 - a • D =
      NormedSpace.exp (a • D) - (1 + a • D) := by abel
  rw [hform]
  calc
    _ ≤ Real.exp (|a| * ‖D‖) * (|a| * ‖D‖)^2 / 2 := ht'
    _ ≤ 3 * (|a| * ‖D‖)^2 / 2 := by gcongr
    _ = _ := by ring

/-- Reverse triangle inequality converts the quadratic remainder into a
lower bound, including zero time, zero matrices and empty finite indices. -/
theorem center_exp_lower {I : Type} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℂ) (a : ℝ) (ha : |a| * ‖D‖ ≤ 1) :
    |a| * ‖D‖ - (3 / 2 : ℝ) * (|a| * ‖D‖)^2 ≤
      ‖NormedSpace.exp (a • D) - 1‖ := by
  have ht := center_exp_quadratic_remainder D a ha
  have htri : ‖a • D‖ ≤ ‖NormedSpace.exp (a • D) - 1‖ +
      ‖NormedSpace.exp (a • D) - 1 - a • D‖ := by
    have h := norm_sub_le (NormedSpace.exp (a • D) - 1)
      (NormedSpace.exp (a • D) - 1 - a • D)
    have hid : (NormedSpace.exp (a • D) - 1) -
        (NormedSpace.exp (a • D) - 1 - a • D) = a • D := by abel
    rwa [hid] at h
  rw [norm_smul, Real.norm_eq_abs] at htri
  linarith

#print axioms center_exp_quadratic_remainder
#print axioms center_exp_lower
end TrotterNonquadraticResearch
