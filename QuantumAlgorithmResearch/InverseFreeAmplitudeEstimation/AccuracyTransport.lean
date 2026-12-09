import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Probability and amplitude accuracy transport

These scalar bridges distinguish Born probability `a ^ 2` from amplitude `a`.
The reverse bridge records the fixed positive lower bound `α` in the required
probability accuracy. No oracle access or query-complexity claim is made here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

/-- Squaring amplitudes in `[0, 1]` increases their additive error by at most two. -/
theorem probability_error_of_amplitude_error
    (a b ε : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hε : 0 ≤ ε)
    (hclose : |b - a| ≤ ε) : |b ^ 2 - a ^ 2| ≤ 2 * ε := by
  have hsum0 : 0 ≤ b + a := add_nonneg hb0 ha0
  have hsum1 : b + a ≤ 2 := by linarith only [hb1, ha1]
  calc
    |b ^ 2 - a ^ 2| = |b - a| * (b + a) := by
      rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring,
        abs_mul, abs_of_nonneg hsum0]
    _ ≤ ε * (b + a) := mul_le_mul_of_nonneg_right hclose hsum0
    _ ≤ ε * 2 := mul_le_mul_of_nonneg_left hsum1 hε
    _ = 2 * ε := mul_comm _ _

/-- Probability accuracy `α * ε` gives amplitude accuracy `ε` above the anchor `α`.
The reported probability is only required to be nonnegative, not bounded by one. -/
theorem amplitude_error_of_probability_error
    (a q α ε : ℝ) (hα : 0 < α) (ha : α ≤ a)
    (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hclose : |q - a ^ 2| ≤ α * ε) : |Real.sqrt q - a| ≤ ε := by
  have ha0 : 0 ≤ a := le_trans hα.le ha
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hsum0 : 0 ≤ Real.sqrt q + a := add_nonneg hs0 ha0
  have hsum : α ≤ Real.sqrt q + a := by linarith only [ha, hs0]
  have hfactor : (Real.sqrt q - a) * (Real.sqrt q + a) = q - a ^ 2 := by
    calc
      (Real.sqrt q - a) * (Real.sqrt q + a) = (Real.sqrt q) ^ 2 - a ^ 2 := by
        ring
      _ = q - a ^ 2 := by rw [Real.sq_sqrt hq]
  have hproduct : |Real.sqrt q - a| * α ≤ ε * α := by
    calc
      |Real.sqrt q - a| * α ≤ |Real.sqrt q - a| * (Real.sqrt q + a) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = |(Real.sqrt q - a) * (Real.sqrt q + a)| := by
        rw [abs_mul, abs_of_nonneg hsum0]
      _ = |q - a ^ 2| := by rw [hfactor]
      _ ≤ α * ε := hclose
      _ = ε * α := mul_comm _ _
  exact (mul_le_mul_iff_left₀ hα).mp hproduct

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
