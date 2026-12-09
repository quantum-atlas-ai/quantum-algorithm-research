module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!

# Local heat absorption for the common quadratic correction
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFCommonHeat

private theorem directed_heat_absorption
    (x m C d u v : ℝ) (hx : 0 ≤ x) (hm : 0 < m) (hd : 0 ≤ d) :
    2 * x ^ 2 * C * d * |u| * |v| - (x / m) * d * u ^ 2 ≤
      m * C ^ 2 * x ^ 3 * d * v ^ 2 := by
  have hsq := mul_nonneg (mul_nonneg (div_nonneg hx hm.le) hd)
    (sq_nonneg (|u| - m * C * x * |v|))
  have hxdiv : x / m * m = x := div_mul_cancel₀ _ hm.ne'
  have hexpand :
      (x / m) * d * (|u| - m * C * x * |v|) ^ 2 =
        (x / m) * d * u ^ 2 + m * C ^ 2 * x ^ 3 * d * v ^ 2 -
          2 * x ^ 2 * C * d * |u| * |v| := by
    calc
      _ = (x / m) * d * |u| ^ 2 + (x / m * m) * m * C ^ 2 * x ^ 2 * d * |v| ^ 2 -
          2 * (x / m * m) * x * C * d * |u| * |v| := by ring
      _ = _ := by
        simp only [hxdiv, sq_abs]
        ring
  rw [hexpand] at hsq
  linarith only [hsq]

/-- Absorb a quadratic pair coupling controlled by the sum of endpoint
losses into a linear share of local heat. The remaining form is cubic in
the field magnitude, with a constant determined by the local loss cap. -/
theorem two_point_heat_absorption
    (x m C M d₀ d₁ u v r : ℝ)
    (hx : 0 ≤ x) (hm : 0 < m)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (h₀ : d₀ ≤ M) (h₁ : d₁ ≤ M)
    (hr : r ≤ C * (d₀ + d₁) * |u| * |v|) :
    2 * x ^ 2 * r - (x / m) * (d₀ * u ^ 2 + d₁ * v ^ 2) ≤
      m * C ^ 2 * M * x ^ 3 * (u ^ 2 + v ^ 2) := by
  have hswap :
      2 * x ^ 2 * C * d₁ * |u| * |v| - (x / m) * d₁ * v ^ 2 ≤
        m * C ^ 2 * x ^ 3 * d₁ * u ^ 2 := by
    simpa only [mul_assoc, mul_comm |u| |v|] using
      directed_heat_absorption x m C d₁ v u hx hm hd₁
  have hc : 0 ≤ m * C ^ 2 * x ^ 3 :=
    mul_nonneg (mul_nonneg hm.le (sq_nonneg C)) (pow_nonneg hx _)
  calc
    _ ≤ 2 * x ^ 2 * (C * (d₀ + d₁) * |u| * |v|) -
          (x / m) * (d₀ * u ^ 2 + d₁ * v ^ 2) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hr
        (mul_nonneg (by norm_num) (sq_nonneg x))) _
    _ = (2 * x ^ 2 * C * d₀ * |u| * |v| - (x / m) * d₀ * u ^ 2) +
        (2 * x ^ 2 * C * d₁ * |u| * |v| - (x / m) * d₁ * v ^ 2) := by ring
    _ ≤ m * C ^ 2 * x ^ 3 * d₀ * v ^ 2 + m * C ^ 2 * x ^ 3 * d₁ * u ^ 2 :=
      add_le_add (directed_heat_absorption x m C d₀ u v hx hm hd₀) hswap
    _ ≤ (m * C ^ 2 * x ^ 3 * M) * v ^ 2 + (m * C ^ 2 * x ^ 3 * M) * u ^ 2 :=
      add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hc) (sq_nonneg v))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hc) (sq_nonneg u))
    _ = _ := by ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFCommonHeat
