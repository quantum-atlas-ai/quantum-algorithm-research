module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # An explicit square-root annulus radius

The even real radial bound for symmetric Laurent profiles permits a radius
whose logarithm scales with the square root of the normalized gap.  These
purely analytic parameter estimates make positive bandwidth explicit; the
zero-bandwidth profile never requires division by its bandwidth.

No Fourier approximation error or finite-bit implementation is asserted here.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- A normalized floor pays for the even hyperbolic-cosine radial bias. -/
theorem cosh_sqrt_floor_bound (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    Real.cosh (Real.sqrt α / 2) ≤ 1 + α / 2 := by
  have hsq : (Real.sqrt α / 2) ^ 2 / 2 = α / 8 := by
    rw [div_pow, Real.sq_sqrt hα]
    ring
  have hsmall : α / 8 < 1 := by linarith
  have hden : 0 < 1 - α / 8 := by linarith
  calc
    Real.cosh (Real.sqrt α / 2) ≤
        Real.exp ((Real.sqrt α / 2) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    _ = Real.exp (α / 8) := by rw [hsq]
    _ ≤ 1 / (1 - α / 8) :=
      Real.exp_bound_div_one_sub_of_interval (div_nonneg hα (by linarith)) hsmall
    _ ≤ 1 + α / 2 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg hα (sub_nonneg.mpr hα1)]

/-- G22: a positive-bandwidth symmetric profile with normalized gap `α` can
use `exp (sqrt α / (2m))` as its radius.  The radius is in `(1,2]`, meets the
second-order real-part budget, has the stated exact logarithm, and has an
explicit reciprocal distance from the unit circle. -/
theorem profile_sqrt_radius_choice (m : ℕ) (α : ℝ)
    (hm : 0 < m) (hα : 0 < α) (hα1 : α ≤ 1) :
    let r := Real.exp (Real.sqrt α / (2 * (m : ℝ)))
    1 < r ∧ r ≤ 2 ∧
    Real.cosh ((m : ℝ) * Real.log r) ≤ 1 + α / 2 ∧
    Real.log r = Real.sqrt α / (2 * (m : ℝ)) ∧
    (r - 1)⁻¹ ≤ 2 * (m : ℝ) / Real.sqrt α := by
  let x := Real.sqrt α / (2 * (m : ℝ))
  let r := Real.exp x
  change 1 < r ∧ r ≤ 2 ∧
    Real.cosh ((m : ℝ) * Real.log r) ≤ 1 + α / 2 ∧
    Real.log r = x ∧ (r - 1)⁻¹ ≤ 2 * (m : ℝ) / Real.sqrt α
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hm)
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsqrt1 : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr hα1
  have hden : 0 < 2 * (m : ℝ) := mul_pos zero_lt_two hmR
  have hx : 0 < x := div_pos hsqrt hden
  have hxhalf : x ≤ (1 / 2 : ℝ) := by
    dsimp only [x]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hr : 1 < r := Real.one_lt_exp_iff.mpr hx
  have hr2 : r ≤ 2 := by
    calc
      r ≤ 1 / (1 - x) :=
        Real.exp_bound_div_one_sub_of_interval hx.le (by linarith [hxhalf])
      _ ≤ 2 := by
        apply (div_le_iff₀ (by linarith [hxhalf] : 0 < 1 - x)).mpr
        linarith [hxhalf]
  have hlog : Real.log r = x := Real.log_exp x
  have hmx : (m : ℝ) * x = Real.sqrt α / 2 := by
    dsimp only [x]
    field_simp [hmR.ne']
  have hbudget : Real.cosh ((m : ℝ) * Real.log r) ≤ 1 + α / 2 := by
    rw [hlog, hmx]
    exact cosh_sqrt_floor_bound α hα.le hα1
  have hlinear : x ≤ r - 1 := by
    have he := Real.add_one_le_exp x
    change x + 1 ≤ r at he
    linarith
  have hinv : (r - 1)⁻¹ ≤ 2 * (m : ℝ) / Real.sqrt α := by
    have hi : (r - 1)⁻¹ ≤ x⁻¹ :=
      (inv_le_inv₀ (sub_pos.mpr hr) hx).mpr hlinear
    simpa only [x, inv_div] using hi
  exact ⟨hr, hr2, hbudget, hlog, hinv⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
