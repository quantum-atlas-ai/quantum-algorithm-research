module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Tactic.NormNum

public section

/-!

# Integrated cancellation in a matched-horizon comparison
-/

set_option autoImplicit false

open MeasureTheory
open scoped Interval

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder

/-- A transported source and its affine reference, compared after subtracting
their common constant and linear field terms, yield a cubic field budget.
The weighted absolute kernel moment controls the inner time integral. -/
theorem compensated_orbit_integral_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F F₀ : ℝ → ℝ → E) (k w : ℝ → ℝ) (ω A : ℝ)
    (hA : 0 ≤ A) (hw : ∀ t, 0 ≤ w t)
    (hk : Integrable (fun t => |k t| * w t))
    (hcompare : ∀ u ∈ Ι (0 : ℝ) ω, ∀ t,
      ‖F u t - F₀ u t‖ ≤ A * u ^ 2 * w t) :
    ‖∫ u in (0 : ℝ)..ω, ∫ t : ℝ, k t • (F u t - F₀ u t)‖ ≤
      (A * (∫ t : ℝ, |k t| * w t)) * (|ω| ^ 3 / 3) := by
  let M : ℝ := ∫ t : ℝ, |k t| * w t
  have hM : 0 ≤ M := integral_nonneg fun t => mul_nonneg (abs_nonneg _) (hw t)
  have hinner (u : ℝ) (hu : u ∈ Ι (0 : ℝ) ω) :
      ‖∫ t : ℝ, k t • (F u t - F₀ u t)‖ ≤ (A * M) * u ^ 2 := by
    have hdom (t : ℝ) :
        ‖k t • (F u t - F₀ u t)‖ ≤ (A * u ^ 2) * (|k t| * w t) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ |k t| * (A * u ^ 2 * w t) :=
          mul_le_mul_of_nonneg_left (hcompare u hu t) (abs_nonneg _)
        _ = _ := by ac_rfl
    calc
      _ ≤ ∫ t : ℝ, (A * u ^ 2) * (|k t| * w t) :=
        norm_integral_le_of_norm_le (hk.const_mul _) (Filter.Eventually.of_forall hdom)
      _ = (A * M) * u ^ 2 := by
        rw [integral_const_mul]
        change (A * u ^ 2) * M = _
        ac_rfl
  have hbound : IntervalIntegrable (fun u : ℝ => (A * M) * u ^ 2) volume 0 ω :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 ω
  have hpoly : (∫ u in (0 : ℝ)..ω, (A * M) * u ^ 2) = (A * M) * (ω ^ 3 / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  calc
    _ ≤ |∫ u in (0 : ℝ)..ω, (A * M) * u ^ 2| :=
      intervalIntegral.norm_integral_le_abs_of_norm_le
        ((ae_restrict_mem measurableSet_uIoc).mono fun u hu => hinner u hu) hbound
    _ = _ := by
      change |∫ u in (0 : ℝ)..ω, (A * M) * u ^ 2| = (A * M) * (|ω| ^ 3 / 3)
      rw [hpoly, abs_mul, abs_of_nonneg (mul_nonneg hA hM), abs_div, abs_pow,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]

end QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder
