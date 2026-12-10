module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Centered bridge occupation variance after an area observation
-/

namespace QuantumAlgorithmResearch.NsdeWiener

private theorem unit_integral_of_derivative {f F : ℝ → ℝ}
    (hf : Continuous f) (hF : ∀ x, HasDerivAt F (f x) x) :
    (∫ x in (0 : ℝ)..1, f x) = F 1 - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable _ _)

private theorem unit_squared_bridge_kernel_triangle :
    (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..t, (x * (1 - t)) ^ 2) = 1 / 180 := by
  have hInner (t : ℝ) :
      (∫ x in (0 : ℝ)..t, (x * (1 - t)) ^ 2) = (1 - t) ^ 2 * (t ^ 3 / 3) := by
    calc
      _ = ∫ x in (0 : ℝ)..t, (1 - t) ^ 2 * x ^ 2 := by
        apply intervalIntegral.integral_congr
        intro x _
        change (x * (1 - t)) ^ 2 = (1 - t) ^ 2 * x ^ 2
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        norm_num [integral_pow]
  simp_rw [hInner]
  have h := unit_integral_of_derivative
    (f := fun t => (1 - t) ^ 2 * (t ^ 3 / 3))
    (F := fun t => (1 / 12) * t ^ 4 - (2 / 15) * t ^ 5 + (1 / 18) * t ^ 6)
    (by fun_prop) (fun t => by
      have hDeriv := (((hasDerivAt_pow 4 t).const_mul (1 / 12)).sub
        ((hasDerivAt_pow 5 t).const_mul (2 / 15))).add
        ((hasDerivAt_pow 6 t).const_mul (1 / 18))
      exact hDeriv.congr_deriv (by ring))
  norm_num at h
  exact h

private theorem unit_bridge_area_regression_squared :
    (∫ t in (0 : ℝ)..1, (6 * t * (1 - t)) ^ 2) = 6 / 5 := by
  have h := unit_integral_of_derivative
    (f := fun t => (6 * t * (1 - t)) ^ 2)
    (F := fun t => 12 * t ^ 3 - 18 * t ^ 4 + (36 / 5) * t ^ 5)
    (by fun_prop) (fun t => by
      have hDeriv := (((hasDerivAt_pow 3 t).const_mul 12).sub
        ((hasDerivAt_pow 4 t).const_mul 18)).add
        ((hasDerivAt_pow 5 t).const_mul (36 / 5))
      exact hDeriv.congr_deriv (by ring))
  norm_num at h
  exact h

/-- On a unit cell the squared-bridge covariance integral, reduced by
the squared area-prediction variance, equals the hidden occupation
variance coefficient. The two terms have coefficients from Gaussian
pairing and from the area variance respectively. -/
public theorem unit_bridge_area_hidden_square_variance :
    4 * (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..t, (x * (1 - t)) ^ 2) -
      2 * ((1 / 12 : ℝ) * (∫ t in (0 : ℝ)..1, (6 * t * (1 - t)) ^ 2)) ^ 2 =
      1 / 450 := by
  rw [unit_squared_bridge_kernel_triangle, unit_bridge_area_regression_squared]
  norm_num

end QuantumAlgorithmResearch.NsdeWiener
