module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

/-!

# Three-frequency primitive matching
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFPrimitiveCorrection

/-- The weight at the first of three distinct reciprocal frequencies
that prescribes moments of degrees zero, one, and two. -/
noncomputable def primitiveMomentWeight (c₀ c₁ c₂ x y z : ℂ) : ℂ :=
  (c₂ - (y + z) * c₁ + y * z * c₀) / ((x - y) * (x - z))

/-- Three distinct reciprocal frequencies allow arbitrary independent
changes of the scalar transfer and its first two primitive coefficients. -/
theorem primitive_three_moments (c₀ c₁ c₂ x y z : ℂ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let a := primitiveMomentWeight c₀ c₁ c₂ x y z
    let b := primitiveMomentWeight c₀ c₁ c₂ y x z
    let c := primitiveMomentWeight c₀ c₁ c₂ z x y
    a + b + c = c₀ ∧
      a * x + b * y + c * z = c₁ ∧
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = c₂ := by
  dsimp only [primitiveMomentWeight]
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hxz' : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hyz' : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have hyx' : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hzx' : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  have hzy' : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  refine ⟨?_, ?_, ?_⟩
  all_goals
    field_simp [hxy', hxz', hyz', hyx', hzx', hzy']
    ring

/-- A lower bound on the two reciprocal-frequency gaps controls the
absolute correction weight uniformly over all choices of the data. -/
theorem norm_primitiveMomentWeight_le (c₀ c₁ c₂ x y z : ℂ) (ρ η : ℝ)
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hy : ‖y‖ ≤ ρ) (hz : ‖z‖ ≤ ρ)
    (hxy : η ≤ ‖x - y‖) (hxz : η ≤ ‖x - z‖) :
    ‖primitiveMomentWeight c₀ c₁ c₂ x y z‖ ≤
      (‖c₂‖ + 2 * ρ * ‖c₁‖ + ρ ^ 2 * ‖c₀‖) / η ^ 2 := by
  have hsum : ‖y + z‖ ≤ 2 * ρ := calc
    ‖y + z‖ ≤ ‖y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ ρ + ρ := add_le_add hy hz
    _ = 2 * ρ := (two_mul _).symm
  have hprod : ‖y * z‖ ≤ ρ ^ 2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul hy hz (norm_nonneg z) hρ
  have hnum : ‖c₂ - (y + z) * c₁ + y * z * c₀‖ ≤
      ‖c₂‖ + 2 * ρ * ‖c₁‖ + ρ ^ 2 * ‖c₀‖ := calc
    ‖c₂ - (y + z) * c₁ + y * z * c₀‖ ≤
        ‖c₂ - (y + z) * c₁‖ + ‖(y * z) * c₀‖ := norm_add_le _ _
    _ ≤ ‖c₂‖ + ‖(y + z) * c₁‖ + ‖(y * z) * c₀‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖c₂‖ + 2 * ρ * ‖c₁‖ + ρ ^ 2 * ‖c₀‖ := by
      rw [norm_mul (y + z) c₁, norm_mul (y * z) c₀]
      exact add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum (norm_nonneg c₁)))
        (mul_le_mul_of_nonneg_right hprod (norm_nonneg c₀))
  have hden : η ^ 2 ≤ ‖(x - y) * (x - z)‖ := by
    rw [norm_mul, pow_two]
    exact mul_le_mul hxy hxz hη.le (norm_nonneg _)
  rw [primitiveMomentWeight, Complex.norm_div]
  exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans hnum) (pow_pos hη _) hden)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFPrimitiveCorrection
