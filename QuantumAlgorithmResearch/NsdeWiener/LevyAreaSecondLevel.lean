module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!

# The ordered second level of two noncommuting noise operators
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- The second-order word of a two-channel path. The first mixed
integral traverses channel one before channel two, so its coefficient
multiplies the operator of channel two on the left. -/
@[expose]
public noncomputable def levyOrderedSecondLevel {R : Type*} [Ring R] [Algebra ℝ R]
    (K₁ K₂ : R) (u v area : ℝ) : R :=
  ((1 / 2 : ℝ) * u ^ 2) • (K₁ * K₁) +
  ((1 / 2 : ℝ) * v ^ 2) • (K₂ * K₂) +
  ((1 / 2 : ℝ) * u * v + area) • (K₂ * K₁) +
  ((1 / 2 : ℝ) * u * v - area) • (K₁ * K₂)

/-- The ordered second level separates into half the squared first
level and the signed Lévy area multiplying the commutator. -/
public theorem levy_ordered_second_level_eq {R : Type*} [Ring R] [Algebra ℝ R]
    (K₁ K₂ : R) (u v area : ℝ) :
    levyOrderedSecondLevel K₁ K₂ u v area =
      (1 / 2 : ℝ) • ((u • K₁ + v • K₂) * (u • K₁ + v • K₂)) +
        area • (K₂ * K₁ - K₁ * K₂) := by
  simp only [levyOrderedSecondLevel, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, smul_smul]
  module

/-- Reversing the area while retaining the two endpoints changes the
ordered second level by twice the area times the same commutator. -/
public theorem levy_ordered_second_level_area_reversal {R : Type*} [Ring R] [Algebra ℝ R]
    (K₁ K₂ : R) (u v area : ℝ) :
    levyOrderedSecondLevel K₁ K₂ u v area - levyOrderedSecondLevel K₁ K₂ u v (-area) =
      (2 * area) • (K₂ * K₁ - K₁ * K₂) := by
  rw [levy_ordered_second_level_eq K₁ K₂ u v area,
    levy_ordered_second_level_eq K₁ K₂ u v (-area)]
  module

open scoped BigOperators

/-- When the mean of orthogonal defects is self-adjoint, their mean
displacement from the identity is minus half the quadratic defect.
The weights may be unnormalized. -/
public theorem orthogonal_mean_defect_eq {R I : Type*} [Ring R] [StarRing R] [Algebra ℝ R]
    [Fintype I] (D : I → R) (weight : I → ℝ)
    (hOrth : ∀ i, star (D i) * D i = 1)
    (hMean : (∑ i, weight i • star (D i)) = ∑ i, weight i • D i) :
    (∑ i, weight i • (D i - 1)) =
      (-(1 / 2 : ℝ)) • ∑ i, weight i • (star (D i - 1) * (D i - 1)) := by
  have hPoint (i : I) :
      star (D i - 1) * (D i - 1) = -(D i - 1) - (star (D i) - 1) := by
    simp only [star_sub, star_one, sub_mul, mul_sub, mul_one, one_mul, hOrth]
    abel
  have hShift :
      (∑ i, weight i • (star (D i) - 1)) = ∑ i, weight i • (D i - 1) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hMean]
  have hSum :
      (∑ i, weight i • (star (D i - 1) * (D i - 1))) =
        -(∑ i, weight i • (D i - 1)) - (∑ i, weight i • (D i - 1)) := by
    calc
      _ = ∑ i, (-(weight i • (D i - 1)) - weight i • (star (D i) - 1)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hPoint, smul_sub, smul_neg]
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hShift]
  rw [hSum]
  module

end QuantumAlgorithmResearch.NsdeWiener
