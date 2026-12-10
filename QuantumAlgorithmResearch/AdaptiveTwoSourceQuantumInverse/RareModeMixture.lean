module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!

# Second moments and query charges for rare-mode mixtures

The entrywise mixture identity, nonnegative scalar covariance,
and the expected cost of sampling one mode in a finite band.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open scoped BigOperators
open Finset

/-- Entrywise second moment identity for the weighted corrected output vectors. -/
theorem mixtureEntry {I R : Type} [CommRing R]
    (modes : Finset I) (p : I → R) (baseL baseR : R)
    (x y : I → R) (leftContribution rightContribution : R)
    (hLeft : (∑ j ∈ modes, p j * x j) = leftContribution)
    (hRight : (∑ j ∈ modes, p j * y j) = rightContribution) :
    (1 - ∑ j ∈ modes, p j) * (baseL * baseR) +
        (∑ j ∈ modes, p j * ((baseL + x j) * (baseR + y j))) =
      (baseL + leftContribution) * (baseR + rightContribution) +
        ((∑ j ∈ modes, p j * (x j * y j)) - leftContribution * rightContribution) := by
  have hexpand (j : I) :
      p j * ((baseL + x j) * (baseR + y j)) =
        p j * (baseL * baseR) + baseL * (p j * y j) +
          baseR * (p j * x j) + p j * (x j * y j) := by ring
  simp only [hexpand, sum_add_distrib, ← sum_mul, ← mul_sum, hLeft, hRight]
  ring

/-- The covariance correction is nonnegative in every real test direction. -/
theorem covarianceNonneg {I : Type}
    (modes : Finset I) (p x : I → ℝ) (pNonneg : ∀ j ∈ modes, 0 ≤ p j)
    (sumLeOne : (∑ j ∈ modes, p j) ≤ 1) :
    0 ≤ (∑ j ∈ modes, p j * x j ^ 2) - (∑ j ∈ modes, p j * x j) ^ 2 := by
  let mean := ∑ j ∈ modes, p j * x j
  have h : 0 ≤ (1 - ∑ j ∈ modes, p j) * mean ^ 2 +
      ∑ j ∈ modes, p j * (x j - mean) ^ 2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr sumLeOne) (sq_nonneg _))
      (sum_nonneg fun j hj => mul_nonneg (pNonneg j hj) (sq_nonneg _))
  have aux (j : I) :
      p j * (x j - mean) ^ 2 =
        p j * x j ^ 2 - (2 * mean) * (p j * x j) + p j * mean ^ 2 := by ring
  have hv :
      (1 - ∑ j ∈ modes, p j) * mean ^ 2 + (∑ j ∈ modes, p j * (x j - mean) ^ 2) =
        (∑ j ∈ modes, p j * x j ^ 2) - mean ^ 2 := by
    simp only [aux, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    change (1 - ∑ j ∈ modes, p j) * mean ^ 2 +
        ((∑ j ∈ modes, p j * x j ^ 2) - (2 * mean) * mean +
        (∑ j ∈ modes, p j) * mean ^ 2) = _
    ring
  exact hv ▸ h

/-- A finite dyadic band charge with weights proportional to the singular value. -/
theorem expectedBandCharge {I : Type} (modes : Finset I)
    (s : I → ℝ) (rate : ℝ) (hRate : 0 < rate)
    (positive : ∀ j ∈ modes, 0 < s j) :
    (∑ j ∈ modes, (s j / (4 * rate)) * (1 / (s j * rate))) =
      (modes.card : ℝ) / (4 * rate ^ 2) := by
  calc
    _ = ∑ _j ∈ modes, 1 / (4 * rate ^ 2) := by
      apply sum_congr rfl
      intro j hj
      have hS : s j ≠ 0 := ne_of_gt (positive j hj)
      have hR : rate ≠ 0 := ne_of_gt hRate
      field_simp [hS, hR]
    _ = _ := by simp [div_eq_mul_inv, nsmul_eq_mul]

end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
