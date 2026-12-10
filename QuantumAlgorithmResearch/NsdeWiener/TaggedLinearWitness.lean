module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Averaging linear witnesses after revealing the first coordinate

A centered revealed innovation keeps the squared energy of an affine
witness. For two independent terminal copies, the conditional variance
contributions to the raw area factor after averaging their first coordinates.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

private theorem finite_centered_affine_second_moment
    {I : Type*} [Fintype I] (weight innovation : I → ℝ) (a b : ℝ)
    (hMass : ∑ i, weight i = 1) (hMean : ∑ i, weight i * innovation i = 0) :
    (∑ i, weight i * (a + b * innovation i) ^ 2) =
      a ^ 2 + b ^ 2 * ∑ i, weight i * innovation i ^ 2 := by
  calc
    _ = ∑ i, (a ^ 2 * weight i + (2 * a * b) * (weight i * innovation i) +
        b ^ 2 * (weight i * innovation i ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hMass, hMean, mul_one,
        mul_zero, add_zero]

/-- A centered scalar innovation preserves the constant energy of a
finite vector of affine witnesses and adds a nonnegative slope term. -/
public theorem tagged_affine_witness_energy
    {I K : Type*} [Fintype I] [Fintype K] (weight innovation : I → ℝ) (intercept slope : K → ℝ)
    (hMass : ∑ i, weight i = 1) (hMean : ∑ i, weight i * innovation i = 0) :
    (∑ i, weight i * (∑ k, (intercept k + slope k * innovation i) ^ 2)) =
      (∑ k, intercept k ^ 2) +
        (∑ k, slope k ^ 2) * ∑ i, weight i * innovation i ^ 2 := by
  let second := ∑ i, weight i * innovation i ^ 2
  calc
    _ = ∑ i, ∑ k, weight i * (intercept k + slope k * innovation i) ^ 2 := by
      simp only [Finset.mul_sum]
    _ = ∑ k, ∑ i, weight i * (intercept k + slope k * innovation i) ^ 2 :=
      Finset.sum_comm
    _ = ∑ k, (intercept k ^ 2 + slope k ^ 2 * second) := by
      apply Finset.sum_congr rfl
      intro k _
      exact finite_centered_affine_second_moment weight innovation _ _ hMass hMean
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]

/-- Independent conditional copies of the terminal pair contribute twice
the product of the first-coordinate second moment and the average remaining
second-coordinate variance to the squared unnormalized area. -/
public theorem tagged_conditioned_area_lower
    {I R : Type*} [Fintype I] [Fintype R]
    (weight x center : I → ℝ) (kernel noise : I → R → ℝ)
    (hw : ∀ i, 0 ≤ weight i)
    (hm : ∀ i, ∑ u, kernel i u = 1)
    (hc : ∀ i, ∑ u, kernel i u * noise i u = 0) :
    2 * (∑ i, weight i * x i ^ 2) * (∑ i, weight i * (∑ u, kernel i u * noise i u ^ 2)) ≤
      ∑ i, ∑ j, (weight i * weight j) *
        (∑ u, ∑ v, (kernel i u * kernel j v) *
          (x i * (center j + noise j v) - x j * (center i + noise i u)) ^ 2) := by
  let variance (i : I) := ∑ u, kernel i u * noise i u ^ 2
  have hCopy (i j : I) :
      (∑ u, ∑ v, (kernel i u * kernel j v) *
        (x i * (center j + noise j v) - x j * (center i + noise i u)) ^ 2) =
      (x i * center j - x j * center i) ^ 2 + x j ^ 2 * variance i + x i ^ 2 * variance j := by
    let d := x i * center j - x j * center i
    calc
      _ = ∑ u, kernel i u * (∑ v, kernel j v *
          ((d + (-x j) * noise i u) + x i * noise j v) ^ 2) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        dsimp only [d]
        ring
      _ = ∑ u, kernel i u * ((d + (-x j) * noise i u) ^ 2 + x i ^ 2 * variance j) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [finite_centered_affine_second_moment (kernel j) (noise j) _ _ (hm j) (hc j)]
      _ = (∑ u, kernel i u * (d + (-x j) * noise i u) ^ 2) + x i ^ 2 * variance j := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hm i, one_mul]
      _ = _ := by
        rw [finite_centered_affine_second_moment (kernel i) (noise i) _ _ (hm i) (hc i)]
        dsimp only [d, variance]
        ring
  have hFactor :
      (∑ i, ∑ j, (weight i * weight j) * (x j ^ 2 * variance i + x i ^ 2 * variance j)) =
        2 * (∑ i, weight i * x i ^ 2) * (∑ i, weight i * variance i) := by
    calc
      _ = ∑ i, ∑ j, ((weight i * variance i) * (weight j * x j ^ 2) +
          (weight i * x i ^ 2) * (weight j * variance j)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (∑ i, weight i * variance i) * (∑ j, weight j * x j ^ 2) +
          (∑ i, weight i * x i ^ 2) * (∑ j, weight j * variance j) := by
        simp only [Finset.sum_add_distrib, ← Fintype.sum_mul_sum]
      _ = _ := by ring
  change 2 * (∑ i, weight i * x i ^ 2) * (∑ i, weight i * variance i) ≤ _
  rw [← hFactor]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [hCopy i j]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
  have hPoint : x j ^ 2 * variance i + x i ^ 2 * variance j ≤
      (x i * center j - x j * center i) ^ 2 + (x j ^ 2 * variance i + x i ^ 2 * variance j) :=
    le_add_of_nonneg_left (sq_nonneg _)
  simpa only [add_assoc] using hPoint

end QuantumAlgorithmResearch.NsdeWiener
