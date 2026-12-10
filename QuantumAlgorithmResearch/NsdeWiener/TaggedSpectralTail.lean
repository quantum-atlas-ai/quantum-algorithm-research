module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Two-copy area and stable Schmidt truncation

A real qubit mixture has a determinant given by the squared area of two
independent weighted directions. A two-copy moment controls its normalized
area without a positive lower bound on the lengths of all vectors.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators Classical

/-- Twice the determinant of the planar weighted direction Gram matrix is
the expected square of the area formed by two independent directions. -/
public theorem tagged_direction_mixture_det_twice
    {ι : Type*} [Fintype ι] (weight x y : ι → ℝ) :
    2 * ((∑ i, weight i * x i ^ 2) * (∑ i, weight i * y i ^ 2) -
      (∑ i, weight i * x i * y i) ^ 2) =
      ∑ i, ∑ j, (weight i * weight j) * (x i * y j - x j * y i) ^ 2 := by
  let a (i : ι) := weight i * x i ^ 2
  let b (i : ι) := weight i * y i ^ 2
  let c (i : ι) := weight i * x i * y i
  calc
    _ = (∑ i, a i) * (∑ j, b j) + (∑ i, b i) * (∑ j, a j) -
        2 * ((∑ i, c i) * (∑ j, c j)) := by
      dsimp only [a, b, c]
      ring
    _ = (∑ i, ∑ j, a i * b j) + (∑ i, ∑ j, b i * a j) -
        2 * (∑ i, ∑ j, c i * c j) := by
      rw [Fintype.sum_mul_sum a b, Fintype.sum_mul_sum b a, Fintype.sum_mul_sum c c]
    _ = ∑ i, ∑ j, (a i * b j + b i * a j - 2 * (c i * c j)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [a, b, c]
      ring

/-- The determinant of the mixture of the actual normalized directions
controls the two-copy unnormalized area by a weighted moment with explicit
radial factors. All radii in this finite form are positive. -/
public theorem tagged_normalized_area_moment_le
    {ι : Type*} [Fintype ι] (weight x y radius : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hrad : ∀ i, 0 < radius i) :
    let det := (∑ i, weight i * (x i / radius i) ^ 2) *
        (∑ i, weight i * (y i / radius i) ^ 2) -
      (∑ i, weight i * (x i / radius i) * (y i / radius i)) ^ 2
    (∑ i, ∑ j, (weight i * weight j) * (x i * y j - x j * y i) ^ 2) ^ 2 ≤
      (2 * det) * ∑ i, ∑ j, (weight i * weight j) * (x i * y j - x j * y i) ^ 2 *
        (radius i * radius j) ^ 2 := by
  intro det
  let raw (k : ι × ι) := (weight k.1 * weight k.2) *
    (x k.1 * y k.2 - x k.2 * y k.1) ^ 2
  let normProduct (k : ι × ι) := (radius k.1 * radius k.2) ^ 2
  have hRaw (k : ι × ι) : 0 ≤ raw k :=
    mul_nonneg (mul_nonneg (hweight k.1) (hweight k.2)) (sq_nonneg _)
  have hNorm (k : ι × ι) : 0 < normProduct k :=
    pow_pos (mul_pos (hrad k.1) (hrad k.2)) _
  have hCS : (∑ k, raw k) ^ 2 ≤
      (∑ k, raw k / normProduct k) * (∑ k, raw k * normProduct k) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    · intro k _
      exact div_nonneg (hRaw k) (hNorm k).le
    · intro k _
      exact mul_nonneg (hRaw k) (hNorm k).le
    · intro k _
      apply le_of_eq
      field_simp [ne_of_gt (hNorm k)] <;> ring
  have hDet : (∑ k, raw k / normProduct k) = 2 * det := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ (tagged_direction_mixture_det_twice weight
      (fun i => x i / radius i) (fun i => y i / radius i)).symm
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [raw, normProduct]
    field_simp [ne_of_gt (hrad i), ne_of_gt (hrad j)] <;> ring
  rw [hDet] at hCS
  simpa only [Fintype.sum_prod_type, raw, normProduct] using hCS

/-- Perturbing squared Schmidt values costs at most their weighted
absolute difference in a small-value cutoff sum. The true cutoff grows by
a factor two, and the squared thresholds can vary by label. -/
public theorem tagged_small_schmidt_mass_transfer
    {ι : Type*} [Fintype ι] (weight reference actual threshold : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hthreshold : ∀ i, 0 ≤ threshold i) :
    (∑ i, weight i * (if actual i ≤ threshold i then actual i else 0)) ≤
      (∑ i, weight i * |actual i - reference i|) +
        ∑ i, weight i * (if reference i ≤ 2 * threshold i then threshold i else 0) := by
  have hLocal (i : ι) :
      (if actual i ≤ threshold i then actual i else 0) ≤
        |actual i - reference i| +
        (if reference i ≤ 2 * threshold i then threshold i else 0) := by
    by_cases ha : actual i ≤ threshold i
    · by_cases hr : reference i ≤ 2 * threshold i
      · rw [if_pos ha, if_pos hr]
        exact ha.trans (le_add_of_nonneg_left (abs_nonneg _))
      · have hgt := lt_of_not_ge hr
        rw [if_pos ha, if_neg hr, abs_of_nonpos (by linarith only [ha, hgt, hthreshold i])]
        linarith only [ha, hgt]
    · rw [if_neg ha]
      exact add_nonneg (abs_nonneg _) (by split <;> simp [hthreshold i])
  calc
    _ ≤ ∑ i, weight i *
        (|actual i - reference i| +
          (if reference i ≤ 2 * threshold i then threshold i else 0)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hLocal i) (hweight i)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib]

end QuantumAlgorithmResearch.NsdeWiener
