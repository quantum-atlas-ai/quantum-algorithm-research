module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Absolute errors in a binary occupation-label prefix level
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- The left transition from two absolute box-mass estimates, with a
normalized fallback when both clipped estimates vanish. -/
@[expose]
public noncomputable def occupationPrefixSplit (estimateLeft estimateRight : ℝ) : ℝ :=
  let total := max 0 estimateLeft + max 0 estimateRight
  if 0 < total then max 0 estimateLeft / total else 1 / 2

/-- The estimated split is a probability and exactly partitions the sum
of its two clipped estimates, including when their sum is zero. -/
public theorem occupation_prefix_split_spec (a b : ℝ) :
    0 ≤ occupationPrefixSplit a b ∧ occupationPrefixSplit a b ≤ 1 ∧
      max 0 a = (max 0 a + max 0 b) * occupationPrefixSplit a b := by
  let total := max 0 a + max 0 b
  have ha : 0 ≤ max 0 a := le_max_left _ _
  have hb : 0 ≤ max 0 b := le_max_left _ _
  change 0 ≤ (if 0 < total then max 0 a / total else 1 / 2) ∧
    (if 0 < total then max 0 a / total else 1 / 2) ≤ 1 ∧
    max 0 a = total * (if 0 < total then max 0 a / total else 1 / 2)
  by_cases ht : 0 < total
  · rw [ite_eq_left ht]
    refine ⟨div_nonneg ha ht.le, (div_le_iff₀ ht).2 ?_, ?_⟩
    · change max 0 a ≤ 1 * (max 0 a + max 0 b)
      linarith only [hb]
    · rw [mul_comm total, div_mul_cancel₀ _ ht.ne']
  · rw [ite_eq_right ht]
    have ht0 : total = 0 := le_antisymm (le_of_not_gt ht) (add_nonneg ha hb)
    have hSum : max 0 a + max 0 b = 0 := ht0
    have ha0 : max 0 a = 0 := by linarith only [ha, hb, hSum]
    refine ⟨by norm_num, by norm_num, ?_⟩
    calc
      max 0 a = 0 := ha0
      _ = total * (1 / 2) := by rw [ht0, zero_mul]

private theorem nonnegative_clamp_absolute_error {x y η : ℝ}
    (hx : 0 ≤ x) (h : |x - y| ≤ η) : |x - max 0 y| ≤ η := by
  by_cases hy : 0 ≤ y
  · rw [max_eq_right hy]
    exact h
  · rw [max_eq_left (le_of_not_ge hy), sub_zero, abs_of_nonneg hx]
    have hxy := (abs_le.mp h).2
    linarith only [hxy, le_of_not_ge hy]

/-- A clipped child pair adds at most two absolute mass tolerances to
the parent's propagated (L¹) error. The bound also applies to empty
boxes and to estimates whose sum differs from the true parent mass. -/
public theorem occupation_prefix_child_pair_l1_le (parent proposal left estimateLeft estimateRight η : ℝ)
    (hLeft : 0 ≤ left) (hRight : 0 ≤ parent - left)
    (hEstimateLeft : |left - estimateLeft| ≤ η)
    (hEstimateRight : |parent - left - estimateRight| ≤ η) :
    let u := occupationPrefixSplit estimateLeft estimateRight
    |left - proposal * u| + |parent - left - proposal * (1 - u)| ≤
      |parent - proposal| + 2 * η := by
  let u := occupationPrefixSplit estimateLeft estimateRight
  let a := max 0 estimateLeft
  let b := max 0 estimateRight
  have ⟨hu0, hu1, hScale⟩ :
      0 ≤ u ∧ u ≤ 1 ∧ a = (a + b) * u :=
    occupation_prefix_split_spec estimateLeft estimateRight
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hA : |left - a| ≤ η := nonnegative_clamp_absolute_error hLeft hEstimateLeft
  have hB : |parent - left - b| ≤ η := nonnegative_clamp_absolute_error hRight hEstimateRight
  have hBalance : left - parent * u =
      (1 - u) * (left - a) - u * (parent - left - b) := by
    calc
      _ = left - parent * u - (a - (a + b) * u) := by
        rw [← hScale, sub_self, sub_zero]
      _ = _ := by ring
  have hDefect : |left - parent * u| ≤ η := by
    rw [hBalance]
    calc
      _ ≤ |(1 - u) * (left - a)| + |u * (parent - left - b)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le ((1 - u) * (left - a)) 0 (u * (parent - left - b))
      _ = (1 - u) * |left - a| + u * |parent - left - b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1u, abs_of_nonneg hu0]
      _ ≤ (1 - u) * η + u * η :=
        add_le_add (mul_le_mul_of_nonneg_left hA h1u) (mul_le_mul_of_nonneg_left hB hu0)
      _ = η := by ring
  have hFirst : |left - proposal * u| ≤ η + |parent - proposal| * u := by
    rw [show left - proposal * u = (left - parent * u) + (parent - proposal) * u by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hu0]
    exact add_le_add hDefect le_rfl
  have hSecond : |parent - left - proposal * (1 - u)| ≤
      η + |parent - proposal| * (1 - u) := by
    rw [show parent - left - proposal * (1 - u) =
      -(left - parent * u) + (parent - proposal) * (1 - u) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg h1u]
    exact add_le_add hDefect le_rfl
  calc
    _ ≤ (η + |parent - proposal| * u) + (η + |parent - proposal| * (1 - u)) :=
      add_le_add hFirst hSecond
    _ = _ := by ring

/-- Across an entire prefix level the previous (L¹) discrepancy
propagates with coefficient one. The remaining charge counts prefixes,
without requiring a positive lower bound on any prefix probability. -/
public theorem occupation_prefix_level_l1_le {I : Type*} [Fintype I]
    (parent proposal left estimateLeft estimateRight : I → ℝ) (η : ℝ)
    (hLeft : ∀ i, 0 ≤ left i) (hRight : ∀ i, 0 ≤ parent i - left i)
    (hEstimateLeft : ∀ i, |left i - estimateLeft i| ≤ η)
    (hEstimateRight : ∀ i, |parent i - left i - estimateRight i| ≤ η) :
    (∑ i, let u := occupationPrefixSplit (estimateLeft i) (estimateRight i)
      |left i - proposal i * u| + |parent i - left i - proposal i * (1 - u)|) ≤
      (∑ i, |parent i - proposal i|) + 2 * (Fintype.card I : ℝ) * η := by
  calc
    _ ≤ ∑ i, (|parent i - proposal i| + 2 * η) :=
      Finset.sum_le_sum fun i _ => occupation_prefix_child_pair_l1_le
        (parent i) (proposal i) (left i) (estimateLeft i) (estimateRight i) η
        (hLeft i) (hRight i) (hEstimateLeft i) (hEstimateRight i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end QuantumAlgorithmResearch.NsdeWiener
