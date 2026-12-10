module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Inverse-radius control for fifth-order conditional output

Finite sublevel masses bound the tenth inverse-radius moment uniformly in
the number of shells. Cauchy–Schwarz uses this bound without requiring the
conditional residual and the anchor radius to be independent.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- A shell mass law with decay faster than the tenth power of the radius
gives a uniform bound on the weighted tenth inverse-radius moment. -/
public theorem tagged_inverse_tenth_le
    {ι : Type*} (good : Finset ι) (band : ι → ℕ) (levels : ℕ)
    (weight radius : ι → ℝ) (base c decay : ℝ)
    (hbase : 0 < base) (hc : 0 ≤ c) (hdecay : 0 ≤ decay)
    (hratio : 1024 * decay < 1)
    (hweight : ∀ i ∈ good, 0 ≤ weight i)
    (hcover : ∀ i ∈ good, band i < levels)
    (hrad : ∀ i ∈ good, base / (2 : ℝ) ^ (band i + 1) ≤ radius i)
    (hmass : ∀ k < levels,
      (∑ i ∈ good.filter (fun i => band i = k), weight i) ≤ c * decay ^ k) :
    (∑ i ∈ good, weight i * (1 / radius i) ^ 10) ≤
      (2 / base) ^ 10 * c / (1 - 1024 * decay) := by
  let term (i : ι) := weight i * (1 / radius i) ^ 10
  have hgeo : (∑ k ∈ Finset.range levels, (1024 * decay) ^ k) ≤
      1 / (1 - 1024 * decay) := by
    apply (le_div_iff₀ (sub_pos.mpr hratio)).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (mul_nonneg (by norm_num) hdecay) _)
  have hband (k : ℕ) (hk : k ∈ Finset.range levels) :
      (∑ i ∈ good.filter (fun i => band i = k), term i) ≤
        ((2 / base) ^ 10 * c) * (1024 * decay) ^ k := by
    calc
      _ ≤ ∑ i ∈ good.filter (fun i => band i = k),
          weight i * ((2 / base) * (2 : ℝ) ^ k) ^ 10 := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hig, hik⟩ := Finset.mem_filter.mp hi
        have hlower := hrad i hig
        rw [hik] at hlower
        have hpos : 0 < base / (2 : ℝ) ^ (k + 1) := by positivity
        have hinv : 1 / radius i ≤ (2 / base) * (2 : ℝ) ^ k := by
          calc
            _ ≤ 1 / (base / (2 : ℝ) ^ (k + 1)) :=
              div_le_div_of_nonneg_left (by norm_num) hpos hlower
            _ = _ := by rw [div_div_eq_mul_div, one_mul, pow_succ]; ring
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg (by norm_num) (hpos.le.trans hlower)) hinv 10)
          (hweight i hig)
      _ = (∑ i ∈ good.filter (fun i => band i = k), weight i) *
          ((2 / base) * (2 : ℝ) ^ k) ^ 10 := by rw [Finset.sum_mul]
      _ ≤ (c * decay ^ k) * ((2 / base) * (2 : ℝ) ^ k) ^ 10 :=
        mul_le_mul_of_nonneg_right (hmass k (Finset.mem_range.mp hk)) (by positivity)
      _ = _ := by
        have hscale : ((2 : ℝ) ^ k) ^ 10 = (1024 : ℝ) ^ k := by
          rw [← pow_mul, Nat.mul_comm k 10, pow_mul] <;> norm_num
        rw [mul_pow (2 / base), hscale, mul_pow 1024]
        ring
  have hmaps : ∀ i ∈ good, band i ∈ Finset.range levels :=
    fun i hi => Finset.mem_range.mpr (hcover i hi)
  change (∑ i ∈ good, term i) ≤ _
  calc
    _ = ∑ k ∈ Finset.range levels, ∑ i ∈ good.filter (fun i => band i = k), term i :=
      (Finset.sum_fiberwise_of_maps_to hmaps term).symm
    _ ≤ ∑ k ∈ Finset.range levels, ((2 / base) ^ 10 * c) * (1024 * decay) ^ k :=
      Finset.sum_le_sum hband
    _ = ((2 / base) ^ 10 * c) * (∑ k ∈ Finset.range levels, (1024 * decay) ^ k) := by
      rw [Finset.mul_sum]
    _ ≤ ((2 / base) ^ 10 * c) * (1 / (1 - 1024 * decay)) :=
      mul_le_mul_of_nonneg_left hgeo (mul_nonneg (by positivity) hc)
    _ = _ := by rw [mul_one_div]

/-- The square of the expected fifth-order radial remainder is bounded by
the product of the residual tenth moment and the anchor inverse tenth
moment, with the original record weights. -/
public theorem tagged_weighted_fifth_remainder_sq_le
    {ι : Type*} (good : Finset ι) (weight residual radius : ι → ℝ)
    (hweight : ∀ i ∈ good, 0 ≤ weight i) :
    (∑ i ∈ good, weight i * (residual i / radius i) ^ 5) ^ 2 ≤
      (∑ i ∈ good, weight i * residual i ^ 10) *
        (∑ i ∈ good, weight i * (1 / radius i) ^ 10) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul good
  · intro i hi
    exact mul_nonneg (hweight i hi) (by positivity)
  · intro i hi
    exact mul_nonneg (hweight i hi) (by positivity)
  · intro i _
    rw [div_eq_mul_inv, one_div]
    exact le_of_eq (by ring)

end QuantumAlgorithmResearch.NsdeWiener
