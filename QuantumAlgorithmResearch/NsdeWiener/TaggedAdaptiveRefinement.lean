module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Finite costs and radius failures for tagged adaptive refinement

Quadratic sublevel masses pay linear refinement work in each dyadic
annulus and pay the deepest refinement on the inner branch. Even when
refined anchors depend on their coarse labels, a shellwise twelfth moment
bounds the total mass that can cross the required radius threshold.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators Classical

/-- Dyadic outer refinement and the deepest inner branch have bounded
expected work under a quadratic small-ball envelope. Input work is charged
at its selected value on each record. -/
public theorem tagged_adaptive_refinement_work_le
    {ι : Type*} (outer inner : Finset ι) (band : ι → ℕ) (depth : ℕ)
    (weight work : ι → ℝ) (base massCap : ℝ)
    (hbase : 0 ≤ base) (hcap : 0 ≤ massCap)
    (hweight : ∀ i, 0 ≤ weight i)
    (hcover : ∀ i ∈ outer, band i ≤ depth)
    (houterWork : ∀ i ∈ outer, work i ≤ base * (2 : ℝ) ^ band i)
    (hinnerWork : ∀ i ∈ inner, work i ≤ base * (4 : ℝ) ^ depth)
    (houterMass : ∀ j ≤ depth,
      (∑ i ∈ outer.filter (fun i => band i = j), weight i) ≤
        massCap * (1 / 4 : ℝ) ^ j)
    (hinnerMass : (∑ i ∈ inner, weight i) ≤ massCap * (1 / 4 : ℝ) ^ depth) :
    (∑ i ∈ outer, weight i * work i) + (∑ i ∈ inner, weight i * work i) ≤
      3 * massCap * base := by
  have hMaps : ∀ i ∈ outer, band i ∈ Finset.range (depth + 1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hcover i hi))
  have hShell (j : ℕ) (hj : j ∈ Finset.range (depth + 1)) :
      (∑ i ∈ outer.filter (fun i => band i = j), weight i * work i) ≤
        (massCap * base) * (1 / 2 : ℝ) ^ j := by
    calc
      _ ≤ ∑ i ∈ outer.filter (fun i => band i = j), weight i * (base * (2 : ℝ) ^ j) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hio, hib⟩ := Finset.mem_filter.mp hi
        apply mul_le_mul_of_nonneg_left _ (hweight i)
        simpa only [hib] using houterWork i hio
      _ = (∑ i ∈ outer.filter (fun i => band i = j), weight i) *
          (base * (2 : ℝ) ^ j) := by rw [Finset.sum_mul]
      _ ≤ (massCap * (1 / 4 : ℝ) ^ j) * (base * (2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_right (houterMass j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (by positivity)
      _ = (massCap * base) * ((1 / 4 : ℝ) ^ j * (2 : ℝ) ^ j) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  have hGeom : (∑ j ∈ Finset.range (depth + 1), (1 / 2 : ℝ) ^ j) ≤ 2 := by
    have hIdentity :=
      geom_sum_mul_of_le_one (x := (1 / 2 : ℝ)) (by norm_num) (depth + 1)
    have hPower : 0 ≤ (1 / 2 : ℝ) ^ (depth + 1) := by positivity
    linarith only [hIdentity, hPower]
  have hOuter : (∑ i ∈ outer, weight i * work i) ≤ 2 * (massCap * base) := by
    calc
      _ = ∑ j ∈ Finset.range (depth + 1),
          ∑ i ∈ outer.filter (fun i => band i = j), weight i * work i :=
        (Finset.sum_fiberwise_of_maps_to hMaps (fun i => weight i * work i)).symm
      _ ≤ ∑ j ∈ Finset.range (depth + 1), (massCap * base) * (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum hShell
      _ = (massCap * base) * ∑ j ∈ Finset.range (depth + 1), (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
      _ ≤ (massCap * base) * 2 := mul_le_mul_of_nonneg_left hGeom (mul_nonneg hcap hbase)
      _ = _ := mul_comm _ _
  have hInner : (∑ i ∈ inner, weight i * work i) ≤ massCap * base := by
    calc
      _ ≤ ∑ i ∈ inner, weight i * (base * (4 : ℝ) ^ depth) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hinnerWork i hi) (hweight i)
      _ = (∑ i ∈ inner, weight i) * (base * (4 : ℝ) ^ depth) := by rw [Finset.sum_mul]
      _ ≤ (massCap * (1 / 4 : ℝ) ^ depth) * (base * (4 : ℝ) ^ depth) :=
        mul_le_mul_of_nonneg_right hinnerMass (by positivity)
      _ = (massCap * base) * ((1 / 4 : ℝ) ^ depth * (4 : ℝ) ^ depth) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  exact (add_le_add hOuter hInner).trans_eq (by ring)

/-- The total weight of records whose anchor displacement reaches one
quarter of their selected shell radius is bounded by the twelfth moment
times an explicit geometric cost at the smallest shell. -/
public theorem tagged_adaptive_refinement_escape_le
    {ι : Type*} (outer : Finset ι) (band : ι → ℕ) (depth : ℕ)
    (weight displacement : ι → ℝ) (moment : ℝ)
    (hmoment : 0 ≤ moment) (hweight : ∀ i, 0 ≤ weight i)
    (hcover : ∀ i ∈ outer, band i ≤ depth)
    (hbudget : ∀ j ≤ depth,
      (∑ i ∈ outer.filter (fun i => band i = j), weight i * displacement i ^ 12) ≤ moment) :
    (∑ i ∈ outer.filter (fun i => (1 / 4 : ℝ) / (2 : ℝ) ^ band i ≤ displacement i),
      weight i) ≤ 2 * (4 : ℝ) ^ 12 * moment * (4096 : ℝ) ^ depth := by
  let bad := outer.filter (fun i => (1 / 4 : ℝ) / (2 : ℝ) ^ band i ≤ displacement i)
  have hMaps : ∀ i ∈ bad, band i ∈ Finset.range (depth + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hcover i (Finset.mem_filter.mp hi).1))
  have hShell (j : ℕ) (hj : j ∈ Finset.range (depth + 1)) :
      (∑ i ∈ bad.filter (fun i => band i = j), weight i) ≤
        ((4 : ℝ) ^ 12 * moment) * (4096 : ℝ) ^ j := by
    have hsubset : bad.filter (fun i => band i = j) ⊆ outer.filter (fun i => band i = j) := by
      intro i hi
      obtain ⟨hib, hband⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hib).1, hband⟩
    have hprob (i : ι) (hi : i ∈ bad.filter (fun i => band i = j)) :
        weight i ≤ weight i * displacement i ^ 12 * (4 * (2 : ℝ) ^ j) ^ 12 := by
      obtain ⟨hib, hband⟩ := Finset.mem_filter.mp hi
      have hcross := (Finset.mem_filter.mp hib).2
      rw [hband] at hcross
      have hprod := (div_le_iff₀ (show 0 < (2 : ℝ) ^ j by positivity)).mp hcross
      have hscale : (1 : ℝ) ≤ displacement i * (4 * (2 : ℝ) ^ j) := by
        calc
          _ = 4 * (1 / 4 : ℝ) := by norm_num
          _ ≤ 4 * (displacement i * (2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
          _ = _ := by ring
      have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hscale 12
      have hweighted := mul_le_mul_of_nonneg_left hpow (hweight i)
      simpa only [one_pow, mul_one, mul_pow, mul_assoc] using hweighted
    calc
      _ ≤ ∑ i ∈ bad.filter (fun i => band i = j),
          weight i * displacement i ^ 12 * (4 * (2 : ℝ) ^ j) ^ 12 :=
        Finset.sum_le_sum hprob
      _ ≤ ∑ i ∈ outer.filter (fun i => band i = j),
          weight i * displacement i ^ 12 * (4 * (2 : ℝ) ^ j) ^ 12 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun i _ _ => mul_nonneg (mul_nonneg (hweight i) (by positivity)) (by positivity))
      _ = (∑ i ∈ outer.filter (fun i => band i = j), weight i * displacement i ^ 12) *
          (4 * (2 : ℝ) ^ j) ^ 12 := by rw [Finset.sum_mul]
      _ ≤ moment * (4 * (2 : ℝ) ^ j) ^ 12 :=
        mul_le_mul_of_nonneg_right (hbudget j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (by positivity)
      _ = _ := by
        have hPower : ((2 : ℝ) ^ j) ^ 12 = (4096 : ℝ) ^ j := by
          rw [← pow_mul, Nat.mul_comm j 12, pow_mul] <;> norm_num
        rw [mul_pow 4, hPower]
        ring
  have hGeom : (∑ j ∈ Finset.range (depth + 1), (4096 : ℝ) ^ j) ≤
      2 * (4096 : ℝ) ^ depth := by
    have hIdentity := geom_sum_mul (4096 : ℝ) (depth + 1)
    rw [pow_succ] at hIdentity
    have hPower : 0 ≤ (4096 : ℝ) ^ depth := by positivity
    linarith only [hIdentity, hPower]
  change (∑ i ∈ bad, weight i) ≤ _
  calc
    _ = ∑ j ∈ Finset.range (depth + 1), ∑ i ∈ bad.filter (fun i => band i = j), weight i :=
      (Finset.sum_fiberwise_of_maps_to hMaps weight).symm
    _ ≤ ∑ j ∈ Finset.range (depth + 1), ((4 : ℝ) ^ 12 * moment) * (4096 : ℝ) ^ j :=
      Finset.sum_le_sum hShell
    _ = ((4 : ℝ) ^ 12 * moment) * ∑ j ∈ Finset.range (depth + 1), (4096 : ℝ) ^ j := by
      rw [Finset.mul_sum]
    _ ≤ ((4 : ℝ) ^ 12 * moment) * (2 * (4096 : ℝ) ^ depth) :=
      mul_le_mul_of_nonneg_left hGeom (mul_nonneg (by positivity) hmoment)
    _ = _ := by ring

end QuantumAlgorithmResearch.NsdeWiener
