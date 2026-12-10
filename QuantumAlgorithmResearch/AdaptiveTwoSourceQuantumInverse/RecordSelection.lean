module

public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.QueryBudget
public import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.GridInterpolation
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!

# Record overlap and endpoint separation
-/

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open Finset
open scoped BigOperators

public section

variable {Y : Type} [DecidableEq Y]

/-- Two good events overlap in at least the sum of their masses minus the total mass. -/
private theorem overlap_mass (smooth rough : Finset Y) (mass : Y → ℝ)
    (hTotal : ∑ y ∈ smooth ∪ rough, mass y ≤ 1)
    (hSmooth : 5 / 8 ≤ ∑ y ∈ smooth, mass y)
    (hRough : 2 / 3 ≤ ∑ y ∈ rough, mass y) :
    7 / 24 ≤ ∑ y ∈ smooth ∩ rough, mass y := by
  have h := Finset.sum_union_inter (f := mass) (s₁ := smooth) (s₂ := rough)
  linarith

/-- An endpoint distribution assigns mass at least one twelfth to records with enough good grid
nodes to interpolate individually. -/
theorem enough_records_for_interpolation {I : Type*}
    (grid : Finset I) (n : ℕ) (hGrid : grid.card = 12 * (n + 1))
    (smooth : I → Finset Y) (rough : Finset Y) (mass : Y → ℝ)
    (hNonneg : ∀ y, 0 ≤ mass y)
    (hTotal : ∀ i ∈ grid, ∑ y ∈ smooth i ∪ rough, mass y ≤ 1)
    (hSmooth : ∀ i ∈ grid, 5 / 8 ≤ ∑ y ∈ smooth i, mass y)
    (hRough : 2 / 3 ≤ ∑ y ∈ rough, mass y) :
    1 / 12 ≤ ∑ y ∈ rough.filter (fun y => n + 1 ≤
      (grid.filter fun i => y ∈ smooth i).card), mass y := by
  classical
  let count (y : Y) := (grid.filter fun i => y ∈ smooth i).card
  let good := rough.filter (fun y => n + 1 ≤ count y)
  let bad := rough.filter (fun y => ¬ n + 1 ≤ count y)
  have hRoughTotal : ∑ y ∈ rough, mass y ≤ 1 := by
    obtain ⟨i, hi⟩ : grid.Nonempty := card_pos.mp (by omega)
    exact (sum_le_sum_of_subset_of_nonneg subset_union_right (fun y _ _ => hNonneg y)).trans
      (hTotal i hi)
  have hSwap : (∑ i ∈ grid, ∑ y ∈ smooth i ∩ rough, mass y) =
      ∑ y ∈ rough, (count y : ℝ) * mass y := by
    calc
      _ = ∑ i ∈ grid, ∑ y ∈ rough, if y ∈ smooth i then mass y else 0 := by
        apply sum_congr rfl
        intro i hi
        rw [← sum_filter, inter_comm]
        rfl
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y hy
        rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hLower : (grid.card : ℝ) * (7 / 24) ≤ ∑ y ∈ rough, (count y : ℝ) * mass y := by
    rw [← hSwap]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum fun i hi => overlap_mass (smooth i) rough mass
        (hTotal i hi) (hSmooth i hi) hRough :
          (∑ _i ∈ grid, (7 / 24 : ℝ)) ≤ ∑ i ∈ grid, ∑ y ∈ smooth i ∩ rough, mass y)
  have hUpper : (∑ y ∈ rough, (count y : ℝ) * mass y) ≤
      (grid.card : ℝ) * (∑ y ∈ good, mass y) + (n + 1 : ℝ) := by
    have hPartition : good ∪ bad = rough := by
      ext y
      simp only [good, bad, mem_union, mem_filter]
      tauto
    have hDisjoint : Disjoint good bad := by
      rw [disjoint_left]
      intro y hy hy'
      exact (mem_filter.mp hy').2 (mem_filter.mp hy).2
    rw [← hPartition, sum_union hDisjoint]
    calc
      _ ≤ (∑ y ∈ good, (grid.card : ℝ) * mass y) +
          ∑ y ∈ bad, (n + 1 : ℝ) * mass y := by
        apply add_le_add
        · exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_filter_le grid (fun i => y ∈ smooth i)) (hNonneg y)
        · apply sum_le_sum
          intro y hy
          apply mul_le_mul_of_nonneg_right _ (hNonneg y)
          have h := (mem_filter.mp hy).2
          exact_mod_cast (le_of_lt (Nat.lt_of_not_ge h))
      _ ≤ _ := by
        rw [← mul_sum, ← mul_sum]
        apply add_le_add_right
        have hBad : ∑ y ∈ bad, mass y ≤ 1 :=
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ =>
            hNonneg y)).trans hRoughTotal
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hBad (show 0 ≤ (n + 1 : ℝ) by positivity)
  have hN : (grid.card : ℝ) = 12 * (n + 1) := by exact_mod_cast hGrid
  have hPos : 0 < (grid.card : ℝ) := by rw [hN]; positivity
  apply (mul_le_mul_iff_of_pos_left hPos).1
  linarith only [hLower.trans hUpper, hN]

/-- The hybrid bound for an endpoint pair gives inverse-square cost in the cube-root noise
parameter. -/
theorem endpoint_pair_query_lower
    (d C β : ℝ) (Q : ℕ) (dist : ℕ → ℝ) (hd : 0 < d) (hC : 0 < C)
    (hStart : dist 0 ≤ 0)
    (hStep : ∀ i, dist (i + 1) ≤ dist i + C * d ^ 3)
    (hSignal : β * d ≤ dist Q) :
    β / C ≤ d ^ 2 * Q := by
  have h := weightedHybrid dist (fun _ => 1) (C * d ^ 3) hStart
    (by simpa using hStep) Q
  rw [sum_const, card_range, nsmul_eq_mul, mul_one] at h
  exact expectedStateRate d C β Q (dist Q) hd hC hSignal h

omit [DecidableEq Y] in
/-- Recordwise interpolation forces a lower bound on the combined smooth-data and Taylor
errors whenever successful endpoint records have mass at least one twelfth. -/
theorem endpoint_extrapolation_necessary (good : Finset Y) (n : ℕ) (hn : 0 < n)
    (nodes : Y → Fin (n + 1) ↪o Fin (12 * (n + 1))) (R endpoint α β W E : ℝ)
    (hR : 0 ≤ R) (he : |endpoint| ≤ R) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (mass window remainder : Y → ℝ) (score : Y → ℝ → ℝ) (P : Y → Polynomial ℝ)
    (hMass : 1 / 12 ≤ ∑ y ∈ good, mass y)
    (hWindow : ∀ y ∈ good, 0 ≤ window y)
    (hRest : ∀ y ∈ good, 0 ≤ remainder y)
    (hPoly : ∀ y ∈ good, (P y).degree < (n + 1 : ℕ))
    (hFine : ∀ y ∈ good, ∀ j, |score y (interpolationGrid n (nodes y j))| ≤ α * window y)
    (hAtNode : ∀ y ∈ good, ∀ j,
      |score y (interpolationGrid n (nodes y j)) -
        (P y).eval (interpolationGrid n (nodes y j))| ≤ remainder y)
    (hAtEndpoint : ∀ y ∈ good, |score y endpoint - (P y).eval endpoint| ≤ remainder y)
    (hSignal : ∀ y ∈ good, β * mass y ≤ score y endpoint)
    (hW : ∑ y ∈ good, window y ≤ W) (hE : ∑ y ∈ good, remainder y ≤ E) :
    let D := (24 * Real.exp 1 * (R + 1)) ^ n
    β / 12 ≤ D * α * W + (D + 1) * E := by
  let D := (24 * Real.exp 1 * (R + 1)) ^ n
  change β / 12 ≤ D * α * W + (D + 1) * E
  apply le_of_not_gt
  intro hh
  refine extrapolationContradiction good mass (fun y => score y endpoint)
    window remainder α β D W E hMass hβ hα (by positivity) hSignal ?_ hW hE hh
  intro y hy
  have hNodes (j : Fin (n + 1)) :
      |(P y).eval (interpolationGrid n (nodes y j))| ≤ α * window y + remainder y := by
    let z := interpolationGrid n (nodes y j)
    calc
      |(P y).eval z| = |score y z - (score y z - (P y).eval z)| := by rw [sub_sub_cancel]
      _ ≤ |score y z| + |score y z - (P y).eval z| := abs_sub _ _
      _ ≤ _ := add_le_add (hFine y hy j) (hAtNode y hy j)
  have hP := grid_polynomial_eval_bound n hn (nodes y) R endpoint
    (α * window y + remainder y) hR he
    (add_nonneg (mul_nonneg hα (hWindow y hy)) (hRest y hy)) (P y) (hPoly y hy) hNodes
  have hScore := le_abs_self (score y endpoint - (P y).eval endpoint)
  change |(P y).eval endpoint| ≤ D * (α * window y + remainder y) at hP
  linarith only [hP, hScore.trans (hAtEndpoint y hy), le_abs_self ((P y).eval endpoint)]

end
end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
