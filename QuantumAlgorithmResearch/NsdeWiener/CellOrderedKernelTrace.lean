module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Ring

/-!

# Increasing-cell sums for separated kernel cycles

Each ordered time group contributes a scalar weight for its cell.
The sum over strictly increasing cells admits a single prefix sweep.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- Evaluate the sum of products over strictly increasing cell
indices. The last time group is stored first in the list. -/
public noncomputable def orderedCellProduct : List (ℕ → ℝ) → ℕ → ℝ
  | [], _ => 1
  | weight :: previous, count =>
      ∑ i ∈ Finset.range count, weight i * orderedCellProduct previous i

/-- For a nonempty list of time groups, the new last cell either is
unused or receives the last group. Previous groups use only the
strict prefix, so one cell cannot get two different groups. -/
public theorem ordered_cell_product_prefix (weight : ℕ → ℝ)
    (previous : List (ℕ → ℝ)) (count : ℕ) :
    orderedCellProduct (weight :: previous) (count + 1) =
      orderedCellProduct (weight :: previous) count +
        weight count * orderedCellProduct previous count := by
  simp only [orderedCellProduct, Finset.sum_range_succ]

/-- One expanded mode choice of a four-cycle with increasing
distinct cells is exactly an increasing-cell product. The closing
edge uses the same earlier-to-later factor convention as the other
three edges of the symmetric kernel. -/
public theorem ordered_four_cycle_component_eq {R : Type*} (left right : R → ℕ → ℝ)
    (a b c d : R) (count : ℕ) :
    (∑ l ∈ Finset.range count, ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k,
      ∑ i ∈ Finset.range j,
        (left a i * right a j) * (left b j * right b k) *
          (left c k * right c l) * (left d i * right d l)) =
      orderedCellProduct
        [fun l => right c l * right d l, fun k => right b k * left c k,
          fun j => right a j * left b j, fun i => left a i * left d i] count := by
  simp only [orderedCellProduct, Finset.mul_sum, mul_one]
  exact Finset.sum_congr rfl (fun _ _ =>
    Finset.sum_congr rfl (fun _ _ =>
      Finset.sum_congr rfl (fun _ _ =>
        Finset.sum_congr rfl (fun _ _ => by ring))))

end QuantumAlgorithmResearch.NsdeWiener
