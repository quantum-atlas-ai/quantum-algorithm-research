module

public import QuantumAlgorithmResearch.NsdeWiener.CellOrderedKernelTrace

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Ordered fourth-trace sector of the rank-two forced-response kernel
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerCellOrderedKernelTraceRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

private noncomputable def rankTwoEdge (left right : Fin 2 → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ a, left a i * right a j

private theorem rankTwoCycle_expand (left right : Fin 2 → ℕ → ℝ) (i j k l : ℕ) :
    rankTwoEdge left right i j * rankTwoEdge left right j k *
        rankTwoEdge left right k l * rankTwoEdge left right i l =
      ∑ q : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        (left q.1 i * right q.1 j) * (left q.2.1 j * right q.2.1 k) *
          (left q.2.2.1 k * right q.2.2.1 l) * (left q.2.2.2 i * right q.2.2.2 l) := by
  simp only [rankTwoEdge, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The sector with four different ordered cells of the rank-two
forced-response cycle is the sum of sixteen prefix-sweep entries.
The kernel has two separated modes on each earlier-to-later edge. -/
theorem forced_rank_two_four_trace_sector
    (left right : Fin 2 → ℕ → ℝ) (count : ℕ) :
    let kernel (i j : ℕ) := ∑ a, left a i * right a j
    (∑ l ∈ Finset.range count, ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k,
      ∑ i ∈ Finset.range j, kernel i j * kernel j k * kernel k l * kernel i l) =
      ∑ q : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        orderedCellProduct
          [fun l => right q.2.2.1 l * right q.2.2.2 l,
           fun k => right q.2.1 k * left q.2.2.1 k,
           fun j => right q.1 j * left q.2.1 j,
           fun i => left q.1 i * left q.2.2.2 i] count := by
  change (∑ l ∈ Finset.range count, ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k,
    ∑ i ∈ Finset.range j, rankTwoEdge left right i j * rankTwoEdge left right j k *
      rankTwoEdge left right k l * rankTwoEdge left right i l) = _
  simp_rw [rankTwoCycle_expand,
    Finset.sum_comm (s := Finset.range _) (t := (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2 × Fin 2)))]
  exact Finset.sum_congr rfl (fun q _ =>
    ordered_four_cycle_component_eq left right q.1 q.2.1 q.2.2.1 q.2.2.2 count)

/-- Appending one cell to the same fourth-trace sector adds just the
mode sum for configurations whose final cell is the appended cell.
The three earlier cells use the previous prefix. -/
theorem forced_rank_two_four_trace_append
    (left right : Fin 2 → ℕ → ℝ) (count : ℕ) :
    let kernel (i j : ℕ) := ∑ a, left a i * right a j
    let sector (m : ℕ) := ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k,
      ∑ i ∈ Finset.range j, kernel i j * kernel j k * kernel k l * kernel i l
    sector (count + 1) = sector count +
      ∑ q : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        (right q.2.2.1 count * right q.2.2.2 count) *
          orderedCellProduct
            [fun k => right q.2.1 k * left q.2.2.1 k,
             fun j => right q.1 j * left q.2.1 j,
             fun i => left q.1 i * left q.2.2.2 i] count := by
  dsimp only
  rw [forced_rank_two_four_trace_sector left right (count + 1),
    forced_rank_two_four_trace_sector left right count]
  simp_rw [ordered_cell_product_prefix, Finset.sum_add_distrib]

end QuantumAlgorithmResearchTests.NsdeWienerCellOrderedKernelTraceRegression
