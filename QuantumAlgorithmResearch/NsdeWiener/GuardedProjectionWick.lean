module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

# Gram estimates for projected Gaussian response tails

An operator bound for the transpose of the discarded response and
its squared entry sum control the Wick terms of the ordinate tail.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- The Gram matrix of the discarded response associated with the
input-coordinate pair `i,j`. -/
public noncomputable def projectedTailGram {I K : Type*} [Fintype K]
    (tail : K → I → ℝ) (i j : I) : ℝ :=
  ∑ k, tail k j * tail k i

/-- The squared Frobenius norm of the tail Gram is bounded by the
squared operator bound for the adjoint times the discarded energy.
Applying the operator bound to each column gives the mixed norm
estimate even for a rectangular or rank-deficient response. -/
public theorem projected_tail_gram_sq_sum_le
    {I K : Type*} [Fintype I] [Fintype K] (tail : K → I → ℝ) (bound : ℝ)
    (hOperator : ∀ v : K → ℝ,
      (∑ j, (∑ k, tail k j * v k) ^ 2) ≤ bound ^ 2 * ∑ k, v k ^ 2) :
    (∑ i, ∑ j, projectedTailGram tail i j ^ 2) ≤
      bound ^ 2 * ∑ k, ∑ i, tail k i ^ 2 := by
  calc
    _ ≤ ∑ i, bound ^ 2 * (∑ k, tail k i ^ 2) := by
      exact Finset.sum_le_sum fun i _ => hOperator (fun k => tail k i)
    _ = bound ^ 2 * ∑ i, ∑ k, tail k i ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [Finset.sum_comm]

/-- Disjoint observed and hidden rows ensure that the two Wick
blocks fit inside one Frobenius sum. The coefficients four and two
are those of the independent bilinear and centered quadratic terms. -/
public theorem projected_tail_wick_blocks_le
    {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    (tail : K → I → ℝ) (observed hidden : Finset I) (bound : ℝ)
    (hDisjoint : Disjoint observed hidden)
    (hOperator : ∀ v : K → ℝ,
      (∑ j, (∑ k, tail k j * v k) ^ 2) ≤ bound ^ 2 * ∑ k, v k ^ 2) :
    4 * (∑ i ∈ observed, ∑ j ∈ hidden, projectedTailGram tail i j ^ 2) +
      2 * (∑ i ∈ hidden, ∑ j ∈ hidden, projectedTailGram tail i j ^ 2) ≤
      4 * (bound ^ 2 * ∑ k, ∑ i, tail k i ^ 2) := by
  let entryEnergy (i : I) := ∑ j ∈ hidden, projectedTailGram tail i j ^ 2
  have hn (i : I) : 0 ≤ entryEnergy i :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRows :
      (∑ i ∈ observed ∪ hidden, entryEnergy i) ≤
        ∑ i, ∑ j, projectedTailGram tail i j ^ 2 := by
    calc
      _ ≤ ∑ i, entryEnergy i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hn i
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
  change 4 * (∑ i ∈ observed, entryEnergy i) + 2 * (∑ i ∈ hidden, entryEnergy i) ≤ _
  calc
    _ ≤ 4 * ((∑ i ∈ observed, entryEnergy i) + ∑ i ∈ hidden, entryEnergy i) := by
      have hHidden : 0 ≤ ∑ i ∈ hidden, entryEnergy i := Finset.sum_nonneg fun i _ => hn i
      linarith
    _ = 4 * ∑ i ∈ observed ∪ hidden, entryEnergy i := by rw [Finset.sum_union hDisjoint]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hRows.trans (projected_tail_gram_sq_sum_le tail bound hOperator)) (by norm_num)

end QuantumAlgorithmResearch.NsdeWiener
