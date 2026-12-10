module

public import QuantumAlgorithmResearch.NsdeWiener.GuardedProjectionWick

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Guarded ordinate variance after output-time projection
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerGuardedProjectionWickRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- After fixing the endpoint normal and fourteen guard normals, the
physical ordinate loses a deterministic linear response, an observed
by hidden bilinear response, and a centered hidden quadratic response.
The finite Wick variance of this actual combination fits within
the operator bound times the sum of deterministic and Gaussian
discarded energies. -/
theorem projected_guarded_ordinate_wick_variance_le
    {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    (tail : K → I → ℝ) (observed hidden : Finset I)
    (initial : K → ℝ) (guardTail : Fin 15 → K → ℝ)
    (z : Fin 15 → ℝ) (bound : ℝ)
    (hDisjoint : Disjoint observed hidden)
    (hOperator : ∀ v : K → ℝ,
      (∑ j, (∑ k, tail k j * v k) ^ 2) ≤ bound ^ 2 * ∑ k, v k ^ 2) :
    let v (k : K) := initial k + ∑ p, z p * guardTail p k
    4 * (∑ j ∈ hidden, (∑ k, tail k j * v k) ^ 2) +
      (4 * (∑ i ∈ observed, ∑ j ∈ hidden, projectedTailGram tail i j ^ 2) +
        2 * (∑ i ∈ hidden, ∑ j ∈ hidden, projectedTailGram tail i j ^ 2)) ≤
      4 * (bound ^ 2 * ((∑ k, v k ^ 2) + ∑ k, ∑ i, tail k i ^ 2)) := by
  let v (k : K) := initial k + ∑ p, z p * guardTail p k
  change 4 * (∑ j ∈ hidden, (∑ k, tail k j * v k) ^ 2) +
    (4 * (∑ i ∈ observed, ∑ j ∈ hidden, projectedTailGram tail i j ^ 2) +
      2 * (∑ i ∈ hidden, ∑ j ∈ hidden, projectedTailGram tail i j ^ 2)) ≤
    4 * (bound ^ 2 * ((∑ k, v k ^ 2) + ∑ k, ∑ i, tail k i ^ 2))
  have hLinear :
      (∑ j ∈ hidden, (∑ k, tail k j * v k) ^ 2) ≤ bound ^ 2 * ∑ k, v k ^ 2 := by
    calc
      _ ≤ ∑ j, (∑ k, tail k j * v k) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hOperator v
  have hWick := projected_tail_wick_blocks_le tail observed hidden bound hDisjoint hOperator
  calc
    _ ≤ 4 * (bound ^ 2 * ∑ k, v k ^ 2) +
        4 * (bound ^ 2 * ∑ k, ∑ i, tail k i ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hLinear (by norm_num)) hWick
    _ = _ := by ring

end QuantumAlgorithmResearchTests.NsdeWienerGuardedProjectionWickRegression
