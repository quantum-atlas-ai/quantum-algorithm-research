module

public import QuantumAlgorithmResearch.NsdeWiener.OccupationPrefixMass

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Four occupation bins prepared by two successive binary rotations
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerOccupationPrefixMassRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

private theorem positive_amplitude_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ |x - y| := by
  have hsum : 0 ≤ Real.sqrt x + Real.sqrt y :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hdiff : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt x + Real.sqrt y := by
    simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg x),
      abs_of_nonneg (Real.sqrt_nonneg y)] using
      abs_sub_le (Real.sqrt x) 0 (Real.sqrt y)
  calc
    _ = |Real.sqrt x - Real.sqrt y| * |Real.sqrt x - Real.sqrt y| := by
      rw [← sq, sq_abs]
    _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
      mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = |(Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y)| := by
      rw [abs_mul, abs_of_nonneg hsum]
    _ = _ := by
      rw [show (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) =
        (Real.sqrt x) ^ 2 - (Real.sqrt y) ^ 2 by ring, Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The actual four terminal bins of two absolute-mass prefix layers
have squared positive-amplitude error at most six bin tolerances.
The first-layer estimate and two second-layer estimates are computed
independently. -/
theorem occupation_four_bin_positive_amplitude_error
    (firstMass estimateRootLeft estimateRootRight η : ℝ)
    (left estimateLeft estimateRight : Fin 2 → ℝ)
    (hFirst : 0 ≤ firstMass) (hOther : 0 ≤ 1 - firstMass)
    (hRootLeft : |firstMass - estimateRootLeft| ≤ η)
    (hRootRight : |1 - firstMass - estimateRootRight| ≤ η)
    (hLeft : ∀ i, 0 ≤ left i)
    (hRight : ∀ i, 0 ≤ (if i = 0 then firstMass else 1 - firstMass) - left i)
    (hEstimateLeft : ∀ i, |left i - estimateLeft i| ≤ η)
    (hEstimateRight : ∀ i,
      |(if i = 0 then firstMass else 1 - firstMass) - left i - estimateRight i| ≤ η) :
    let root := occupationPrefixSplit estimateRootLeft estimateRootRight
    let parent (i : Fin 2) := if i = 0 then firstMass else 1 - firstMass
    let proposal (i : Fin 2) := if i = 0 then root else 1 - root
    (∑ i, let u := occupationPrefixSplit (estimateLeft i) (estimateRight i)
      (Real.sqrt (left i) - Real.sqrt (proposal i * u)) ^ 2 +
      (Real.sqrt (parent i - left i) - Real.sqrt (proposal i * (1 - u))) ^ 2) ≤ 6 * η := by
  let root := occupationPrefixSplit estimateRootLeft estimateRootRight
  let parent (i : Fin 2) := if i = 0 then firstMass else 1 - firstMass
  let proposal (i : Fin 2) := if i = 0 then root else 1 - root
  have hRoot : |firstMass - root| + |1 - firstMass - (1 - root)| ≤ 2 * η := by
    simpa only [one_mul, sub_self, abs_zero, zero_add] using
      occupation_prefix_child_pair_l1_le 1 1 firstMass estimateRootLeft estimateRootRight η
        hFirst hOther hRootLeft hRootRight
  have hBefore : (∑ i, |parent i - proposal i|) ≤ 2 * η := by
    rw [Fin.sum_univ_two]
    simpa [parent, proposal] using hRoot
  have hAfter := occupation_prefix_level_l1_le parent proposal left estimateLeft estimateRight η
    hLeft hRight hEstimateLeft hEstimateRight
  have hNonneg (i : Fin 2) : 0 ≤ proposal i := by
    have h := occupation_prefix_split_spec estimateRootLeft estimateRootRight
    by_cases hi : i = 0
    · simpa only [proposal, ite_eq_left hi] using h.1
    · simpa only [proposal, ite_eq_right hi] using sub_nonneg.mpr h.2.1
  calc
    _ ≤ ∑ i, let u := occupationPrefixSplit (estimateLeft i) (estimateRight i)
          |left i - proposal i * u| + |parent i - left i - proposal i * (1 - u)| := by
      apply Finset.sum_le_sum
      intro i _
      have hu := occupation_prefix_split_spec (estimateLeft i) (estimateRight i)
      exact add_le_add
        (positive_amplitude_sq_le (hLeft i) (mul_nonneg (hNonneg i) hu.1))
        (positive_amplitude_sq_le (hRight i)
          (mul_nonneg (hNonneg i) (sub_nonneg.mpr hu.2.1)))
    _ ≤ (∑ i, |parent i - proposal i|) + 2 * (Fintype.card (Fin 2) : ℝ) * η := hAfter
    _ ≤ 2 * η + 2 * (Fintype.card (Fin 2) : ℝ) * η := add_le_add hBefore le_rfl
    _ = 6 * η := by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      ring

end QuantumAlgorithmResearchTests.NsdeWienerOccupationPrefixMassRegression
