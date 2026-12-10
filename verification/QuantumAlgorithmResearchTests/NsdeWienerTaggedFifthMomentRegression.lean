module

public import QuantumAlgorithmResearch.NsdeWiener.TaggedFifthMoment

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict consumer of the fifth-order tagged Taylor budget -/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTaggedFifthMomentRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators Classical

/-- A twenty-four-direction sublevel bound gives a uniform fifth-order
Taylor budget for normed terminal anchors and displacements with their
original record weights, preserving the physical tenth-moment budget. -/
theorem tagged_fifth_remainder_from_twenty_four_directions
    {ι E : Type*} [NormedAddCommGroup E]
    (good : Finset ι) (band : ι → ℕ) (levels : ℕ)
    (weight : ι → ℝ) (anchor terminal : ι → E) (c moment : ℝ)
    (hc : 0 ≤ c) (hmoment : 0 ≤ moment)
    (hweight : ∀ i ∈ good, 0 ≤ weight i)
    (hcover : ∀ i ∈ good, band i < levels)
    (hrad : ∀ i ∈ good, 1 / (2 : ℝ) ^ (band i + 1) ≤ ‖anchor i‖)
    (hupper : ∀ i ∈ good, ‖anchor i‖ ≤ 1 / (2 : ℝ) ^ band i)
    (hball : ∀ k < levels,
      (∑ i ∈ good.filter (fun i => ‖anchor i‖ ≤ 1 / (2 : ℝ) ^ k), weight i) ≤
        c * (1 / 4096 : ℝ) ^ k)
    (hresidual : (∑ i ∈ good, weight i * ‖terminal i - anchor i‖ ^ 10) ≤ moment) :
    (∑ i ∈ good, weight i * (‖terminal i - anchor i‖ / ‖anchor i‖) ^ 5) ^ 2 ≤
      moment * ((4096 / 3 : ℝ) * c) := by
  have hmass (k : ℕ) (hk : k < levels) :
      (∑ i ∈ good.filter (fun i => band i = k), weight i) ≤ c * (1 / 4096 : ℝ) ^ k := by
    have hsubset :
        good.filter (fun i => band i = k) ⊆
          good.filter (fun i => ‖anchor i‖ ≤ 1 / (2 : ℝ) ^ k) := by
      intro i hi
      obtain ⟨hig, hik⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hig, by simpa only [hik] using hupper i hig⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun i hi _ => hweight i (Finset.mem_filter.mp hi).1)).trans (hball k hk)
  have hInverse := tagged_inverse_tenth_le good band levels weight (fun i => ‖anchor i‖)
    1 c (1 / 4096) (by norm_num) hc (by norm_num) (by norm_num)
    hweight hcover hrad hmass
  have hNormalized :
      (∑ i ∈ good, weight i * (1 / ‖anchor i‖) ^ 10) ≤ (4096 / 3 : ℝ) * c := by
    refine hInverse.trans_eq ?_
    norm_num
    ring
  have hTaylor := tagged_weighted_fifth_remainder_sq_le good weight
    (fun i => ‖terminal i - anchor i‖) (fun i => ‖anchor i‖) hweight
  exact hTaylor.trans <| mul_le_mul hresidual hNormalized
    (Finset.sum_nonneg (fun i hi => mul_nonneg (hweight i hi) (by positivity))) hmoment

end QuantumAlgorithmResearchTests.NsdeWienerTaggedFifthMomentRegression
