module

public import QuantumAlgorithmResearch.NsdeWiener.NodalContrastVariance

import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

/-!
# Strict consumer for the first and last area averages
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerNodalContrastVarianceRegression

open MeasureTheory ProbabilityTheory
open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- The first and last cell of a four-cell block have endpoint
weights equal to one half, the actual weights of affine interpolation
under normalized bridge-area regression. Of the four independent
increments, the two gap increments contribute their full variance. -/
theorem four_cell_area_contrast_gap_floor
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (h : ℝ) (hh : 0 ≤ h)
    (X : ℕ → Ω → ℝ)
    (hX : ∀ k ∈ Finset.range 4, MemLp (X k) 2 μ)
    (hIndep : Set.Pairwise (↑(Finset.range 4) : Set ℕ) fun i j => IndepFun (X i) (X j) μ)
    (hVar : ∀ k ∈ Finset.range 4, variance (X k) μ = h) :
    h * 2 ≤ variance
      (∑ k ∈ Finset.range 4, fun ω => nodalContrastCoefficient (Finset.range 5)
        (fun j => if j < 2 then 1 / 2 else 0)
        (fun j => if 3 ≤ j then 1 / 2 else 0) k * X k ω) μ := by
  let gap : Finset ℕ := {1, 2}
  have hGap : gap ⊆ Finset.range 4 := by
    intro k hk
    change k ∈ ({1, 2} : Finset ℕ) at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have hMass :
      (∑ j ∈ Finset.range 5, (if 3 ≤ j then (1 / 2 : ℝ) else 0)) = 1 := by
    norm_num [Finset.sum_range_succ]
  have hEarly : ∀ k ∈ gap, ∀ j ∈ Finset.range 5, k < j →
      (if j < 2 then (1 / 2 : ℝ) else 0) = 0 := by
    intro k hk j _ hkj
    change k ∈ ({1, 2} : Finset ℕ) at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have h : ¬ j < 2 := by omega
    exact ite_eq_right h
  have hLate : ∀ k ∈ gap, ∀ j ∈ Finset.range 5, j ≤ k →
      (if 3 ≤ j then (1 / 2 : ℝ) else 0) = 0 := by
    intro k hk j _ hjk
    change k ∈ ({1, 2} : Finset ℕ) at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have h : ¬ 3 ≤ j := by omega
    exact ite_eq_right h
  have hFloor := variance_nodal_contrast_ge_gap (Finset.range 5) (Finset.range 4) gap
    (fun j => if j < 2 then 1 / 2 else 0) (fun j => if 3 ≤ j then 1 / 2 else 0)
    h X hh hGap hMass hEarly hLate hX hIndep hVar
  have hCard : gap.card = 2 := by decide
  simpa only [hCard, Nat.cast_ofNat] using hFloor

end QuantumAlgorithmResearchTests.NsdeWienerNodalContrastVarianceRegression
