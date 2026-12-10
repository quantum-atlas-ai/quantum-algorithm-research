module

public import QuantumAlgorithmResearch.NsdeWiener.TaggedAdaptiveRefinement

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strict consumers for signed tagged refinement -/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTaggedAdaptiveRefinementRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators Classical

/-- The selected cell counts for the actual norm-based dispatch have
linear expected cost, including the deepest inner refinement. -/
theorem signed_refinement_selected_cell_count_le
    {ι E : Type*} [NormedAddCommGroup E]
    (records : Finset ι) (weight : ι → ℝ) (anchor : ι → E)
    (band : ι → ℕ) (depth : ℕ) (cells massCap : ℝ)
    (hcells : 0 ≤ cells) (hcap : 0 ≤ massCap)
    (hweight : ∀ i, 0 ≤ weight i)
    (hall : (∑ i ∈ records, weight i) ≤ massCap)
    (hcover : ∀ i ∈ records, 1 / (2 : ℝ) ^ depth ≤ ‖anchor i‖ → band i ≤ depth)
    (hupper : ∀ i ∈ records, 1 / (2 : ℝ) ^ depth ≤ ‖anchor i‖ →
      0 < band i → ‖anchor i‖ ≤ 2 / (2 : ℝ) ^ band i)
    (hball : ∀ j ≤ depth,
      (∑ i ∈ records.filter (fun i => ‖anchor i‖ ≤ 2 / (2 : ℝ) ^ j), weight i) ≤
        massCap * (1 / 4 : ℝ) ^ j) :
    (∑ i ∈ records.filter (fun i => 1 / (2 : ℝ) ^ depth ≤ ‖anchor i‖),
      weight i * (cells * (2 : ℝ) ^ band i)) +
      (∑ i ∈ records.filter (fun i => ‖anchor i‖ < 1 / (2 : ℝ) ^ depth),
        weight i * (cells * (4 : ℝ) ^ depth)) ≤
      3 * massCap * cells := by
  let outer := records.filter (fun i => 1 / (2 : ℝ) ^ depth ≤ ‖anchor i‖)
  let inner := records.filter (fun i => ‖anchor i‖ < 1 / (2 : ℝ) ^ depth)
  let work (i : ι) := if 1 / (2 : ℝ) ^ depth ≤ ‖anchor i‖ then
    cells * (2 : ℝ) ^ band i else cells * (4 : ℝ) ^ depth
  have hWorkOuter (i : ι) (hi : i ∈ outer) : work i = cells * (2 : ℝ) ^ band i :=
    ite_eq_left (Finset.mem_filter.mp hi).2
  have hWorkInner (i : ι) (hi : i ∈ inner) : work i = cells * (4 : ℝ) ^ depth :=
    ite_eq_right (not_le.mpr (Finset.mem_filter.mp hi).2)
  have hOuterMass (j : ℕ) (hj : j ≤ depth) :
      (∑ i ∈ outer.filter (fun i => band i = j), weight i) ≤
        massCap * (1 / 4 : ℝ) ^ j := by
    by_cases hz : j = 0
    · subst j
      have hsub : outer.filter (fun i => band i = 0) ⊆ records :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hweight i)
      simpa only [pow_zero, mul_one] using hsum.trans hall
    · have hsub : outer.filter (fun i => band i = j) ⊆
          records.filter (fun i => ‖anchor i‖ ≤ 2 / (2 : ℝ) ^ j) := by
        intro i hi
        obtain ⟨hio, hib⟩ := Finset.mem_filter.mp hi
        obtain ⟨hir, hrad⟩ := Finset.mem_filter.mp hio
        have hpos : 0 < band i := by
          rw [hib]
          exact Nat.pos_of_ne_zero hz
        exact Finset.mem_filter.mpr ⟨hir, by simpa only [hib] using hupper i hir hrad hpos⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hweight i)).trans
        (hball j hj)
  have hInnerSubset :
      inner ⊆ records.filter (fun i => ‖anchor i‖ ≤ 2 / (2 : ℝ) ^ depth) := by
    intro i hi
    obtain ⟨hir, hrad⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hir, hrad.le.trans (div_le_div_of_nonneg_right
      (show (1 : ℝ) ≤ 2 by linarith) (by positivity))⟩
  have hInnerMass : (∑ i ∈ inner, weight i) ≤ massCap * (1 / 4 : ℝ) ^ depth :=
    (Finset.sum_le_sum_of_subset_of_nonneg hInnerSubset (fun i _ _ => hweight i)).trans
      (hball depth le_rfl)
  have h := tagged_adaptive_refinement_work_le outer inner band depth weight work
    cells massCap hcells hcap hweight
    (fun i hi => hcover i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
    (fun i hi => (hWorkOuter i hi).le) (fun i hi => (hWorkInner i hi).le)
    hOuterMass hInnerMass
  have hOuterEq :
      (∑ i ∈ outer, weight i * work i) =
        ∑ i ∈ outer, weight i * (cells * (2 : ℝ) ^ band i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hWorkOuter i hi]
  have hInnerEq :
      (∑ i ∈ inner, weight i * work i) =
        ∑ i ∈ inner, weight i * (cells * (4 : ℝ) ^ depth) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hWorkInner i hi]
  rw [hOuterEq, hInnerEq] at h
  exact h

/-- A small refined terminal radius on an outer label forces a large
terminal anchor displacement. The resulting fallback mass is controlled
by the shellwise twelfth moments of the actual normed-space responses. -/
theorem signed_refinement_radius_fallback_mass_le
    {ι E : Type*} [NormedAddCommGroup E]
    (outer : Finset ι) (weight : ι → ℝ) (coarse refined : ι → E)
    (band : ι → ℕ) (depth : ℕ) (moment : ℝ)
    (hmoment : 0 ≤ moment) (hweight : ∀ i, 0 ≤ weight i)
    (hcover : ∀ i ∈ outer, band i ≤ depth)
    (hcoarse : ∀ i ∈ outer, (3 / 4 : ℝ) / (2 : ℝ) ^ band i ≤ ‖coarse i‖)
    (hbudget : ∀ j ≤ depth,
      (∑ i ∈ outer.filter (fun i => band i = j),
        weight i * ‖coarse i - refined i‖ ^ 12) ≤ moment) :
    (∑ i ∈ outer.filter (fun i => ‖refined i‖ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ band i),
      weight i) ≤ 2 * (4 : ℝ) ^ 12 * moment * (4096 : ℝ) ^ depth := by
  have hsubset :
      outer.filter (fun i => ‖refined i‖ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ band i) ⊆
        outer.filter (fun i => (1 / 4 : ℝ) / (2 : ℝ) ^ band i ≤ ‖coarse i - refined i‖) := by
    intro i hi
    obtain ⟨hio, hrad⟩ := Finset.mem_filter.mp hi
    have hlow := hcoarse i hio
    have htriangle : ‖coarse i‖ ≤ ‖coarse i - refined i‖ + ‖refined i‖ := by
      calc
        _ = ‖(coarse i - refined i) + refined i‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    refine Finset.mem_filter.mpr ⟨hio, ?_⟩
    simp only [div_eq_mul_inv] at hlow hrad ⊢
    linarith only [hlow, hrad, htriangle]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun i _ _ => hweight i)).trans
    (tagged_adaptive_refinement_escape_le outer band depth weight
      (fun i => ‖coarse i - refined i‖) moment hmoment hweight hcover hbudget)

end QuantumAlgorithmResearchTests.NsdeWienerTaggedAdaptiveRefinementRegression
