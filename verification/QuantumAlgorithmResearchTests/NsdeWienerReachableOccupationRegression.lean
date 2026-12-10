module

public import QuantumAlgorithmResearch.NsdeWiener.ReachableOccupation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict consumers for the one-hop innovation kernels
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerReachableOccupationRegression

open QuantumAlgorithmResearch.NsdeWiener MeasureTheory

/-- One intermediate linear coupling yields fifth- and seventh-power
variance bounds for the single and double primitive kernels. -/
theorem one_hop_window_variance_bounds
    (φ : ℝ → ℝ) (gain L : ℝ) (hg : 0 ≤ gain) (hL : 0 ≤ L) (hφ : Continuous φ)
    (h : ∀ t ∈ Set.Icc 0 L, (gain / 2) * t ≤ φ t) :
    (gain ^ 2 * L ^ 5 / 80 ≤
      ∫ t in (0 : ℝ)..L, (∫ v in (0 : ℝ)..t, φ v) ^ 2) ∧
    (gain ^ 2 * L ^ 7 / 1008 ≤
      ∫ t in (0 : ℝ)..L, (∫ v in (0 : ℝ)..t, (∫ u in (0 : ℝ)..v, φ u)) ^ 2) := by
  let f := fun t : ℝ => ∫ v in (0 : ℝ)..t, φ v
  let g := fun t : ℝ => ∫ v in (0 : ℝ)..t, f v
  have hf : Continuous f :=
    intervalIntegral.continuous_primitive (fun a b => hφ.intervalIntegrable a b) 0
  have hgcont : Continuous g :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  have hf_lower (t : ℝ) (ht : t ∈ Set.Icc 0 L) : (gain / 4) * t ^ 2 ≤ f t := by
    have hlocal : ∀ v ∈ Set.Icc 0 t, (gain / 2) * v ^ 1 ≤ φ v := by
      intro v hv
      simpa only [pow_one] using h v ⟨hv.1, hv.2.trans ht.2⟩
    calc
      _ = (gain / 2) * t ^ (1 + 1 : ℕ) / ((1 : ℝ) + 1) := by
        norm_num
        ring
      _ ≤ _ := by
        have hBound := transfer_primitive_ge_monomial φ (gain / 2) t 1 ht.1 hφ hlocal
        simpa only [Nat.cast_one] using hBound
  have hg_lower (t : ℝ) (ht : t ∈ Set.Icc 0 L) : (gain / 12) * t ^ 3 ≤ g t := by
    have hlocal : ∀ v ∈ Set.Icc 0 t, (gain / 4) * v ^ 2 ≤ f v :=
      fun v hv => hf_lower v ⟨hv.1, hv.2.trans ht.2⟩
    calc
      _ = (gain / 4) * t ^ (2 + 1 : ℕ) / ((2 : ℝ) + 1) := by
        norm_num
        ring
      _ ≤ _ := transfer_primitive_ge_monomial f (gain / 4) t 2 ht.1 hf hlocal
  constructor
  · change gain ^ 2 * L ^ 5 / 80 ≤ ∫ t in (0 : ℝ)..L, f t ^ 2
    calc
      _ = (gain / 4) ^ 2 * L ^ (2 * 2 + 1 : ℕ) / (((2 * 2 : ℕ) : ℝ) + 1) := by
        norm_num
        ring
      _ ≤ _ := innovation_variance_ge_monomial f (gain / 4) L 2 (by positivity) hL hf hf_lower
  · change gain ^ 2 * L ^ 7 / 1008 ≤ ∫ t in (0 : ℝ)..L, g t ^ 2
    calc
      _ = (gain / 12) ^ 2 * L ^ (2 * 3 + 1 : ℕ) / (((2 * 3 : ℕ) : ℝ) + 1) := by
        norm_num
        ring
      _ ≤ _ :=
        innovation_variance_ge_monomial g (gain / 12) L 3 (by positivity) hL hgcont hg_lower

end QuantumAlgorithmResearchTests.NsdeWienerReachableOccupationRegression
