module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Projected upstream variance on a terminal window

A grid cell average near a scaled noise direction retains half of its
certified gain. Squaring and summing the gains gives a variance bound
without a lower bound on any downstream coordinate.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted squared kernel norms retain a definite fraction of
the variance of a common projected noise direction. -/
public theorem projected_window_energy_ge
    {ι : Type*} (s : Finset ι) (w gain : ι → ℝ) (kernel : ι → E)
    (direction : E) (σ : ℝ) (hσ : 0 ≤ σ) (hdir : σ ≤ ‖direction‖)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ i ∈ s, 0 ≤ gain i)
    (herror : ∀ i ∈ s, ‖kernel i - gain i • direction‖ ≤ gain i * (σ / 2)) :
    (σ ^ 2 / 4) * (∑ i ∈ s, w i * gain i ^ 2) ≤ ∑ i ∈ s, w i * ‖kernel i‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hTriangle : ‖gain i • direction‖ ≤ ‖kernel i‖ + ‖kernel i - gain i • direction‖ := by
    have heq : gain i • direction = kernel i - (kernel i - gain i • direction) := by abel
    calc
      _ = ‖kernel i - (kernel i - gain i • direction)‖ := congrArg norm heq
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg i hi)] at hTriangle
  have hLower : gain i * (σ / 2) ≤ ‖kernel i‖ := by
    nlinarith only [hTriangle, mul_le_mul_of_nonneg_left hdir (hg i hi), herror i hi]
  have hNonneg : 0 ≤ gain i * (σ / 2) :=
    mul_nonneg (hg i hi) (div_nonneg hσ (by norm_num))
  calc
    _ = w i * (gain i * (σ / 2)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNonneg hLower 2) (hw i hi)

end QuantumAlgorithmResearch.NsdeWiener
