import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechOptimizedComparison

/-!
# The even-time comparison constant

The same scale used by the optimized Young estimate now enters only through
its square. This module records the exact coefficient and comparisons without
adding model assumptions or changing the earlier public constants.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def sechEvenComparisonConstant (β K L : ℝ) : ℝ :=
  1 + sechComparisonScale β K L ^ 2

theorem sechEvenComparisonConstant_one_le (β K L : ℝ) :
    1 ≤ sechEvenComparisonConstant β K L := by
  unfold sechEvenComparisonConstant
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem sechEvenComparisonConstant_pos (β K L : ℝ) :
    0 < sechEvenComparisonConstant β K L :=
  lt_of_lt_of_le zero_lt_one (sechEvenComparisonConstant_one_le β K L)

/-- The exact coefficient, valid also at zero incidence. -/
theorem sechEvenComparisonConstant_eq (β K L : ℝ) (hL : 0 ≤ L) :
    sechEvenComparisonConstant β K L =
      1 + (β ^ 2 / 4) * Real.exp (|β| * K / 2) ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2 := by
  rw [sechEvenComparisonConstant, sechComparisonScale_sq β K L hL]

@[simp] theorem sechEvenComparisonConstant_zero_incidence (β K : ℝ) :
    sechEvenComparisonConstant β K 0 = 1 := by
  simp [sechEvenComparisonConstant, sechComparisonScale]

/-- A scalar boundary statement; physical time integration still requires positive beta. -/
@[simp] theorem sechEvenComparisonConstant_zero_beta (K L : ℝ) :
    sechEvenComparisonConstant 0 K L = 1 := by
  simp [sechEvenComparisonConstant, sechComparisonScale]

theorem sechEvenComparisonConstant_neg_beta (β K L : ℝ) :
    sechEvenComparisonConstant (-β) K L = sechEvenComparisonConstant β K L := by
  simp [sechEvenComparisonConstant, sechComparisonScale, incidentGaussianRecoveryConstant]

theorem sechEvenComparisonConstant_mono (β K : ℝ) {L L' : ℝ} (hLL : L ≤ L') :
    sechEvenComparisonConstant β K L ≤ sechEvenComparisonConstant β K L' := by
  have hrec : 0 ≤ incidentGaussianRecoveryConstant β K := by
    unfold incidentGaussianRecoveryConstant
    positivity
  have hs : sechComparisonScale β K L ≤ sechComparisonScale β K L' := by
    unfold sechComparisonScale
    gcongr
  unfold sechEvenComparisonConstant
  have h := sechComparisonScale_nonneg β K L
  gcongr

/-- Removing the linear scale term improves the previous optimized Young constant. -/
theorem sechEvenComparisonConstant_le_optimized (β K L : ℝ) :
    sechEvenComparisonConstant β K L ≤ sechOptimizedComparisonConstant β K L := by
  unfold sechEvenComparisonConstant sechOptimizedComparisonConstant
  have h := sechComparisonScale_nonneg β K L
  nlinarith

theorem sechEvenComparisonConstant_lt_optimized (β K L : ℝ)
    (hs : 0 < sechComparisonScale β K L) :
    sechEvenComparisonConstant β K L < sechOptimizedComparisonConstant β K L := by
  unfold sechEvenComparisonConstant sechOptimizedComparisonConstant
  nlinarith

theorem sechEvenComparisonConstant_le_legacy (β K L : ℝ) (hL : 0 ≤ L) :
    sechEvenComparisonConstant β K L ≤ sechIncidentComparisonConstant β K L :=
  (sechEvenComparisonConstant_le_optimized β K L).trans
    (sechOptimizedComparisonConstant_le_legacy β K L hL)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
