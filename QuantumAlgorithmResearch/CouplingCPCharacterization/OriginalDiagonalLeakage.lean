import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalLiftIteration
set_option backward.isDefEq.respectTransparency false
/-! # Original diagonal-state target leakage from classical coalescence

This bridge concerns T^t(D_pi), not an arbitrary initial density or physical
circuit power. Its target overlap is the actual matrix trace against the
original qsample projector, with no assumed quantum mixing certificate.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical
open General

private theorem target_trace_entries {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) * A) =
      ∑ x, ∑ y, sourceAmplitude (augmentedGraphStationaryLaw G hn) x *
        sourceAmplitude (augmentedGraphStationaryLaw G hn) y * A x y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sourceTarget, sourceAmplitude_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The actual complex target overlap equals one minus the π⊗π average of
the SAME original pair-chain survival, with no transpose ambiguity. -/
theorem originalDiagonal_target_overlap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) :
    Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
      originalLiftIterate G hn m (originalGibbsDiagonal G)) =
      ((1 - ∑ x, ∑ y, augmentedGraphGibbs G x * augmentedGraphGibbs G y *
        originalPairSurvival G m x y : ℝ) : ℂ) := by
  let π := augmentedGraphStationaryLaw G hn
  have hnorm : (∑ x, ∑ y, π.prob x * π.prob y) = 1 := by
    simp_rw [← Finset.mul_sum, π.normalized, mul_one]
    exact π.normalized
  have hsum : (∑ x, ∑ y, π.prob x * π.prob y * (1 - originalPairSurvival G m x y)) =
      1 - ∑ x, ∑ y, π.prob x * π.prob y * originalPairSurvival G m x y := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hnorm]
  rw [target_trace_entries]
  simp_rw [originalLiftIterate_diagonal_entry]
  have term (x y : AugmentedConfig G) :
      sourceAmplitude π x * sourceAmplitude π y *
        (sourceAmplitude π x * sourceAmplitude π y * ((1 - originalPairSurvival G m x y : ℝ) : ℂ)) =
      ((π.prob x * π.prob y * (1 - originalPairSurvival G m x y) : ℝ) : ℂ) := by
    calc
      _ = sourceAmplitude π x ^ 2 * sourceAmplitude π y ^ 2 *
          ((1 - originalPairSurvival G m x y : ℝ) : ℂ) := by ring
      _ = _ := by rw [sourceAmplitude_sq, sourceAmplitude_sq]; push_cast; rfl
  change (∑ x, ∑ y, sourceAmplitude π x * sourceAmplitude π y *
    (sourceAmplitude π x * sourceAmplitude π y * ((1 - originalPairSurvival G m x y : ℝ) : ℂ))) = _
  simp_rw [term]
  simp only [← Complex.ofReal_sum]
  rw [hsum]
  rfl

/-- Exponential target leakage of the stationary DIAGONAL input under powers
of the original lift. This is not yet an arbitrary-density mixing theorem. -/
theorem originalDiagonal_leakage_exp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (m : ℕ) :
    0 ≤ 1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
        originalLiftIterate G hn (m + 1) (originalGibbsDiagonal G))).re ∧
      1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
        originalLiftIterate G hn (m + 1) (originalGibbsDiagonal G))).re ≤
      (n : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ))) := by
  rw [originalDiagonal_target_overlap]
  simp only [Complex.ofReal_re, sub_sub_cancel]
  constructor
  · apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (mul_nonneg ((augmentedGraphStationaryLaw G hn).positive x).le
      ((augmentedGraphStationaryLaw G hn).positive y).le) (originalPairSurvival_bounds G hn _ x y).1
  · let r : ℝ := n * Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ)))
    calc
      _ ≤ ∑ x, ∑ y, augmentedGraphGibbs G x * augmentedGraphGibbs G y * r := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (originalPairSurvival_exp G hdeg hn m x y)
          (mul_nonneg (le_of_lt ((augmentedGraphStationaryLaw G hn).positive x))
            (le_of_lt ((augmentedGraphStationaryLaw G hn).positive y)))
      _ = r := by
        have hs : (∑ x : AugmentedConfig G, augmentedGraphGibbs G x) = 1 :=
          (augmentedGraphStationaryLaw G hn).normalized
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hs, one_mul]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
