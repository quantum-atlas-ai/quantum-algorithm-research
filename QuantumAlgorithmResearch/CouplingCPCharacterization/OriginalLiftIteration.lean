import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalCoalescence
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralWeightedChannel
set_option backward.isDefEq.respectTransparency false
/-! # Powers of the original lift and its own classical pair chain

The initial matrix is the actual stationary diagonal. The entry identity uses
the original stationary-ratio formula, including its reversed quantum indices.
No physical repeated program or arbitrary-input convergence is asserted here.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
open scoped BigOperators Classical
open General

noncomputable def originalGibbsDiagonal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ :=
  Matrix.diagonal (fun x => (augmentedGraphGibbs G x : ℂ))

/-- Powers of the SAME original weighted lift on arbitrary complex matrices. -/
noncomputable def originalLiftIterate {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) : ℕ → Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ →
      Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ
  | 0, A => A
  | m + 1, A => weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn)
      (originalLiftIterate G hn m A)

theorem originalLiftIterate_trace {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    Matrix.trace (originalLiftIterate G hn m A) = Matrix.trace A := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [originalLiftIterate, weightedLift_trace, ih]

theorem originalGibbsDiagonal_trace {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) : Matrix.trace (originalGibbsDiagonal G) = 1 := by
  simpa only [originalGibbsDiagonal, augmentedGraphStationaryLaw, Matrix.trace_diagonal, ← Complex.ofReal_sum,
    Complex.ofReal_one] using congrArg Complex.ofReal (augmentedGraphStationaryLaw G hn).normalized

/-- Exact pair-chain identity, at ALL times (including the old-label t=0
boundary). The stochastic array here is the same C used by the quantum lift. -/
theorem originalLiftIterate_diagonal_entry {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (x y : AugmentedConfig G) :
    originalLiftIterate G hn m (originalGibbsDiagonal G) x y =
      sourceAmplitude (augmentedGraphStationaryLaw G hn) x *
        sourceAmplitude (augmentedGraphStationaryLaw G hn) y *
          ((1 - originalPairSurvival G m x y : ℝ) : ℂ) := by
  let π := augmentedGraphStationaryLaw G hn
  change originalLiftIterate G hn m (originalGibbsDiagonal G) x y =
    sourceAmplitude π x * sourceAmplitude π y * ((1 - originalPairSurvival G m x y : ℝ) : ℂ)
  induction m generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst y
      simp [originalLiftIterate, originalGibbsDiagonal,
        originalPairSurvival, originalPairIterate, ← pow_two, π]
      rfl
    · simp [originalLiftIterate, originalGibbsDiagonal,
        originalPairSurvival, originalPairIterate, h]
  | succ m ih =>
    have term (a b : AugmentedConfig G) :
        (sourceAmplitude π x * sourceAmplitude π y / (sourceAmplitude π a * sourceAmplitude π b)) *
          (augmentedGraphCoupling G a b x y : ℂ) *
          (sourceAmplitude π a * sourceAmplitude π b * ((1 - originalPairSurvival G m a b : ℝ) : ℂ)) =
        sourceAmplitude π x * sourceAmplitude π y *
          ((augmentedGraphCoupling G a b x y * (1 - originalPairSurvival G m a b) : ℝ) : ℂ) := by
      push_cast
      field_simp [sourceAmplitude_ne_zero]
    have hsum : (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G,
        augmentedGraphCoupling G a b x y * (1 - originalPairSurvival G m a b)) =
          1 - originalPairSurvival G (m + 1) x y := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [show (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G,
        augmentedGraphCoupling G a b x y) = 1 from General.source_coupling_sum (S := augmentedGraphSource G hn) x y]
      rfl
    change (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G,
      (sourceAmplitude π x * sourceAmplitude π y / (sourceAmplitude π a * sourceAmplitude π b)) *
        (augmentedGraphCoupling G a b x y : ℂ) *
        originalLiftIterate G hn m (originalGibbsDiagonal G) a b) = _
    simp_rw [ih, term]
    simp only [← Finset.mul_sum, ← Complex.ofReal_sum, hsum]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
