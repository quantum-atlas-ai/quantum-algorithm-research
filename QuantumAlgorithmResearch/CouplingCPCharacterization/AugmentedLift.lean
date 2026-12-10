import QuantumAlgorithmResearch.CouplingCPCharacterization.AugmentedSource
import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalPhysical
set_option backward.isDefEq.respectTransparency false
/-! # Original augmented lift: old-label dephasing and coherent fresh labels

The following identity is derived from the unchanged classical source and its
normalized law. It is not a definition of that source by circuit output. No
physical old-label dispatch or finite retry theorem is assumed here.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators Classical

/-- Site labels carry the actual uniform normalization factor. -/
theorem augmented_sourceAmplitude {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (site : Fin n) (x : AugmentedConfig G) :
    General.sourceAmplitude (augmentedGraphStationaryLaw G hn) x =
      General.sourceAmplitude (originalGraphStationaryLaw G site) x.1 / (Real.sqrt n : ℂ) := by
  unfold General.sourceAmplitude
  change (Real.sqrt (graphGibbs G x.1 / n) : ℂ) = (Real.sqrt (graphGibbs G x.1) : ℂ) / _
  rw [Real.sqrt_div' _ (Nat.cast_nonneg n)]
  push_cast
  rfl

/-- Uniform site normalization cancels from the four-root ratio, on arbitrary
input and output labels; the original coupling alone enforces old-label equality. -/
theorem augmented_stationary_ratio {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (site : Fin n) (a b x y : AugmentedConfig G) :
    (General.sourceAmplitude (augmentedGraphStationaryLaw G hn) x *
        General.sourceAmplitude (augmentedGraphStationaryLaw G hn) y) /
      (General.sourceAmplitude (augmentedGraphStationaryLaw G hn) a *
        General.sourceAmplitude (augmentedGraphStationaryLaw G hn) b) =
    (General.sourceAmplitude (originalGraphStationaryLaw G site) x.1 *
        General.sourceAmplitude (originalGraphStationaryLaw G site) y.1) /
      (General.sourceAmplitude (originalGraphStationaryLaw G site) a.1 *
        General.sourceAmplitude (originalGraphStationaryLaw G site) b.1) := by
  simp_rw [augmented_sourceAmplitude G hn site]
  have hc : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hn : (0 : ℝ) < n))
  field_simp [General.sourceAmplitude_ne_zero, hc]

private theorem augmented_coefficient {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (a b x y : AugmentedConfig G) :
    (General.sourceAmplitude (augmentedGraphStationaryLaw G hn) x *
        General.sourceAmplitude (augmentedGraphStationaryLaw G hn) y) /
      (General.sourceAmplitude (augmentedGraphStationaryLaw G hn) a *
        General.sourceAmplitude (augmentedGraphStationaryLaw G hn) b) *
      ((augmentedGraphSource G hn).coupling a b x y : ℂ) =
    if a.2 = b.2 then
      ((General.sourceAmplitude (originalGraphStationaryLaw G a.2) x.1 *
          General.sourceAmplitude (originalGraphStationaryLaw G a.2) y.1) /
        (General.sourceAmplitude (originalGraphStationaryLaw G a.2) a.1 *
          General.sourceAmplitude (originalGraphStationaryLaw G a.2) b.1) *
        (originalGraphCoupling G a.2 a.1 b.1 x.1 y.1 : ℂ)) / n
    else 0 := by
  rw [augmented_stationary_ratio G hn a.2]
  change _ * (augmentedGraphCoupling G a b x y : ℂ) = _
  by_cases h : a.2 = b.2
  · simp only [augmentedGraphCoupling, if_pos h, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  · simp [augmentedGraphCoupling, h]

/-- The literal original lift first discards different OLD input-label blocks,
uses their actual selected site, and has coherent fresh output-label entries
1/n. This holds for every complex operator, not just states or diagonal inputs. -/
theorem augmented_weightedLift_eq_blocks {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (x y : AugmentedConfig G) :
    General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A x y =
      (∑ site : Fin n, General.weightedLift (originalGraphSource G site)
        (originalGraphStationaryLaw G site) (fun a b => A (a, site) (b, site)) x.1 y.1) / n := by
  simp only [General.weightedLift, augmented_coefficient, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rfl

/-- Every fresh label pair has the same amplitude coefficient; no output-label
measurement or classical uniform mixture is introduced by the source formula. -/
theorem augmented_weightedLift_output_labels {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (x y : ColouredConfig G) (l k l' k' : Fin n) :
    General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A (x,l) (y,k) =
    General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A (x,l') (y,k') := by
  rw [augmented_weightedLift_eq_blocks, augmented_weightedLift_eq_blocks]

theorem augmented_weightedLift_matrixUnit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (a b x y : ColouredConfig G) (i j l k : Fin n) :
    General.weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn)
      (Matrix.single (a,i) (b,j) 1) (x,l) (y,k) =
    if i = j then
      General.weightedLift (originalGraphSource G i) (originalGraphStationaryLaw G i)
        (Matrix.single a b 1) x y / n else 0 := by
  simp only [General.weightedLift, Matrix.single_apply, ite_and, mul_ite, mul_zero, mul_one]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [augmented_coefficient]
  rfl

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
