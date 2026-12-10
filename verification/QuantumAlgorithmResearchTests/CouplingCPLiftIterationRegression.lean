import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalDiagonalLeakage
import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalLiftPositivity
set_option backward.isDefEq.respectTransparency false
/-! Strict consumers of actual source powers, positivity and D_pi leakage. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPLiftIteration
open QuantumAlgorithmResearch.CouplingCPCharacterization
open FixedAngle General
open scoped BigOperators Classical ComplexOrder

-- The starting diagonal retains genuine old-label distinctions at t=0.
example : originalGibbsDiagonal (⊥ : SimpleGraph (Fin 2))
    (graphVacuum ⊥, 0) (graphVacuum ⊥, 1) = 0 := by
  simp [originalGibbsDiagonal, Matrix.diagonal]

-- The actual Kraus environment has no fresh-output-label tag.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n × Fin 8) (a : AugmentedConfig G) (x : ColouredConfig G) (l k : Fin n) :
    originalAugmentedGram G r a (x,l) = originalAugmentedGram G r a (x,k) := rfl

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b x y : AugmentedConfig G) :
    (∑ r : Fin n × Fin 8, originalAugmentedGram G r a x * originalAugmentedGram G r b y) =
      augmentedGraphCoupling G a b x y := originalAugmentedGram_identity G a b x y

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) :
    weightedLift (augmentedGraphSource G hn) (augmentedGraphStationaryLaw G hn) A =
      ∑ r : Fin n × Fin 8,
        originalAugmentedKraus G hn r * A * (originalAugmentedKraus G hn r).conjTranspose :=
  original_augmented_lift_kraus G hn A

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) :
    (originalLiftIterate G hn m A).PosSemidef ∧
      Matrix.trace (originalLiftIterate G hn m A) = Matrix.trace A :=
  ⟨originalLiftIterate_posSemidef G hn m A hA, originalLiftIterate_trace G hn m A⟩

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (x y : AugmentedConfig G) :
    originalLiftIterate G hn m (originalGibbsDiagonal G) x y =
      sourceAmplitude (augmentedGraphStationaryLaw G hn) x *
        sourceAmplitude (augmentedGraphStationaryLaw G hn) y *
          ((1 - originalPairSurvival G m x y : ℝ) : ℂ) :=
  originalLiftIterate_diagonal_entry G hn m x y

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) :
    (originalLiftIterate G hn m (originalGibbsDiagonal G)).PosSemidef ∧
      Matrix.trace (originalLiftIterate G hn m (originalGibbsDiagonal G)) = 1 :=
  originalDiagonalIterate_density G hn m

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) :
    Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
      originalLiftIterate G hn m (originalGibbsDiagonal G)) =
      ((1 - ∑ x, ∑ y, augmentedGraphGibbs G x * augmentedGraphGibbs G y *
        originalPairSurvival G m x y : ℝ) : ℂ) := originalDiagonal_target_overlap G hn m

-- Positive time and the special input are explicit: this theorem is not an
-- arbitrary-initial-density or physical repeated-program conclusion.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (m : ℕ) :
    0 ≤ 1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
        originalLiftIterate G hn (m + 1) (originalGibbsDiagonal G))).re ∧
      1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
        originalLiftIterate G hn (m + 1) (originalGibbsDiagonal G))).re ≤
      (n : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ))) :=
  originalDiagonal_leakage_exp G hdeg hn m

#print axioms originalLiftIterate_diagonal_entry
#print axioms originalAugmentedGram_identity
#print axioms original_augmented_lift_kraus
#print axioms originalLiftIterate_posSemidef
#print axioms originalDiagonalIterate_density
#print axioms originalDiagonal_target_overlap
#print axioms originalDiagonal_leakage_exp
end Tests.CouplingCPLiftIteration
