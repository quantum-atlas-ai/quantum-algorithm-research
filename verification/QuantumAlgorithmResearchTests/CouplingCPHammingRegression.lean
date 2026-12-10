import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalCoalescence
set_option backward.isDefEq.respectTransparency false
/-! Strict consumers of the ORIGINAL C drift and positive-time classical survival. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPHamming
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open LocalRecipe
open scoped BigOperators Classical

-- Non-grand trine mismatch, including free-vacancy vs blocked-vacancy.
example : originalLocalDisagreement 0 1 = 3 * occupiedMass / 4 := by
  norm_num +decide [originalLocalDisagreement_eq, contextFree]
example : originalLocalDisagreement 2 3 = occupiedMass := by
  norm_num +decide [originalLocalDisagreement_eq, contextFree]
example : contextSpin 2 = contextSpin 3 := by decide +kernel

-- Coloured Hamming retains the colour disagreement that occupancy forgets.
example : spinDistance (fun _ : Fin 1 => (0 : Fin 3)) (fun _ => 1) = 1 := by
  norm_num [spinDistance, spinDisagreement, Fin.sum_univ_one]

-- Exact one-site expectation is over the original LEGAL graph outputs.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (site : Fin n) (x y : ColouredConfig G) :
    (∑ a : ColouredConfig G, ∑ b : ColouredConfig G,
      originalGraphCoupling G site a b x y * spinDistance a.val b.val) =
      spinDistance x.val y.val - spinDisagreement (x.val site) (y.val site) +
        originalLocalDisagreement (colourContext G site x.val) (colourContext G site y.val) :=
  originalGraphCoupling_distance G site x y

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ u, G.degree u ≤ Δ) (hn : 0 < n) (x y : AugmentedConfig G) :
    (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G,
      augmentedGraphCoupling G a b x y * spinDistance a.1.val b.1.val) ≤
      (1 - fixedAngleMargin Δ / n) * spinDistance x.1.val y.1.val :=
  original_augmented_hamming_contraction G Δ hdeg hn x y

example : fixedAngleMargin 6 = (27 * Real.sqrt 2 - 38) / 16 := fixedAngleMargin_six
example : (1 / 128 : ℝ) < fixedAngleMargin 6 := fixedAngleMargin_gt (by decide)

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (x y : AugmentedConfig G) :
    (∑ a : AugmentedConfig G, ∑ b : AugmentedConfig G,
      augmentedGraphCoupling G a b x y * spinDistance a.1.val b.1.val) ≤
      (1 - 1 / (128 * (n : ℝ))) * spinDistance x.1.val y.1.val :=
  original_augmented_hamming_degree_six G hdeg hn x y

-- Pseudometric boundary: equal graph, different OLD labels have survival one
-- at t=0. The theorem below deliberately starts at m+1, not at zero.
example : originalPairSurvival (⊥ : SimpleGraph (Fin 2)) 0
    (graphVacuum ⊥, 0) (graphVacuum ⊥, 1) = 1 := by
  norm_num [originalPairSurvival, originalPairIterate]
example : spinDistance (graphVacuum (⊥ : SimpleGraph (Fin 2))).val (graphVacuum ⊥).val = 0 :=
  spinDistance_self _

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (a b x y : AugmentedConfig G) (hxy : x.1 = y.1) :
    augmentedGraphCoupling G a b x y = if a = b then augmentedGraphKernel G a x else 0 :=
  augmentedGraphCoupling_same_graph G hn a b x y hxy

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (x y : AugmentedConfig G) :
    0 ≤ originalPairSurvival G m x y ∧ originalPairSurvival G m x y ≤ 1 :=
  originalPairSurvival_bounds G hn m x y

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ u, G.degree u ≤ Δ) (hn : 0 < n) (hΔ : Δ ≤ 6)
    (m : ℕ) (x y : AugmentedConfig G) :
    originalPairSurvival G (m + 1) x y ≤
      (n : ℝ) * (1 - fixedAngleMargin Δ / n) ^ (m + 1) :=
  originalPairSurvival_geometric G Δ hdeg hn hΔ m x y

-- This exponential bound is classical survival of the SAME C, not a quantum
-- leakage or a physical m-fold program theorem.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (m : ℕ) (x y : AugmentedConfig G) :
    originalPairSurvival G (m + 1) x y ≤
      (n : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ))) :=
  originalPairSurvival_exp G hdeg hn m x y

-- Identical adjacency-list premises to the same actual emitted step.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6)
    (m : ℕ) (x y : AugmentedConfig G) :
    originalPairSurvival G (m + 1) x y ≤
      (n : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ))) :=
  originalPairSurvival_exp_from_rows G degree hn rows hrows hmem hdegree hmax m x y

#print axioms originalLocalDisagreement_eq
#print axioms colourContext_free_disagreement_sum_le
#print axioms originalGraphCoupling_distance
#print axioms original_augmented_hamming_contraction
#print axioms fixedAngleMargin_gt
#print axioms originalPairSurvival_geometric
#print axioms originalPairSurvival_exp
#print axioms originalPairSurvival_exp_from_rows
end Tests.CouplingCPHamming
