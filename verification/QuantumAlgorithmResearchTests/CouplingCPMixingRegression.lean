import QuantumAlgorithmResearch.CouplingCPCharacterization.OriginalMixingPrecision
set_option backward.isDefEq.respectTransparency false
/-! Strict consumers of original-source minimum mass and arbitrary-density mixing. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPMixing
open QuantumAlgorithmResearch.CouplingCPCharacterization
open FixedAngle General
open scoped BigOperators Classical ComplexOrder

-- The normalized product sums over all THREE symbols, retaining both colours.
example : (∑ j : Fin 3, localProbability j) = 1 := localProbability_sum
example (j : Fin 3) : (1 / 16 : ℝ) ≤ localProbability j := localProbability_lower j
example : graphProductProbability (fun i : Fin 0 => Fin.elim0 i) = 1 := by
  simp [graphProductProbability]
example : (∑ x : SpinConfig 0, graphProductProbability x) = 1 := graphProductProbability_sum 0

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphPartition G * LocalRecipe.vacantMass ^ n ≤ 1 := graphPartition_product_le_one G

-- No degree or positivity-of-n assumption is needed for the graph lower bound.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : ColouredConfig G) :
    (1 / 16 : ℝ) ^ n ≤ graphGibbs G x := graphGibbs_lower G x
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : AugmentedConfig G) :
    (1 / 16 : ℝ) ^ n / n ≤ augmentedGraphGibbs G x := augmentedGraphGibbs_lower G x

-- Arbitrary density input: no D_pi or domination hypothesis is supplied.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    (((n : ℂ) * 16 ^ n) • originalGibbsDiagonal G - A).PosSemidef :=
  original_density_domination G hn A hA htr

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (m : ℕ) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    (((n : ℂ) * 16 ^ n) • originalLiftIterate G hn m (originalGibbsDiagonal G) -
      originalLiftIterate G hn m A).PosSemidef := original_density_power_domination G hn m A hA htr

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (m : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    0 ≤ 1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
        originalLiftIterate G hn (m + 1) A)).re ∧
      1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) *
        originalLiftIterate G hn (m + 1) A)).re ≤
      (n : ℝ) ^ 2 * 16 ^ n * Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ))) :=
  original_density_leakage_exp G hdeg hn m A hA htr

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ)
    (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm (A - sourceTarget (augmentedGraphStationaryLaw G hn)) / 2 ≤
      Real.sqrt (1 - (Matrix.trace (sourceTarget (augmentedGraphStationaryLaw G hn) * A)).re) :=
  original_target_trace_distance_le_leakage G hn A hA htr

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (m : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm (originalLiftIterate G hn (m + 1) A -
      sourceTarget (augmentedGraphStationaryLaw G hn)) / 2 ≤
      Real.sqrt ((n : ℝ) ^ 2 * 16 ^ n * Real.exp (-((m + 1 : ℕ) : ℝ) / (128 * (n : ℝ)))) :=
  original_density_trace_distance_exp G hdeg hn m A hA htr

-- The actual count formula: n=1/q=0 and padded labels. K=0 is a valid
-- analytic extension; the Python emitter itself requires K>=1.
example : compilerMixingSteps 1 0 = 768 := by decide +kernel
example : compilerMixingSteps 1 1 = 1024 := by decide +kernel
example : compilerMixingSteps 3 1 = 7680 := by decide +kernel
example : compilerMixingSteps 129 0 = 8817408 := by decide +kernel

-- THIS is ideal-channel convergence; physical m-fold execution remains separate.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 6) (hn : 0 < n) (K : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm (originalLiftIterate G hn (compilerMixingSteps n K) A -
      sourceTarget (augmentedGraphStationaryLaw G hn)) / 2 ≤ (1 / 2 : ℝ) ^ K / 2 :=
  original_density_mixing_precision G hdeg hn K A hA htr

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (degree : ℕ) (hn : 0 < n) (rows : Fin n → List (Fin n))
    (hrows : ∀ site, (rows site).Nodup) (hmem : ∀ site u, u ∈ rows site ↔ G.Adj site u)
    (hdegree : ∀ site, (rows site).length ≤ degree) (hmax : degree ≤ 6) (K : ℕ)
    (A : Matrix (AugmentedConfig G) (AugmentedConfig G) ℂ) (hA : A.PosSemidef) (htr : Matrix.trace A = 1) :
    Matrix.traceNorm (originalLiftIterate G hn (compilerMixingSteps n K) A -
      sourceTarget (augmentedGraphStationaryLaw G hn)) / 2 ≤ (1 / 2 : ℝ) ^ K / 2 :=
  original_density_mixing_precision_from_rows G degree hn rows hrows hmem hdegree hmax K A hA htr

#print axioms graphPartition_product_le_one
#print axioms graphGibbs_lower
#print axioms original_density_power_domination
#print axioms original_density_leakage_exp
#print axioms original_target_trace_distance_le_leakage
#print axioms original_density_trace_distance_exp
#print axioms original_density_mixing_precision
#print axioms original_density_mixing_precision_from_rows
end Tests.CouplingCPMixing
