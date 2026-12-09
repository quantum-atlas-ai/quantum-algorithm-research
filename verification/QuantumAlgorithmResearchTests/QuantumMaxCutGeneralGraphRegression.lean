import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingRelaxationRounding
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP StarBoundsAndGramRounding
open EndToEndQuantumApproximation GeneralGraphStateRounding
open SimpleGraphProjectorGeometry PhysicalMatchingSpectralBound
open MatchingRelaxationRounding

set_option autoImplicit false

-- Literal physical support theorem: neither a spectral inequality nor an
-- external matching comparison is hidden among the consumer's hypotheses.
example {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]
    (F : Finset E) (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (c : E → ℝ) (hc : ∀ e ∈ F, 0 ≤ c e)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    ∃ M : Finset E, M ⊆ F ∧
      (↑M : Set E).Pairwise (fun e f => ¬ EdgeAdjacent src dst e f) ∧
      (∑ e ∈ F, c e * sdpEdgeExcess (statePauliGram ρ (src e) (dst e))) ≤
        ∑ e ∈ M, c e :=
  exists_matching_dominating_positive_excess F src dst hne hsimple c hc ρ hρ ht

-- Complete state-to-state type, with independent universes for vertices and
-- edges. All candidates and the empty fallback are fixed by the graph.
example {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1) :
    let cand := graphMatchingCandidate src dst
    let j₀ := emptyGraphMatchingIndex src dst
    let gVec := statePauliGramVec hρ
    (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
      (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
        Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
    Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
    Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec)
      (threeRowLaw (GramIndex V)) ∧
    idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
      ∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw (GramIndex V)) :=
  generalGraph_quantumState_idealRatio w hw src dst hne hsimple hρ htr

-- Empty edge types retain the actual physical-state conclusion. This consumer
-- rules out a leaked nonempty-edge or strictly-positive spectral premise.
example {V : Type*} [DecidableEq V] [Fintype V]
    (src dst : Fin 0 → V)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (Z : Fin 3 → EuclideanSpace ℝ (GramIndex V)) :
    (sampleGlobalHybridDensity (fun _ : Fin 0 => (1 : ℝ)) src dst
      (graphMatchingCandidate src dst) (emptyGraphMatchingIndex src dst)
      (statePauliGramVec hρ) Z).PosSemidef ∧
    Matrix.trace (sampleGlobalHybridDensity (fun _ : Fin 0 => (1 : ℝ)) src dst
      (graphMatchingCandidate src dst) (emptyGraphMatchingIndex src dst)
      (statePauliGramVec hρ) Z) = 1 := by
  have h := generalGraph_quantumState_idealRatio (fun _ : Fin 0 => (1 : ℝ))
    (fun _ => by norm_num) src dst (fun e => Fin.elim0 e)
    (fun e => Fin.elim0 e) hρ htr
  exact h.1 Z

-- The actual relaxation input is an n-by-n real matrix plus edge variables.
-- This consumer fixes the Gaussian index to V and accepts no reference state,
-- ideal objective comparison, external Gram vectors, or optimization premise.
-- Feasibility still explicitly contains every matching-support comparison.
example {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (C : Matrix V V ℝ) (x : E → ℝ)
    (h : MatchingRelaxationFeasible src dst C x) :
    let cand := graphMatchingCandidate src dst
    let j₀ := emptyGraphMatchingIndex src dst
    let gVec := relaxationGramVec C
    (∀ Z : Fin 3 → EuclideanSpace ℝ V,
      (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
        Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
    Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
    Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) (threeRowLaw V) ∧
    idealRatio * (∑ e : E, w e * cardEdgeVal (C (src e) (dst e))) ≤
      ∫ Z : Fin 3 → EuclideanSpace ℝ V,
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw V) :=
  matchingRelaxation_idealRatio w hw src dst hne hsimple C x h

-- Physical feasibility and the exact /4 objective bridge are checked together,
-- so the new finite-coordinate relaxation cannot silently change normalization.
example {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    (w : E → ℝ) (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    MatchingRelaxationFeasible src dst (statePauliGram ρ)
        (fun e => sdpEdgeExcess (statePauliGram ρ (src e) (dst e))) ∧
      matchingRelaxationObjective w src dst (statePauliGram ρ) =
        (Matrix.trace (globalGraphHamiltonian w src dst * ρ)).re :=
  ⟨physical_matchingRelaxation_feasible src dst hne hsimple ρ hρ htr,
    matchingRelaxationObjective_physical_eq w src dst hne ρ htr⟩
