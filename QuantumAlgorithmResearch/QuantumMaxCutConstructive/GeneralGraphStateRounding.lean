import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalMatchingSpectralBound
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.IndependentMatchingBridge
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SupportFunctionRounding
set_option backward.isDefEq.respectTransparency false
/-!
# Ideal state rounding on arbitrary finite simple graphs

The full finite family of independent edge sets supplies the candidate
matchings. The physical spectral theorem proves its support comparison, so
the final state-to-state expectation theorem has no external matching
decomposition or spectral premise. This family can be exponentially large;
the theorem does not assert polynomial graph-input complexity or construct
the finite-precision circuit required by the original open question.
-/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open PhysicalGlobalState MatchingAugmentedSDP StarBoundsAndGramRounding
open EndToEndQuantumApproximation IndependentMatchingBridge
open PhysicalMatchingSpectralBound SupportFunctionRounding

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GeneralGraphStateRounding

/-- All independent edge subsets, without an efficiency assertion. -/
def GraphMatchingIndex {E V : Type*} (src dst : E → V) :=
  {S : Finset E // IndependentEdges src dst S}

noncomputable instance {E V : Type*} [Fintype E] (src dst : E → V) :
    Fintype (GraphMatchingIndex src dst) := by
  classical
  unfold GraphMatchingIndex
  infer_instance

/-- The empty matching supplies the selector fallback even for empty graphs. -/
def emptyGraphMatchingIndex {E V : Type*} (src dst : E → V) :
    GraphMatchingIndex src dst := ⟨∅, independentEdges_empty src dst⟩

noncomputable def graphMatchingCandidate {E V : Type*} (src dst : E → V)
    (j : GraphMatchingIndex src dst) : List (V × V) :=
  edgeSetMatching src dst j.val

theorem graphMatchingCandidate_isValid
    {E V : Type*} (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (j : GraphMatchingIndex src dst) :
    IsValidMatching (graphMatchingCandidate src dst j) :=
  edgeSetMatching_isValid src dst hne j.val j.property

/-- The general physical positive-excess theorem discharges the entire
nonnegative support comparison for this complete matching family. -/
theorem physical_excess_has_matching_support
    {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype V]
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hsimple : ∀ e f,
      (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f)
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    HasNonnegativeMatchingSupport src dst (graphMatchingCandidate src dst)
      (fun e => sdpEdgeExcess (statePauliGram ρ (src e) (dst e))) := by
  intro c hc
  obtain ⟨M, _, hM, hbound⟩ := exists_matching_dominating_positive_excess
    Finset.univ src dst hne hsimple c (fun e _ => hc e) ρ hρ ht
  have hind : IndependentEdges src dst M := by
    intro e he f hf hef
    exact hM he hf hef
  refine ⟨⟨M, hind⟩, ?_⟩
  change (∑ e : E, c e * sdpEdgeExcess (statePauliGram ρ (src e) (dst e))) ≤
    ∑ e : E, c e * (if (src e, dst e) ∈ edgeSetMatching src dst M then 1 else 0)
  rw [edgeSetMatching_weight src dst hsimple c M]
  exact hbound

/-- General simple-graph ideal state-to-state rounding. The reference is an
arbitrary physical density matrix, and the output is the existing actual
finite-selector hybrid state. No external odd-set, convex-decomposition,
matching-support, or local spectral inequality is assumed. -/
theorem generalGraph_quantumState_idealRatio
    {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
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
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw (GramIndex V)) := by
  apply quantumState_idealRatio_of_matching_support w hw src dst hne hρ htr
    (graphMatchingCandidate src dst) (emptyGraphMatchingIndex src dst)
  · exact graphMatchingCandidate_isValid src dst hne
  · intro j e
    exact reverse_not_mem_edgeSetMatching src dst hne hsimple j.val e
  · exact physical_excess_has_matching_support src dst hne hsimple ρ_ref hρ htr

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GeneralGraphStateRounding
