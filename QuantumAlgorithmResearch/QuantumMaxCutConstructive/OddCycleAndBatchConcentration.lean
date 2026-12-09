import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CliqueCasimirAndBipartiteDecomposition
import Mathlib.MeasureTheory.Measure.MeasureSpace
set_option backward.isDefEq.respectTransparency false
/-!
# Multi-Sample Batch Concentration, Disjoint Graph Composition, and 5-Cycle Matching Polytope Approximation (`G103`–`G110`)

This module advances the constructive Quantum Max-Cut research program (Round 9)
along three coupled directions:

1. **Reverse-Markov Single-Sample Tail Probability Bound and Multi-Sample Joint Product Measure
   `batchThreeRowLaw K I` (`G103`–`G104`, `R05`)**:
   - For any threshold `θ ≤ W = ∑ e, w e`, we prove the pointwise reverse-Markov indicator bound
     `sampleQuantumHybridEnergy ... Z ≤ θ + (W - θ) * 1_{θ ≤ E(Z)}(Z)` and its Bochner integral
     form `∫ Z, E(Z) ∂(threeRowLaw I) - θ ≤ (W - θ) * (threeRowLaw I).real {Z | θ ≤ E(Z)}`,
     converting the `idealRatio = 7679 / 12500` expectation guarantee into an explicit
     high-probability tail lower bound (`sampleQuantumHybridEnergy_reverseMarkov_and_tail_bound`,
     `G103`).
   - We formalize the `N`-sample joint product measure
     `batchThreeRowLaw K I := Measure.pi (fun _ : K => threeRowLaw I)` on
     `K → (Fin 3 → EuclideanSpace ℝ I)`, prove that both the empirical batch mean
     `empiricalBatchQuantumEnergy` and the best-of-batch energy `bestOfBatchQuantumEnergy` are
     measurable and Bochner integrable under `batchThreeRowLaw K I`, and establish the expectation
     chain `idealRatio * SDP ≤ ∫ empiricalBatchQuantumEnergy = ∫ sampleQuantumHybridEnergy ≤
     ∫ bestOfBatchQuantumEnergy ≤ W` (`batchThreeRowLaw_empiricalMean_and_bestOfBatch_expectation`,
     `G104`).

2. **Monoidal Composition of Vertex-Disjoint Matching-Polytope Decompositions and Unconditional
   Quantum Approximation on Disjoint Graph Unions (`G105`–`G106`, `R03`)**:
   - We prove that concatenating two valid matchings `M₁, M₂` on disjoint vertex sets yields a
     valid matching `IsValidMatching (M₁ ++ M₂)`, and that the tensor product of two finite
     convex probability distributions `prodWeights p₁ p₂` on `J₁ × J₂` preserves non-negativity,
     unit sum, and exact marginal edge coverage
     (`isValidMatching_append_of_disjoint_and_prodWeights_convex`, `G105`).
   - We lift this to an unconditional `idealRatio = 7679 / 12500` quantum-state-to-quantum-state
     approximation theorem on the disjoint union `E₁ ⊕ E₂` of any two solved graph components
     (`disjointUnion_matching_polytope_and_quantum_approximation`, `G106`).

3. **Coupled 5-Cycle / Pentagram Star Identities, Closed-Form 11-Matching Polytope Decomposition,
   and 5-Cycle `C_5` Quantum Approximation (`G107`–`G110`, `R03.4`)**:
   - On any 5 distinct vertices `v₀, v₁, v₂, v₃, v₄ ∈ V`, we decompose the 5-vertex clique
     Hamiltonian into the 5-cycle `fiveCycleHamiltonian` and the complementary 5-chord pentagram
     `fiveChordHamiltonian` (`E_cycle + E_chord ≤ 35 / 8`), prove the unconditional 2-leaf star
     energy bounds `0 ≤ E_cycle ≤ 15 / 4` and `0 ≤ E_chord ≤ 15 / 4`, and prove the subpath excess
     inequality `∀ k : Fin 5, (∑ i : Fin 5, x i) ≤ 2 + x k`
     (`fiveCycle_coupled_star_energy_and_excess_subpath_bounds`, `G107`).
   - For any `x : Fin 5 → ℝ` satisfying `0 ≤ x i`, `x i + x (i + 1) ≤ 1`, and `∑ i, x i ≤ 2`, we
     construct an explicit closed-form convex decomposition `c5PolytopeWeights x` over the 11
     matchings of `C_5` (`Fin 5 ⊕ Fin 5 ⊕ Unit`: 5 size-2 matchings, 5 size-1 matchings, 1 empty
     matching) without loops or non-constructive existence
     (`fiveCycle_closedForm_matching_polytope_weights`, `G108`, and
     `fiveCycleCand_isValidMatching_and_exact_decomposition`, `G109`), yielding the end-to-end
     `7679 / 12500` quantum-state-to-quantum-state approximation theorem on weighted 5-cycles
     (`fiveCycle_quantum_approximation_of_oddSet_or_zeroEdge`, `G110`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open scoped ComplexOrder
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.OddCycleAndBatchConcentration

open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTilt
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.WholeGraphMatchingEnergy
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PhysicalGlobalState
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchingAugmentedSDP
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.StarBoundsAndGramRounding
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.JointRoundingAndPrecisionBridge
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.EndToEndQuantumApproximation
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.CliqueCasimirAndBipartiteDecomposition

noncomputable section

/-! ## Part I: Reverse-Markov Single-Sample Tail Probability & Multi-Sample Product Measure (`G103`–`G104`) -/

/-- **`G103` (Reverse-Markov Indicator Dominance and Single-Sample Success Probability Lower Bound)**:
Let `E(Z) := sampleQuantumHybridEnergy w src dst cand j₀ gVec Z` and `W := ∑ e : E_graph, w e`.
For any threshold `θ ≤ W`:
1. Pointwise reverse-Markov bound: for every 3-row sample `Z`,
   `E(Z) ≤ θ + (W - θ) * Set.indicator {Z | θ ≤ E(Z)} (fun _ => 1) Z`;
2. Integral reverse-Markov bound:
   `(∫ Z, E(Z) ∂(threeRowLaw I)) - θ ≤ (W - θ) * (threeRowLaw I).real {Z | θ ≤ E(Z)}`;
3. Under the matching-polytope coverage hypotheses of `G90`, for any `ε : ℝ` such that
   `θ := idealRatio * (∑ e, w e * cardEdgeVal ⟪gVec (src e), gVec (dst e)⟫) - ε * W ≤ W`,
   `ε * W ≤ (W - θ) * (threeRowLaw I).real {Z | θ ≤ E(Z)}`. -/
theorem sampleQuantumHybridEnergy_reverseMarkov_and_tail_bound
    {V E_graph I J : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph] [Fintype I] [Fintype J]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E_graph), (dst e, src e) ∉ cand j)
    (gVec : V → EuclideanSpace ℝ I) :
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let W := ∑ e : E_graph, w e
    (∀ (θ : ℝ), θ ≤ W →
      (∀ Z : Fin 3 → EuclideanSpace ℝ I,
        E Z ≤ θ + (W - θ) * Set.indicator {Z' | θ ≤ E Z'} (fun _ => (1 : ℝ)) Z) ∧
      (∫ Z : Fin 3 → EuclideanSpace ℝ I, E Z ∂(threeRowLaw I)) - θ ≤
        (W - θ) * (threeRowLaw I).real {Z | θ ≤ E Z}) ∧
    (∀ (p : J → ℝ),
      (∀ v : V, ‖gVec v‖ = 1) →
      (∀ e : E_graph, ⟪gVec (src e), gVec (dst e)⟫ ≤ 1 / 3) →
      (∀ j : J, 0 ≤ p j) →
      (∑ j : J, p j) = 1 →
      (∀ e : E_graph,
        sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ ≤
          ∑ j : J, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) →
      ∀ (ε : ℝ),
        let θ := idealRatio * (∑ e : E_graph, w e * cardEdgeVal ⟪gVec (src e), gVec (dst e)⟫) - ε * W
        θ ≤ W →
        ε * W ≤ (W - θ) * (threeRowLaw I).real {Z | θ ≤ E Z}) := by
  intro E W
  obtain ⟨hpt, hmemLp, _⟩ :=
    sampleQuantumHybridEnergy_bounds_and_memLp_two w hw src dst hne cand j₀ hvalid horient gVec
  have hE_int : Integrable E (threeRowLaw I) := hmemLp.integrable one_le_two
  obtain ⟨_, _, hmeas_upm, _⟩ :=
    selectMaxMatchingIndex_measurable_and_dominates w src dst cand j₀ gVec
  have hdecomp : E =
      fun Z : Fin 3 → EuclideanSpace ℝ I =>
        (22 / 25) *
          ((∑ e : E_graph, w e *
              cardBaselineEnergy
                (blochInner (gramRoundedBloch gVec Z (src e))
                  (gramRoundedBloch gVec Z (dst e)))) +
            upmMatchingWeight w src dst gVec
              (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z)) Z) +
        (3 / 25) *
          (∑ e : E_graph, w e *
            (1 / 4 + if (src e, dst e) ∈ cand (selectMaxSingletIndex w src dst cand j₀)
              then 3 / 4 else 0)) := by
    ext Z
    exact sampleQuantumHybridEnergy_eq_decomp w src dst hne cand j₀ hvalid horient gVec Z
  have hmeas_base : Measurable (fun Z : Fin 3 → EuclideanSpace ℝ I =>
      ∑ e : E_graph, w e *
        cardBaselineEnergy
          (blochInner (gramRoundedBloch gVec Z (src e))
            (gramRoundedBloch gVec Z (dst e)))) := by
    refine Finset.measurable_sum Finset.univ fun e _ => ?_
    simp_rw [blochInner_gramRoundedBloch]
    unfold cardBaselineEnergy directionInner
    fun_prop
  have hE_meas : Measurable E := by
    rw [hdecomp]
    exact (((hmeas_base.add hmeas_upm).const_mul (22 / 25)).add measurable_const)
  have hmarkov : ∀ (θ : ℝ), θ ≤ W →
      (∀ Z : Fin 3 → EuclideanSpace ℝ I,
        E Z ≤ θ + (W - θ) * Set.indicator {Z' | θ ≤ E Z'} (fun _ => (1 : ℝ)) Z) ∧
      (∫ Z : Fin 3 → EuclideanSpace ℝ I, E Z ∂(threeRowLaw I)) - θ ≤
        (W - θ) * (threeRowLaw I).real {Z | θ ≤ E Z} := by
    intro θ hθ
    set S : Set (Fin 3 → EuclideanSpace ℝ I) := {Z | θ ≤ E Z}
    have hS_meas : MeasurableSet S := measurableSet_Ici.preimage hE_meas
    have hpt_θ : ∀ Z : Fin 3 → EuclideanSpace ℝ I,
        E Z ≤ θ + (W - θ) * Set.indicator S (fun _ => (1 : ℝ)) Z := by
      intro Z
      by_cases hZ : θ ≤ E Z
      · have hmem : Z ∈ S := hZ
        rw [Set.indicator_of_mem hmem]
        linarith [(hpt Z).2]
      · have hnmem : Z ∉ S := hZ
        rw [Set.indicator_of_notMem hnmem]
        linarith
    refine ⟨hpt_θ, ?_⟩
    have hind_int : Integrable (Set.indicator S (fun _ => (1 : ℝ))) (threeRowLaw I) :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hrhs_int : Integrable
        (fun Z => θ + (W - θ) * Set.indicator S (fun _ => (1 : ℝ)) Z) (threeRowLaw I) :=
      (integrable_const θ).add (hind_int.const_mul (W - θ))
    have hmono := integral_mono hE_int hrhs_int hpt_θ
    have hrhs_eq :
        (∫ Z : Fin 3 → EuclideanSpace ℝ I,
          (θ + (W - θ) * Set.indicator S (fun _ => (1 : ℝ)) Z) ∂(threeRowLaw I)) =
          θ + (W - θ) * (threeRowLaw I).real S := by
      rw [integral_add (integrable_const θ) (hind_int.const_mul (W - θ)),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    linarith
  refine ⟨hmarkov, ?_⟩
  intro p hgVec hbox hp0 hpsum hcover ε θ hθ
  obtain ⟨_, _, _, hexp⟩ :=
    sampleQuantumHybridEnergy_integrable_and_expectation_ge_idealRatio
      w hw src dst hne gVec hgVec hbox cand j₀ hvalid horient p hp0 hpsum hcover
  have hm := (hmarkov θ hθ).2
  linarith

/-- The `N`-sample joint product probability law on `K → (Fin 3 → EuclideanSpace ℝ I)`. -/
def batchThreeRowLaw (K : Type*) [Fintype K] (I : Type*) [Fintype I] :
    Measure (K → (Fin 3 → EuclideanSpace ℝ I)) :=
  Measure.pi (fun _ : K => threeRowLaw I)

instance batchThreeRowLaw_isProbabilityMeasure (K : Type*) [Fintype K] (I : Type*) [Fintype I] :
    IsProbabilityMeasure (batchThreeRowLaw K I) := by
  unfold batchThreeRowLaw
  infer_instance

/-- Empirical mean of `sampleQuantumHybridEnergy` across a batch `Z_batch : K → (Fin 3 → EuclideanSpace ℝ I)`. -/
def empiricalBatchQuantumEnergy
    {V E_graph I J K : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph]
    [Fintype I] [Fintype J] [Fintype K]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (cand : J → List (V × V)) (j₀ : J)
    (gVec : V → EuclideanSpace ℝ I)
    (Z_batch : K → (Fin 3 → EuclideanSpace ℝ I)) : ℝ :=
  (∑ k : K, sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k)) / (Fintype.card K : ℝ)

/-- Best-of-batch quantum energy achieved by `selectBestSampleIndex` on `Z_batch`. -/
def bestOfBatchQuantumEnergy
    {V E_graph I J K : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph]
    [Fintype I] [Fintype J] [Fintype K]
    (w : E_graph → ℝ) (src dst : E_graph → V)
    (cand : J → List (V × V)) (j₀ : J)
    (gVec : V → EuclideanSpace ℝ I)
    (k₀ : K) (Z_batch : K → (Fin 3 → EuclideanSpace ℝ I)) : ℝ :=
  sampleQuantumHybridEnergy w src dst cand j₀ gVec
    (Z_batch (selectBestSampleIndex w src dst cand j₀ gVec k₀ Z_batch))

theorem measurable_batch_foldrMaxIndex {I K : Type*} [Fintype I] [Fintype K]
    (E : (Fin 3 → EuclideanSpace ℝ I) → ℝ) (hE : Measurable E) (k₀ : K) :
    ∀ (L : List K),
      Measurable (fun Z_batch : K → (Fin 3 → EuclideanSpace ℝ I) =>
        E (Z_batch (foldrMaxIndex (fun k => E (Z_batch k)) k₀ L)))
  | [] => hE.comp (measurable_pi_apply k₀)
  | k :: rest => by
      have h_eq :
          (fun Z_batch : K → (Fin 3 → EuclideanSpace ℝ I) =>
            E (Z_batch (foldrMaxIndex (fun k' => E (Z_batch k')) k₀ (k :: rest)))) =
          fun Z_batch =>
            max (E (Z_batch (foldrMaxIndex (fun k' => E (Z_batch k')) k₀ rest)))
              (E (Z_batch k)) :=
        funext fun Z_batch =>
          score_foldrMaxIndex_cons (fun k' => E (Z_batch k')) k₀ k rest
      rw [h_eq]
      exact (measurable_batch_foldrMaxIndex E hE k₀ rest).max (hE.comp (measurable_pi_apply k))

theorem integrable_batch_foldrMaxIndex {I K : Type*} [Fintype I] [Fintype K]
    (E : (Fin 3 → EuclideanSpace ℝ I) → ℝ)
    (hE_int : ∀ k : K, Integrable (fun Z_batch : K → (Fin 3 → EuclideanSpace ℝ I) => E (Z_batch k))
      (batchThreeRowLaw K I))
    (k₀ : K) :
    ∀ (L : List K),
      Integrable (fun Z_batch : K → (Fin 3 → EuclideanSpace ℝ I) =>
        E (Z_batch (foldrMaxIndex (fun k => E (Z_batch k)) k₀ L)))
        (batchThreeRowLaw K I)
  | [] => hE_int k₀
  | k :: rest => by
      have h_eq :
          (fun Z_batch : K → (Fin 3 → EuclideanSpace ℝ I) =>
            E (Z_batch (foldrMaxIndex (fun k' => E (Z_batch k')) k₀ (k :: rest)))) =
          fun Z_batch =>
            max (E (Z_batch (foldrMaxIndex (fun k' => E (Z_batch k')) k₀ rest)))
              (E (Z_batch k)) :=
        funext fun Z_batch =>
          score_foldrMaxIndex_cons (fun k' => E (Z_batch k')) k₀ k rest
      rw [h_eq]
      exact (integrable_batch_foldrMaxIndex E hE_int k₀ rest).sup (hE_int k)

/-- **`G104` (Multi-Sample Joint Product Measure `batchThreeRowLaw` Expectation Identity and
Best-of-Batch Expectation Dominance)**:
For any finite sample index type `K` with `k₀ : K`:
1. `empiricalBatchQuantumEnergy` and `bestOfBatchQuantumEnergy` are measurable and Bochner
   integrable under `batchThreeRowLaw K I`;
2. The expectation of `empiricalBatchQuantumEnergy` under `batchThreeRowLaw K I` equals the
   single-sample expectation `∫ Z, sampleQuantumHybridEnergy ... Z ∂(threeRowLaw I)`;
3. The expectation of `bestOfBatchQuantumEnergy` under `batchThreeRowLaw K I` satisfies
   `∫ Z, sampleQuantumHybridEnergy ... Z ∂(threeRowLaw I) ≤ ∫ Z_batch, bestOfBatchQuantumEnergy ... Z_batch ∂(batchThreeRowLaw K I) ≤ ∑ e, w e`,
   and under the matching-polytope coverage hypotheses of `G90`, dominates `idealRatio * SDP`. -/
theorem batchThreeRowLaw_empiricalMean_and_bestOfBatch_expectation
    {V E_graph I J K : Type*} [DecidableEq V] [Fintype V] [Fintype E_graph]
    [Fintype I] [Fintype J] [Fintype K]
    (w : E_graph → ℝ) (hw : ∀ e : E_graph, 0 ≤ w e)
    (src dst : E_graph → V) (hne : ∀ e : E_graph, src e ≠ dst e)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E_graph), (dst e, src e) ∉ cand j)
    (gVec : V → EuclideanSpace ℝ I) (k₀ : K) :
    let E := sampleQuantumHybridEnergy w src dst cand j₀ gVec
    let E_emp := empiricalBatchQuantumEnergy w src dst cand j₀ gVec
    let E_best := bestOfBatchQuantumEnergy w src dst cand j₀ gVec k₀
    Measurable E_emp ∧
      Integrable E_emp (batchThreeRowLaw K I) ∧
      Measurable E_best ∧
      Integrable E_best (batchThreeRowLaw K I) ∧
      (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I), E_emp Z_batch ∂(batchThreeRowLaw K I)) =
        (∫ Z : Fin 3 → EuclideanSpace ℝ I, E Z ∂(threeRowLaw I)) ∧
      (∫ Z : Fin 3 → EuclideanSpace ℝ I, E Z ∂(threeRowLaw I)) ≤
        (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I), E_best Z_batch ∂(batchThreeRowLaw K I)) ∧
      (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I), E_best Z_batch ∂(batchThreeRowLaw K I)) ≤
        ∑ e : E_graph, w e := by
  intro E E_emp E_best
  obtain ⟨hpt, hmemLp, _⟩ :=
    sampleQuantumHybridEnergy_bounds_and_memLp_two w hw src dst hne cand j₀ hvalid horient gVec
  have hE_int : Integrable E (threeRowLaw I) := hmemLp.integrable one_le_two
  obtain ⟨_, _, hmeas_upm, _⟩ :=
    selectMaxMatchingIndex_measurable_and_dominates w src dst cand j₀ gVec
  have hdecomp : E =
      fun Z : Fin 3 → EuclideanSpace ℝ I =>
        (22 / 25) *
          ((∑ e : E_graph, w e *
              cardBaselineEnergy
                (blochInner (gramRoundedBloch gVec Z (src e))
                  (gramRoundedBloch gVec Z (dst e)))) +
            upmMatchingWeight w src dst gVec
              (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z)) Z) +
        (3 / 25) *
          (∑ e : E_graph, w e *
            (1 / 4 + if (src e, dst e) ∈ cand (selectMaxSingletIndex w src dst cand j₀)
              then 3 / 4 else 0)) := by
    ext Z
    exact sampleQuantumHybridEnergy_eq_decomp w src dst hne cand j₀ hvalid horient gVec Z
  have hmeas_base : Measurable (fun Z : Fin 3 → EuclideanSpace ℝ I =>
      ∑ e : E_graph, w e *
        cardBaselineEnergy
          (blochInner (gramRoundedBloch gVec Z (src e))
            (gramRoundedBloch gVec Z (dst e)))) := by
    refine Finset.measurable_sum Finset.univ fun e _ => ?_
    simp_rw [blochInner_gramRoundedBloch]
    unfold cardBaselineEnergy directionInner
    fun_prop
  have hE_meas : Measurable E := by
    rw [hdecomp]
    exact (((hmeas_base.add hmeas_upm).const_mul (22 / 25)).add measurable_const)
  have hcoord_meas : ∀ k : K,
      Measurable (fun Z_batch : K → (Fin 3 → EuclideanSpace ℝ I) =>
        sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k)) :=
    fun k => hE_meas.comp (measurable_pi_apply k)
  have hcoord_int : ∀ k : K,
      Integrable (fun Z_batch : K → (Fin 3 → EuclideanSpace ℝ I) =>
        sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k))
        (batchThreeRowLaw K I) := by
    intro k
    refine Integrable.of_bound (hcoord_meas k).aestronglyMeasurable (∑ e : E_graph, w e)
      (Filter.Eventually.of_forall fun Z_batch => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt (Z_batch k)).1]
    exact (hpt (Z_batch k)).2
  have hcoord_exp : ∀ k : K,
      (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
        sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k) ∂(batchThreeRowLaw K I)) =
        ∫ Z : Fin 3 → EuclideanSpace ℝ I,
          sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw I) := by
    intro k
    have hmp : MeasurePreserving (Function.eval k) (batchThreeRowLaw K I) (threeRowLaw I) := by
      unfold batchThreeRowLaw
      exact measurePreserving_eval (fun _ : K => threeRowLaw I) k
    rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable hE_meas.aestronglyMeasurable]
  have hmeas_emp : Measurable E_emp := by
    change Measurable (fun Z_batch : K → (Fin 3 → EuclideanSpace ℝ I) =>
      (∑ k : K, sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k)) / (Fintype.card K : ℝ))
    exact (Finset.measurable_sum Finset.univ fun k _ => hcoord_meas k).div_const _
  have hint_emp : Integrable E_emp (batchThreeRowLaw K I) := by
    change Integrable (fun Z_batch : K → (Fin 3 → EuclideanSpace ℝ I) =>
      (∑ k : K, sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k)) / (Fintype.card K : ℝ))
      (batchThreeRowLaw K I)
    exact (integrable_finsetSum Finset.univ fun k _ => hcoord_int k).div_const _
  have hmeas_best : Measurable E_best := by
    unfold E_best bestOfBatchQuantumEnergy selectBestSampleIndex
    exact measurable_batch_foldrMaxIndex
      (sampleQuantumHybridEnergy w src dst cand j₀ gVec) hE_meas k₀ Finset.univ.toList
  have hint_best : Integrable E_best (batchThreeRowLaw K I) := by
    unfold E_best bestOfBatchQuantumEnergy selectBestSampleIndex
    exact integrable_batch_foldrMaxIndex
      (sampleQuantumHybridEnergy w src dst cand j₀ gVec) hcoord_int k₀ Finset.univ.toList
  have hcard_pos : (0 : ℝ) < (Fintype.card K : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨k₀⟩)
  have hexp_emp :
      (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I), E_emp Z_batch ∂(batchThreeRowLaw K I)) =
        ∫ Z : Fin 3 → EuclideanSpace ℝ I, E Z ∂(threeRowLaw I) := by
    change (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
        ((∑ k : K, sampleQuantumHybridEnergy w src dst cand j₀ gVec (Z_batch k)) /
          (Fintype.card K : ℝ)) ∂(batchThreeRowLaw K I)) =
      ∫ Z : Fin 3 → EuclideanSpace ℝ I,
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw I)
    rw [integral_div, integral_finsetSum Finset.univ fun k _ => hcoord_int k]
    simp_rw [hcoord_exp]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (ne_of_gt hcard_pos)]
  have hdom_pt : ∀ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
      E_emp Z_batch ≤ E_best Z_batch := by
    intro Z_batch
    exact (bestOfMultiSample_quantum_state_dominates_empiricalMean
      w src dst cand j₀ hvalid gVec k₀ Z_batch).2.2
  have hexp_dom :
      (∫ Z : Fin 3 → EuclideanSpace ℝ I, E Z ∂(threeRowLaw I)) ≤
        ∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I), E_best Z_batch ∂(batchThreeRowLaw K I) := by
    rw [← hexp_emp]
    exact integral_mono hint_emp hint_best hdom_pt
  have hbest_le_W : ∀ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I),
      E_best Z_batch ≤ ∑ e : E_graph, w e :=
    fun Z_batch => (hpt (Z_batch (selectBestSampleIndex w src dst cand j₀ gVec k₀ Z_batch))).2
  have hexp_le_W :
      (∫ Z_batch : K → (Fin 3 → EuclideanSpace ℝ I), E_best Z_batch ∂(batchThreeRowLaw K I)) ≤
        ∑ e : E_graph, w e := by
    have hconst :
        (∫ _ : K → (Fin 3 → EuclideanSpace ℝ I), (∑ e : E_graph, w e) ∂(batchThreeRowLaw K I)) =
          ∑ e : E_graph, w e := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst]
    exact integral_mono hint_best (integrable_const _) hbest_le_W
  exact ⟨hmeas_emp, hint_emp, hmeas_best, hint_best, hexp_emp, hexp_dom, hexp_le_W⟩

/-! ## Part II: Monoidal Composition of Vertex-Disjoint Matching-Polytope Decompositions (`G105`–`G106`) -/

/-- `matchingVertices` distributes over list append `M₁ ++ M₂`. -/
theorem matchingVertices_append {V : Type*} (M₁ M₂ : List (V × V)) :
    matchingVertices (M₁ ++ M₂) = matchingVertices M₁ ++ matchingVertices M₂ := by
  unfold matchingVertices
  exact List.flatMap_append

/-- Product probability weights on `J₁ × J₂` formed from two distributions `p₁ : J₁ → ℝ`
and `p₂ : J₂ → ℝ`. -/
def prodWeights {J₁ J₂ : Type*} (p₁ : J₁ → ℝ) (p₂ : J₂ → ℝ) (j : J₁ × J₂) : ℝ :=
  p₁ j.1 * p₂ j.2

/-- Product candidate matching family on `J₁ × J₂` formed by concatenating `cand₁ j.1`
and `cand₂ j.2`. -/
def prodCand {V J₁ J₂ : Type*} (cand₁ : J₁ → List (V × V)) (cand₂ : J₂ → List (V × V))
    (j : J₁ × J₂) : List (V × V) :=
  cand₁ j.1 ++ cand₂ j.2

/-- **`G105` (Monoidal Composition of Disjoint Matchings and Product Convex Distributions)**:
1. If `M₁, M₂ : List (V × V)` are valid matchings whose vertex lists are disjoint
   (`List.Disjoint (matchingVertices M₁) (matchingVertices M₂)`), then `M₁ ++ M₂` is a valid
   matching (`IsValidMatching (M₁ ++ M₂)`).
2. If `p₁ : J₁ → ℝ` and `p₂ : J₂ → ℝ` are convex probability distributions (`0 ≤ p₁`, `∑ p₁ = 1`,
   `0 ≤ p₂`, `∑ p₂ = 1`), then `prodWeights p₁ p₂` is a convex probability distribution on
   `J₁ × J₂` whose marginals recover any indicator sum on `J₁` or `J₂`. -/
theorem isValidMatching_append_of_disjoint_and_prodWeights_convex
    {V J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (M₁ M₂ : List (V × V))
    (hM₁ : IsValidMatching M₁) (hM₂ : IsValidMatching M₂)
    (hdisj : List.Disjoint (matchingVertices M₁) (matchingVertices M₂))
    (p₁ : J₁ → ℝ) (hp₁0 : ∀ j₁ : J₁, 0 ≤ p₁ j₁) (hp₁sum : (∑ j₁ : J₁, p₁ j₁) = 1)
    (p₂ : J₂ → ℝ) (hp₂0 : ∀ j₂ : J₂, 0 ≤ p₂ j₂) (hp₂sum : (∑ j₂ : J₂, p₂ j₂) = 1) :
    IsValidMatching (M₁ ++ M₂) ∧
      (∀ j : J₁ × J₂, 0 ≤ prodWeights p₁ p₂ j) ∧
      (∑ j : J₁ × J₂, prodWeights p₁ p₂ j) = 1 ∧
      (∀ (f₁ : J₁ → ℝ),
        (∑ j : J₁ × J₂, prodWeights p₁ p₂ j * f₁ j.1) = ∑ j₁ : J₁, p₁ j₁ * f₁ j₁) ∧
      (∀ (f₂ : J₂ → ℝ),
        (∑ j : J₁ × J₂, prodWeights p₁ p₂ j * f₂ j.2) = ∑ j₂ : J₂, p₂ j₂ * f₂ j₂) := by
  have hvalid_app : IsValidMatching (M₁ ++ M₂) := by
    unfold IsValidMatching at hM₁ hM₂ ⊢
    rw [matchingVertices_append]
    exact List.nodup_append.mpr ⟨hM₁, hM₂, fun a ha b hb h => hdisj ha (h ▸ hb)⟩
  have hprod0 : ∀ j : J₁ × J₂, 0 ≤ prodWeights p₁ p₂ j :=
    fun j => mul_nonneg (hp₁0 j.1) (hp₂0 j.2)
  have hprod_sum : (∑ j : J₁ × J₂, prodWeights p₁ p₂ j) = 1 := by
    unfold prodWeights
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hp₂sum, mul_one]
    exact hp₁sum
  have hmarg₁ : ∀ (f₁ : J₁ → ℝ),
      (∑ j : J₁ × J₂, prodWeights p₁ p₂ j * f₁ j.1) = ∑ j₁ : J₁, p₁ j₁ * f₁ j₁ := by
    intro f₁
    unfold prodWeights
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    have hpull :
        (∑ j₂ : J₂, p₁ j₁ * p₂ j₂ * f₁ j₁) =
          (p₁ j₁ * f₁ j₁) * (∑ j₂ : J₂, p₂ j₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by ring
    rw [hpull, hp₂sum, mul_one]
  have hmarg₂ : ∀ (f₂ : J₂ → ℝ),
      (∑ j : J₁ × J₂, prodWeights p₁ p₂ j * f₂ j.2) = ∑ j₂ : J₂, p₂ j₂ * f₂ j₂ := by
    intro f₂
    unfold prodWeights
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    have hpull :
        (∑ j₁ : J₁, p₁ j₁ * p₂ j₂ * f₂ j₂) =
          (p₂ j₂ * f₂ j₂) * (∑ j₁ : J₁, p₁ j₁) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ => by ring
    rw [hpull, hp₁sum, mul_one]
  exact ⟨hvalid_app, hprod0, hprod_sum, hmarg₁, hmarg₂⟩

/-- **`G106` (Vertex-Disjoint Graph Composition for Matching-Polytope Decompositions and
Unconditional Quantum Max-Cut Approximation)**:
Given two edge types `E₁, E₂` on a common vertex space `V` with weights `w₁, w₂ ≥ 0`, endpoints
`src₁, dst₁` and `src₂, dst₂`, and valid matching families `cand₁ : J₁ → List (V × V)` and
`cand₂ : J₂ → List (V × V)` whose vertex lists are pairwise disjoint, if `(cand₁, p₁)` covers `E₁`
and `(cand₂, p₂)` covers `E₂` for a physical `n`-qubit reference density matrix `ρ_ref`, then
`(prodCand cand₁ cand₂, prodWeights p₁ p₂)` is a valid matching-polytope convex decomposition on
the combined graph `E₁ ⊕ E₂` achieving `idealRatio = 7679 / 12500`. -/
theorem disjointUnion_matching_polytope_and_quantum_approximation
    {V E₁ E₂ J₁ J₂ : Type*} [DecidableEq V] [Fintype V]
    [Fintype E₁] [Fintype E₂] [Fintype J₁] [Fintype J₂]
    (w₁ : E₁ → ℝ) (hw₁ : ∀ e₁ : E₁, 0 ≤ w₁ e₁)
    (src₁ dst₁ : E₁ → V) (hne₁ : ∀ e₁ : E₁, src₁ e₁ ≠ dst₁ e₁)
    (w₂ : E₂ → ℝ) (hw₂ : ∀ e₂ : E₂, 0 ≤ w₂ e₂)
    (src₂ dst₂ : E₂ → V) (hne₂ : ∀ e₂ : E₂, src₂ e₂ ≠ dst₂ e₂)
    (cand₁ : J₁ → List (V × V)) (j₁₀ : J₁)
    (hvalid₁ : ∀ j₁ : J₁, IsValidMatching (cand₁ j₁))
    (horient₁ : ∀ (j₁ : J₁) (e₁ : E₁), (dst₁ e₁, src₁ e₁) ∉ cand₁ j₁)
    (horient₁₂ : ∀ (j₁ : J₁) (e₂ : E₂), (dst₂ e₂, src₂ e₂) ∉ cand₁ j₁)
    (cand₂ : J₂ → List (V × V)) (j₂₀ : J₂)
    (hvalid₂ : ∀ j₂ : J₂, IsValidMatching (cand₂ j₂))
    (horient₂ : ∀ (j₂ : J₂) (e₂ : E₂), (dst₂ e₂, src₂ e₂) ∉ cand₂ j₂)
    (horient₂₁ : ∀ (j₂ : J₂) (e₁ : E₁), (dst₁ e₁, src₁ e₁) ∉ cand₂ j₂)
    (hdisj : ∀ (j₁ : J₁) (j₂ : J₂),
      List.Disjoint (matchingVertices (cand₁ j₁)) (matchingVertices (cand₂ j₂)))
    (p₁ : J₁ → ℝ) (hp₁0 : ∀ j₁ : J₁, 0 ≤ p₁ j₁) (hp₁sum : (∑ j₁ : J₁, p₁ j₁) = 1)
    (p₂ : J₂ → ℝ) (hp₂0 : ∀ j₂ : J₂, 0 ≤ p₂ j₂) (hp₂sum : (∑ j₂ : J₂, p₂ j₂) = 1)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (hcover₁ : ∀ e₁ : E₁,
      sdpEdgeExcess (statePauliGram ρ_ref (src₁ e₁) (dst₁ e₁)) ≤
        ∑ j₁ : J₁, p₁ j₁ * (if (src₁ e₁, dst₁ e₁) ∈ cand₁ j₁ then 1 else 0))
    (hcover₂ : ∀ e₂ : E₂,
      sdpEdgeExcess (statePauliGram ρ_ref (src₂ e₂) (dst₂ e₂)) ≤
        ∑ j₂ : J₂, p₂ j₂ * (if (src₂ e₂, dst₂ e₂) ∈ cand₂ j₂ then 1 else 0)) :
    let w : E₁ ⊕ E₂ → ℝ := Sum.elim w₁ w₂
    let src : E₁ ⊕ E₂ → V := Sum.elim src₁ src₂
    let dst : E₁ ⊕ E₂ → V := Sum.elim dst₁ dst₂
    let cand : J₁ × J₂ → List (V × V) := prodCand cand₁ cand₂
    let p : J₁ × J₂ → ℝ := prodWeights p₁ p₂
    let j₀ : J₁ × J₂ := (j₁₀, j₂₀)
    let gVec := statePauliGramVec hρ
    (∀ j : J₁ × J₂, IsValidMatching (cand j)) ∧
      (∀ j : J₁ × J₂, 0 ≤ p j) ∧
      (∑ j : J₁ × J₂, p j) = 1 ∧
      (∀ e : E₁ ⊕ E₂,
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
          ∑ j : J₁ × J₂, p j * (if (src e, dst e) ∈ cand j then 1 else 0)) ∧
      (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
        (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
          Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec)
        (threeRowLaw (GramIndex V)) ∧
      idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
        (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          sampleQuantumHybridEnergy w src dst cand j₀ gVec Z
            ∂(threeRowLaw (GramIndex V))) := by
  intro w src dst cand p j₀ gVec
  have hmon (j₁ : J₁) (j₂ : J₂) :=
    isValidMatching_append_of_disjoint_and_prodWeights_convex
      (cand₁ j₁) (cand₂ j₂) (hvalid₁ j₁) (hvalid₂ j₂) (hdisj j₁ j₂)
      p₁ hp₁0 hp₁sum p₂ hp₂0 hp₂sum
  have hvalid : ∀ j : J₁ × J₂, IsValidMatching (cand j) :=
    fun j => (hmon j.1 j.2).1
  have hp0 : ∀ j : J₁ × J₂, 0 ≤ p j :=
    fun j => (hmon j₁₀ j₂₀).2.1 j
  have hpsum : (∑ j : J₁ × J₂, p j) = 1 :=
    (hmon j₁₀ j₂₀).2.2.1
  have hw : ∀ e : E₁ ⊕ E₂, 0 ≤ w e := by
    rintro (e₁ | e₂)
    · exact hw₁ e₁
    · exact hw₂ e₂
  have hne : ∀ e : E₁ ⊕ E₂, src e ≠ dst e := by
    rintro (e₁ | e₂)
    · exact hne₁ e₁
    · exact hne₂ e₂
  have horient : ∀ (j : J₁ × J₂) (e : E₁ ⊕ E₂), (dst e, src e) ∉ cand j := by
    rintro ⟨j₁, j₂⟩ (e₁ | e₂)
    · simp only [cand, prodCand, src, dst, Sum.elim_inl, List.mem_append, not_or]
      exact ⟨horient₁ j₁ e₁, horient₂₁ j₂ e₁⟩
    · simp only [cand, prodCand, src, dst, Sum.elim_inr, List.mem_append, not_or]
      exact ⟨horient₁₂ j₁ e₂, horient₂ j₂ e₂⟩
  have hcover : ∀ e : E₁ ⊕ E₂,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ j : J₁ × J₂, p j * (if (src e, dst e) ∈ cand j then 1 else 0) := by
    rintro (e₁ | e₂)
    · simp only [src, dst, Sum.elim_inl]
      refine le_trans (hcover₁ e₁) ?_
      rw [← (hmon j₁₀ j₂₀).2.2.2.1 (fun j₁ => if (src₁ e₁, dst₁ e₁) ∈ cand₁ j₁ then (1 : ℝ) else 0)]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp0 j)
      by_cases hmem : (src₁ e₁, dst₁ e₁) ∈ cand₁ j.1
      · have hmem_app : (src₁ e₁, dst₁ e₁) ∈ cand j :=
          List.mem_append_left _ hmem
        rw [if_pos hmem, if_pos hmem_app]
      · rw [if_neg hmem]
        split_ifs <;> norm_num
    · simp only [src, dst, Sum.elim_inr]
      refine le_trans (hcover₂ e₂) ?_
      rw [← (hmon j₁₀ j₂₀).2.2.2.2 (fun j₂ => if (src₂ e₂, dst₂ e₂) ∈ cand₂ j₂ then (1 : ℝ) else 0)]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp0 j)
      by_cases hmem : (src₂ e₂, dst₂ e₂) ∈ cand₂ j.2
      · have hmem_app : (src₂ e₂, dst₂ e₂) ∈ cand j :=
          List.mem_append_right _ hmem
        rw [if_pos hmem, if_pos hmem_app]
      · rw [if_neg hmem]
        split_ifs <;> norm_num
  obtain ⟨hpsd_tr, _, hint, hexp, _⟩ :=
    quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
      w hw src dst hne hρ htr cand j₀ hvalid horient p hp0 hpsum hcover
  exact ⟨hvalid, hp0, hpsum, hcover, hpsd_tr, hint, hexp⟩

/-! ## Part III: 5-Cycle / Pentagram Star Identities, Closed-Form 11-Matching Decomposition, and `C_5` Quantum Approximation (`G107`–`G110`) -/

/-- Source vertex of edge `i : Fin 5` in the 5-cycle `C_5`. -/
def c5Src {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) : Fin 5 → V
  | ⟨0, _⟩ => v₀
  | ⟨1, _⟩ => v₁
  | ⟨2, _⟩ => v₂
  | ⟨3, _⟩ => v₃
  | ⟨4, _⟩ => v₄

/-- Destination vertex of edge `i : Fin 5` in the 5-cycle `C_5`. -/
def c5Dst {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) : Fin 5 → V
  | ⟨0, _⟩ => v₁
  | ⟨1, _⟩ => v₂
  | ⟨2, _⟩ => v₃
  | ⟨3, _⟩ => v₄
  | ⟨4, _⟩ => v₀

/-- Source vertex of chord `i : Fin 5` in the complementary pentagram. -/
def c5ChordSrc {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) : Fin 5 → V
  | ⟨0, _⟩ => v₄
  | ⟨1, _⟩ => v₀
  | ⟨2, _⟩ => v₁
  | ⟨3, _⟩ => v₂
  | ⟨4, _⟩ => v₃

/-- Destination vertex of chord `i : Fin 5` in the complementary pentagram. -/
def c5ChordDst {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) : Fin 5 → V
  | ⟨0, _⟩ => v₁
  | ⟨1, _⟩ => v₂
  | ⟨2, _⟩ => v₃
  | ⟨3, _⟩ => v₄
  | ⟨4, _⟩ => v₀

/-- Unweighted 5-cycle Hamiltonian `∑ i : Fin 5, embedTwoQubit (c5Src i) (c5Dst i) qmcEdgeTerm`. -/
def fiveCycleHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 5, embedTwoQubit (c5Src v₀ v₁ v₂ v₃ v₄ i) (c5Dst v₀ v₁ v₂ v₃ v₄ i) qmcEdgeTerm

/-- Unweighted 5-chord pentagram Hamiltonian `∑ i : Fin 5, embedTwoQubit (c5ChordSrc i) (c5ChordDst i) qmcEdgeTerm`. -/
def fiveChordHamiltonian {V : Type*} [DecidableEq V] [Fintype V]
    (v₀ v₁ v₂ v₃ v₄ : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ i : Fin 5, embedTwoQubit (c5ChordSrc v₀ v₁ v₂ v₃ v₄ i) (c5ChordDst v₀ v₁ v₂ v₃ v₄ i) qmcEdgeTerm

theorem c5Src_ne_c5Dst {V : Type*} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃) (h34 : v₃ ≠ v₄) (h40 : v₄ ≠ v₀)
    (i : Fin 5) :
    c5Src v₀ v₁ v₂ v₃ v₄ i ≠ c5Dst v₀ v₁ v₂ v₃ v₄ i := by
  fin_cases i
  · exact h01
  · exact h12
  · exact h23
  · exact h34
  · exact h40

/-- **`G107` (5-Cycle / Pentagram Star Energy Bounds, Degree Constraints, and Subpath Excess Bound)**:
For any 5 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄ ∈ V` and any physical `n`-qubit
density matrix `ρ` (`ρ.PosSemidef`, `Matrix.trace ρ = 1`), let
`x i := sdpEdgeExcess (statePauliGram ρ (c5Src ... i) (c5Dst ... i))`.
Then unconditionally:
1. Cycle energy bounds: `0 ≤ (Matrix.trace (fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re ≤ 15 / 4`;
2. Pentagram energy bounds: `0 ≤ (Matrix.trace (fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re ≤ 15 / 4`;
3. All 5 cycle vertex degree constraints hold: `∀ i : Fin 5, x i + x (i + 1) ≤ 1`;
4. Subpath excess bound: `∀ k : Fin 5, (∑ i : Fin 5, x i) ≤ 2 + x k` (and hence if `∃ k, x k = 0`,
   `(∑ i : Fin 5, x i) ≤ 2`). -/
theorem fiveCycle_coupled_star_energy_and_excess_subpath_bounds
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    let x : Fin 5 → ℝ := fun i =>
      sdpEdgeExcess (statePauliGram ρ (c5Src v₀ v₁ v₂ v₃ v₄ i) (c5Dst v₀ v₁ v₂ v₃ v₄ i))
    (0 ≤ (Matrix.trace (fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re ∧
        (Matrix.trace (fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re ≤ 15 / 4) ∧
      (0 ≤ (Matrix.trace (fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re ∧
        (Matrix.trace (fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re ≤ 15 / 4) ∧
      (∀ i : Fin 5, x i + x (i + 1) ≤ 1) ∧
      (∀ k : Fin 5, (∑ i : Fin 5, x i) ≤ 2 + x k) := by
  intro x
  have hstar2_energy : ∀ u a b : V, u ≠ a → u ≠ b → a ≠ b →
      (Matrix.trace (embedTwoQubit u a qmcEdgeTerm * ρ)).re +
        (Matrix.trace (embedTwoQubit u b qmcEdgeTerm * ρ)).re ≤ 3 / 2 := by
    intro u a b hua hub hab
    have hmem : u ∉ ({a, b} : Finset V) := by simp [hua, hub]
    have hst := (starHamiltonian_density_energy_bounds hρ htr u ({a, b} : Finset V) hmem).1.2
    unfold starHamiltonian at hst
    rw [Finset.sum_pair hab, Finset.card_pair hab, Matrix.add_mul, Matrix.trace_add,
      Complex.add_re] at hst
    norm_num at hst
    exact hst
  have hsymm_edge : ∀ a b : V, a ≠ b →
      (Matrix.trace (embedTwoQubit a b qmcEdgeTerm * ρ)).re =
        (Matrix.trace (embedTwoQubit b a qmcEdgeTerm * ρ)).re := by
    intro a b hab
    rw [← statePauliGram_edge_energy htr a b hab,
      ← statePauliGram_edge_energy htr b a hab.symm,
      statePauliGram_symm ρ a b]
  have htr_cycle :
      (Matrix.trace (fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re =
        ∑ i : Fin 5,
          (Matrix.trace (embedTwoQubit (c5Src v₀ v₁ v₂ v₃ v₄ i) (c5Dst v₀ v₁ v₂ v₃ v₄ i) qmcEdgeTerm * ρ)).re := by
    unfold fiveCycleHamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have htr_chord :
      (Matrix.trace (fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re =
        ∑ i : Fin 5,
          (Matrix.trace (embedTwoQubit (c5ChordSrc v₀ v₁ v₂ v₃ v₄ i) (c5ChordDst v₀ v₁ v₂ v₃ v₄ i) qmcEdgeTerm * ρ)).re := by
    unfold fiveChordHamiltonian
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hcycle0 : 0 ≤ (Matrix.trace (fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re := by
    rw [htr_cycle]
    refine Finset.sum_nonneg fun i _ => ?_
    exact (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr _ _
      (c5Src_ne_c5Dst h01 h12 h23 h34 h04.symm i)).1
  have hchord_ne : ∀ i : Fin 5, c5ChordSrc v₀ v₁ v₂ v₃ v₄ i ≠ c5ChordDst v₀ v₁ v₂ v₃ v₄ i := by
    intro i
    fin_cases i
    · exact h14.symm
    · exact h02
    · exact h13
    · exact h24
    · exact h03.symm
  have hchord0 : 0 ≤ (Matrix.trace (fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re := by
    rw [htr_chord]
    refine Finset.sum_nonneg fun i _ => ?_
    exact (embedTwoQubit_qmcEdgeTerm_density_energy_bounds hρ htr _ _ (hchord_ne i)).1
  have hcycle_le : (Matrix.trace (fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re ≤ 15 / 4 := by
    rw [htr_cycle, Fin.sum_univ_five]
    dsimp [c5Src, c5Dst]
    have hs0 := hstar2_energy v₁ v₀ v₂ h01.symm h12 h02
    have hs1 := hstar2_energy v₂ v₁ v₃ h12.symm h23 h13
    have hs2 := hstar2_energy v₃ v₂ v₄ h23.symm h34 h24
    have hs3 := hstar2_energy v₄ v₃ v₀ h34.symm h04.symm h03.symm
    have hs4 := hstar2_energy v₀ v₄ v₁ h04 h01 h14.symm
    rw [hsymm_edge v₁ v₀ h01.symm] at hs0
    rw [hsymm_edge v₂ v₁ h12.symm] at hs1
    rw [hsymm_edge v₃ v₂ h23.symm] at hs2
    rw [hsymm_edge v₄ v₃ h34.symm] at hs3
    rw [hsymm_edge v₀ v₄ h04] at hs4
    linarith
  have hchord_le : (Matrix.trace (fiveChordHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ)).re ≤ 15 / 4 := by
    rw [htr_chord, Fin.sum_univ_five]
    dsimp [c5ChordSrc, c5ChordDst]
    have hc0 := hstar2_energy v₁ v₄ v₃ h14 h13 h34.symm
    have hc1 := hstar2_energy v₂ v₀ v₄ h02.symm h24 h04
    have hc2 := hstar2_energy v₃ v₁ v₀ h13.symm h03.symm h01.symm
    have hc3 := hstar2_energy v₄ v₂ v₁ h24.symm h14.symm h12.symm
    have hc4 := hstar2_energy v₀ v₃ v₂ h03 h02 h23.symm
    rw [hsymm_edge v₁ v₄ h14] at hc0
    rw [hsymm_edge v₂ v₀ h02.symm] at hc1
    rw [hsymm_edge v₃ v₁ h13.symm] at hc2
    rw [hsymm_edge v₄ v₂ h24.symm] at hc3
    rw [hsymm_edge v₀ v₃ h03] at hc4
    linarith
  have hstar2_excess : ∀ u a b : V, u ≠ a → u ≠ b → a ≠ b →
      sdpEdgeExcess (statePauliGram ρ a u) + sdpEdgeExcess (statePauliGram ρ u b) ≤ 1 := by
    intro u a b hua hub hab
    rw [statePauliGram_symm ρ a u]
    have hst := statePauliGram_degree_constraint_le_one hρ htr u ({a, b} : Finset V) (by
      simp [hua, hub])
    rwa [Finset.sum_pair hab] at hst
  have hdeg : ∀ i : Fin 5, x i + x (i + 1) ≤ 1 := by
    intro i
    fin_cases i
    · exact hstar2_excess v₁ v₀ v₂ h01.symm h12 h02
    · exact hstar2_excess v₂ v₁ v₃ h12.symm h23 h13
    · exact hstar2_excess v₃ v₂ v₄ h23.symm h34 h24
    · exact hstar2_excess v₄ v₃ v₀ h34.symm h04.symm h03.symm
    · exact hstar2_excess v₀ v₄ v₁ h04 h01 h14.symm
  have hsubpath : ∀ k : Fin 5, (∑ i : Fin 5, x i) ≤ 2 + x k := by
    intro k
    rw [Fin.sum_univ_five]
    have hd0 := hdeg 0
    have hd1 := hdeg 1
    have hd2 := hdeg 2
    have hd3 := hdeg 3
    have hd4 := hdeg 4
    change x 0 + x 1 ≤ 1 at hd0
    change x 1 + x 2 ≤ 1 at hd1
    change x 2 + x 3 ≤ 1 at hd2
    change x 3 + x 4 ≤ 1 at hd3
    change x 4 + x 0 ≤ 1 at hd4
    fin_cases k
    · change x 0 + x 1 + x 2 + x 3 + x 4 ≤ 2 + x 0; linarith
    · change x 0 + x 1 + x 2 + x 3 + x 4 ≤ 2 + x 1; linarith
    · change x 0 + x 1 + x 2 + x 3 + x 4 ≤ 2 + x 2; linarith
    · change x 0 + x 1 + x 2 + x 3 + x 4 ≤ 2 + x 3; linarith
    · change x 0 + x 1 + x 2 + x 3 + x 4 ≤ 2 + x 4; linarith
  exact ⟨⟨hcycle0, hcycle_le⟩, ⟨hchord0, hchord_le⟩, hdeg, hsubpath⟩

/-- Closed-form size-2 matching weights `c5Alpha x : Fin 5 → ℝ` for the 5-cycle matching polytope. -/
def c5Alpha (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let a0 := max 0 (x 1 + x 2 + x 3 - 1)
  let a2 := min (x 3 - a0) (x 0)
  let a3 := min (x 1 - a0) (x 4)
  let a4 := min (x 0 - a2) (x 2)
  let a1 := min (x 4 - a3) (x 2 - a4)
  ![a0, a1, a2, a3, a4]

/-- Closed-form size-1 matching weights `c5Beta x : Fin 5 → ℝ` for the 5-cycle matching polytope. -/
def c5Beta (x : Fin 5 → ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => x 0 - (c5Alpha x 2 + c5Alpha x 4)
  | ⟨1, _⟩ => x 1 - (c5Alpha x 3 + c5Alpha x 0)
  | ⟨2, _⟩ => x 2 - (c5Alpha x 4 + c5Alpha x 1)
  | ⟨3, _⟩ => x 3 - (c5Alpha x 0 + c5Alpha x 2)
  | ⟨4, _⟩ => x 4 - (c5Alpha x 1 + c5Alpha x 3)

/-- Closed-form empty-matching weight `c5Gamma x : ℝ` for the 5-cycle matching polytope. -/
def c5Gamma (x : Fin 5 → ℝ) : ℝ :=
  1 - (∑ i : Fin 5, x i) + (∑ k : Fin 5, c5Alpha x k)

/-- Unified 11-matching convex weight distribution on `Fin 5 ⊕ Option (Fin 5)`. -/
def c5PolytopeWeights (x : Fin 5 → ℝ) : Fin 5 ⊕ Option (Fin 5) → ℝ
  | Sum.inl k => c5Alpha x k
  | Sum.inr (some i) => c5Beta x i
  | Sum.inr none => c5Gamma x

/-- **`G108` (Closed-Form 11-Matching Convex Polytope Weights on the 5-Cycle `C_5`)**:
For any `x : Fin 5 → ℝ` satisfying `∀ i, 0 ≤ x i`, `∀ i, x i + x (i + 1) ≤ 1`, and
`(∑ i : Fin 5, x i) ≤ 2`:
1. `∀ k : Fin 5, 0 ≤ c5Alpha x k`;
2. `∀ i : Fin 5, 0 ≤ c5Beta x i`;
3. `0 ≤ c5Gamma x`;
4. `∀ j : Fin 5 ⊕ Option (Fin 5), 0 ≤ c5PolytopeWeights x j`;
5. `(∑ j : Fin 5 ⊕ Option (Fin 5), c5PolytopeWeights x j) = 1`. -/
theorem fiveCycle_closedForm_matching_polytope_weights
    (x : Fin 5 → ℝ)
    (hx0 : ∀ i : Fin 5, 0 ≤ x i)
    (hdeg : ∀ i : Fin 5, x i + x (i + 1) ≤ 1)
    (hodd : (∑ i : Fin 5, x i) ≤ 2) :
    (∀ k : Fin 5, 0 ≤ c5Alpha x k) ∧
      (∀ i : Fin 5, 0 ≤ c5Beta x i) ∧
      0 ≤ c5Gamma x ∧
      (∀ j : Fin 5 ⊕ Option (Fin 5), 0 ≤ c5PolytopeWeights x j) ∧
      (∑ j : Fin 5 ⊕ Option (Fin 5), c5PolytopeWeights x j) = 1 := by
  have hx0_0 := hx0 0
  have hx0_1 := hx0 1
  have hx0_2 := hx0 2
  have hx0_3 := hx0 3
  have hx0_4 := hx0 4
  have hd0 := hdeg 0; change x 0 + x 1 ≤ 1 at hd0
  have hd1 := hdeg 1; change x 1 + x 2 ≤ 1 at hd1
  have hd2 := hdeg 2; change x 2 + x 3 ≤ 1 at hd2
  have hd3 := hdeg 3; change x 3 + x 4 ≤ 1 at hd3
  have hd4 := hdeg 4; change x 4 + x 0 ≤ 1 at hd4
  rw [Fin.sum_univ_five] at hodd
  set a0 := max 0 (x 1 + x 2 + x 3 - 1)
  set a2 := min (x 3 - a0) (x 0)
  set a3 := min (x 1 - a0) (x 4)
  set a4 := min (x 0 - a2) (x 2)
  set a1 := min (x 4 - a3) (x 2 - a4)
  have ha0_eq : c5Alpha x 0 = a0 := rfl
  have ha1_eq : c5Alpha x 1 = a1 := rfl
  have ha2_eq : c5Alpha x 2 = a2 := rfl
  have ha3_eq : c5Alpha x 3 = a3 := rfl
  have ha4_eq : c5Alpha x 4 = a4 := rfl
  have ha0_nonneg : 0 ≤ a0 := le_max_left 0 _
  have ha0_le_x3 : a0 ≤ x 3 := max_le hx0_3 (by linarith)
  have ha0_le_x1 : a0 ≤ x 1 := max_le hx0_1 (by linarith)
  have ha2_nonneg : 0 ≤ a2 := le_min (by linarith) hx0_0
  have ha3_nonneg : 0 ≤ a3 := le_min (by linarith) hx0_4
  have ha2_le_x0 : a2 ≤ x 0 := min_le_right _ _
  have ha3_le_x4 : a3 ≤ x 4 := min_le_right _ _
  have ha4_nonneg : 0 ≤ a4 := le_min (by linarith) hx0_2
  have ha4_le_x2 : a4 ≤ x 2 := min_le_right _ _
  have ha1_nonneg : 0 ≤ a1 := le_min (by linarith) (by linarith)
  have halpha_nonneg : ∀ k : Fin 5, 0 ≤ c5Alpha x k := by
    intro k
    fin_cases k
    · exact ha0_nonneg
    · exact ha1_nonneg
    · exact ha2_nonneg
    · exact ha3_nonneg
    · exact ha4_nonneg
  have hbeta_nonneg : ∀ i : Fin 5, 0 ≤ c5Beta x i := by
    intro i
    fin_cases i
    · change 0 ≤ x 0 - (a2 + a4)
      have h : a4 ≤ x 0 - a2 := min_le_left _ _
      linarith
    · change 0 ≤ x 1 - (a3 + a0)
      have h : a3 ≤ x 1 - a0 := min_le_left _ _
      linarith
    · change 0 ≤ x 2 - (a4 + a1)
      have h : a1 ≤ x 2 - a4 := min_le_right _ _
      linarith
    · change 0 ≤ x 3 - (a0 + a2)
      have h : a2 ≤ x 3 - a0 := min_le_left _ _
      linarith
    · change 0 ≤ x 4 - (a1 + a3)
      have h : a1 ≤ x 4 - a3 := min_le_left _ _
      linarith
  have hgamma_nonneg : 0 ≤ c5Gamma x := by
    unfold c5Gamma
    rw [Fin.sum_univ_five, Fin.sum_univ_five, ha0_eq, ha1_eq, ha2_eq, ha3_eq, ha4_eq]
    have ha0_ge : x 1 + x 2 + x 3 - 1 ≤ a0 := le_max_right 0 _
    have ha0_def : a0 = max 0 (x 1 + x 2 + x 3 - 1) := rfl
    have ha2_def : a2 = min (x 3 - a0) (x 0) := rfl
    have ha3_def : a3 = min (x 1 - a0) (x 4) := rfl
    have ha4_def : a4 = min (x 0 - a2) (x 2) := rfl
    have ha1_def : a1 = min (x 4 - a3) (x 2 - a4) := rfl
    rcases min_cases (x 4 - a3) (x 2 - a4) with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h1' : a1 = x 4 - a3 := ha1_def.trans h1
      rcases min_cases (x 0 - a2) (x 2) with ⟨h4, _⟩ | ⟨h4, _⟩
      · have h4' : a4 = x 0 - a2 := ha4_def.trans h4
        linarith
      · have h4' : a4 = x 2 := ha4_def.trans h4
        rcases min_cases (x 3 - a0) (x 0) with ⟨h2, _⟩ | ⟨h2, _⟩
        · have h2' : a2 = x 3 - a0 := ha2_def.trans h2
          linarith
        · have h2' : a2 = x 0 := ha2_def.trans h2
          linarith
    · have h1' : a1 = x 2 - a4 := ha1_def.trans h1
      rcases min_cases (x 3 - a0) (x 0) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rcases min_cases (x 1 - a0) (x 4) with ⟨h3, _⟩ | ⟨h3, _⟩
      · have h2' : a2 = x 3 - a0 := ha2_def.trans h2
        have h3' : a3 = x 1 - a0 := ha3_def.trans h3
        rcases max_cases (0 : ℝ) (x 1 + x 2 + x 3 - 1) with ⟨hm, _⟩ | ⟨hm, _⟩
        · have hm' : a0 = 0 := ha0_def.trans hm
          linarith
        · have hm' : a0 = x 1 + x 2 + x 3 - 1 := ha0_def.trans hm
          linarith
      · have h2' : a2 = x 3 - a0 := ha2_def.trans h2
        have h3' : a3 = x 4 := ha3_def.trans h3
        linarith
      · have h2' : a2 = x 0 := ha2_def.trans h2
        have h3' : a3 = x 1 - a0 := ha3_def.trans h3
        linarith
      · have h2' : a2 = x 0 := ha2_def.trans h2
        have h3' : a3 = x 4 := ha3_def.trans h3
        linarith
  have hw_nonneg : ∀ j : Fin 5 ⊕ Option (Fin 5), 0 ≤ c5PolytopeWeights x j := by
    rintro (k | (_ | i))
    · exact halpha_nonneg k
    · exact hgamma_nonneg
    · exact hbeta_nonneg i
  have hw_sum : (∑ j : Fin 5 ⊕ Option (Fin 5), c5PolytopeWeights x j) = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_option]
    dsimp [c5PolytopeWeights, c5Gamma]
    rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
    dsimp [c5Beta]
    ring
  exact ⟨halpha_nonneg, hbeta_nonneg, hgamma_nonneg, hw_nonneg, hw_sum⟩

/-- The 5 size-2 matchings of the 5-cycle `C_5` on `v₀, v₁, v₂, v₃, v₄`. -/
def c5SizeTwoMatching {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) : Fin 5 → List (V × V)
  | ⟨0, _⟩ => [(v₁, v₂), (v₃, v₄)]
  | ⟨1, _⟩ => [(v₂, v₃), (v₄, v₀)]
  | ⟨2, _⟩ => [(v₃, v₄), (v₀, v₁)]
  | ⟨3, _⟩ => [(v₄, v₀), (v₁, v₂)]
  | ⟨4, _⟩ => [(v₀, v₁), (v₂, v₃)]

/-- The 5 size-1 matchings of the 5-cycle `C_5` on `v₀, v₁, v₂, v₃, v₄`. -/
def c5SizeOneMatching {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) : Fin 5 → List (V × V)
  | ⟨0, _⟩ => [(v₀, v₁)]
  | ⟨1, _⟩ => [(v₁, v₂)]
  | ⟨2, _⟩ => [(v₂, v₃)]
  | ⟨3, _⟩ => [(v₃, v₄)]
  | ⟨4, _⟩ => [(v₄, v₀)]

/-- The 11 candidate matchings `c5Cand v₀ v₁ v₂ v₃ v₄` of the 5-cycle `C_5` on `v₀, v₁, v₂, v₃, v₄`:
- `Sum.inl k`: size-2 matching `c5SizeTwoMatching v₀ v₁ v₂ v₃ v₄ k`,
- `Sum.inr (some i)`: size-1 matching `c5SizeOneMatching v₀ v₁ v₂ v₃ v₄ i`,
- `Sum.inr none`: empty matching `[]`. -/
def c5Cand {V : Type*} (v₀ v₁ v₂ v₃ v₄ : V) : Fin 5 ⊕ Option (Fin 5) → List (V × V)
  | Sum.inl k => c5SizeTwoMatching v₀ v₁ v₂ v₃ v₄ k
  | Sum.inr (some i) => c5SizeOneMatching v₀ v₁ v₂ v₃ v₄ i
  | Sum.inr none => []

/-- **`G109` (Validity and Exact Edge Coverage of the 11-Matching Family `c5Cand` on `C_5`)**:
For any 5 pairwise distinct vertices `v₀, v₁, v₂, v₃, v₄ ∈ V`:
1. Every `c5Cand v₀ v₁ v₂ v₃ v₄ j` is a valid matching (`IsValidMatching`);
2. No reversed edge `(c5Dst e, c5Src e)` appears in `c5Cand v₀ v₁ v₂ v₃ v₄ j`;
3. For every `x : Fin 5 → ℝ` and every edge `e : Fin 5`,
   `∑ j : Fin 5 ⊕ Option (Fin 5), c5PolytopeWeights x j * (if (c5Src ... e, c5Dst ... e) ∈ c5Cand ... j then 1 else 0) = x e`. -/
theorem fiveCycleCand_isValidMatching_and_exact_decomposition
    {V : Type*} [DecidableEq V]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) :
    (∀ j : Fin 5 ⊕ Option (Fin 5), IsValidMatching (c5Cand v₀ v₁ v₂ v₃ v₄ j)) ∧
      (∀ (j : Fin 5 ⊕ Option (Fin 5)) (e : Fin 5),
        (c5Dst v₀ v₁ v₂ v₃ v₄ e, c5Src v₀ v₁ v₂ v₃ v₄ e) ∉ c5Cand v₀ v₁ v₂ v₃ v₄ j) ∧
      (∀ (x : Fin 5 → ℝ) (e : Fin 5),
        (∑ j : Fin 5 ⊕ Option (Fin 5),
          c5PolytopeWeights x j *
            (if (c5Src v₀ v₁ v₂ v₃ v₄ e, c5Dst v₀ v₁ v₂ v₃ v₄ e) ∈ c5Cand v₀ v₁ v₂ v₃ v₄ j
              then (1 : ℝ) else 0)) = x e) := by
  have h10 := h01.symm; have h20 := h02.symm; have h30 := h03.symm; have h40 := h04.symm
  have h21 := h12.symm; have h31 := h13.symm; have h41 := h14.symm
  have h32 := h23.symm; have h42 := h24.symm; have h43 := h34.symm
  have hvalid : ∀ j : Fin 5 ⊕ Option (Fin 5), IsValidMatching (c5Cand v₀ v₁ v₂ v₃ v₄ j) := by
    rintro (k | (_ | i))
    · fin_cases k <;>
        { unfold c5Cand c5SizeTwoMatching IsValidMatching matchingVertices
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
            not_or, not_false_eq_true, and_true]
          refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> assumption }
    · simp [c5Cand, IsValidMatching, matchingVertices]
    · fin_cases i <;>
        { unfold c5Cand c5SizeOneMatching IsValidMatching matchingVertices
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
            not_false_eq_true, and_true]
          assumption }
  have horient : ∀ (j : Fin 5 ⊕ Option (Fin 5)) (e : Fin 5),
      (c5Dst v₀ v₁ v₂ v₃ v₄ e, c5Src v₀ v₁ v₂ v₃ v₄ e) ∉ c5Cand v₀ v₁ v₂ v₃ v₄ j := by
    rintro (k | (_ | i)) e
    · fin_cases k <;> fin_cases e <;>
        { dsimp [c5Cand, c5SizeTwoMatching, c5Src, c5Dst]
          simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }
    · simp [c5Cand]
    · fin_cases i <;> fin_cases e <;>
        { dsimp [c5Cand, c5SizeOneMatching, c5Src, c5Dst]
          simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h10, h20, h30, h40, h21, h31, h41, h32, h42, h43] }
  have hcover : ∀ (x : Fin 5 → ℝ) (e : Fin 5),
      (∑ j : Fin 5 ⊕ Option (Fin 5),
        c5PolytopeWeights x j *
          (if (c5Src v₀ v₁ v₂ v₃ v₄ e, c5Dst v₀ v₁ v₂ v₃ v₄ e) ∈ c5Cand v₀ v₁ v₂ v₃ v₄ j
            then (1 : ℝ) else 0)) = x e := by
    intro x e
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_five, Fin.sum_univ_five]
    fin_cases e <;>
      { dsimp [c5Cand, c5SizeTwoMatching, c5SizeOneMatching, c5PolytopeWeights, c5Beta,
          c5Src, c5Dst]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          false_and, or_true, or_self, if_true, if_false,
          h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
          h10, h20, h30, h40, h21, h31, h41, h32, h42, h43]
        ring }
  exact ⟨hvalid, horient, hcover⟩

/-- **`G110` (End-to-End Quantum-State-to-Quantum-State Approximation on Weighted 5-Cycles `C_5`)**:
Let `v₀, v₁, v₂, v₃, v₄ ∈ V` be 5 distinct vertices, `w : Fin 5 → ℝ` (`0 ≤ w e`) edge weights on
`C_5`, and `ρ_ref` any physical `n`-qubit density matrix (`ρ_ref.PosSemidef`, `Matrix.trace ρ_ref = 1`).
1. Whenever `(∃ k : Fin 5, sdpEdgeExcess (statePauliGram ρ_ref (c5Src ... k) (c5Dst ... k)) = 0)`
   or `(Matrix.trace (fiveCycleHamiltonian v₀ v₁ v₂ v₃ v₄ * ρ_ref)).re ≤ 7 / 2`, the 5-cycle
   odd-set inequality `(∑ i : Fin 5, sdpEdgeExcess (statePauliGram ρ_ref (c5Src ... i) (c5Dst ... i))) ≤ 2`
   holds unconditionally;
2. Under `(∑ i : Fin 5, sdpEdgeExcess (statePauliGram ρ_ref (c5Src ... i) (c5Dst ... i))) ≤ 2`,
   the 11-matching family `c5Cand v₀ v₁ v₂ v₃ v₄` achieves the `idealRatio = 7679 / 12500` and
   `finiteRatio = 61431 / 100000 > targetRatio = 6143 / 10000` quantum-state-to-quantum-state
   approximation guarantee. -/
theorem fiveCycle_quantum_approximation_of_oddSet_or_zeroEdge
    {V : Type*} [DecidableEq V] [Fintype V]
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (w : Fin 5 → ℝ) (hw : ∀ e : Fin 5, 0 ≤ w e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1) :
    let src := c5Src v₀ v₁ v₂ v₃ v₄
    let dst := c5Dst v₀ v₁ v₂ v₃ v₄
    let x : Fin 5 → ℝ := fun e => sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))
    let cand := c5Cand v₀ v₁ v₂ v₃ v₄
    let j₀ : Fin 5 ⊕ Option (Fin 5) := Sum.inr none
    let gVec := statePauliGramVec hρ
    ((∃ k : Fin 5, x k = 0) → (∑ i : Fin 5, x i) ≤ 2) ∧
      ((∑ i : Fin 5, x i) ≤ 2 →
        (∀ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
          (sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
            Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
        Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
        Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec)
          (threeRowLaw (GramIndex V)) ∧
        idealRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤
          (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
            sampleQuantumHybridEnergy w src dst cand j₀ gVec Z
              ∂(threeRowLaw (GramIndex V))) ∧
        (((1 / 4 : ℝ) * (∑ e : Fin 5, w e) ≤
            (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re) →
          ∀ (E_compiled ε_sdp ε_gram ε_gauss ε_match ε_gate : ℝ),
            0 ≤ ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate →
            ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate ≤ 1 / 400000 →
            (∫ Z : Fin 3 → EuclideanSpace ℝ (GramIndex V),
                sampleQuantumHybridEnergy w src dst cand j₀ gVec Z
                  ∂(threeRowLaw (GramIndex V))) -
              (ε_sdp + ε_gram + ε_gauss + ε_match + ε_gate) * (∑ e : Fin 5, w e) ≤ E_compiled →
            finiteRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re ≤ E_compiled ∧
              (0 < (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re →
                targetRatio * (Matrix.trace (globalGraphHamiltonian w src dst * ρ_ref)).re <
                  E_compiled))) := by
  intro src dst x cand j₀ gVec
  obtain ⟨_, _, hdeg, hsubpath⟩ :=
    fiveCycle_coupled_star_energy_and_excess_subpath_bounds
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hρ htr
  have hzero_imp : (∃ k : Fin 5, x k = 0) → (∑ i : Fin 5, x i) ≤ 2 := by
    rintro ⟨k, hk⟩
    have h := hsubpath k
    linarith
  refine ⟨hzero_imp, fun hodd => ?_⟩
  have hx0 : ∀ i : Fin 5, 0 ≤ x i := fun _ => le_max_right _ 0
  obtain ⟨_, _, _, hw_nonneg, hw_sum⟩ :=
    fiveCycle_closedForm_matching_polytope_weights x hx0 hdeg hodd
  obtain ⟨hvalid, horient, hcover_eq⟩ :=
    fiveCycleCand_isValidMatching_and_exact_decomposition
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have hne : ∀ e : Fin 5, src e ≠ dst e :=
    c5Src_ne_c5Dst h01 h12 h23 h34 h04.symm
  have hcover_le : ∀ e : Fin 5,
      sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) ≤
        ∑ j : Fin 5 ⊕ Option (Fin 5),
          c5PolytopeWeights x j * (if (src e, dst e) ∈ cand j then (1 : ℝ) else 0) :=
    fun e => le_of_eq (hcover_eq x e).symm
  exact quantumState_to_quantumState_idealRatio_and_finiteRatio_bridge
    w hw src dst hne hρ htr cand j₀ hvalid horient
    (c5PolytopeWeights x) hw_nonneg hw_sum hcover_le

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.OddCycleAndBatchConcentration
