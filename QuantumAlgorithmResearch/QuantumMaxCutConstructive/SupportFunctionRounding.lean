import QuantumAlgorithmResearch.QuantumMaxCutConstructive.EndToEndQuantumApproximation
set_option backward.isDefEq.respectTransparency false
/-!
# Matching support comparisons and the existing Gaussian rounding selectors

This module replaces the convex-decomposition premise in the samplewise
rounding argument by an explicit comparison against every nonnegative test
weight. Two instances of that comparison, for the UPM positive gains and the
singlet gains, feed the existing finite argmax selectors. Their actual quantum
energy then satisfies the existing ideal expectation bound.

The support comparison remains a hypothesis, including in the physical-state
wrapper. No general matching spectral theorem or candidate-coverage theorem is
asserted here. Enumerating a finite candidate family is not a polynomial-time
algorithm claim, and no finite-precision implementation is constructed.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.SupportFunctionRounding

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

noncomputable section

/-- Every nonnegative linear test of `x` is bounded by some candidate's edge
incidence score. This definition does not assert validity or completeness of
the candidate family; those are separate mathematical obligations. -/
def HasNonnegativeMatchingSupport {V E J : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) (cand : J → List (V × V)) (x : E → ℝ) : Prop :=
  ∀ c : E → ℝ, (∀ e : E, 0 ≤ c e) →
    ∃ j : J, (∑ e : E, c e * x e) ≤
      ∑ e : E, c e * (if (src e, dst e) ∈ cand j then 1 else 0)

/-- Two nonnegative support tests give lower bounds on the scores of the
existing actual argmax selectors. The support witnesses are only used in
pointwise comparisons, so no measurability of those witnesses is required. -/
theorem selectedMatchingWeights_ge_of_support
    {V E I J : Type*} [DecidableEq V] [Fintype E] [Fintype I] [Fintype J]
    (w : E → ℝ) (hw : ∀ e : E, 0 ≤ w e)
    (src dst : E → V) (cand : J → List (V × V)) (j₀ : J)
    (gVec : V → EuclideanSpace ℝ I) (x : E → ℝ)
    (hsupport : HasNonnegativeMatchingSupport src dst cand x) :
    (∀ Z : Fin 3 → EuclideanSpace ℝ I,
      (∑ e : E, w e * (x e *
        cardPositiveGain
          (blochInner (gramRoundedBloch gVec Z (src e))
            (gramRoundedBloch gVec Z (dst e))))) ≤
        upmMatchingWeight w src dst gVec
          (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z)) Z) ∧
    (∑ e : E, w e * (x e * (3 / 4))) ≤
      singletMatchingWeight w src dst
        (cand (selectMaxSingletIndex w src dst cand j₀)) := by
  obtain ⟨hdom_upm, hdom_sing, _, _⟩ :=
    selectMaxMatchingIndex_measurable_and_dominates w src dst cand j₀ gVec
  constructor
  · intro Z
    let gain : E → ℝ := fun e =>
      cardPositiveGain
        (blochInner (gramRoundedBloch gVec Z (src e))
          (gramRoundedBloch gVec Z (dst e)))
    have hgain : ∀ e : E, 0 ≤ gain e := fun _ => le_max_right _ 0
    obtain ⟨j, hj⟩ := hsupport (fun e => w e * gain e)
      (fun e => mul_nonneg (hw e) (hgain e))
    calc
      (∑ e : E, w e * (x e * gain e)) =
          ∑ e : E, (w e * gain e) * x e := by
            apply Finset.sum_congr rfl
            intro e _
            ring
      _ ≤ ∑ e : E, (w e * gain e) *
          (if (src e, dst e) ∈ cand j then 1 else 0) := hj
      _ = upmMatchingWeight w src dst gVec (cand j) Z := by
        unfold upmMatchingWeight
        apply Finset.sum_congr rfl
        intro e _
        dsimp only [gain]
        ring
      _ ≤ upmMatchingWeight w src dst gVec
          (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z)) Z := hdom_upm Z j
  · obtain ⟨j, hj⟩ := hsupport (fun e => w e * (3 / 4))
      (fun e => mul_nonneg (hw e) (by norm_num))
    calc
      (∑ e : E, w e * (x e * (3 / 4))) =
          ∑ e : E, (w e * (3 / 4)) * x e := by
            apply Finset.sum_congr rfl
            intro e _
            ring
      _ ≤ ∑ e : E, (w e * (3 / 4)) *
          (if (src e, dst e) ∈ cand j then 1 else 0) := hj
      _ = singletMatchingWeight w src dst (cand j) := by
        unfold singletMatchingWeight
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ ≤ singletMatchingWeight w src dst
          (cand (selectMaxSingletIndex w src dst cand j₀)) := hdom_sing j

/-- The existing selected quantum state dominates the hybrid lower bound for
any `x` with nonnegative matching support. No Gram feasibility or convex
weights are needed for this pointwise statement. -/
theorem sampleQuantumHybridEnergy_dominates_of_support
    {V E I J : Type*} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    (w : E → ℝ) (hw : ∀ e : E, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e : E, src e ≠ dst e)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E), (dst e, src e) ∉ cand j)
    (gVec : V → EuclideanSpace ℝ I) (x : E → ℝ)
    (hsupport : HasNonnegativeMatchingSupport src dst cand x) :
    ∀ Z : Fin 3 → EuclideanSpace ℝ I,
      ((sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
        Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      sampleHybridGraphLowerBound w src dst gVec x Z ≤
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z := by
  obtain ⟨hupm, hsing⟩ :=
    selectedMatchingWeights_ge_of_support w hw src dst cand j₀ gVec x hsupport
  intro Z
  refine ⟨?_, ?_⟩
  · exact globalHybridDensity_posSemidef_and_trace_one
      (gramRoundedBloch gVec Z) (gramRoundedBloch_unit gVec Z)
      (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z))
      (cand (selectMaxSingletIndex w src dst cand j₀)) (hvalid _) (hvalid _)
  · have hlower_split : sampleHybridGraphLowerBound w src dst gVec x Z =
        (22 / 25) *
          ((∑ e : E, w e *
              cardBaselineEnergy
                (blochInner (gramRoundedBloch gVec Z (src e))
                  (gramRoundedBloch gVec Z (dst e)))) +
            ∑ e : E, w e * (x e *
              cardPositiveGain
                (blochInner (gramRoundedBloch gVec Z (src e))
                  (gramRoundedBloch gVec Z (dst e))))) +
        (3 / 25) *
          ((∑ e : E, w e * (1 / 4)) +
            ∑ e : E, w e * (x e * (3 / 4))) := by
      unfold sampleHybridGraphLowerBound sampleHybridEdgeScore
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    have hsing_split :
        (∑ e : E, w e *
          (1 / 4 + if (src e, dst e) ∈ cand (selectMaxSingletIndex w src dst cand j₀)
            then 3 / 4 else 0)) =
        (∑ e : E, w e * (1 / 4)) +
          singletMatchingWeight w src dst
            (cand (selectMaxSingletIndex w src dst cand j₀)) := by
      unfold singletMatchingWeight
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    rw [hlower_split,
      sampleQuantumHybridEnergy_eq_decomp w src dst hne cand j₀ hvalid horient gVec Z,
      hsing_split]
    linarith [hupm Z]

/-- Measurability and integrability of the actual finite-selector energy do
not depend on a convex decomposition or on a support comparison. -/
theorem sampleQuantumHybridEnergy_measurable_integrable
    {V E I J : Type*} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    (w : E → ℝ) (src dst : E → V) (hne : ∀ e : E, src e ≠ dst e)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E), (dst e, src e) ∉ cand j)
    (gVec : V → EuclideanSpace ℝ I) :
    Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
      Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) (threeRowLaw I) := by
  obtain ⟨_, _, hmeas_upm, hint_upm⟩ :=
    selectMaxMatchingIndex_measurable_and_dominates w src dst cand j₀ gVec
  have hdecomp : sampleQuantumHybridEnergy w src dst cand j₀ gVec =
      fun Z : Fin 3 → EuclideanSpace ℝ I =>
        (22 / 25) *
          ((∑ e : E, w e *
              cardBaselineEnergy
                (blochInner (gramRoundedBloch gVec Z (src e))
                  (gramRoundedBloch gVec Z (dst e)))) +
            upmMatchingWeight w src dst gVec
              (cand (selectMaxMatchingIndex w src dst cand j₀ gVec Z)) Z) +
        (3 / 25) *
          (∑ e : E, w e *
            (1 / 4 + if (src e, dst e) ∈ cand (selectMaxSingletIndex w src dst cand j₀)
              then 3 / 4 else 0)) := by
    ext Z
    exact sampleQuantumHybridEnergy_eq_decomp w src dst hne cand j₀ hvalid horient gVec Z
  have hmeas_base : Measurable (fun Z : Fin 3 → EuclideanSpace ℝ I =>
      ∑ e : E, w e *
        cardBaselineEnergy
          (blochInner (gramRoundedBloch gVec Z (src e))
            (gramRoundedBloch gVec Z (dst e)))) := by
    refine Finset.measurable_sum Finset.univ fun e _ => ?_
    simp_rw [blochInner_gramRoundedBloch]
    unfold cardBaselineEnergy directionInner
    fun_prop
  have hint_base : Integrable (fun Z : Fin 3 → EuclideanSpace ℝ I =>
      ∑ e : E, w e *
        cardBaselineEnergy
          (blochInner (gramRoundedBloch gVec Z (src e))
            (gramRoundedBloch gVec Z (dst e)))) (threeRowLaw I) :=
    integrable_finsetSum Finset.univ fun e _ =>
      (integrable_cardBaselineEnergy_gramRoundedBloch gVec (src e) (dst e)).const_mul (w e)
  rw [hdecomp]
  exact ⟨((hmeas_base.add hmeas_upm).const_mul (22 / 25)).add measurable_const,
    ((hint_base.add hint_upm).const_mul (22 / 25)).add (integrable_const _)⟩

/-- Conditional ideal rounding guarantee from matching support comparisons.
The conclusion concerns the unchanged finite argmax selectors and their
genuine quantum energy; it has no convex-decomposition premise. -/
theorem sampleQuantumHybridEnergy_expectation_ge_idealRatio_of_support
    {V E I J : Type*} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    (w : E → ℝ) (hw : ∀ e : E, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e : E, src e ≠ dst e)
    (gVec : V → EuclideanSpace ℝ I) (hg : ∀ v : V, ‖gVec v‖ = 1)
    (hs : ∀ e : E, ⟪gVec (src e), gVec (dst e)⟫ ≤ 1 / 3)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E), (dst e, src e) ∉ cand j)
    (x : E → ℝ)
    (hx : ∀ e : E, sdpEdgeExcess ⟪gVec (src e), gVec (dst e)⟫ ≤ x e)
    (hsupport : HasNonnegativeMatchingSupport src dst cand x) :
    (∀ Z : Fin 3 → EuclideanSpace ℝ I,
      ((sampleGlobalHybridDensity w src dst cand j₀ gVec Z).PosSemidef ∧
        Matrix.trace (sampleGlobalHybridDensity w src dst cand j₀ gVec Z) = 1) ∧
      sampleHybridGraphLowerBound w src dst gVec x Z ≤
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z) ∧
    Measurable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) ∧
    Integrable (sampleQuantumHybridEnergy w src dst cand j₀ gVec) (threeRowLaw I) ∧
    idealRatio * (∑ e : E, w e * cardEdgeVal ⟪gVec (src e), gVec (dst e)⟫) ≤
      ∫ Z : Fin 3 → EuclideanSpace ℝ I,
        sampleQuantumHybridEnergy w src dst cand j₀ gVec Z ∂(threeRowLaw I) := by
  have hpointwise := sampleQuantumHybridEnergy_dominates_of_support
    w hw src dst hne cand j₀ hvalid horient gVec x hsupport
  obtain ⟨hmeas, hint⟩ := sampleQuantumHybridEnergy_measurable_integrable
    w src dst hne cand j₀ hvalid horient gVec
  obtain ⟨hint_lb, _, hideal⟩ :=
    integral_sampleHybridGraphLowerBound_ge_idealRatio w hw src dst gVec hg hs x hx
  refine ⟨hpointwise, hmeas, hint, ?_⟩
  exact le_trans hideal (integral_mono hint_lb hint fun Z => (hpointwise Z).2)

/-- Physical-state wrapper for the support-function rounding theorem.
Its support premise must still be supplied for the reference state's excess
vector. This is an ideal expectation statement, with no algorithmic runtime
or finite-precision realization asserted. -/
theorem quantumState_idealRatio_of_matching_support
    {V E J : Type*} [DecidableEq V] [Fintype V] [Fintype E] [Fintype J]
    (w : E → ℝ) (hw : ∀ e : E, 0 ≤ w e)
    (src dst : E → V) (hne : ∀ e : E, src e ≠ dst e)
    {ρ_ref : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hρ : ρ_ref.PosSemidef) (htr : Matrix.trace ρ_ref = 1)
    (cand : J → List (V × V)) (j₀ : J)
    (hvalid : ∀ j : J, IsValidMatching (cand j))
    (horient : ∀ (j : J) (e : E), (dst e, src e) ∉ cand j)
    (hsupport : HasNonnegativeMatchingSupport src dst cand
      (fun e => sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)))) :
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
  dsimp only
  obtain ⟨hinner, hunit, hbox, henergy⟩ :=
    statePauliGramVec_inner_and_bounds hρ htr w src dst hne
  have hs : ∀ e : E,
      ⟪statePauliGramVec hρ (src e), statePauliGramVec hρ (dst e)⟫ ≤ 1 / 3 :=
    fun e => (hbox (src e) (dst e) (hne e)).2
  have hx : ∀ e : E,
      sdpEdgeExcess ⟪statePauliGramVec hρ (src e), statePauliGramVec hρ (dst e)⟫ ≤
        sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e)) := by
    intro e
    rw [hinner (src e) (dst e)]
  obtain ⟨hstate, hmeas, hint, hideal⟩ :=
    sampleQuantumHybridEnergy_expectation_ge_idealRatio_of_support
      w hw src dst hne (statePauliGramVec hρ) hunit hs cand j₀ hvalid horient
      (fun e => sdpEdgeExcess (statePauliGram ρ_ref (src e) (dst e))) hx hsupport
  rw [← henergy] at hideal
  exact ⟨fun Z => (hstate Z).1, hmeas, hint, hideal⟩

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.SupportFunctionRounding
