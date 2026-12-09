import QuantumAlgorithmResearch.LCHSCommutatorScaling.TruncatedFilterLocality
/-!
# Time-Truncated Filter Decomposition & Finite-Radius Duhamel Cone Regression Tests

Independently restated literal specifications, concrete numerical consumers, and axiom
audits for `TruncatedFilterLocalityModel.lean` and `TruncatedFilterLocality.lean`
(Proposition `prop:finite-field-truncated-filter-locality` of
`general_graph_normal_form.tex`).
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSTruncatedFilterLocalityRegression

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Independently Restated Specifications -/

/-- Literal specification of Proposition `prop:finite-field-truncated-filter-locality` (1):
positivity, `1 / 12` upper bound, antitonicity of the exponential long-time filter tail
factor, positivity of the geometric tail factor, and exact cancellation of `N` at the
logarithmic cutoff `T_* = (1 / (2 π)) * log(N / ε_tail)`. -/
def TruncatedFilterTailSpec : Prop :=
  (∀ T_star : ℝ, 0 < (1 / 12 : ℝ) * Real.exp (-2 * Real.pi * T_star)) ∧
  (∀ T_star : ℝ, 0 ≤ T_star →
    (1 / 12 : ℝ) * Real.exp (-2 * Real.pi * T_star) ≤ 1 / 12) ∧
  (∀ T₁ T₂ : ℝ, T₁ ≤ T₂ →
    (1 / 12 : ℝ) * Real.exp (-2 * Real.pi * T₂) ≤
      (1 / 12 : ℝ) * Real.exp (-2 * Real.pi * T₁)) ∧
  (∀ T_star : ℝ, 0 < T_star →
    0 < Real.exp (-2 * Real.pi * T_star) /
      (2 * Real.pi ^ 2 * (1 - Real.exp (-2 * Real.pi * T_star)))) ∧
  (∀ N ε_tail : ℝ, 0 < N → 0 < ε_tail →
    N * ((1 / 12 : ℝ) *
      Real.exp (-2 * Real.pi * ((1 / (2 * Real.pi)) * Real.log (N / ε_tail)))) =
      (1 / 12 : ℝ) * ε_tail)

theorem truncatedFilterTailSpec_holds : TruncatedFilterTailSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T_star
    simpa [truncatedFilterTailFactor] using truncatedFilterTailFactor_pos T_star
  · intro T_star hT
    simpa [truncatedFilterTailFactor] using truncatedFilterTailFactor_le_one_twelfth hT
  · intro T₁ T₂ h
    simpa [truncatedFilterTailFactor] using truncatedFilterTailFactor_anti h
  · intro T_star hT
    simpa [truncatedFilterGeometricTailFactor] using truncatedFilterGeometricTailFactor_pos hT
  · intro N ε_tail hN hε
    simpa [truncatedFilterTailFactor, logarithmicFilterCutoff] using
      logarithmicFilterCutoff_tail_identity hN hε

/-- Literal specification of Proposition `prop:finite-field-truncated-filter-locality` (2):
rising factorial combinatorial identity, simplex-volume cancellation, Dyson convergence
window `0 ≤ z ≤ 1 / 2`, and core-weight amplification bound. -/
def DuhamelConeAndDysonWindowSpec : Prop :=
  (∀ q k : ℕ, 1 ≤ q →
    ∏ j ∈ Finset.range k, (q + j) = Nat.factorial k * Nat.choose (q + k - 1) k) ∧
  (∀ (q k : ℕ) (Δ γ_ω t normX : ℝ), 1 ≤ q →
    (Nat.choose (q + k - 1) k : ℝ) * (2 * (Δ + 1) * γ_ω * |t|) ^ k * normX =
      ((∏ j ∈ Finset.range k, ((q + j : ℕ) : ℝ)) / (Nat.factorial k : ℝ)) *
        (2 * (Δ + 1) * γ_ω * |t|) ^ k * normX) ∧
  (∀ Δ γ_ω μ' t : ℝ, 0 ≤ Δ → 0 < γ_ω →
    |t| ≤ 1 / (4 * (Δ + 1) * Real.exp (μ' + 1) * γ_ω) →
    let z := 2 * (Δ + 1) * Real.exp (μ' + 1) * γ_ω * |t|
    0 ≤ z ∧ z ≤ 1 / 2 ∧ 1 / (1 - z) ≤ 2) ∧
  (∀ (z μ' : ℝ) (m : ℕ), 0 ≤ z → z ≤ 1 / 2 →
    Real.exp (μ' * (m : ℝ)) * ((1 / (1 - z)) ^ m * Real.exp (m : ℝ)) ≤
      Real.exp ((μ' + 1 + Real.log 2) * (m : ℝ)))

theorem duhamelConeAndDysonWindowSpec_holds : DuhamelConeAndDysonWindowSpec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q k hq
    exact rising_prod_eq_factorial_mul_choose q k hq
  · intro q k Δ γ_ω t normX hq
    simpa [duhamelStepBound] using duhamelStepBound_eq_simplex_mul_rising_prod q k Δ γ_ω t normX hq
  · intro Δ γ_ω μ' t hΔ hγ ht
    simpa [dysonExpansionRatio, dysonConvergenceRadius] using
      dysonExpansionRatio_le_half hΔ hγ ht
  · intro z μ' m hz0 hz
    exact short_time_core_amplification_bound μ' m hz0 hz

/-- Literal specification of Proposition `prop:finite-field-truncated-filter-locality` (3):
intensive `(1 / 12)` core-norm contraction of the short-time truncated filter and
extensive global tail bound with `N`-cancellation at the logarithmic cutoff. -/
def ShortTimeFilterContractionAndTailSpec : Prop :=
  (∀ (coreSupport : Fin 3 → Finset (Fin 3)) (w w_trunc : Fin 3 → ℝ) (z μ' C : ℝ),
    0 ≤ z → z ≤ 1 / 2 →
    (∀ Q : Fin 3, 0 ≤ w Q) →
    (∀ Q : Fin 3,
      w_trunc Q ≤
        (1 / 12 : ℝ) * (1 / (1 - z)) ^ (coreSupport Q).card *
          Real.exp ((coreSupport Q).card : ℝ) * w Q) →
    IsCoreNormBounded coreSupport w (μ' + 1 + Real.log 2) C →
    IsCoreNormBounded coreSupport w_trunc μ' ((1 / 12 : ℝ) * C)) ∧
  (∀ (coreSupport : Fin 3 → Finset (Fin 3)) (w : Fin 3 → ℝ) (C ε_tail : ℝ),
    0 < ε_tail →
    (∀ Q : Fin 3, (coreSupport Q).Nonempty) →
    (∀ Q : Fin 3, 0 ≤ w Q) →
    IsCoreNormBounded coreSupport w 1 C →
    let T_star := logarithmicFilterCutoff (Fintype.card (Fin 3) : ℝ) ε_tail
    excludedFilterTailExtensiveBound T_star C (Fintype.card (Fin 3)) =
      (1 / (12 * Real.exp 1)) * C * ε_tail ∧
    truncatedFilterTailFactor T_star * (∑ Q : Fin 3, w Q) ≤
      (1 / (12 * Real.exp 1)) * C * ε_tail)

theorem shortTimeFilterContractionAndTailSpec_holds :
    ShortTimeFilterContractionAndTailSpec := by
  refine ⟨?_, ?_⟩
  · intro coreSupport w w_trunc z μ' C hz0 hz hw htrunc hC
    exact isCoreNormBounded_shortTimeTruncatedFilter coreSupport hz0 hz hw htrunc hC
  · intro coreSupport w C ε_tail hε h_nonempty hw hC
    have hN : 0 < Fintype.card (Fin 3) := by decide
    exact excluded_filter_tail_at_logarithmic_cutoff coreSupport w hN hε h_nonempty hw hC

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete rising factorial consumer at `q = 3, k = 4`:
`∏ j ∈ range 4, (3 + j) = 3 * 4 * 5 * 6 = 360 = 24 * 15 = 4! * choose(6, 4)`
and concrete `duhamelStepBound` evaluation. -/
theorem concrete_duhamel_rising_factorial_consumer :
    ∏ j ∈ Finset.range 4, (3 + j) = 360 ∧
    Nat.factorial 4 * Nat.choose (3 + 4 - 1) 4 = 360 ∧
    duhamelStepBound 3 4 2 (1 / 4) 1 5 =
      ((∏ j ∈ Finset.range 4, ((3 + j : ℕ) : ℝ)) / (Nat.factorial 4 : ℝ)) *
        (2 * (2 + 1) * (1 / 4) * |1|) ^ 4 * 5 := by
  refine ⟨by decide, by decide, ?_⟩
  exact duhamelStepBound_eq_simplex_mul_rising_prod 3 4 2 (1 / 4) 1 5 (by decide)

/-- Concrete Dyson convergence window consumer at `Δ = 3, γ_ω = 1 / 2, μ' = 1`:
at the horizon `t = dysonConvergenceRadius 3 (1 / 2) 1`, the expansion ratio `z` satisfies
`0 ≤ z ≤ 1 / 2` and `1 / (1 - z) ≤ 2`. -/
theorem concrete_dyson_window_consumer :
    0 < dysonConvergenceRadius 3 (1 / 2) 1 ∧
    (let t := dysonConvergenceRadius 3 (1 / 2) 1
     0 ≤ dysonExpansionRatio 3 (1 / 2) 1 t ∧
     dysonExpansionRatio 3 (1 / 2) 1 t ≤ 1 / 2 ∧
     1 / (1 - dysonExpansionRatio 3 (1 / 2) 1 t) ≤ 2) := by
  have hpos : 0 < dysonConvergenceRadius 3 (1 / 2) 1 :=
    dysonConvergenceRadius_pos 1 (by norm_num) (by norm_num)
  refine ⟨hpos, ?_⟩
  dsimp only
  have ht : |dysonConvergenceRadius 3 (1 / 2) 1| ≤ dysonConvergenceRadius 3 (1 / 2) 1 := by
    rw [abs_of_pos hpos]
  exact dysonExpansionRatio_le_half (by norm_num) (by norm_num) ht

/-- Concrete 3-vertex connected-core system on `Fin 3` consuming both the short-time
`(1 / 12)` core-norm contraction and the logarithmic-cutoff tail cancellation. -/
def sampleCoreSupport : Fin 3 → Finset (Fin 3)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {1, 2}
  | ⟨2, _⟩ => {0, 2}

noncomputable def sampleSeedWeight : Fin 3 → ℝ := fun _ => 1

noncomputable def sampleTruncWeight : Fin 3 → ℝ := fun Q =>
  (1 / 12 : ℝ) * (1 / (1 - (1 / 3 : ℝ))) ^ (sampleCoreSupport Q).card *
    Real.exp ((sampleCoreSupport Q).card : ℝ) * sampleSeedWeight Q

theorem concrete_three_site_truncated_filter_consumer :
    (∀ v : Fin 3,
      siteCoreWeight sampleCoreSupport sampleTruncWeight 1 v ≤
        (1 / 12 : ℝ) *
          siteCoreWeight sampleCoreSupport sampleSeedWeight (1 + 1 + Real.log 2) v) ∧
    (let N : ℝ := (Fintype.card (Fin 3) : ℝ)
     N * truncatedFilterTailFactor (logarithmicFilterCutoff N (1 / 100)) =
       (1 / 12 : ℝ) * (1 / 100)) := by
  refine ⟨?_, ?_⟩
  · intro v
    apply siteCoreWeight_shortTimeTruncatedFilter_le
      sampleCoreSupport (z := 1 / 3) (μ' := 1) (by norm_num) (by norm_num)
    · intro _
      unfold sampleSeedWeight
      norm_num
    · intro Q
      unfold sampleTruncWeight
      exact le_rfl
  · dsimp only
    have hcard : (0 : ℝ) < (Fintype.card (Fin 3) : ℝ) := by
      exact_mod_cast (by decide : 0 < Fintype.card (Fin 3))
    exact logarithmicFilterCutoff_tail_identity hcard (by norm_num)

/-! ## Section 3: Axiom Audit -/

#print axioms truncatedFilterTailFactor_pos
#print axioms truncatedFilterTailFactor_le_one_twelfth
#print axioms truncatedFilterTailFactor_anti
#print axioms truncatedFilterGeometricTailFactor_pos
#print axioms logarithmicFilterCutoff_tail_identity
#print axioms rising_prod_eq_factorial_mul_choose
#print axioms duhamelStepBound_eq_simplex_mul_rising_prod
#print axioms dysonConvergenceRadius_pos
#print axioms dysonExpansionRatio_le_half
#print axioms short_time_core_amplification_bound
#print axioms siteCoreWeight_shortTimeTruncatedFilter_le
#print axioms isCoreNormBounded_shortTimeTruncatedFilter
#print axioms excluded_filter_tail_extensive_bound
#print axioms excluded_filter_tail_at_logarithmic_cutoff
#print axioms truncatedFilterTailSpec_holds
#print axioms duhamelConeAndDysonWindowSpec_holds
#print axioms shortTimeFilterContractionAndTailSpec_holds
#print axioms concrete_duhamel_rising_factorial_consumer
#print axioms concrete_dyson_window_consumer
#print axioms concrete_three_site_truncated_filter_consumer

end QuantumAlgorithmResearchTests.LCHSTruncatedFilterLocalityRegression
