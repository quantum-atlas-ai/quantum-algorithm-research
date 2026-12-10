import QuantumAlgorithmResearch.LCHSCommutatorScaling.TwoTermOptimalBlock
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
set_option backward.isDefEq.respectTransparency false
/-!
# Two-Term Optimal Success Block, Perturbation Stability, and Conditional Coherent-Read Regression Tests

Independently restated literal specifications, concrete numerical consumers, and axiom
audits for `TwoTermOptimalBlockModel.lean` and `TwoTermOptimalBlock.lean`
(Sections 3, 4, and 5 of `mathematical-notes.tex`).
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSTwoTermOptimalBlockRegression

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! ## Section 1: Independently Restated Specifications -/

/-- Literal specification of Section 4 (`notes:two-term`, lines 199–222):
unitary-branch radius bounds, unitary branch normalization, preparation amplitude normalization,
and comparison between the two-term block radius `R = r + |d|` and three-term `ℓ₁` mass
`|c| + |h| + |d|`. -/
def TwoTermBlockDecompositionSpec : Prop :=
  (∀ d : ℝ, 1 ≤ twoTermUnitRadius d ∧ 0 < twoTermUnitRadius d) ∧
  (∀ c h d : ℝ, c ^ 2 + h ^ 2 - d ^ 2 = 1 →
    c ^ 2 + h ^ 2 = (twoTermUnitRadius d) ^ 2 ∧
    (c / twoTermUnitRadius d) ^ 2 + (h / twoTermUnitRadius d) ^ 2 = 1) ∧
  (∀ d : ℝ,
    twoTermUnitRadius d / twoTermBlockRadius d + |d| / twoTermBlockRadius d = 1 ∧
    (twoTermPrepWeightU d) ^ 2 + (twoTermPrepWeightQ d) ^ 2 = 1) ∧
  (∀ c h d : ℝ, c ^ 2 + h ^ 2 - d ^ 2 = 1 →
    twoTermBlockRadius d ≤ |c| + |h| + |d| ∧
    |c| + |h| + |d| ≤ Real.sqrt 2 * twoTermUnitRadius d + |d| ∧
    |c| + |h| + |d| ≤ (3 / 2) * twoTermBlockRadius d)

theorem twoTermBlockDecompositionSpec_holds : TwoTermBlockDecompositionSpec :=
  ⟨twoTermUnitRadius_pos,
   fun _ _ _ h => twoTerm_unitary_branch_norm_one h,
   twoTerm_prep_weights_sum_one,
   fun _ _ _ h => twoTerm_vs_threeTerm_mass_comparison h⟩

/-- Literal specification of Sections 3 and 4.1 (`notes:filtering` lines 174–186 and
`notes:two-term` lines 213, 239–247):
two-term success probability sandwich `[R⁻⁴, 1]` and `κ⁻⁴` lower bound, perturbation
stability near `d = 0`, and discretization-induced dark-state obstruction at `Δ = π / ω`. -/
def TwoTermSuccessAndPerturbationSpec : Prop :=
  (∀ d normMx κ : ℝ,
    (twoTermBlockRadius d)⁻¹ ≤ normMx →
    normMx ≤ twoTermBlockRadius d →
    twoTermBlockRadius d ≤ κ →
    (twoTermBlockRadius d)⁻¹ ^ 4 ≤ (normMx / twoTermBlockRadius d) ^ 2 ∧
    (normMx / twoTermBlockRadius d) ^ 2 ≤ 1 ∧
    κ⁻¹ ^ 4 ≤ (normMx / twoTermBlockRadius d) ^ 2) ∧
  (∀ κ η normBtildeX normMx_over_R : ℝ,
    0 < κ → 0 ≤ η → η ≤ 1 / (2 * κ ^ 2) →
    κ⁻¹ ^ 2 - η ≤ normBtildeX →
    κ⁻¹ ^ 2 ≤ normMx_over_R →
    1 / (2 * κ ^ 2) ≤ normBtildeX ∧
    1 / (4 * κ ^ 4) ≤ normBtildeX ^ 2 ∧
    2 * η / normMx_over_R ≤ 2 * η * κ ^ 2) ∧
  (∀ (c T : ℝ) (m : ℕ), 0 < c → 0 < T →
    Real.exp (-2 * c * T) < 1 ∧
    Real.cos Real.pi = -1 ∧
    Real.sin Real.pi = 0 ∧
    ((-1 : ℝ) ^ m) ^ 2 = 1)

theorem twoTermSuccessAndPerturbationSpec_holds : TwoTermSuccessAndPerturbationSpec :=
  ⟨fun _ _ _ h1 h2 h3 => twoTerm_success_probability_mem_Icc h1 h2 h3,
   fun _ _ _ _ hκ hη0 hη hB hM => twoTerm_perturbed_block_stability hκ hη0 hη hB hM,
   fun _ _ m hc hT => coarse_trotter_discretization_dark_state_obstruction hc hT m⟩

/-- Literal specification of Section 5 (`notes:read`, lines 266–277):
sector condition bound `κ_*`, four-branch nonnegativity, `ℓ₁` sum `α`, cancellation of the
`+I` and `-I` branches, and common-`α` success lower bound `1 / (4 κ_*⁴)`. -/
def ConditionalCoherentReadSpec : Prop :=
  (∀ a w_min : ℝ, 0 < a → a < w_min →
    1 < oscillatoryKappaStar a w_min ∧
    (oscillatoryKappaStar a w_min) ^ 2 = (w_min + a) / (w_min - a)) ∧
  (∀ (r d α : ℝ) (branchVal : Fin 4 → ℝ),
    0 ≤ r → r + |d| ≤ α → branchVal 2 = branchVal 3 →
    (∀ i : Fin 4, 0 ≤ conditionalReadWeights r d α i) ∧
    (∑ i : Fin 4, conditionalReadWeights r d α i = α) ∧
    conditionalReadSigns 2 * conditionalReadWeights r d α 2 +
      conditionalReadSigns 3 * conditionalReadWeights r d α 3 = 0 ∧
    (∑ i : Fin 4,
      conditionalReadSigns i * (conditionalReadWeights r d α i * branchVal i)) =
        r * branchVal 0 + |d| * branchVal 1) ∧
  (∀ κ_star R_j α normMjX : ℝ,
    0 < κ_star → 1 ≤ R_j → R_j ≤ κ_star → κ_star ≤ α → α ≤ 2 * κ_star →
    R_j⁻¹ ≤ normMjX →
    1 / (4 * κ_star ^ 4) ≤ (normMjX / α) ^ 2)

theorem conditionalCoherentReadSpec_holds : ConditionalCoherentReadSpec :=
  ⟨fun _ _ ha hw => oscillatoryKappaStar_gt_one_and_sq ha hw,
   fun _ _ _ branchVal hr hα hb23 => conditionalReadWeights_nonneg_and_sum branchVal hr hα hb23,
   fun _ _ _ _ hκ hR1 hRκ hκα hα2 hM =>
     conditionalRead_common_alpha_success_lower hκ hR1 hRκ hκα hα2 hM⟩

/-! ## Section 2: Concrete Numerical Consumers -/

/-- Concrete two-term optimal block consumer at `(c, h, d) = (1, 4 / 3, 4 / 3)`:
`r = 5 / 3`, `R = 3`, `(c / r)² + (h / r)² = 1`, `(twoTermPrepWeightU (4 / 3))² +
(twoTermPrepWeightQ (4 / 3))² = 1`, and `3 ≤ |1| + |4 / 3| + |4 / 3| = 11 / 3 ≤ 9 / 2`. -/
theorem concrete_twoTerm_block_consumer :
    twoTermUnitRadius (4 / 3) = 5 / 3 ∧
    twoTermBlockRadius (4 / 3) = 3 ∧
    (1 / twoTermUnitRadius (4 / 3)) ^ 2 + ((4 / 3) / twoTermUnitRadius (4 / 3)) ^ 2 = 1 ∧
    (twoTermPrepWeightU (4 / 3)) ^ 2 + (twoTermPrepWeightQ (4 / 3)) ^ 2 = 1 ∧
    twoTermBlockRadius (4 / 3) ≤ |(1 : ℝ)| + |4 / 3| + |4 / 3| ∧
    |(1 : ℝ)| + |4 / 3| + |4 / 3| ≤ (3 / 2) * twoTermBlockRadius (4 / 3) := by
  have hhyp : (1 : ℝ) ^ 2 + (4 / 3) ^ 2 - (4 / 3) ^ 2 = 1 := by norm_num
  have hr : twoTermUnitRadius (4 / 3) = 5 / 3 := by
    unfold twoTermUnitRadius
    have hsq : (1 : ℝ) + (4 / 3) ^ 2 = (5 / 3) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hR : twoTermBlockRadius (4 / 3) = 3 := by
    unfold twoTermBlockRadius Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius
    have hr' : Real.sqrt (1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := hr
    rw [hr', abs_of_pos (by norm_num)]
    norm_num
  have hunit := (twoTerm_unitary_branch_norm_one hhyp).2
  have hprep := (twoTerm_prep_weights_sum_one (4 / 3)).2
  have hmass := twoTerm_vs_threeTerm_mass_comparison hhyp
  exact ⟨hr, hR, hunit, hprep, hmass.1, hmass.2.2⟩

/-- Concrete perturbation stability and coarse Trotter obstruction consumer at
`κ = 2, η = 1 / 16, normBtildeX = 3 / 16, normMx_over_R = 1 / 4`:
`1 / 8 ≤ 3 / 16`, `1 / 64 ≤ (3 / 16)²`, `2 * (1 / 16) / (1 / 4) ≤ 2 * (1 / 16) * 2² = 1 / 2`,
and `((-1)^5)² = 1` vs `exp(-2) < 1`. -/
theorem concrete_perturbation_and_coarse_trotter_consumer :
    (1 / (2 * (2 : ℝ) ^ 2) ≤ (3 / 16 : ℝ) ∧
     1 / (4 * (2 : ℝ) ^ 4) ≤ (3 / 16 : ℝ) ^ 2 ∧
     2 * (1 / 16 : ℝ) / (1 / 4 : ℝ) ≤ 2 * (1 / 16 : ℝ) * (2 : ℝ) ^ 2) ∧
    (Real.exp (-2 * (1 : ℝ) * 1) < 1 ∧
     Real.cos Real.pi = -1 ∧
     Real.sin Real.pi = 0 ∧
     ((-1 : ℝ) ^ 5) ^ 2 = 1) := by
  have hstab := twoTerm_perturbed_block_stability
    (κ := 2) (η := 1 / 16) (normBtildeX := 3 / 16) (normMx_over_R := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htrot := coarse_trotter_discretization_dark_state_obstruction
    (c := 1) (T := 1) (by norm_num) (by norm_num) 5
  exact ⟨hstab, htrot⟩

/-- Concrete conditional coherent-read consumer at `r = 5 / 3, d = 4 / 3, R_j = 3,
κ_star = 3, α = 4, normMjX = 1 / 3`:
weights `(5 / 3, 4 / 3, 1 / 2, 1 / 2)` are nonnegative and sum to `4`, the padding branches
cancel, and `1 / (4 * 3⁴) = 1 / 324 ≤ ((1 / 3) / 4)² = 1 / 144`. -/
theorem concrete_conditional_read_consumer :
    (∀ i : Fin 4, 0 ≤ conditionalReadWeights (5 / 3) (4 / 3) 4 i) ∧
    (∑ i : Fin 4, conditionalReadWeights (5 / 3) (4 / 3) 4 i = 4) ∧
    conditionalReadSigns 2 * conditionalReadWeights (5 / 3) (4 / 3) 4 2 +
      conditionalReadSigns 3 * conditionalReadWeights (5 / 3) (4 / 3) 4 3 = 0 ∧
    1 / (4 * (3 : ℝ) ^ 4) ≤ ((1 / 3 : ℝ) / 4) ^ 2 := by
  have hread := conditionalReadWeights_nonneg_and_sum
    (r := 5 / 3) (d := 4 / 3) (α := 4) (fun _ => 1)
    (by norm_num) (by norm_num [abs_of_pos]) rfl
  have hsucc := conditionalRead_common_alpha_success_lower
    (κ_star := 3) (R_j := 3) (α := 4) (normMjX := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hread.1, hread.2.1, hread.2.2.1, hsucc⟩

/-! ## Section 3: Axiom Audit -/

#print axioms twoTermUnitRadius_pos
#print axioms twoTerm_unitary_branch_norm_one
#print axioms twoTerm_prep_weights_sum_one
#print axioms twoTerm_vs_threeTerm_mass_comparison
#print axioms twoTerm_success_probability_mem_Icc
#print axioms twoTerm_perturbed_block_stability
#print axioms coarse_trotter_discretization_dark_state_obstruction
#print axioms oscillatoryKappaStar_gt_one_and_sq
#print axioms conditionalReadWeights_nonneg_and_sum
#print axioms conditionalRead_common_alpha_success_lower
#print axioms twoTermBlockDecompositionSpec_holds
#print axioms twoTermSuccessAndPerturbationSpec_holds
#print axioms conditionalCoherentReadSpec_holds
#print axioms concrete_twoTerm_block_consumer
#print axioms concrete_perturbation_and_coarse_trotter_consumer
#print axioms concrete_conditional_read_consumer

end QuantumAlgorithmResearchTests.LCHSTwoTermOptimalBlockRegression
