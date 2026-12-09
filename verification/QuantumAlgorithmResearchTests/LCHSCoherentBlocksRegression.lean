import QuantumAlgorithmResearch.LCHSCommutatorScaling.CoherentBlocks
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
set_option backward.isDefEq.respectTransparency false
/-!
# Strict Regression and Concrete Consumer Tests for Listed Coherent Frequency Blocks

Independent full-type expectations, `#print axioms` checks, and concrete 2-block
rational consumers for `CoherentBlocksModel.lean` and `CoherentBlocks.lean`
(`blocks:conditioning`, `blocks:window`, `blocks:attenuation`, `blocks:native-error`,
and `blocks:different-decays` of `sections/coherent_blocks.tex`).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSCoherentBlocks

open QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped BigOperators

/-- Independent full-type contract for Lemma `blocks:conditioning` (`coherent_direct_sum_norm_sandwich`). -/
def CoherentDirectSumNormSandwichSpec : Prop :=
  ∀ {J : ℕ} {R normSqX normSqF : Fin (J + 1) → ℝ},
    (∀ j : Fin (J + 1), 1 ≤ R j) →
    (∀ j : Fin (J + 1), 0 ≤ normSqX j) →
    (∀ j : Fin (J + 1),
      (R j)⁻¹ ^ 2 * normSqX j ≤ normSqF j ∧ normSqF j ≤ (R j) ^ 2 * normSqX j) →
    (maxBlockRadius R)⁻¹ ^ 2 * (∑ j : Fin (J + 1), normSqX j) ≤
      ∑ j : Fin (J + 1), normSqF j ∧
    (∑ j : Fin (J + 1), normSqF j) ≤
      jointBlockConditionFactor R * (∑ j : Fin (J + 1), normSqX j)

/-- Independent full-type contract for Eq. `blocks:window` (`sharedCoherentWindow_sandwich`). -/
def SharedCoherentWindowSandwichSpec : Prop :=
  ∀ {J : ℕ} {γ₀ γ₁ γ₂ R : Fin (J + 1) → ℝ} {c₀ c₁ d' : Fin (J + 1) → ℚ},
    (∀ j : Fin (J + 1), R j = Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (γ₂ j)) →
    (∀ j : Fin (J + 1), (γ₀ j) ^ 2 + (γ₁ j) ^ 2 - (γ₂ j) ^ 2 = 1) →
    (∀ j : Fin (J + 1),
      pointwiseCoefficientError (γ₀ j) (γ₁ j) (γ₂ j) (c₀ j) (c₁ j) (d' j) ≤ 1 / 8) →
    maxBlockRadius R ≤ (sharedMaxPointwiseProxy d' : ℝ) ∧
    (sharedMaxPointwiseProxy d' : ℝ) ≤ (9 / 4) * maxBlockRadius R ∧
    (7 / 8 : ℝ) ≤ (sharedMaxNormProxy c₀ c₁ d' : ℝ) ∧
    (sharedMaxNormProxy c₀ c₁ d' : ℝ) ≤ 2 * maxBlockRadius R ∧
    4 * (sharedMaxNormProxy c₀ c₁ d' : ℝ) * maxBlockRadius R ≤
      (sharedCoherentWindow c₀ c₁ d' : ℝ) ∧
    (sharedCoherentWindow c₀ c₁ d' : ℝ) < 36 * jointBlockConditionFactor R

/-- Independent full-type contract for Eq. `blocks:attenuation` (`blockAttenuationParam_mem_Icc_and_sqrt`). -/
def BlockAttenuationParamSpec : Prop :=
  ∀ {β α : ℝ}, 0 ≤ β → β ≤ α → 0 < α →
    0 ≤ blockAttenuationParam β α ∧
    blockAttenuationParam β α ≤ 1 ∧
    Real.sqrt (1 - blockAttenuationParam β α) = β / α

/-- Independent full-type contract for Eq. `blocks:native-error` (`uniform_block_error_bound_independent_of_J`). -/
def UniformBlockErrorBoundSpec : Prop :=
  ∀ {α err_att norm_Aj β_j err_A err_G δ ε₀ R_bar : ℝ} {b : ℕ},
    0 < α → 0 < ε₀ → 0 < R_bar →
    0 ≤ β_j → β_j ≤ α →
    0 ≤ err_att → err_att ≤ 32 * (2 : ℝ)⁻¹ ^ b →
    0 ≤ norm_Aj → norm_Aj ≤ 1 →
    0 ≤ err_A → err_A ≤ 128 * (2 : ℝ)⁻¹ ^ b →
    err_G ≤ δ →
    δ ≤ ε₀ / (8 * R_bar) →
    1280 * α * R_bar / ε₀ ≤ (2 : ℝ) ^ b →
    blockErrorBudget α err_att norm_Aj β_j err_A err_G ≤ ε₀ / (4 * R_bar)

/-- Independent full-type contract for Proposition `blocks:different-decays` (`two_block_different_decay_obstruction`). -/
def TwoBlockDifferentDecayObstructionSpec : Prop :=
  ∀ {R : Fin 2 → ℝ}, (∀ i : Fin 2, 1 ≤ R i) → ∀ t : ℝ,
    oscillatoryBlockConditionFactor (![1, 2] 0) (![2, 3] 0) = 3 ∧
    oscillatoryBlockConditionFactor (![1, 2] 0) (![2, 3] 0) ≤ 3 ∧
    oscillatoryBlockConditionFactor (![1, 2] 1) (![2, 3] 1) = 5 ∧
    oscillatoryBlockConditionFactor (![1, 2] 1) (![2, 3] 1) ≤ 5 ∧
    Real.exp t ≤ multiDecayBlockConditioning ![1, 2] R t 0 1

example : CoherentDirectSumNormSandwichSpec := @coherent_direct_sum_norm_sandwich
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.le_maxBlockRadius
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.one_le_maxBlockRadius
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.one_le_jointBlockConditionFactor
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.coherent_direct_sum_norm_sandwich

example : SharedCoherentWindowSandwichSpec := @sharedCoherentWindow_sandwich
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.maxBlockRadius_le_sharedMaxPointwiseProxy
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.sharedMaxPointwiseProxy_le_nine_fourths_maxBlockRadius
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.seven_eighths_le_sharedMaxNormProxy
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.sharedMaxNormProxy_le_two_maxBlockRadius
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.sharedCoherentWindow_sandwich

example : BlockAttenuationParamSpec := @blockAttenuationParam_mem_Icc_and_sqrt
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.blockAttenuationParam_mem_Icc_and_sqrt
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.wrongAttenuation_suppresses_maximal_block

example : UniformBlockErrorBoundSpec := @uniform_block_error_bound_independent_of_J
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.blockErrorBudget_le_delta_add_precision
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.uniform_block_error_bound_independent_of_J
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.all_blocks_error_bound_independent_of_J

example : TwoBlockDifferentDecayObstructionSpec := @two_block_different_decay_obstruction
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.exp_le_multiDecayBlockConditioning
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.two_block_different_decay_obstruction
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.text_two_block_different_decay_obstruction

/-! ## Concrete 2-Block Consumers -/

/-- Concrete 2-block exact hyperboloid points:
block `0` at `(1, 0, 0)` (`1² + 0² - 0² = 1`) and
block `1` at `(0, 5 / 4, 3 / 4)` (`0² + (5 / 4)² - (3 / 4)² = 1`). -/
def concreteGamma0 : Fin 2 → ℝ := ![1, 0]
def concreteGamma1 : Fin 2 → ℝ := ![0, 5 / 4]
def concreteGamma2 : Fin 2 → ℝ := ![0, 3 / 4]
def concreteC0 : Fin 2 → ℚ := ![1, 0]
def concreteC1 : Fin 2 → ℚ := ![0, 5 / 4]
def concreteD : Fin 2 → ℚ := ![0, 3 / 4]
def concreteR : Fin 2 → ℝ := fun j => Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (concreteGamma2 j)

theorem concrete_hyperboloid (j : Fin 2) :
    (concreteGamma0 j) ^ 2 + (concreteGamma1 j) ^ 2 - (concreteGamma2 j) ^ 2 = 1 := by
  fin_cases j <;> norm_num [concreteGamma0, concreteGamma1, concreteGamma2]

theorem concrete_zero_error (j : Fin 2) :
    pointwiseCoefficientError
      (concreteGamma0 j) (concreteGamma1 j) (concreteGamma2 j)
      (concreteC0 j) (concreteC1 j) (concreteD j) ≤ 1 / 8 := by
  fin_cases j <;>
    norm_num [pointwiseCoefficientError, concreteGamma0, concreteGamma1, concreteGamma2,
      concreteC0, concreteC1, concreteD]

/-- Concrete consumer of `sharedCoherentWindow_sandwich` on the 2-block hyperboloid instance. -/
example :
    maxBlockRadius concreteR ≤ (sharedMaxPointwiseProxy concreteD : ℝ) ∧
    (sharedMaxPointwiseProxy concreteD : ℝ) ≤ (9 / 4) * maxBlockRadius concreteR ∧
    (7 / 8 : ℝ) ≤ (sharedMaxNormProxy concreteC0 concreteC1 concreteD : ℝ) ∧
    (sharedMaxNormProxy concreteC0 concreteC1 concreteD : ℝ) ≤ 2 * maxBlockRadius concreteR ∧
    4 * (sharedMaxNormProxy concreteC0 concreteC1 concreteD : ℝ) * maxBlockRadius concreteR ≤
      (sharedCoherentWindow concreteC0 concreteC1 concreteD : ℝ) ∧
    (sharedCoherentWindow concreteC0 concreteC1 concreteD : ℝ) <
      36 * jointBlockConditionFactor concreteR :=
  sharedCoherentWindow_sandwich (fun _ => rfl) concrete_hyperboloid concrete_zero_error

/-- Concrete consumer of `blockAttenuationParam_mem_Icc_and_sqrt` and
`wrongAttenuation_suppresses_maximal_block` at `β = 1`, `α = 2`. -/
example :
    0 ≤ blockAttenuationParam 1 2 ∧
    blockAttenuationParam 1 2 ≤ 1 ∧
    Real.sqrt (1 - blockAttenuationParam 1 2) = 1 / 2 ∧
    Real.sqrt (1 - ((2 : ℝ) / 2) ^ 2) = 0 ∧
    Real.sqrt (1 - blockAttenuationParam 2 2) = 1 := by
  have h1 := blockAttenuationParam_mem_Icc_and_sqrt (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 2)
  have h2 := wrongAttenuation_suppresses_maximal_block (by norm_num : (0 : ℝ) < 2)
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2⟩

/-- Concrete consumer of `two_block_different_decay_obstruction` on `concreteR`. -/
example (t : ℝ) :
    oscillatoryBlockConditionFactor (![1, 2] 0) (![2, 3] 0) = 3 ∧
    oscillatoryBlockConditionFactor (![1, 2] 1) (![2, 3] 1) = 5 ∧
    Real.exp t ≤ multiDecayBlockConditioning ![1, 2] concreteR t 0 1 := by
  have h := two_block_different_decay_obstruction
    (fun i => sharpGramRadius_ge_one (concreteGamma2 i)) t
  exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩

end Qatlib.Tests.LCHSCoherentBlocks
