import QuantumAlgorithmResearch.LCHSCommutatorScaling.PointwiseWindow
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Pointwise Amplification Window Regression Tests

Strict consumer regression suite for `PointwiseWindowModel.lean` and `PointwiseWindow.lean`:
1. Independently restated literal contracts for Lemma `scalar:pointwise-window` and
   Eq. `scalar:window-integer-data` of `sections/scalar.tex`.
2. Concrete rational evaluations of `rationalNormProxy`, `rationalPointwiseProxy`,
   `rationalPointwiseWindowRatio`, `rationalPointwiseWindowBits`, `rationalPointwiseWindow`,
   `unreducedCommonScaleWindowRatio`, and `unreducedNormalizedWindowRatio`.
3. Non-trivial perturbed hyperboloid consumer at `(γ₀, γ₁, γ₂) = (0, 5/4, 3/4)` with
   `R_t = 2`, `χ_t = 4`, and perturbed rational coefficients `(1/32, 39/32, 25/32)`.
4. Physical Pauli `(PauliX, PauliZ)` consumer at `(a, ω, t, ε) = (3, 5, 1/2, 1/4)` with
   `ν = 4`, `κ = 2`, and `a ≤ ν`.
5. Axiom audit on all primary theorems.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Tests.LCHSPointwiseWindow

open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator

/-! ## 1. Independently Restated Literal Specifications -/

/-- Independently restated specification of the unreduced common-scale window ratio
and its scale invariance (`scalar.tex`, Eq. `scalar:window-integer-data`). -/
def CommonScaleWindowSpec : Prop :=
  (∀ (S₀ c₀ c₁ c₂ : ℚ), 0 < S₀ →
    unreducedCommonScaleMass (S₀ * c₀) (S₀ * c₁) (S₀ * c₂) / S₀ =
      rationalNormProxy c₀ c₁ c₂ ∧
    2 * (S₀ + |S₀ * c₂|) / S₀ = rationalPointwiseProxy c₂ ∧
    unreducedCommonScaleWindowRatio S₀ (S₀ * c₀) (S₀ * c₁) (S₀ * c₂) =
      rationalPointwiseWindowRatio c₀ c₁ c₂) ∧
  (∀ (k S₀ C₀ C₁ C₂ : ℚ), 0 < k →
    unreducedCommonScaleWindowRatio (k * S₀) (k * C₀) (k * C₁) (k * C₂) =
      unreducedCommonScaleWindowRatio S₀ C₀ C₁ C₂) ∧
  (∀ (L c₀ c₁ c₂ : ℚ), L ≠ 0 →
    unreducedNormalizedWindowRatio L (L * c₀) (L * c₁) (L * c₂) =
      8 * (1 + |c₀| + |c₁|) * (rationalNormProxy c₀ c₁ c₂ + 2 * |c₂|) /
        (rationalNormProxy c₀ c₁ c₂) ^ 2)

theorem common_scale_window_spec_holds : CommonScaleWindowSpec := by
  refine ⟨fun S₀ c₀ c₁ c₂ hS₀ =>
    ⟨unreducedCommonScaleMass_div S₀ c₀ c₁ c₂ hS₀,
     unreducedCommonScaleProxy_div S₀ c₂ hS₀,
     unreducedCommonScaleWindowRatio_eq S₀ c₀ c₁ c₂ hS₀⟩,
    unreducedCommonScaleWindowRatio_scale_invariant,
    unreducedNormalizedWindowRatio_eq⟩

/-- Independently restated specification of Lemma `scalar:pointwise-window` on the
unit hyperboloid (`scalar.tex`, Eqs. `scalar:pointwise-proxy-bounds`–`num:window-bound`). -/
def PointwiseWindowHyperboloidSpec : Prop :=
  ∀ (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ),
    γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1 →
    pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ ≤ 1 / 8 →
    1 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ∧
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ < (rationalPointwiseProxy c₂ : ℝ) ∧
    (rationalPointwiseProxy c₂ : ℝ) ≤ (9 / 4) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ∧
    (7 / 8 : ℝ) ≤ (rationalNormProxy c₀ c₁ c₂ : ℝ) ∧
    (rationalNormProxy c₀ c₁ c₂ : ℝ) ≤ (13 / 8) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ∧
    (rationalNormProxy c₀ c₁ c₂ : ℝ) ≤ 2 * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ∧
    0 < rationalPointwiseWindowBits c₀ c₁ c₂ ∧
    4 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
      (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) ∧
    (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) <
      8 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ∧
    8 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
      36 * sharpPointwiseFactor γ₂ ∧
    (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) < 36 * sharpPointwiseFactor γ₂ ∧
    (∀ (q_R q_κ : ℕ),
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ≤ (2 : ℝ) ^ q_R → q_R ≤ q_κ →
      rationalPointwiseWindowBits c₀ c₁ c₂ ≤ 5 + 2 * q_R ∧
      5 + 2 * q_R ≤ 5 + 2 * q_κ)

theorem pointwise_window_hyperboloid_spec_holds : PointwiseWindowHyperboloidSpec := by
  intro γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr
  have hc₂ : |(c₂ : ℝ) - γ₂| ≤ 1 / 8 :=
    (abs_c2_sub_le_pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂).trans herr
  refine ⟨sharpGramRadius_ge_one γ₂,
    sharpGramRadius_lt_rationalPointwiseProxy γ₂ c₂ hc₂,
    rationalPointwiseProxy_le_nine_fourths_sharpGramRadius γ₂ c₂ hc₂,
    seven_eighths_le_rationalNormProxy γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr,
    rationalNormProxy_le_thirteen_eighths_sharpGramRadius γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr,
    rationalNormProxy_le_two_sharpGramRadius γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr,
    rationalPointwiseWindowBits_pos γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr,
    rationalPointwiseWindow_ge_ratio c₀ c₁ c₂,
    rationalPointwiseWindow_lt_two_mul_ratio γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr,
    eight_mul_proxy_le_thirty_six_sharpPointwiseFactor γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr,
    rationalPointwiseWindow_lt_thirty_six_sharpPointwiseFactor γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr,
    fun q_R q_κ hqR hqκ =>
      rationalPointwiseWindowBits_le_five_add_two_mul γ₀ γ₁ γ₂ c₀ c₁ c₂ q_R q_κ h herr hqR hqκ⟩

/-! ## 2. Concrete Rational Window and Common-Scale Evaluations -/

theorem concrete_rational_window_values :
    rationalNormProxy 0 (5 / 4) (3 / 4) = 2 ∧
    rationalPointwiseProxy (3 / 4) = 7 / 2 ∧
    rationalPointwiseWindowRatio 0 (5 / 4) (3 / 4) = 28 ∧
    rationalPointwiseWindowBits 0 (5 / 4) (3 / 4) = 5 ∧
    rationalPointwiseWindow 0 (5 / 4) (3 / 4) = 32 ∧
    unreducedCommonScaleWindowRatio 8 0 10 6 = 28 ∧
    unreducedCommonScaleWindowRatio 40 0 50 30 = 28 := by
  refine ⟨by norm_num [rationalNormProxy],
    by norm_num [rationalPointwiseProxy],
    by norm_num [rationalPointwiseWindowRatio, rationalNormProxy, rationalPointwiseProxy],
    ?_, ?_,
    by norm_num [unreducedCommonScaleWindowRatio],
    by norm_num [unreducedCommonScaleWindowRatio]⟩
  · have hr : rationalPointwiseWindowRatio 0 (5 / 4) (3 / 4) = 28 := by
      norm_num [rationalPointwiseWindowRatio, rationalNormProxy, rationalPointwiseProxy]
    unfold rationalPointwiseWindowBits rationalPrecisionBits
    rw [hr]
    decide
  · have hb : rationalPointwiseWindowBits 0 (5 / 4) (3 / 4) = 5 := by
      have hr : rationalPointwiseWindowRatio 0 (5 / 4) (3 / 4) = 28 := by
        norm_num [rationalPointwiseWindowRatio, rationalNormProxy, rationalPointwiseProxy]
      unfold rationalPointwiseWindowBits rationalPrecisionBits
      rw [hr]
      decide
    unfold rationalPointwiseWindow
    rw [hb]
    decide

/-! ## 3. Perturbed Hyperboloid Pointwise Consumer -/

private theorem sharp_radius_three_quarters : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (3 / 4) = 2 := by
  have hs : 1 + (3 / 4 : ℝ) ^ 2 = (5 / 4 : ℝ) ^ 2 := by norm_num
  unfold Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius
  rw [hs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  norm_num

private theorem sharp_factor_three_quarters : sharpPointwiseFactor (3 / 4) = 4 := by
  unfold sharpPointwiseFactor
  rw [sharp_radius_three_quarters]
  norm_num

/-- Concrete perturbed consumer on the hyperboloid point `(0, 5/4, 3/4)` with rational
approximations `(1/32, 39/32, 25/32)` (`δ = 3/32 < 1/8`). -/
theorem perturbed_hyperboloid_window_consumer :
    let c₀ : ℚ := 1 / 32
    let c₁ : ℚ := 39 / 32
    let c₂ : ℚ := 25 / 32
    pointwiseCoefficientError 0 (5 / 4) (3 / 4) c₀ c₁ c₂ = 3 / 32 ∧
    (7 / 8 : ℝ) < (rationalNormProxy c₀ c₁ c₂ : ℝ) ∧
    (rationalNormProxy c₀ c₁ c₂ : ℝ) ≤ 13 / 4 ∧
    (2 : ℝ) < (rationalPointwiseProxy c₂ : ℝ) ∧
    (rationalPointwiseProxy c₂ : ℝ) ≤ 9 / 2 ∧
    4 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
      (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) ∧
    (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) < 144 ∧
    rationalPointwiseWindowBits c₀ c₁ c₂ ≤ 7 := by
  let c₀ : ℚ := 1 / 32
  let c₁ : ℚ := 39 / 32
  let c₂ : ℚ := 25 / 32
  have hhyp : (0 : ℝ) ^ 2 + (5 / 4 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2 = 1 := by norm_num
  have herr_eq : pointwiseCoefficientError 0 (5 / 4) (3 / 4) c₀ c₁ c₂ = 3 / 32 := by
    unfold pointwiseCoefficientError
    norm_num [c₀, c₁, c₂]
  have herr_lt : pointwiseCoefficientError 0 (5 / 4) (3 / 4) c₀ c₁ c₂ < 1 / 8 := by
    rw [herr_eq]; norm_num
  have herr_le : pointwiseCoefficientError 0 (5 / 4) (3 / 4) c₀ c₁ c₂ ≤ 1 / 8 :=
    herr_lt.le
  have hc₂ : |(c₂ : ℝ) - 3 / 4| ≤ 1 / 8 := by norm_num [c₂]
  have hβ_lt := seven_eighths_lt_rationalNormProxy 0 (5 / 4) (3 / 4) c₀ c₁ c₂ hhyp herr_lt
  have hβ_up := rationalNormProxy_le_thirteen_eighths_sharpGramRadius
    0 (5 / 4) (3 / 4) c₀ c₁ c₂ hhyp herr_le
  have hR_lt := sharpGramRadius_lt_rationalPointwiseProxy (3 / 4) c₂ hc₂
  have hR_up := rationalPointwiseProxy_le_nine_fourths_sharpGramRadius (3 / 4) c₂ hc₂
  have hM_low := rationalPointwiseWindow_ge_ratio c₀ c₁ c₂
  have hM_lt := rationalPointwiseWindow_lt_thirty_six_sharpPointwiseFactor
    0 (5 / 4) (3 / 4) c₀ c₁ c₂ hhyp herr_le
  have hqR : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (3 / 4) ≤ (2 : ℝ) ^ (1 : ℕ) := by
    rw [sharp_radius_three_quarters]; norm_num
  have hbits := (rationalPointwiseWindowBits_le_five_add_two_mul
    0 (5 / 4) (3 / 4) c₀ c₁ c₂ 1 1 hhyp herr_le hqR (le_refl 1)).1
  rw [sharp_radius_three_quarters] at hβ_up hR_lt hR_up
  rw [sharp_factor_three_quarters] at hM_lt
  refine ⟨herr_eq, hβ_lt, by linarith, hR_lt, by linarith, hM_low, by linarith, by omega⟩

/-! ## 4. Physical Pauli Consumer at `(a, ω, t, ε) = (3, 5, 1/2, 1/4)` -/

private theorem x_hermitian : PauliX.IsHermitian :=
  permMatrix_conjTranspose Bool.not_not

private theorem z_hermitian : PauliZ.IsHermitian := pauliZ_conjTranspose

private theorem x_square : PauliX * PauliX = 1 := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]

private theorem xz_anticommute : PauliX * PauliZ = -(PauliZ * PauliX) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, PauliZ, Matrix.mul_apply, Fintype.sum_bool]

private theorem physical_freq_three_five : exactPhysicalFrequency 3 5 = 4 := by
  unfold exactPhysicalFrequency
  have hs : (5 : ℝ) ^ 2 - (3 : ℝ) ^ 2 = (4 : ℝ) ^ 2 := by norm_num
  rw [hs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

/-- Physical Pauli consumer verifying operator norm, inverse vector bound, generated
pointwise window sandwich, `36 κ² = 144`, and `36 ((|a| + |ω|) / |a|)² = 256`. -/
theorem physical_pauli_pointwise_window_consumer :
    let γ := exactPhysicalCoefficients 3 5 (1 / 2)
    let c := rationalGeneratedCoefficients 3 5 (1 / 2) (1 / 4)
    let F := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 3 5 (Real.cos 2) (Real.sin 2 / 4)
    let R_t := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ.2.2
    ‖F‖ ≤ R_t ∧
    (∀ v : Qatlib.Foundations.PureStateMath.QState Bool,
      ‖toEuclidean_fromVec v‖ ≤ R_t * ‖toEuclidean_fromVec (F *ᵥ v)‖) ∧
    R_t ≤ 2 ∧
    0 < generatedPointwiseWindowBits 3 5 (1 / 2) (1 / 4) ∧
    4 * (rationalNormProxy c.1 c.2.1 c.2.2 : ℝ) * (rationalPointwiseProxy c.2.2 : ℝ) ≤
      (generatedPointwiseWindow 3 5 (1 / 2) (1 / 4) : ℝ) ∧
    (generatedPointwiseWindow 3 5 (1 / 2) (1 / 4) : ℝ) <
      36 * sharpPointwiseFactor γ.2.2 ∧
    36 * sharpPointwiseFactor γ.2.2 ≤ 144 ∧
    sharpPointwiseFactor γ.2.2 ≤ (8 / 3 : ℝ) ^ 2 := by
  have hcons := sharp_gram_pointwise_window_consumer Bool PauliX PauliZ 3 5 (1 / 2) (1 / 4)
    x_hermitian z_hermitian x_square pauliZ_mul_self xz_anticommute
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgen := generated_pointwise_window_bounds 3 5 (1 / 2) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hinva := sharpPointwiseFactor_le_inv_a_sq 3 5 (1 / 2)
    (by norm_num) (by norm_num) (by rw [physical_freq_three_five]; norm_num)
  dsimp only at hcons hgen
  push_cast at hcons hgen
  rw [physical_freq_three_five] at hcons
  have hcos : (4 : ℝ) * (1 / 2 : ℝ) = 2 := by norm_num
  rw [hcos] at hcons
  have hκ : ((5 : ℝ) + 3) / 4 = 2 := by norm_num
  rw [hκ] at hcons
  have habs : (|(3 : ℝ)| + |(5 : ℝ)|) / |(3 : ℝ)| = 8 / 3 := by norm_num
  rw [habs] at hinva
  exact ⟨hcons.1, hcons.2.1, hcons.2.2.1,
    hgen.2.2.2.2.2.2.2.1,
    hcons.2.2.2.1, hcons.2.2.2.2.1,
    by linarith [hcons.2.2.2.2.2], hinva⟩

/-! ## 5. Axiom Audit -/

#print axioms unreducedCommonScaleWindowRatio_eq
#print axioms unreducedCommonScaleWindowRatio_scale_invariant
#print axioms unreducedNormalizedWindowRatio_eq
#print axioms pointwise_proxy_sandwich
#print axioms seven_eighths_lt_rationalNormProxy
#print axioms rationalNormProxy_le_thirteen_eighths_sharpGramRadius
#print axioms pointwise_window_sandwich
#print axioms rationalPointwiseWindowBits_le_five_add_two_mul
#print axioms sharpPointwiseFactor_le_kappa_sq
#print axioms sharpPointwiseFactor_le_inv_a_sq
#print axioms physical_pointwise_window_bounds
#print axioms generated_pointwise_window_bounds
#print axioms sharp_gram_pointwise_window_consumer
#print axioms common_scale_window_spec_holds
#print axioms pointwise_window_hyperboloid_spec_holds
#print axioms concrete_rational_window_values
#print axioms perturbed_hyperboloid_window_consumer
#print axioms physical_pauli_pointwise_window_consumer

end Qatlib.Tests.LCHSPointwiseWindow
