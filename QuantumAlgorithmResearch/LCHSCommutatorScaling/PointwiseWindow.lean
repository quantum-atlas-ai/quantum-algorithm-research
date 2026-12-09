import QuantumAlgorithmResearch.LCHSCommutatorScaling.PointwiseWindowModel
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGram
import QuantumAlgorithmResearch.LCHSCommutatorScaling.GeneratedCoefficients
import Qatlib.Concepts.QmaCompleteness.HistoryHam.QmaCompletenessEnergy
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Computable Pointwise Amplification Window Theorems

This module proves Lemma `scalar:pointwise-window` ("Computable pointwise window") and
Eq. `scalar:window-integer-data` from
`scalar.tex`
(lines 257–360), connecting the rational pointwise proxy and dyadic amplification window
to `SharpGram.lean` and `GeneratedCoefficients.lean`.

## Main Results
1. **Unreduced common-scale identities and scale invariance**:
   - `unreducedCommonScaleMass_div`, `unreducedCommonScaleProxy_div`,
     `unreducedCommonScaleWindowRatio_eq`, `unreducedCommonScaleWindowRatio_scale_invariant`,
     and `unreducedNormalizedWindowRatio_eq`.
2. **Sharp Gram radius bounds and pointwise proxy sandwich**:
   - `sharpGramRadius_ge_one`, `sharpGramRadius_lt_rationalPointwiseProxy`,
     `rationalPointwiseProxy_le_nine_fourths_sharpGramRadius`, `pointwise_proxy_sandwich`.
3. **Hyperboloid coefficient mass bounds**:
   - `one_le_abs_add_abs_of_hyperboloid`, `abs_add_abs_le_sqrt_two_mul_sqrt`,
     `idealCoefficientMass_le_three_halves_sharpGramRadius`,
     `seven_eighths_le_rationalNormProxy`, `seven_eighths_lt_rationalNormProxy`,
     `rationalNormProxy_le_thirteen_eighths_sharpGramRadius`,
     `rationalNormProxy_le_two_sharpGramRadius`.
4. **Dyadic window sandwich and bit-width bounds**:
   - `rationalPointwiseWindowBits_pos`, `rationalPointwiseWindow_ge_ratio`,
     `rationalPointwiseWindow_lt_two_mul_ratio`,
     `rationalPointwiseWindow_lt_thirty_six_sharpPointwiseFactor`,
     `pointwise_window_sandwich`, `rationalPointwiseWindowBits_le_five_add_two_mul`.
5. **Physical curve and generated coefficient window bounds**:
   - `sharpPointwiseFactor_le_kappa_sq`, `sharpPointwiseFactor_le_inv_a_sq`,
     `physical_pointwise_window_bounds`, `generated_pointwise_window_bounds`.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Unreduced Common-Scale Integer/Rational Arithmetic -/

/-- `rationalNormProxy` agrees with `rationalWeightMass` on `rationalRescaledWeights`. -/
theorem rationalNormProxy_eq_rationalWeightMass (c₀ c₁ c₂ : ℚ) :
    rationalNormProxy c₀ c₁ c₂ =
      rationalWeightMass (rationalRescaledWeights c₀ c₁ c₂) := by
  unfold rationalNormProxy rationalWeightMass rationalRescaledWeights
  simp [Fintype.sum_option, Fin.sum_univ_two, add_assoc]

/-- Common-scale mass identity `β = μ / S₀` (`scalar.tex`, Eq. `scalar:window-integer-data`). -/
theorem unreducedCommonScaleMass_div (S₀ c₀ c₁ c₂ : ℚ) (hS₀ : 0 < S₀) :
    unreducedCommonScaleMass (S₀ * c₀) (S₀ * c₁) (S₀ * c₂) / S₀ =
      rationalNormProxy c₀ c₁ c₂ := by
  unfold unreducedCommonScaleMass rationalNormProxy
  simp only [abs_mul, abs_of_pos hS₀]
  have hne : S₀ ≠ 0 := hS₀.ne'
  field_simp [hne]

/-- Common-scale proxy identity `R̂_t = 2 (S₀ + μ₂) / S₀`
(`scalar.tex`, Eq. `scalar:window-integer-data`). -/
theorem unreducedCommonScaleProxy_div (S₀ c₂ : ℚ) (hS₀ : 0 < S₀) :
    2 * (S₀ + |S₀ * c₂|) / S₀ = rationalPointwiseProxy c₂ := by
  unfold rationalPointwiseProxy
  rw [abs_mul, abs_of_pos hS₀]
  have hne : S₀ ≠ 0 := hS₀.ne'
  field_simp [hne]

/-- Unreduced common-scale window ratio identity
`8 μ (S₀ + μ₂) / S₀² = 4 β R̂_t` (`scalar.tex`, Eq. `scalar:window-integer-data`). -/
theorem unreducedCommonScaleWindowRatio_eq (S₀ c₀ c₁ c₂ : ℚ) (hS₀ : 0 < S₀) :
    unreducedCommonScaleWindowRatio S₀ (S₀ * c₀) (S₀ * c₁) (S₀ * c₂) =
      rationalPointwiseWindowRatio c₀ c₁ c₂ := by
  unfold unreducedCommonScaleWindowRatio rationalPointwiseWindowRatio
    rationalNormProxy rationalPointwiseProxy
  simp only [abs_mul, abs_of_pos hS₀]
  have hne : S₀ ≠ 0 := hS₀.ne'
  field_simp [hne]
  ring

/-- Replacing `(S₀, C₀, C₁, C₂)` by a common positive multiple `(k S₀, k C₀, k C₁, k C₂)`
leaves `unreducedCommonScaleWindowRatio` unchanged (`scalar.tex`, lines 354–355). -/
theorem unreducedCommonScaleWindowRatio_scale_invariant
    (k S₀ C₀ C₁ C₂ : ℚ) (hk : 0 < k) :
    unreducedCommonScaleWindowRatio (k * S₀) (k * C₀) (k * C₁) (k * C₂) =
      unreducedCommonScaleWindowRatio S₀ C₀ C₁ C₂ := by
  unfold unreducedCommonScaleWindowRatio
  simp only [abs_mul, abs_of_pos hk]
  have hkne : k ≠ 0 := hk.ne'
  have hnum :
      8 * (k * |C₀| + k * |C₁| + k * |C₂|) * (k * S₀ + k * |C₂|) =
        k ^ 2 * (8 * (|C₀| + |C₁| + |C₂|) * (S₀ + |C₂|)) := by ring
  have hden : (k * S₀) ^ 2 = k ^ 2 * S₀ ^ 2 := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hkne)]

/-- Scale invariance of `unreducedNormalizedWindowRatio` for any nonzero scale `L ≠ 0`. -/
theorem unreducedNormalizedWindowRatio_eq (L c₀ c₁ c₂ : ℚ) (hL : L ≠ 0) :
    unreducedNormalizedWindowRatio L (L * c₀) (L * c₁) (L * c₂) =
      8 * (1 + |c₀| + |c₁|) * (rationalNormProxy c₀ c₁ c₂ + 2 * |c₂|) /
        (rationalNormProxy c₀ c₁ c₂) ^ 2 := by
  unfold unreducedNormalizedWindowRatio rationalNormProxy
  simp only [abs_mul]
  have habs : |L| ≠ 0 := abs_ne_zero.mpr hL
  have hnum :
      8 * (|L| + |L| * |c₀| + |L| * |c₁|) *
          ((|L| * |c₀| + |L| * |c₁| + |L| * |c₂|) + 2 * (|L| * |c₂|)) =
        |L| ^ 2 * (8 * (1 + |c₀| + |c₁|) * ((|c₀| + |c₁| + |c₂|) + 2 * |c₂|)) := by ring
  have hden :
      (|L| * |c₀| + |L| * |c₁| + |L| * |c₂|) ^ 2 =
        |L| ^ 2 * (|c₀| + |c₁| + |c₂|) ^ 2 := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 habs)]

/-- Specialization of `unreducedNormalizedWindowRatio_eq` when `|c₀| + |c₁| = 1`. -/
theorem unreducedNormalizedWindowRatio_eq_of_unit_even_odd
    (L c₀ c₁ c₂ : ℚ) (hL : L ≠ 0) (hc : |c₀| + |c₁| = 1) :
    unreducedNormalizedWindowRatio L (L * c₀) (L * c₁) (L * c₂) =
      16 * (rationalNormProxy c₀ c₁ c₂ + 2 * |c₂|) /
        (rationalNormProxy c₀ c₁ c₂) ^ 2 := by
  rw [unreducedNormalizedWindowRatio_eq L c₀ c₁ c₂ hL]
  congr 1
  linear_combination (8 * (rationalNormProxy c₀ c₁ c₂ + 2 * |c₂|)) * hc

/-! ## Section 2: Sharp Gram Radius Bounds and Pointwise Proxy Sandwich -/

/-- For every real `γ₂`, `1 ≤ √(1 + γ₂²)`. -/
theorem one_le_sqrt_one_add_sq (γ₂ : ℝ) : 1 ≤ Real.sqrt (1 + γ₂ ^ 2) := by
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + γ₂ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg γ₂])

/-- For every real `γ₂`, `√(1 + γ₂²) ≤ 1 + |γ₂|`. -/
theorem sqrt_one_add_sq_le (γ₂ : ℝ) : Real.sqrt (1 + γ₂ ^ 2) ≤ 1 + |γ₂| := by
  have hnonneg : 0 ≤ 1 + |γ₂| := by positivity
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_abs γ₂, abs_nonneg γ₂]

/-- For every real `γ₂`, `1 + |γ₂| ≤ sharpGramRadius γ₂`. -/
theorem one_add_abs_le_sharpGramRadius (γ₂ : ℝ) :
    1 + |γ₂| ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ := by
  unfold Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius
  linarith [one_le_sqrt_one_add_sq γ₂]

/-- For every real `γ₂`, `1 ≤ sharpGramRadius γ₂` (`scalar.tex`, Eq. `scalar:pointwise-proxy-bounds`). -/
theorem sharpGramRadius_ge_one (γ₂ : ℝ) : 1 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ := by
  linarith [one_add_abs_le_sharpGramRadius γ₂, abs_nonneg γ₂]

/-- `sharpGramRadius γ₂` is always strictly positive. -/
theorem sharpGramRadius_pos (γ₂ : ℝ) : 0 < Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ :=
  lt_of_lt_of_le one_pos (sharpGramRadius_ge_one γ₂)

/-- For every real `γ₂`, `sharpGramRadius γ₂ ≤ 1 + 2 |γ₂|`. -/
theorem sharpGramRadius_le_one_add_two_abs (γ₂ : ℝ) :
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ≤ 1 + 2 * |γ₂| := by
  unfold Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius
  linarith [sqrt_one_add_sq_le γ₂]

/-- For every real `γ₂`, `1 ≤ sharpPointwiseFactor γ₂`. -/
theorem sharpPointwiseFactor_ge_one (γ₂ : ℝ) : 1 ≤ sharpPointwiseFactor γ₂ := by
  unfold sharpPointwiseFactor
  nlinarith [sharpGramRadius_ge_one γ₂]

/-- The rational pointwise proxy satisfies `2 ≤ rationalPointwiseProxy c₂`. -/
theorem rationalPointwiseProxy_ge_two (c₂ : ℚ) :
    (2 : ℚ) ≤ rationalPointwiseProxy c₂ := by
  unfold rationalPointwiseProxy
  linarith [abs_nonneg c₂]

/-- Real-cast lower bound `2 ≤ (rationalPointwiseProxy c₂ : ℝ)`. -/
theorem rationalPointwiseProxy_cast_ge_two (c₂ : ℚ) :
    (2 : ℝ) ≤ (rationalPointwiseProxy c₂ : ℝ) := by
  exact_mod_cast rationalPointwiseProxy_ge_two c₂

/-- If `|c₂ - γ₂| ≤ 1 / 8`, then `sharpGramRadius γ₂ < (rationalPointwiseProxy c₂ : ℝ)`
(`scalar.tex`, line 313). -/
theorem sharpGramRadius_lt_rationalPointwiseProxy (γ₂ : ℝ) (c₂ : ℚ)
    (h : |(c₂ : ℝ) - γ₂| ≤ 1 / 8) :
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ < (rationalPointwiseProxy c₂ : ℝ) := by
  have habs : |γ₂| ≤ |(c₂ : ℝ)| + 1 / 8 := by
    have h1 := abs_sub_abs_le_abs_sub γ₂ (c₂ : ℝ)
    rw [abs_sub_comm] at h1
    linarith
  have hcast : (rationalPointwiseProxy c₂ : ℝ) = 2 + 2 * |(c₂ : ℝ)| := by
    unfold rationalPointwiseProxy
    push_cast
    rfl
  have hR := sharpGramRadius_le_one_add_two_abs γ₂
  linarith

/-- Weak inequality `sharpGramRadius γ₂ ≤ (rationalPointwiseProxy c₂ : ℝ)` under `|c₂ - γ₂| ≤ 1 / 8`. -/
theorem sharpGramRadius_le_rationalPointwiseProxy (γ₂ : ℝ) (c₂ : ℚ)
    (h : |(c₂ : ℝ) - γ₂| ≤ 1 / 8) :
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ≤ (rationalPointwiseProxy c₂ : ℝ) :=
  (sharpGramRadius_lt_rationalPointwiseProxy γ₂ c₂ h).le

/-- If `|c₂ - γ₂| ≤ 1 / 8`, then `(rationalPointwiseProxy c₂ : ℝ) ≤ (9 / 4) * sharpGramRadius γ₂`
(`scalar.tex`, lines 317–318). -/
theorem rationalPointwiseProxy_le_nine_fourths_sharpGramRadius (γ₂ : ℝ) (c₂ : ℚ)
    (h : |(c₂ : ℝ) - γ₂| ≤ 1 / 8) :
    (rationalPointwiseProxy c₂ : ℝ) ≤ (9 / 4) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ := by
  have habs : |(c₂ : ℝ)| ≤ |γ₂| + 1 / 8 := by
    have h1 := abs_sub_abs_le_abs_sub (c₂ : ℝ) γ₂
    linarith
  have hcast : (rationalPointwiseProxy c₂ : ℝ) = 2 + 2 * |(c₂ : ℝ)| := by
    unfold rationalPointwiseProxy
    push_cast
    rfl
  have hR1 := sharpGramRadius_ge_one γ₂
  have hR2 := one_add_abs_le_sharpGramRadius γ₂
  linarith [abs_nonneg γ₂]

/-- Complete proxy sandwich `1 ≤ R_t ≤ R̂_t ≤ (9 / 4) R_t` (with strict `R_t < R̂_t`)
from Lemma `scalar:pointwise-window`, Eq. `scalar:pointwise-proxy-bounds`. -/
theorem pointwise_proxy_sandwich (γ₂ : ℝ) (c₂ : ℚ)
    (h : |(c₂ : ℝ) - γ₂| ≤ 1 / 8) :
    1 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ∧
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ < (rationalPointwiseProxy c₂ : ℝ) ∧
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ≤ (rationalPointwiseProxy c₂ : ℝ) ∧
    (rationalPointwiseProxy c₂ : ℝ) ≤ (9 / 4) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ :=
  ⟨sharpGramRadius_ge_one γ₂,
   sharpGramRadius_lt_rationalPointwiseProxy γ₂ c₂ h,
   sharpGramRadius_le_rationalPointwiseProxy γ₂ c₂ h,
   rationalPointwiseProxy_le_nine_fourths_sharpGramRadius γ₂ c₂ h⟩

/-! ## Section 3: Hyperboloid Norm Proxy Bounds -/

/-- On the unit hyperboloid `γ₀² + γ₁² - γ₂² = 1`, we have `1 ≤ |γ₀| + |γ₁|`. -/
theorem one_le_abs_add_abs_of_hyperboloid (γ₀ γ₁ γ₂ : ℝ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1) :
    1 ≤ |γ₀| + |γ₁| := by
  have hsq : 1 ≤ (|γ₀| + |γ₁|) ^ 2 := by
    nlinarith [sq_abs γ₀, sq_abs γ₁, sq_nonneg γ₂, mul_nonneg (abs_nonneg γ₀) (abs_nonneg γ₁)]
  nlinarith [abs_nonneg γ₀, abs_nonneg γ₁]

/-- On the unit hyperboloid `γ₀² + γ₁² - γ₂² = 1`, the ideal `ℓ₁` mass is at least `1`. -/
theorem one_le_idealCoefficientMass_of_hyperboloid (γ₀ γ₁ γ₂ : ℝ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1) :
    1 ≤ idealCoefficientMass γ₀ γ₁ γ₂ := by
  unfold idealCoefficientMass
  linarith [one_le_abs_add_abs_of_hyperboloid γ₀ γ₁ γ₂ h, abs_nonneg γ₂]

/-- Cauchy–Schwarz bound `|γ₀| + |γ₁| ≤ √2 √(1 + γ₂²)` on the unit hyperboloid
(`scalar.tex`, line 300). -/
theorem abs_add_abs_le_sqrt_two_mul_sqrt (γ₀ γ₁ γ₂ : ℝ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1) :
    |γ₀| + |γ₁| ≤ Real.sqrt 2 * Real.sqrt (1 + γ₂ ^ 2) := by
  have hrhs_nonneg : 0 ≤ Real.sqrt 2 * Real.sqrt (1 + γ₂ ^ 2) := by positivity
  rw [← Real.sqrt_sq (by positivity : 0 ≤ |γ₀| + |γ₁|), ← Real.sqrt_sq hrhs_nonneg]
  apply Real.sqrt_le_sqrt
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq1 : (Real.sqrt (1 + γ₂ ^ 2)) ^ 2 = 1 + γ₂ ^ 2 :=
    Real.sq_sqrt (by positivity)
  calc
    (|γ₀| + |γ₁|) ^ 2 ≤ 2 * (γ₀ ^ 2 + γ₁ ^ 2) := by
      nlinarith [sq_nonneg (|γ₀| - |γ₁|), sq_abs γ₀, sq_abs γ₁]
    _ = 2 * (1 + γ₂ ^ 2) := by linarith
    _ = (Real.sqrt 2 * Real.sqrt (1 + γ₂ ^ 2)) ^ 2 := by
      rw [mul_pow, hsq2, hsq1]


/-- On the unit hyperboloid, `|γ₀| + |γ₁| + |γ₂| ≤ (3 / 2) R_t` (`scalar.tex`, line 303). -/
theorem idealCoefficientMass_le_three_halves_sharpGramRadius (γ₀ γ₁ γ₂ : ℝ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1) :
    idealCoefficientMass γ₀ γ₁ γ₂ ≤ (3 / 2) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ := by
  unfold idealCoefficientMass Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius
  have hcs := abs_add_abs_le_sqrt_two_mul_sqrt γ₀ γ₁ γ₂ h
  have h32 : Real.sqrt 2 * Real.sqrt (1 + γ₂ ^ 2) ≤ (3 / 2) * Real.sqrt (1 + γ₂ ^ 2) :=
    mul_le_mul_of_nonneg_right Qatlib.Concepts.QmaCompleteness.HistoryHam.sqrt_two_le_three_halves (Real.sqrt_nonneg _)
  linarith [abs_nonneg γ₂]

/-- Reverse triangle inequality relating `rationalNormProxy` and `idealCoefficientMass`
via `pointwiseCoefficientError`. -/
theorem rationalNormProxy_sub_idealCoefficientMass_abs_le
    (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ) :
    |(rationalNormProxy c₀ c₁ c₂ : ℝ) - idealCoefficientMass γ₀ γ₁ γ₂| ≤
      pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ := by
  unfold rationalNormProxy idealCoefficientMass pointwiseCoefficientError
  push_cast
  have h0 := abs_abs_sub_abs_le (c₀ : ℝ) γ₀
  have h1 := abs_abs_sub_abs_le (c₁ : ℝ) γ₁
  have h2 := abs_abs_sub_abs_le (c₂ : ℝ) γ₂
  rw [abs_le] at h0 h1 h2 ⊢
  constructor <;> linarith

/-- Component error bound `|c₂ - γ₂| ≤ pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂`. -/
theorem abs_c2_sub_le_pointwiseCoefficientError
    (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ) :
    |(c₂ : ℝ) - γ₂| ≤ pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ := by
  unfold pointwiseCoefficientError
  linarith [abs_nonneg ((c₀ : ℝ) - γ₀), abs_nonneg ((c₁ : ℝ) - γ₁)]

/-- Lower bound `7 / 8 ≤ β` on the unit hyperboloid when `δ ≤ 1 / 8`. -/
theorem seven_eighths_le_rationalNormProxy (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1)
    (herr : pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ ≤ 1 / 8) :
    (7 / 8 : ℝ) ≤ (rationalNormProxy c₀ c₁ c₂ : ℝ) := by
  have hideal := one_le_idealCoefficientMass_of_hyperboloid γ₀ γ₁ γ₂ h
  have hdiff := (abs_le.mp (rationalNormProxy_sub_idealCoefficientMass_abs_le γ₀ γ₁ γ₂ c₀ c₁ c₂)).1
  linarith

/-- Strict lower bound `7 / 8 < β` on the unit hyperboloid when `δ < 1 / 8`
(`scalar.tex`, Eq. `scalar:pointwise-proxy-bounds`). -/
theorem seven_eighths_lt_rationalNormProxy (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1)
    (herr : pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ < 1 / 8) :
    (7 / 8 : ℝ) < (rationalNormProxy c₀ c₁ c₂ : ℝ) := by
  have hideal := one_le_idealCoefficientMass_of_hyperboloid γ₀ γ₁ γ₂ h
  have hdiff := (abs_le.mp (rationalNormProxy_sub_idealCoefficientMass_abs_le γ₀ γ₁ γ₂ c₀ c₁ c₂)).1
  linarith

/-- Sharper upper bound `β ≤ (13 / 8) R_t` on the unit hyperboloid when `δ ≤ 1 / 8`
(`scalar.tex`, line 310). -/
theorem rationalNormProxy_le_thirteen_eighths_sharpGramRadius
    (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1)
    (herr : pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ ≤ 1 / 8) :
    (rationalNormProxy c₀ c₁ c₂ : ℝ) ≤ (13 / 8) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ := by
  have hideal := idealCoefficientMass_le_three_halves_sharpGramRadius γ₀ γ₁ γ₂ h
  have hdiff := (abs_le.mp (rationalNormProxy_sub_idealCoefficientMass_abs_le γ₀ γ₁ γ₂ c₀ c₁ c₂)).2
  have hR1 := sharpGramRadius_ge_one γ₂
  linarith

/-- Upper bound `β ≤ 2 R_t` on the unit hyperboloid when `δ ≤ 1 / 8`
(`scalar.tex`, Eq. `scalar:pointwise-proxy-bounds`). -/
theorem rationalNormProxy_le_two_sharpGramRadius
    (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1)
    (herr : pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ ≤ 1 / 8) :
    (rationalNormProxy c₀ c₁ c₂ : ℝ) ≤ 2 * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ := by
  have h13 := rationalNormProxy_le_thirteen_eighths_sharpGramRadius γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr
  have hR1 := sharpGramRadius_ge_one γ₂
  linarith

/-! ## Section 4: Dyadic Window Sandwich and Precision Width Bounds -/

/-- Whenever `1 < x`, the binary precision `rationalPrecisionBits x` is strictly positive. -/
theorem rationalPrecisionBits_pos_of_one_lt {x : ℚ} (hx : 1 < x) :
    0 < rationalPrecisionBits x := by
  unfold rationalPrecisionBits
  have hceil : 1 < Nat.ceil x := by
    have h1 : (1 : ℚ) < (Nat.ceil x : ℚ) := hx.trans_le (Nat.le_ceil x)
    exact_mod_cast h1
  exact Nat.clog_pos (by decide) hceil

/-- Whenever `1 < x`, the dyadic ceiling `2 ^ rationalPrecisionBits x` is strictly less than `2 x`
(`scalar.tex`, lines 32–35). -/
theorem pow_rationalPrecisionBits_lt_two_mul {x : ℚ} (hx : 1 < x) :
    ((2 ^ rationalPrecisionBits x : ℕ) : ℚ) < 2 * x := by
  let w := rationalPrecisionBits x
  have hceil : 1 < Nat.ceil x := by
    have h1 : (1 : ℚ) < (Nat.ceil x : ℚ) := hx.trans_le (Nat.le_ceil x)
    exact_mod_cast h1
  have hw : 0 < w := rationalPrecisionBits_pos_of_one_lt hx
  have hpred : 2 ^ (w - 1) < Nat.ceil x :=
    Nat.pow_pred_clog_lt_self (by decide) hceil
  have hlt_x : ((2 ^ (w - 1) : ℕ) : ℚ) < x := Nat.lt_ceil.mp hpred
  have hpow : (2 ^ w : ℕ) = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hw]
    rw [pow_succ, Nat.mul_comm]
  change ((2 ^ w : ℕ) : ℚ) < 2 * x
  rw [hpow, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Lower bound `4 β R̂_t ≤ M` (`scalar.tex`, Eq. `scalar:window-size`). -/
theorem rationalPointwiseWindow_ge_ratio (c₀ c₁ c₂ : ℚ) :
    4 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
      (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) := by
  have hq : rationalPointwiseWindowRatio c₀ c₁ c₂ ≤
      (2 : ℚ) ^ rationalPointwiseWindowBits c₀ c₁ c₂ :=
    rational_precision_bits_bound (rationalPointwiseWindowRatio c₀ c₁ c₂)
  have hR : (rationalPointwiseWindowRatio c₀ c₁ c₂ : ℝ) ≤
      (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) := by
    unfold rationalPointwiseWindow
    exact_mod_cast hq
  unfold rationalPointwiseWindowRatio at hR
  push_cast at hR
  exact hR

/-- Under `7 / 8 ≤ β`, the window ratio satisfies `7 ≤ 4 β R̂_t` (`scalar.tex`, line 320). -/
theorem seven_le_rationalPointwiseWindowRatio (c₀ c₁ c₂ : ℚ)
    (hβ : (7 / 8 : ℚ) ≤ rationalNormProxy c₀ c₁ c₂) :
    (7 : ℚ) ≤ rationalPointwiseWindowRatio c₀ c₁ c₂ := by
  unfold rationalPointwiseWindowRatio
  have hR := rationalPointwiseProxy_ge_two c₂
  nlinarith

/-- Under `7 / 8 ≤ β`, the window bit width `w` is strictly positive (`scalar.tex`, line 288). -/
theorem rationalPointwiseWindowBits_pos_of_mass_lower (c₀ c₁ c₂ : ℚ)
    (hβ : (7 / 8 : ℚ) ≤ rationalNormProxy c₀ c₁ c₂) :
    0 < rationalPointwiseWindowBits c₀ c₁ c₂ := by
  apply rationalPrecisionBits_pos_of_one_lt
  linarith [seven_le_rationalPointwiseWindowRatio c₀ c₁ c₂ hβ]

/-- On the unit hyperboloid with `δ ≤ 1 / 8`, `0 < rationalPointwiseWindowBits c₀ c₁ c₂`. -/
theorem rationalPointwiseWindowBits_pos (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1)
    (herr : pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ ≤ 1 / 8) :
    0 < rationalPointwiseWindowBits c₀ c₁ c₂ := by
  apply rationalPointwiseWindowBits_pos_of_mass_lower
  have hβR : ((7 / 8 : ℚ) : ℝ) ≤ (rationalNormProxy c₀ c₁ c₂ : ℝ) := by
    push_cast
    exact seven_eighths_le_rationalNormProxy γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr
  exact Rat.cast_le.mp hβR

/-- Strict upper bound `M < 8 β R̂_t` whenever `7 / 8 ≤ β`
(`scalar.tex`, Eq. `scalar:window-size`). -/
theorem rationalPointwiseWindow_lt_two_mul_ratio_of_mass_lower (c₀ c₁ c₂ : ℚ)
    (hβ : (7 / 8 : ℚ) ≤ rationalNormProxy c₀ c₁ c₂) :
    (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) <
      8 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) := by
  have h1 : (1 : ℚ) < rationalPointwiseWindowRatio c₀ c₁ c₂ := by
    linarith [seven_le_rationalPointwiseWindowRatio c₀ c₁ c₂ hβ]
  have hq : ((rationalPointwiseWindow c₀ c₁ c₂ : ℕ) : ℚ) <
      2 * rationalPointwiseWindowRatio c₀ c₁ c₂ :=
    pow_rationalPrecisionBits_lt_two_mul h1
  have hR : (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) <
      (2 * rationalPointwiseWindowRatio c₀ c₁ c₂ : ℚ) := by
    exact_mod_cast hq
  unfold rationalPointwiseWindowRatio at hR
  push_cast at hR
  linarith

/-- On the unit hyperboloid with `δ ≤ 1 / 8`, `M < 8 β R̂_t`. -/
theorem rationalPointwiseWindow_lt_two_mul_ratio
    (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1)
    (herr : pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ ≤ 1 / 8) :
    (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) <
      8 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) := by
  apply rationalPointwiseWindow_lt_two_mul_ratio_of_mass_lower
  have hβR : ((7 / 8 : ℚ) : ℝ) ≤ (rationalNormProxy c₀ c₁ c₂ : ℝ) := by
    push_cast
    exact seven_eighths_le_rationalNormProxy γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr
  exact Rat.cast_le.mp hβR

/-- On the unit hyperboloid with `δ ≤ 1 / 8`, `8 β R̂_t ≤ 36 R_t² = 36 χ_t`
(`scalar.tex`, Eq. `scalar:window-size`). -/
theorem eight_mul_proxy_le_thirty_six_sharpPointwiseFactor
    (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1)
    (herr : pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ ≤ 1 / 8) :
    8 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
      36 * sharpPointwiseFactor γ₂ := by
  unfold sharpPointwiseFactor
  have hβ := rationalNormProxy_le_two_sharpGramRadius γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr
  have hc₂ : |(c₂ : ℝ) - γ₂| ≤ 1 / 8 :=
    (abs_c2_sub_le_pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂).trans herr
  have hRhat := rationalPointwiseProxy_le_nine_fourths_sharpGramRadius γ₂ c₂ hc₂
  have hβ_pos : 0 ≤ (rationalNormProxy c₀ c₁ c₂ : ℝ) := by
    linarith [seven_eighths_le_rationalNormProxy γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr]
  have hR_pos : 0 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ := (sharpGramRadius_pos γ₂).le
  have hprod :
      (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
        (2 * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂) * ((9 / 4) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂) :=
    mul_le_mul hβ hRhat (by linarith [rationalPointwiseProxy_cast_ge_two c₂]) (by positivity)
  linarith

/-- On the unit hyperboloid with `δ ≤ 1 / 8`, `M < 36 R_t² = 36 χ_t`
(`scalar.tex`, Eq. `scalar:window-size`). -/
theorem rationalPointwiseWindow_lt_thirty_six_sharpPointwiseFactor
    (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1)
    (herr : pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ ≤ 1 / 8) :
    (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) < 36 * sharpPointwiseFactor γ₂ :=
  (rationalPointwiseWindow_lt_two_mul_ratio γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr).trans_le
    (eight_mul_proxy_le_thirty_six_sharpPointwiseFactor γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr)

/-- Complete dyadic window sandwich of Lemma `scalar:pointwise-window`:
`0 < w` and `4 β R̂_t ≤ M < 8 β R̂_t ≤ 36 R_t² = 36 χ_t`. -/
theorem pointwise_window_sandwich
    (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1)
    (herr : pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ ≤ 1 / 8) :
    0 < rationalPointwiseWindowBits c₀ c₁ c₂ ∧
    4 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
      (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) ∧
    (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) <
      8 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ∧
    8 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
      36 * (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂) ^ 2 ∧
    36 * (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂) ^ 2 = 36 * sharpPointwiseFactor γ₂ :=
  ⟨rationalPointwiseWindowBits_pos γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr,
   rationalPointwiseWindow_ge_ratio c₀ c₁ c₂,
   rationalPointwiseWindow_lt_two_mul_ratio γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr,
   eight_mul_proxy_le_thirty_six_sharpPointwiseFactor γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr,
   rfl⟩

/-- Precision length bound `w ≤ 5 + 2 q_R ≤ 5 + 2 q_κ` (`scalar.tex`, Eq. `num:window-bound`). -/
theorem rationalPointwiseWindowBits_le_five_add_two_mul
    (γ₀ γ₁ γ₂ : ℝ) (c₀ c₁ c₂ : ℚ) (q_R q_κ : ℕ)
    (h : γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1)
    (herr : pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ ≤ 1 / 8)
    (hqR : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ≤ (2 : ℝ) ^ q_R) (hqκ : q_R ≤ q_κ) :
    rationalPointwiseWindowBits c₀ c₁ c₂ ≤ 5 + 2 * q_R ∧
    5 + 2 * q_R ≤ 5 + 2 * q_κ := by
  refine ⟨?_, by omega⟩
  unfold rationalPointwiseWindowBits rationalPrecisionBits
  apply Nat.clog_le_of_le_pow
  apply Nat.ceil_le.mpr
  have h8 := eight_mul_proxy_le_thirty_six_sharpPointwiseFactor γ₀ γ₁ γ₂ c₀ c₁ c₂ h herr
  unfold sharpPointwiseFactor at h8
  have h4 : (rationalPointwiseWindowRatio c₀ c₁ c₂ : ℝ) ≤ 18 * (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂) ^ 2 := by
    unfold rationalPointwiseWindowRatio
    push_cast
    linarith
  have hR_nonneg : 0 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ := (sharpGramRadius_pos γ₂).le
  have hsq : (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂) ^ 2 ≤ ((2 : ℝ) ^ q_R) ^ 2 :=
    pow_le_pow_left₀ hR_nonneg hqR 2
  have hpow : (18 : ℝ) * ((2 : ℝ) ^ q_R) ^ 2 ≤ (2 : ℝ) ^ (5 + 2 * q_R) := by
    have h2q : ((2 : ℝ) ^ q_R) ^ 2 = (2 : ℝ) ^ (2 * q_R) := by
      rw [← pow_mul, Nat.mul_comm]
    rw [h2q, pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num : (18 : ℝ) ≤ (2 : ℝ) ^ 5) (by positivity)
  have hreal : (rationalPointwiseWindowRatio c₀ c₁ c₂ : ℝ) ≤
      (((2 : ℚ) ^ (5 + 2 * q_R) : ℚ) : ℝ) := by
    push_cast
    exact h4.trans ((mul_le_mul_of_nonneg_left hsq (by norm_num)).trans hpow)
  exact_mod_cast hreal

/-! ## Section 5: Physical Curve and Generated Coefficient Window Bounds -/

/-- For `0 < a < ω`, the physical frequency `ν = √(ω² - a²)` satisfies `0 < ν` and `ν² = ω² - a²`. -/
theorem exactPhysicalFrequency_pos_and_sq (a ω : ℝ) (ha : 0 < a) (haω : a < ω) :
    0 < exactPhysicalFrequency a ω ∧
    (exactPhysicalFrequency a ω) ^ 2 = ω ^ 2 - a ^ 2 := by
  unfold exactPhysicalFrequency
  have hgap : 0 < ω ^ 2 - a ^ 2 := by nlinarith
  exact ⟨Real.sqrt_pos.mpr hgap, Real.sq_sqrt hgap.le⟩

/-- The ideal physical coefficients `(γ₀, γ₁, γ₂) = exactPhysicalCoefficients a ω t`
lie on the unit hyperboloid `γ₀² + γ₁² - γ₂² = 1`. -/
theorem exactPhysicalCoefficients_hyperboloid (a ω t : ℝ)
    (ha : 0 < a) (haω : a < ω) :
    let (γ₀, γ₁, γ₂) := exactPhysicalCoefficients a ω t
    γ₀ ^ 2 + γ₁ ^ 2 - γ₂ ^ 2 = 1 := by
  obtain ⟨hν, hsq⟩ := exactPhysicalFrequency_pos_and_sq a ω ha haω
  unfold exactPhysicalCoefficients
  dsimp only
  let ν := exactPhysicalFrequency a ω
  calc
    Real.cos (ν * t) ^ 2 + (ω * (Real.sin (ν * t) / ν)) ^ 2 -
        (a * (Real.sin (ν * t) / ν)) ^ 2
      = Real.cos (ν * t) ^ 2 + (ω ^ 2 - a ^ 2) * (Real.sin (ν * t) / ν) ^ 2 := by ring
    _ = Real.cos (ν * t) ^ 2 + Real.sin (ν * t) ^ 2 := by
      rw [← hsq, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hν.ne')]
    _ = 1 := by nlinarith [Real.sin_sq_add_cos_sq (ν * t)]

/-- On the physical curve, `R_t ≤ (ω + a) / ν = (|a| + |ω|) / ν` and
`χ_t = sharpPointwiseFactor γ₂ ≤ ((ω + a) / ν)² = ((|a| + |ω|) / ν)²`
(`scalar.tex`, lines 331–334). -/
theorem sharpPointwiseFactor_le_kappa_sq (a ω t : ℝ)
    (ha : 0 < a) (haω : a < ω) :
    let ν := exactPhysicalFrequency a ω
    let γ₂ := (exactPhysicalCoefficients a ω t).2.2
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ≤ (ω + a) / ν ∧
    sharpPointwiseFactor γ₂ ≤ ((ω + a) / ν) ^ 2 ∧
    sharpPointwiseFactor γ₂ ≤ ((|a| + |ω|) / ν) ^ 2 := by
  obtain ⟨hν, hsq⟩ := exactPhysicalFrequency_pos_and_sq a ω ha haω
  have hω : 0 < ω := ha.trans haω
  have hR : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius ((exactPhysicalCoefficients a ω t).2.2) ≤
      (ω + a) / exactPhysicalFrequency a ω :=
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharp_gram_physical_radius a ω (exactPhysicalFrequency a ω) t ha haω hν hsq
  have hR_nonneg : 0 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius ((exactPhysicalCoefficients a ω t).2.2) :=
    (sharpGramRadius_pos _).le
  have hsq_le : sharpPointwiseFactor ((exactPhysicalCoefficients a ω t).2.2) ≤
      ((ω + a) / exactPhysicalFrequency a ω) ^ 2 :=
    pow_le_pow_left₀ hR_nonneg hR 2
  have habs : (|a| + |ω|) / exactPhysicalFrequency a ω =
      (ω + a) / exactPhysicalFrequency a ω := by
    rw [abs_of_pos ha, abs_of_pos hω, add_comm]
  refine ⟨hR, hsq_le, ?_⟩
  rw [habs]
  exact hsq_le

/-- In the regime `a ≤ ν` (equivalently `2 a² ≤ ω²`), the physical pointwise factor also
satisfies `sharpPointwiseFactor γ₂ ≤ ((|a| + |ω|) / |a|)²`. -/
theorem sharpPointwiseFactor_le_inv_a_sq (a ω t : ℝ)
    (ha : 0 < a) (haω : a < ω) (haν : a ≤ exactPhysicalFrequency a ω) :
    sharpPointwiseFactor (exactPhysicalCoefficients a ω t).2.2 ≤
      ((|a| + |ω|) / |a|) ^ 2 := by
  obtain ⟨hν, _⟩ := exactPhysicalFrequency_pos_and_sq a ω ha haω
  have hκ := (sharpPointwiseFactor_le_kappa_sq a ω t ha haω).2.2
  have hdiv : (|a| + |ω|) / exactPhysicalFrequency a ω ≤ (|a| + |ω|) / |a| := by
    rw [abs_of_pos ha]
    exact div_le_div_of_nonneg_left (by positivity) ha haν
  exact hκ.trans (pow_le_pow_left₀ (div_nonneg (by positivity) hν.le) hdiv 2)

/-- Physical-curve consumer theorem combining Lemma `scalar:pointwise-window` with `SharpGram`:
for any rational coefficients `(c₀, c₁, c₂)` within `ℓ₁` error `1 / 8` of
`exactPhysicalCoefficients a ω t`, the dyadic window `M = rationalPointwiseWindow c₀ c₁ c₂`
satisfies `4 β R̂_t ≤ M < 8 β R̂_t ≤ 36 χ_t ≤ 36 ((|a| + |ω|) / ν)²`. -/
theorem physical_pointwise_window_bounds (a ω t : ℝ) (c₀ c₁ c₂ : ℚ)
    (ha : 0 < a) (haω : a < ω)
    (herr : pointwiseCoefficientError
      (exactPhysicalCoefficients a ω t).1
      (exactPhysicalCoefficients a ω t).2.1
      (exactPhysicalCoefficients a ω t).2.2 c₀ c₁ c₂ ≤ 1 / 8) :
    let ν := exactPhysicalFrequency a ω
    let γ₂ := (exactPhysicalCoefficients a ω t).2.2
    0 < rationalPointwiseWindowBits c₀ c₁ c₂ ∧
    4 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
      (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) ∧
    (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) <
      8 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ∧
    8 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
      36 * sharpPointwiseFactor γ₂ ∧
    (rationalPointwiseWindow c₀ c₁ c₂ : ℝ) < 36 * sharpPointwiseFactor γ₂ ∧
    36 * sharpPointwiseFactor γ₂ ≤ 36 * ((|a| + |ω|) / ν) ^ 2 := by
  have hhyp := exactPhysicalCoefficients_hyperboloid a ω t ha haω
  have hbits := rationalPointwiseWindowBits_pos
    (exactPhysicalCoefficients a ω t).1
    (exactPhysicalCoefficients a ω t).2.1
    (exactPhysicalCoefficients a ω t).2.2 c₀ c₁ c₂ hhyp herr
  have hlow := rationalPointwiseWindow_ge_ratio c₀ c₁ c₂
  have hlt := rationalPointwiseWindow_lt_two_mul_ratio
    (exactPhysicalCoefficients a ω t).1
    (exactPhysicalCoefficients a ω t).2.1
    (exactPhysicalCoefficients a ω t).2.2 c₀ c₁ c₂ hhyp herr
  have h8 := eight_mul_proxy_le_thirty_six_sharpPointwiseFactor
    (exactPhysicalCoefficients a ω t).1
    (exactPhysicalCoefficients a ω t).2.1
    (exactPhysicalCoefficients a ω t).2.2 c₀ c₁ c₂ hhyp herr
  have hκ := (sharpPointwiseFactor_le_kappa_sq a ω t ha haω).2.2
  exact ⟨hbits, hlow, hlt, h8, hlt.trans_le h8, by linarith⟩

/-- End-to-end theorem for `generatedPointwiseWindow a ω t ε`:
the automatically generated rational coefficients `rationalGeneratedCoefficients a ω t ε`
satisfy `δ < 1 / 8` for all `0 < a < ω` and `0 < ε ≤ 1`, discharging all hypotheses of
Lemma `scalar:pointwise-window` (`scalar.tex`, lines 276–336). -/
theorem generated_pointwise_window_bounds (a ω t ε : ℚ)
    (ha : 0 < a) (haω : a < ω) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let (γ₀, γ₁, γ₂) := exactPhysicalCoefficients (a : ℝ) (ω : ℝ) (t : ℝ)
    let (c₀, c₁, c₂) := rationalGeneratedCoefficients a ω t ε
    let ν := exactPhysicalFrequency (a : ℝ) (ω : ℝ)
    pointwiseCoefficientError γ₀ γ₁ γ₂ c₀ c₁ c₂ < 1 / 8 ∧
    1 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ∧
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ < (rationalPointwiseProxy c₂ : ℝ) ∧
    (rationalPointwiseProxy c₂ : ℝ) ≤ (9 / 4) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ∧
    (7 / 8 : ℝ) < (rationalNormProxy c₀ c₁ c₂ : ℝ) ∧
    (rationalNormProxy c₀ c₁ c₂ : ℝ) ≤ (13 / 8) * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ∧
    (rationalNormProxy c₀ c₁ c₂ : ℝ) ≤ 2 * Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ₂ ∧
    0 < generatedPointwiseWindowBits a ω t ε ∧
    4 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
      (generatedPointwiseWindow a ω t ε : ℝ) ∧
    (generatedPointwiseWindow a ω t ε : ℝ) <
      8 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ∧
    8 * (rationalNormProxy c₀ c₁ c₂ : ℝ) * (rationalPointwiseProxy c₂ : ℝ) ≤
      36 * sharpPointwiseFactor γ₂ ∧
    (generatedPointwiseWindow a ω t ε : ℝ) < 36 * sharpPointwiseFactor γ₂ ∧
    36 * sharpPointwiseFactor γ₂ ≤ 36 * ((|(a : ℝ)| + |(ω : ℝ)|) / ν) ^ 2 := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have haωR : (a : ℝ) < (ω : ℝ) := by exact_mod_cast haω
  have hωR : 0 < (ω : ℝ) := haR.trans haωR
  have hε1R : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  obtain ⟨hR1, hDR, hgen⟩ := rational_generated_coefficient_error a ω t ε ha haω hε hε1
  obtain ⟨hν, _⟩ := exactPhysicalFrequency_pos_and_sq (a : ℝ) (ω : ℝ) haR haωR
  have hR_gt_one : 1 < (rationalFamilyRadius a ω : ℝ) := by
    have hpos : 0 < (|(ω : ℝ)| + |(a : ℝ)|) / exactPhysicalFrequency (a : ℝ) (ω : ℝ) := by
      positivity
    change 1 + (|(ω : ℝ)| + |(a : ℝ)|) / exactPhysicalFrequency (a : ℝ) (ω : ℝ) ≤
      (rationalFamilyRadius a ω : ℝ) at hDR
    linarith
  let c := rationalGeneratedCoefficients a ω t ε
  let γ := exactPhysicalCoefficients (a : ℝ) (ω : ℝ) (t : ℝ)
  have herr_eq :
      pointwiseCoefficientError γ.1 γ.2.1 γ.2.2 c.1 c.2.1 c.2.2 =
        rationalRescaledCoefficientError (a : ℝ) (ω : ℝ)
          (Real.cos (exactPhysicalFrequency (a : ℝ) (ω : ℝ) * (t : ℝ)))
          (Real.sin (exactPhysicalFrequency (a : ℝ) (ω : ℝ) * (t : ℝ)) /
            exactPhysicalFrequency (a : ℝ) (ω : ℝ))
          c.1 c.2.1 c.2.2 := rfl
  have herr_lt : pointwiseCoefficientError γ.1 γ.2.1 γ.2.2 c.1 c.2.1 c.2.2 < 1 / 8 := by
    rw [herr_eq]
    have hlt_div : (ε : ℝ) / (8 * (rationalFamilyRadius a ω : ℝ)) < 1 / 8 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact hgen.trans_lt hlt_div
  have herr_le : pointwiseCoefficientError γ.1 γ.2.1 γ.2.2 c.1 c.2.1 c.2.2 ≤ 1 / 8 :=
    herr_lt.le
  have hc₂ : |(c.2.2 : ℝ) - γ.2.2| ≤ 1 / 8 :=
    (abs_c2_sub_le_pointwiseCoefficientError γ.1 γ.2.1 γ.2.2 c.1 c.2.1 c.2.2).trans herr_le
  have hhyp := exactPhysicalCoefficients_hyperboloid (a : ℝ) (ω : ℝ) (t : ℝ) haR haωR
  have hphys := physical_pointwise_window_bounds (a : ℝ) (ω : ℝ) (t : ℝ) c.1 c.2.1 c.2.2
    haR haωR herr_le
  exact ⟨herr_lt,
    sharpGramRadius_ge_one γ.2.2,
    sharpGramRadius_lt_rationalPointwiseProxy γ.2.2 c.2.2 hc₂,
    rationalPointwiseProxy_le_nine_fourths_sharpGramRadius γ.2.2 c.2.2 hc₂,
    seven_eighths_lt_rationalNormProxy γ.1 γ.2.1 γ.2.2 c.1 c.2.1 c.2.2 hhyp herr_lt,
    rationalNormProxy_le_thirteen_eighths_sharpGramRadius γ.1 γ.2.1 γ.2.2 c.1 c.2.1 c.2.2 hhyp herr_le,
    rationalNormProxy_le_two_sharpGramRadius γ.1 γ.2.1 γ.2.2 c.1 c.2.1 c.2.2 hhyp herr_le,
    hphys.1, hphys.2.1, hphys.2.2.1, hphys.2.2.2.1, hphys.2.2.2.2.1, hphys.2.2.2.2.2⟩

/-- Operator-level physical consumer combining `sharp_gram_generic_bounds`,
`sharp_gram_physical_bounds`, and `generated_pointwise_window_bounds` on any finite
register `I` with anticommuting Hermitian involutions `P, Q`. -/
theorem sharp_gram_pointwise_window_consumer
    (I : Type) [Fintype I] [DecidableEq I]
    (P Q : Matrix I I ℂ) (a ω t ε : ℚ)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P))
    (ha : 0 < a) (haω : a < ω) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let ν := exactPhysicalFrequency (a : ℝ) (ω : ℝ)
    let γ := exactPhysicalCoefficients (a : ℝ) (ω : ℝ) (t : ℝ)
    let c := rationalGeneratedCoefficients a ω t ε
    let F := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q (a : ℝ) (ω : ℝ) (Real.cos (ν * (t : ℝ)))
      (Real.sin (ν * (t : ℝ)) / ν)
    let R_t := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius γ.2.2
    let κ := ((ω : ℝ) + (a : ℝ)) / ν
    ‖F‖ ≤ R_t ∧
    (∀ v : Qatlib.Foundations.PureStateMath.QState I,
      ‖toEuclidean_fromVec v‖ ≤ R_t * ‖toEuclidean_fromVec (F *ᵥ v)‖) ∧
    R_t ≤ κ ∧
    4 * (rationalNormProxy c.1 c.2.1 c.2.2 : ℝ) * (rationalPointwiseProxy c.2.2 : ℝ) ≤
      (generatedPointwiseWindow a ω t ε : ℝ) ∧
    (generatedPointwiseWindow a ω t ε : ℝ) <
      36 * sharpPointwiseFactor γ.2.2 ∧
    36 * sharpPointwiseFactor γ.2.2 ≤ 36 * κ ^ 2 := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have haωR : (a : ℝ) < (ω : ℝ) := by exact_mod_cast haω
  obtain ⟨hν, hsq⟩ := exactPhysicalFrequency_pos_and_sq (a : ℝ) (ω : ℝ) haR haωR
  have hhyp := exactPhysicalCoefficients_hyperboloid (a : ℝ) (ω : ℝ) (t : ℝ) haR haωR
  let ν := exactPhysicalFrequency (a : ℝ) (ω : ℝ)
  let γ := exactPhysicalCoefficients (a : ℝ) (ω : ℝ) (t : ℝ)
  have hg := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharp_gram_generic_bounds P Q γ.1 γ.2.1 γ.2.2 hPh hQh hP hQ hPQ hhyp
  dsimp only at hg
  have hn := hg.2.2.2.2.1
  have hi := hg.2.2.2.2.2
  dsimp only [γ, exactPhysicalCoefficients, ν] at hn hi
  rw [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep_physical_coefficients] at hn hi
  have hphys := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharp_gram_physical_bounds P Q (a : ℝ) (ω : ℝ) ν (t : ℝ)
    hPh hQh hP hQ hPQ haR haωR hν hsq
  have hgen := generated_pointwise_window_bounds a ω t ε ha haω hε hε1
  have hκ_eq : (|(a : ℝ)| + |(ω : ℝ)|) / ν = ((ω : ℝ) + (a : ℝ)) / ν := by
    rw [abs_of_pos haR, abs_of_pos (haR.trans haωR), add_comm]
  refine ⟨hn, hi, hphys.1, hgen.2.2.2.2.2.2.2.2.1,
    hgen.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hlast := hgen.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hκ_eq] at hlast
  exact hlast

end QuantumAlgorithmResearch.LCHSCommutatorScaling
