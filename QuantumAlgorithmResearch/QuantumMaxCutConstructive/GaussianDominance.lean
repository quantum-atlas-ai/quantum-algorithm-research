import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Pointwise comparison of two explicit six-dimensional density expressions

These are real-valued functions.  This file does not assert that a Gaussian
pair law is equal to a measure with either density, nor that their integrals
are one.  Those probability identities are separate proof obligations.

The parameter `r` corresponds to negative correlation `-r` in the candidate
Gaussian model.  No probabilistic interpretation is used in these proofs.
-/

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDominance

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

def corrDensity (r : ℝ) (x y : E) : ℝ :=
  Real.exp (-((‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * r * inner ℝ x y) / (2 * (1 - r ^ 2)))) /
    ((2 * Real.pi) ^ 3 * (1 - r ^ 2) * Real.sqrt (1 - r ^ 2))

def scaledIndependentDensity (r : ℝ) (x y : E) : ℝ :=
  Real.exp (-((‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * (1 - r)))) /
    ((2 * Real.pi) ^ 3 * (1 - r) ^ 3)

def densityFactor (r : ℝ) : ℝ :=
  (1 - r) ^ 3 / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2))

theorem one_sub_sq_pos (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < 1 - r ^ 2 := by
  have h : 0 < (1 - r) * (1 + r) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem densityFactor_pos (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < densityFactor r := by
  have ha : 0 < 1 - r := by linarith
  have hb : 0 < 1 - r ^ 2 := one_sub_sq_pos r hr0 hr1
  unfold densityFactor
  exact div_pos (pow_pos ha 3) (mul_pos hb (Real.sqrt_pos.2 hb))

theorem two_inner_le_norm_sq_add (x y : E) :
    2 * inner ℝ x y ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h := norm_sub_sq_real x y
  nlinarith [sq_nonneg ‖x - y‖]

/-- Comparison of the two quadratic exponents, before applying `exp`. -/
theorem corrQuadratic_le_scaledIndependent (r : ℝ) (x y : E)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * r * inner ℝ x y) / (2 * (1 - r ^ 2)) ≤
      (‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * (1 - r)) := by
  have ha : 0 < 1 - r := by linarith
  have hb : 0 < 1 - r ^ 2 := one_sub_sq_pos r hr0 hr1
  have hnorm : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y := by
    linarith [two_inner_le_norm_sq_add x y]
  have hprod :
      0 ≤ 2 * r * (1 - r) * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) (le_of_lt ha)) hnorm
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hb) (mul_pos (by norm_num) ha)).2
  nlinarith

theorem factor_mul_scaledIndependentDensity (r : ℝ) (x y : E)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    densityFactor r * scaledIndependentDensity r x y =
      Real.exp (-((‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * (1 - r)))) /
        ((2 * Real.pi) ^ 3 * (1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) := by
  have ha : 0 < 1 - r := by linarith
  have hb : 0 < 1 - r ^ 2 := one_sub_sq_pos r hr0 hr1
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.2 hb
  unfold densityFactor scaledIndependentDensity
  field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hs, ne_of_gt Real.pi_pos]

/-- Pointwise comparison only; identifying either side as an actual pair-law
density is intentionally not a conclusion of this theorem. -/
theorem scaledIndependentDensity_mul_factor_le_corrDensity (r : ℝ) (x y : E)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    densityFactor r * scaledIndependentDensity r x y ≤ corrDensity r x y := by
  have hb : 0 < 1 - r ^ 2 := one_sub_sq_pos r hr0 hr1
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.2 hb
  have hd : 0 < (2 * Real.pi) ^ 3 * (1 - r ^ 2) * Real.sqrt (1 - r ^ 2) :=
    mul_pos (mul_pos (pow_pos (mul_pos (by norm_num) Real.pi_pos) 3) hb) hs
  rw [factor_mul_scaledIndependentDensity r x y hr0 hr1]
  unfold corrDensity
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (corrQuadratic_le_scaledIndependent r x y hr0 hr1)))
    (le_of_lt hd)

theorem densityFactor_eq_ratio_mul (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    densityFactor r = ((1 - r) / (1 + r)) * ((1 - r) / Real.sqrt (1 - r ^ 2)) := by
  have hb : 0 < 1 - r ^ 2 := one_sub_sq_pos r hr0 hr1
  have hp : 0 < 1 + r := by linarith
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.2 hb
  unfold densityFactor
  field_simp [ne_of_gt hb, ne_of_gt hp, ne_of_gt hs]
  ring

/-- The interval upper endpoint alone suffices for this rational factor bound. -/
theorem densityFactor_lower_three_fifths (r : ℝ)
    (hr0 : 0 ≤ r) (hrU : r ≤ 23 / 50) :
    (3 / 5 : ℝ) * (1 - r) / (1 + r) ≤ densityFactor r := by
  have hr1 : r < 1 := by linarith
  have ha : 0 < 1 - r := by linarith
  have hp : 0 < 1 + r := by linarith
  have hb : 0 < 1 - r ^ 2 := one_sub_sq_pos r hr0 hr1
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.2 hb
  have hpoly : 0 ≤ (1 - r) * (16 - 34 * r) :=
    mul_nonneg (le_of_lt ha) (by linarith)
  have hsqrt : Real.sqrt (1 - r ^ 2) ≤ (5 / 3 : ℝ) * (1 - r) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hratio : (3 / 5 : ℝ) ≤ (1 - r) / Real.sqrt (1 - r ^ 2) := by
    apply (le_div_iff₀ hs).2
    nlinarith
  calc
    (3 / 5 : ℝ) * (1 - r) / (1 + r) = ((1 - r) / (1 + r)) * (3 / 5) := by ring
    _ ≤ ((1 - r) / (1 + r)) * ((1 - r) / Real.sqrt (1 - r ^ 2)) :=
      mul_le_mul_of_nonneg_left hratio (div_nonneg (le_of_lt ha) (le_of_lt hp))
    _ = densityFactor r := (densityFactor_eq_ratio_mul r hr0 hr1).symm

theorem densityFactor_lower_on_certificate_interval (r : ℝ)
    (hrL : 19 / 50 ≤ r) (hrU : r ≤ 23 / 50) :
    (81 / 365 : ℝ) ≤ densityFactor r := by
  have hr0 : 0 ≤ r := by linarith
  have hp : 0 < 1 + r := by linarith
  have hratio : (27 / 73 : ℝ) ≤ (1 - r) / (1 + r) := by
    apply (le_div_iff₀ hp).2
    nlinarith
  calc
    (81 / 365 : ℝ) = (3 / 5 : ℝ) * (27 / 73) := by norm_num
    _ ≤ (3 / 5 : ℝ) * ((1 - r) / (1 + r)) :=
      mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ = (3 / 5 : ℝ) * (1 - r) / (1 + r) := by ring
    _ ≤ densityFactor r := densityFactor_lower_three_fifths r hr0 hrU

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDominance
