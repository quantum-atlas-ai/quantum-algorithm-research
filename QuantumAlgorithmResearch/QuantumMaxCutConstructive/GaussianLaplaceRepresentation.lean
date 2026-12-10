import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Half-line Gaussian--Laplace representation and absolute parameter integrals

For nonzero vectors the one-dimensional parameter kernel is integrable before
its Gaussian integral formula is used.  For a zero vector the entire absolute
two-parameter kernel is proved pointwise zero and handled separately; no use is
made of a divergent Gaussian integral multiplied by zero.

This file treats fixed vectors and the two real parameters only.  Tonelli or
Fubini involving the actual Gaussian pair measure is a separate later bridge.
-/

open MeasureTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianLaplaceRepresentation

noncomputable section

def halfLineMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

instance halfLineMeasure_sigmaFinite : SigmaFinite halfLineMeasure := by
  unfold halfLineMeasure
  infer_instance

def laplaceKernel (x : E) (a : ℝ) : ℝ := Real.exp (-(a ^ 2 * ‖x‖ ^ 2))

theorem laplaceKernel_eq_gaussian (x : E) :
    laplaceKernel x = fun a : ℝ => Real.exp (-‖x‖ ^ 2 * a ^ 2) := by
  funext a
  unfold laplaceKernel
  exact congrArg Real.exp (by ring)

/-- The half-axis kernel is genuinely integrable for a nonzero vector. -/
theorem halfAxis_integrable (x : E) (hx : x ≠ 0) :
    IntegrableOn (laplaceKernel x) (Set.Ioi (0 : ℝ)) := by
  rw [laplaceKernel_eq_gaussian]
  exact (integrable_exp_neg_mul_sq (pow_pos (norm_pos_iff.mpr hx) 2)).integrableOn

theorem integrable_laplaceKernel (x : E) (hx : x ≠ 0) :
    Integrable (laplaceKernel x) halfLineMeasure :=
  halfAxis_integrable x hx

/-- A nondegenerate use of the Gaussian half-line integral formula. -/
theorem halfAxis_integral (x : E) (hx : x ≠ 0) :
    (∫ a in Set.Ioi (0 : ℝ), laplaceKernel x a) = Real.sqrt Real.pi / (2 * ‖x‖) := by
  have _hIntegral : IntegrableOn (laplaceKernel x) (Set.Ioi (0 : ℝ)) :=
    halfAxis_integrable x hx
  rw [laplaceKernel_eq_gaussian, integral_gaussian_Ioi,
    Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq (norm_nonneg x)]
  rw [div_div, mul_comm ‖x‖ (2 : ℝ)]

def absLaplaceKernel (x y : E) (a b : ℝ) : ℝ :=
  |inner ℝ x y| * Real.exp (-(a ^ 2 * ‖x‖ ^ 2) - b ^ 2 * ‖y‖ ^ 2)

theorem absLaplaceKernel_nonneg (x y : E) (a b : ℝ) :
    0 ≤ absLaplaceKernel x y a b := by
  unfold absLaplaceKernel
  exact mul_nonneg (abs_nonneg _) (le_of_lt (Real.exp_pos _))

@[simp]
theorem absLaplaceKernel_zero_left (y : E) (a b : ℝ) :
    absLaplaceKernel 0 y a b = 0 := by
  simp [absLaplaceKernel]

@[simp]
theorem absLaplaceKernel_zero_right (x : E) (a b : ℝ) :
    absLaplaceKernel x 0 a b = 0 := by
  simp [absLaplaceKernel]

theorem absLaplaceKernel_factor (x y : E) (a b : ℝ) :
    absLaplaceKernel x y a b =
      (|inner ℝ x y| * laplaceKernel x a) * laplaceKernel y b := by
  unfold absLaplaceKernel laplaceKernel
  rw [sub_eq_add_neg, Real.exp_add]
  ring

/-- Every inner parameter section is integrable, including the zero-vector
cases.  No condition is imposed on the fixed outer parameter. -/
theorem absLaplaceKernel_inner_integrable (x y : E) (a : ℝ) :
    IntegrableOn (absLaplaceKernel x y a) (Set.Ioi (0 : ℝ)) := by
  by_cases hy : y = 0
  · subst y
    have hzero : absLaplaceKernel x 0 a = fun _ : ℝ => 0 := by
      funext b
      exact absLaplaceKernel_zero_right x a b
    rw [hzero]
    exact integrable_zero ℝ ℝ (volume.restrict (Set.Ioi (0 : ℝ)))
  · have h := (integrable_laplaceKernel y hy).const_mul
      (|inner ℝ x y| * laplaceKernel x a)
    exact h.congr (Filter.Eventually.of_forall fun b =>
      (absLaplaceKernel_factor x y a b).symm)

/-- Joint integrability in the two half-line parameters.  The zero cases are
proved by pointwise vanishing, before any Gaussian factorization is used. -/
theorem absLaplaceKernel_integrable_prod (x y : E) :
    Integrable (fun p : ℝ × ℝ => absLaplaceKernel x y p.1 p.2)
      (halfLineMeasure.prod halfLineMeasure) := by
  by_cases hx : x = 0
  · subst x
    simp
  by_cases hy : y = 0
  · subst y
    simp
  have h := ((integrable_laplaceKernel x hx).const_mul |inner ℝ x y|).mul_prod
    (integrable_laplaceKernel y hy)
  exact h.congr (Filter.Eventually.of_forall fun p =>
    (absLaplaceKernel_factor x y p.1 p.2).symm)

/-- The outer integral is integrable as a consequence of the independently
proved joint integrability. -/
theorem absLaplaceKernel_outer_integrable (x y : E) :
    IntegrableOn
      (fun a : ℝ => ∫ b in Set.Ioi (0 : ℝ), absLaplaceKernel x y a b)
      (Set.Ioi (0 : ℝ)) := by
  change Integrable
    (fun a : ℝ => ∫ b, absLaplaceKernel x y a b ∂halfLineMeasure) halfLineMeasure
  exact (absLaplaceKernel_integrable_prod x y).integral_prod_left

theorem absLaplaceKernel_inner_integral (x y : E) (hy : y ≠ 0) (a : ℝ) :
    (∫ b in Set.Ioi (0 : ℝ), absLaplaceKernel x y a b) =
      (|inner ℝ x y| * laplaceKernel x a) * (Real.sqrt Real.pi / (2 * ‖y‖)) := by
  simp only [absLaplaceKernel_factor, integral_const_mul, halfAxis_integral y hy]

/-- Fixed-vector absolute integral, with zero vectors included explicitly. -/
theorem absLaplaceKernel_double_integral (x y : E) :
    (∫ a in Set.Ioi (0 : ℝ), ∫ b in Set.Ioi (0 : ℝ), absLaplaceKernel x y a b) =
      (Real.pi / 4) * |inner ℝ x y| / (‖x‖ * ‖y‖) := by
  by_cases hx : x = 0
  · subst x
    simp
  by_cases hy : y = 0
  · subst y
    simp
  calc
    (∫ a in Set.Ioi (0 : ℝ), ∫ b in Set.Ioi (0 : ℝ), absLaplaceKernel x y a b) =
        ∫ a in Set.Ioi (0 : ℝ),
          (|inner ℝ x y| * laplaceKernel x a) * (Real.sqrt Real.pi / (2 * ‖y‖)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (absLaplaceKernel_inner_integral x y hy)
    _ = (|inner ℝ x y| * (Real.sqrt Real.pi / (2 * ‖x‖))) *
        (Real.sqrt Real.pi / (2 * ‖y‖)) := by
      rw [integral_mul_const, integral_const_mul, halfAxis_integral x hx]
    _ = (Real.sqrt Real.pi ^ 2 / 4) * |inner ℝ x y| / (‖x‖ * ‖y‖) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (Real.pi / 4) * |inner ℝ x y| / (‖x‖ * ‖y‖) := by
      rw [Real.sq_sqrt Real.pi_nonneg]

theorem normalized_abs_inner_le_one (x y : E) :
    |inner ℝ x y| / (‖x‖ * ‖y‖) ≤ 1 := by
  have h := abs_real_inner_div_norm_mul_norm_le_one x y
  rw [abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y))] at h
  exact h

theorem absLaplaceKernel_double_integral_le (x y : E) :
    (∫ a in Set.Ioi (0 : ℝ), ∫ b in Set.Ioi (0 : ℝ), absLaplaceKernel x y a b) ≤
      Real.pi / 4 := by
  rw [absLaplaceKernel_double_integral]
  calc
    (Real.pi / 4) * |inner ℝ x y| / (‖x‖ * ‖y‖) =
        (Real.pi / 4) * (|inner ℝ x y| / (‖x‖ * ‖y‖)) := by ring
    _ ≤ (Real.pi / 4) * 1 :=
      mul_le_mul_of_nonneg_left (normalized_abs_inner_le_one x y)
        (div_nonneg Real.pi_nonneg (by norm_num))
    _ = Real.pi / 4 := by ring

/-- The same bound for the joint parameter integral; Fubini is applied only
after `absLaplaceKernel_integrable_prod` has been established. -/
theorem absLaplaceKernel_prod_integral_le (x y : E) :
    (∫ p : ℝ × ℝ, absLaplaceKernel x y p.1 p.2
      ∂(halfLineMeasure.prod halfLineMeasure)) ≤ Real.pi / 4 := by
  rw [integral_prod _ (absLaplaceKernel_integrable_prod x y)]
  exact absLaplaceKernel_double_integral_le x y

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianLaplaceRepresentation
