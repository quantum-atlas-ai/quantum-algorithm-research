import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianLaplaceRepresentation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianNullEvents
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
/-!
# Absolute integrability and signed Fubini for the actual Gaussian pair

The parameter sections are independently integrable, with absolute integral at
most `pi / 4`.  This bound and the actual Gaussian probability measure imply
joint integrability.  Only then is signed Fubini applied.  Zero-vector sections
vanish pointwise before any half-line Gaussian integral formula is used.

This supplies the Laplace expectation bridge, not the weighted Gaussian moment
calculation or the original approximation-algorithm endpoint.
-/

open MeasureTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianNullEvents
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianLaplaceRepresentation

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianLaplaceFubini

noncomputable section

def parameterMeasure : Measure (ℝ × ℝ) := halfLineMeasure.prod halfLineMeasure

instance parameterMeasure_sigmaFinite : SigmaFinite parameterMeasure := by
  unfold parameterMeasure
  infer_instance

def signedLaplaceKernel (x y : E) (a b : ℝ) : ℝ :=
  inner ℝ x y * Real.exp (-(a ^ 2 * ‖x‖ ^ 2) - b ^ 2 * ‖y‖ ^ 2)

@[simp]
theorem signedLaplaceKernel_zero_left (y : E) (a b : ℝ) :
    signedLaplaceKernel 0 y a b = 0 := by
  simp [signedLaplaceKernel]

@[simp]
theorem signedLaplaceKernel_zero_right (x : E) (a b : ℝ) :
    signedLaplaceKernel x 0 a b = 0 := by
  simp [signedLaplaceKernel]

theorem norm_signedLaplaceKernel (x y : E) (a b : ℝ) :
    ‖signedLaplaceKernel x y a b‖ = absLaplaceKernel x y a b := by
  rw [Real.norm_eq_abs]
  unfold signedLaplaceKernel absLaplaceKernel
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]

theorem signedLaplaceKernel_factor (x y : E) (a b : ℝ) :
    signedLaplaceKernel x y a b =
      (inner ℝ x y * laplaceKernel x a) * laplaceKernel y b := by
  unfold signedLaplaceKernel laplaceKernel
  rw [sub_eq_add_neg, Real.exp_add]
  ring

theorem signedLaplaceKernel_parameter_integrable (x y : E) :
    Integrable (fun q : ℝ × ℝ => signedLaplaceKernel x y q.1 q.2)
      parameterMeasure := by
  have hm : Continuous (fun q : ℝ × ℝ => signedLaplaceKernel x y q.1 q.2) := by
    unfold signedLaplaceKernel
    fun_prop
  refine (absLaplaceKernel_integrable_prod x y).mono'
    hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun q =>
    le_of_eq (norm_signedLaplaceKernel x y q.1 q.2)

/-- All fixed-vector cases, including either zero vector, are evaluated without
using a divergent parameter integral multiplied by zero. -/
theorem signedLaplaceKernel_parameter_integral (x y : E) :
    (∫ q : ℝ × ℝ, signedLaplaceKernel x y q.1 q.2 ∂parameterMeasure) =
      (Real.pi / 4) * (inner ℝ x y / (‖x‖ * ‖y‖)) := by
  by_cases hx : x = 0
  · subst x
    simp
  by_cases hy : y = 0
  · subst y
    simp
  rw [show parameterMeasure = halfLineMeasure.prod halfLineMeasure from rfl,
    integral_prod _ (signedLaplaceKernel_parameter_integrable x y)]
  calc
    (∫ a, ∫ b, signedLaplaceKernel x y a b ∂halfLineMeasure ∂halfLineMeasure) =
        ∫ a, (inner ℝ x y * laplaceKernel x a) *
          (Real.sqrt Real.pi / (2 * ‖y‖)) ∂halfLineMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun a => by
        simp only [signedLaplaceKernel_factor, integral_const_mul]
        rw [show (∫ b, laplaceKernel y b ∂halfLineMeasure) =
          Real.sqrt Real.pi / (2 * ‖y‖) from halfAxis_integral y hy]
    _ = (inner ℝ x y * (Real.sqrt Real.pi / (2 * ‖x‖))) *
        (Real.sqrt Real.pi / (2 * ‖y‖)) := by
      rw [integral_mul_const, integral_const_mul]
      rw [show (∫ a, laplaceKernel x a ∂halfLineMeasure) =
        Real.sqrt Real.pi / (2 * ‖x‖) from halfAxis_integral x hx]
    _ = (Real.sqrt Real.pi ^ 2 / 4) *
        (inner ℝ x y / (‖x‖ * ‖y‖)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (Real.pi / 4) * (inner ℝ x y / (‖x‖ * ‖y‖)) := by
      rw [Real.sq_sqrt Real.pi_nonneg]

def signedKernel (s : ℝ) (p : E × E) (q : ℝ × ℝ) : ℝ :=
  signedLaplaceKernel p.1 (correlatedSecond s p) q.1 q.2

theorem continuous_signedKernel (s : ℝ) :
    Continuous (fun z : (E × E) × (ℝ × ℝ) => signedKernel s z.1 z.2) := by
  unfold signedKernel signedLaplaceKernel correlatedSecond
  fun_prop

theorem signedKernel_parameter_integrable (s : ℝ) (p : E × E) :
    Integrable (signedKernel s p) parameterMeasure :=
  signedLaplaceKernel_parameter_integrable p.1 (correlatedSecond s p)

theorem signedKernel_parameter_integral (s : ℝ) (p : E × E) :
    (∫ q, signedKernel s p q ∂parameterMeasure) =
      (Real.pi / 4) * normalizedInner s p :=
  signedLaplaceKernel_parameter_integral p.1 (correlatedSecond s p)

/-- A uniform absolute section bound, independent of `s` and valid even on the
exceptional zero-vector events. -/
theorem signedKernel_parameter_norm_integral_le (s : ℝ) (p : E × E) :
    (∫ q, ‖signedKernel s p q‖ ∂parameterMeasure) ≤ Real.pi / 4 := by
  simp only [signedKernel, norm_signedLaplaceKernel]
  exact absLaplaceKernel_prod_integral_le p.1 (correlatedSecond s p)

/-- The outer absolute section integral is measurable and bounded under the
actual Gaussian probability measure.  The bound proves its integrability. -/
theorem integrable_signedKernel_parameter_norm_integral (s : ℝ) :
    Integrable (fun p => ∫ q, ‖signedKernel s p q‖ ∂parameterMeasure) baseMeasure := by
  have hm : AEStronglyMeasurable
      (fun z : (E × E) × (ℝ × ℝ) => signedKernel s z.1 z.2)
      (baseMeasure.prod parameterMeasure) :=
    (continuous_signedKernel s).aestronglyMeasurable
  refine (integrable_const (Real.pi / 4)).mono'
    hm.norm.integral_prod_right' ?_
  exact Filter.Eventually.of_forall fun p => by
    rw [Real.norm_of_nonneg (integral_nonneg fun q => norm_nonneg _)]
    exact signedKernel_parameter_norm_integral_le s p

/-- Genuine joint Bochner integrability on the actual Gaussian inputs and both
half-line parameters; no expectation formula is used as a hypothesis. -/
theorem integrable_signedKernel (s : ℝ) :
    Integrable (fun z : (E × E) × (ℝ × ℝ) => signedKernel s z.1 z.2)
      (baseMeasure.prod parameterMeasure) := by
  apply (integrable_prod_iff (continuous_signedKernel s).aestronglyMeasurable).2
  exact ⟨Filter.Eventually.of_forall (signedKernel_parameter_integrable s),
    integrable_signedKernel_parameter_norm_integral s⟩

theorem signedKernel_integral_swap (s : ℝ) :
    (∫ p, ∫ q, signedKernel s p q ∂parameterMeasure ∂baseMeasure) =
      ∫ q, ∫ p, signedKernel s p q ∂baseMeasure ∂parameterMeasure :=
  integral_integral_swap (integrable_signedKernel s)

/-- R08 (3): the actual direction expectation has the signed Laplace/Fubini
representation, after replacing the direction integrand on its actual null
events.  This theorem assumes only the nondegenerate correlation range. -/
theorem directionCorrelation_eq_laplace_integral (s : ℝ) (hs : |s| < 1) :
    directionCorrelation s = (4 / Real.pi) *
      (∫ q : ℝ × ℝ, ∫ p : E × E,
        inner ℝ p.1 (correlatedSecond s p) *
          Real.exp (-(q.1 ^ 2 * ‖p.1‖ ^ 2) -
            q.2 ^ 2 * ‖correlatedSecond s p‖ ^ 2)
        ∂baseMeasure ∂(halfLineMeasure.prod halfLineMeasure)) := by
  have hscaled :
      (∫ q, ∫ p, signedKernel s p q ∂baseMeasure ∂parameterMeasure) =
        (Real.pi / 4) * directionCorrelation s := by
    calc
      (∫ q, ∫ p, signedKernel s p q ∂baseMeasure ∂parameterMeasure) =
          ∫ p, ∫ q, signedKernel s p q ∂parameterMeasure ∂baseMeasure :=
        (signedKernel_integral_swap s).symm
      _ = ∫ p, (Real.pi / 4) * normalizedInner s p ∂baseMeasure := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (signedKernel_parameter_integral s)
      _ = (Real.pi / 4) * directionCorrelation s := by
        rw [integral_const_mul, ← directionCorrelation_eq_normalized_integral s hs]
  change directionCorrelation s = (4 / Real.pi) *
    (∫ q, ∫ p, signedKernel s p q ∂baseMeasure ∂parameterMeasure)
  rw [hscaled]
  field_simp [Real.pi_ne_zero]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianLaplaceFubini
