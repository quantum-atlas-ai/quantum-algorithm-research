import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.MeasureSpace
set_option backward.isDefEq.respectTransparency false
/-!
# Null events for the actual Gaussian pair model

Every point has zero standard-Gaussian measure.  Conditional on the first
vector, a nondegenerate affine Gaussian second vector can vanish at only one
point of the independent second input.  Product almost-everywhere reasoning
then removes the exceptional events from direction normalization.

No joint-density identity, spherical law, or correlation lower bound is used.
The null events and integrand replacement are proved for the actual model.
-/

open MeasureTheory
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianNullEvents

noncomputable section

/-- The coordinate Gaussian product assigns zero mass to every singleton,
including points other than the origin. -/
theorem gamma_singleton (v : E) : gamma ({v} : Set E) = 0 := by
  letI : MeasureTheory.NullSingletonClass (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
  change (ProbabilityTheory.stdGaussian E) ({v} : Set E) = 0
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin 3)]
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : (fun x : Fin 3 → ℝ => WithLp.toLp 2 x) ⁻¹' ({v} : Set E) =
      ({WithLp.ofLp v} : Set (Fin 3 → ℝ)) := by
    apply Set.ext
    intro x
    change WithLp.toLp 2 x = v ↔ x = WithLp.ofLp v
    constructor
    · intro hx
      exact congrArg (fun w : E => WithLp.ofLp w) hx
    · intro hx
      subst x
      rfl
  rw [hpre]
  have hzero : ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)
      ({WithLp.ofLp v 0} : Set ℝ) = 0 := by
    exact MeasureTheory.NullSingletonClass.measure_singleton _
  rw [Measure.pi_singleton]
  exact Finset.prod_eq_zero (s := (Finset.univ : Finset (Fin 3))) (i := (0 : Fin 3))
    (Finset.mem_univ _) hzero

theorem gamma_ae_ne_point (v : E) : ∀ᵐ x ∂gamma, x ≠ v := by
  rw [ae_iff]
  have hset : {a : E | ¬ a ≠ v} = ({v} : Set E) := by
    ext x
    simp
  rw [hset]
  exact gamma_singleton v

theorem sqrt_one_sub_sq_pos (s : ℝ) (hs : |s| < 1) :
    0 < Real.sqrt (1 - s ^ 2) := by
  have hsl : -1 < s := (abs_lt.mp hs).1
  have hsu : s < 1 := (abs_lt.mp hs).2
  have hp : 0 < (1 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
  apply Real.sqrt_pos.2
  nlinarith

/-- A nonzero scalar coefficient makes the affine zero unique. -/
theorem affine_zero_unique (s c : ℝ) (hc : c ≠ 0) (x z : E)
    (hzero : s • x + c • z = 0) :
    z = c⁻¹ • (-(s • x)) := by
  have hcz : c • z = -(s • x) := by
    simpa using congrArg (fun w : E => -(s • x) + w) hzero
  calc
    z = c⁻¹ • (c • z) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • (-(s • x)) := congrArg (fun w : E => c⁻¹ • w) hcz

theorem correlatedSecond_section_ae_ne_zero (s : ℝ) (hs : |s| < 1) (x : E) :
    ∀ᵐ z ∂gamma, correlatedSecond s (x, z) ≠ 0 := by
  let c : ℝ := Real.sqrt (1 - s ^ 2)
  have hc : c ≠ 0 := ne_of_gt (sqrt_one_sub_sq_pos s hs)
  apply (gamma_ae_ne_point (c⁻¹ • (-(s • x)))).mono
  intro z hz hzero
  apply hz
  apply affine_zero_unique s c hc x z
  exact hzero

/-- The vanishing event for the correlated second vector is null under the
actual independent Gaussian product measure. -/
theorem correlatedSecond_ae_ne_zero (s : ℝ) (hs : |s| < 1) :
    ∀ᵐ p ∂baseMeasure, correlatedSecond s p ≠ 0 := by
  change ∀ᵐ p ∂gamma.prod gamma, correlatedSecond s p ≠ 0
  have hm : MeasurableSet {p : E × E | correlatedSecond s p ≠ 0} :=
    ((measurable_correlatedSecond s) (measurableSet_singleton (0 : E))).compl
  apply (Measure.ae_prod_iff_ae_ae hm).2
  exact Filter.Eventually.of_forall (correlatedSecond_section_ae_ne_zero s hs)

theorem baseMeasure_ae_pair_nonzero (s : ℝ) (hs : |s| < 1) :
    ∀ᵐ p ∂baseMeasure, p.1 ≠ (0 : E) ∧ correlatedSecond s p ≠ 0 :=
  baseMeasure_ae_fst_ne_zero.and (correlatedSecond_ae_ne_zero s hs)

theorem inner_direction_eq_quotient (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    inner ℝ (direction x) (direction y) = inner ℝ x y / (‖x‖ * ‖y‖) := by
  classical
  rw [direction, if_neg hx, direction, if_neg hy,
    real_inner_smul_left, inner_smul_right]
  rw [div_eq_mul_inv, mul_inv_rev]
  ring

def normalizedInner (s : ℝ) (p : E × E) : ℝ :=
  inner ℝ p.1 (correlatedSecond s p) / (‖p.1‖ * ‖correlatedSecond s p‖)

/-- The total direction integrand agrees almost everywhere with the usual
normalized-inner-product formula. -/
theorem baseDirectionInner_ae_eq_normalizedInner (s : ℝ) (hs : |s| < 1) :
    baseDirectionInner s =ᵐ[baseMeasure] normalizedInner s := by
  apply (baseMeasure_ae_pair_nonzero s hs).mono
  intro p hp
  exact inner_direction_eq_quotient p.1 (correlatedSecond s p) hp.1 hp.2

theorem integrable_normalizedInner (s : ℝ) (hs : |s| < 1) :
    Integrable (normalizedInner s) baseMeasure :=
  (integrable_baseDirectionInner s).congr (baseDirectionInner_ae_eq_normalizedInner s hs)

/-- Replaces the direction integrand in the genuine Gaussian expectation,
without assuming any density formula for that law. -/
theorem directionCorrelation_eq_normalized_integral (s : ℝ) (hs : |s| < 1) :
    directionCorrelation s = ∫ p, normalizedInner s p ∂baseMeasure := by
  rw [directionCorrelation_eq_base_integral]
  exact integral_congr_ae (baseDirectionInner_ae_eq_normalizedInner s hs)

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianNullEvents
