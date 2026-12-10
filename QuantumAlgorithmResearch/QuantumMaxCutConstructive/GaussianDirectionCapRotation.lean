import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDirectionCap
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
/-!
# Rotation of positive Gaussian direction caps and independent-pair slices

The first-axis cap is imported from its isolated proof draft. A reflection
sends each fixed unit vector to `unitAxis`, and the actual standard Gaussian
law is invariant under this linear isometry. Normalized directions commute
with the isometry only away from zero; the proved Gaussian null event is
used before transporting the cap set.

The independent-pair conclusion then integrates the fixed-vector cap law
over the first coordinate. No measurable selection of rotations is needed,
and no sphere-uniform distribution is assumed. Only `0 < t < 1` is covered.

-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDirectionCapRotation

open GaussianPairModel

noncomputable section

def projectedCap (a : E) (t : ℝ) : Set E :=
  {v | t < inner ℝ a (direction v)}

theorem measurableSet_projectedCap (a : E) (t : ℝ) :
    MeasurableSet (projectedCap a t) := by
  exact measurableSet_lt measurable_const (by fun_prop)

/-- At the arbitrarily assigned zero direction, this equivariance statement
need not hold; the nonzero premise is essential. -/
theorem direction_linearIsometryEquiv_of_ne_zero
    (U : E ≃ₗᵢ[ℝ] E) (v : E) (hv : v ≠ 0) :
    direction (U v) = U (direction v) := by
  have hUv : U v ≠ 0 := by
    intro h
    exact hv (U.injective (h.trans (map_zero U).symm))
  simp only [direction, if_neg hv, if_neg hUv, U.norm_map, map_smul]

/-- The cap law for every fixed unit vector follows from the actual
Gaussian isometry invariance and the first-axis cap theorem. -/
theorem gamma_direction_cap (a : E) (ha : ‖a‖ = 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    gamma {v : E | t < inner ℝ a (direction v)} =
      ENNReal.ofReal ((1 - t) / 2) := by
  let U : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (a - unitAxis))ᗮ.reflection
  have hUa : U a = unitAxis :=
    Submodule.reflection_sub (ha.trans norm_unitAxis.symm)
  have hmap : gamma.map U = gamma := by
    change (stdGaussian E).map U = stdGaussian E
    exact stdGaussian_map U
  have hae : projectedCap a t =ᵐ[gamma] U ⁻¹' projectedCap unitAxis t := by
    filter_upwards [gamma_ae_ne_zero] with v hv
    apply propext
    change (t < inner ℝ a (direction v)) ↔
      t < inner ℝ unitAxis (direction (U v))
    rw [direction_linearIsometryEquiv_of_ne_zero U v hv, ← hUa, U.inner_map_map]
  change gamma (projectedCap a t) = _
  calc
    gamma (projectedCap a t) = gamma (U ⁻¹' projectedCap unitAxis t) := measure_congr hae
    _ = (gamma.map U) (projectedCap unitAxis t) :=
      (Measure.map_apply U.continuous.measurable (measurableSet_projectedCap unitAxis t)).symm
    _ = gamma (projectedCap unitAxis t) := by rw [hmap]
    _ = ENNReal.ofReal ((1 - t) / 2) :=
      GaussianDirectionCap.gamma_axis_direction_cap t ht0 ht1

/-- The direction inner product of two independent genuine standard
Gaussians has the same positive-threshold cap probability. The proof uses
product-measure slices and does not condition on a selected random rotation. -/
theorem baseMeasure_directionInner_cap (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    baseMeasure {p : E × E | t < directionInner p} =
      ENNReal.ofReal ((1 - t) / 2) := by
  have hm : MeasurableSet {p : E × E | t < directionInner p} :=
    measurableSet_lt measurable_const measurable_directionInner
  have hslice (x : E) :
      gamma (Prod.mk x ⁻¹' {p : E × E | t < directionInner p}) =
        ENNReal.ofReal ((1 - t) / 2) :=
    gamma_direction_cap (direction x) (norm_direction x) t ht0 ht1
  change (gamma.prod gamma) {p : E × E | t < directionInner p} = _
  rw [Measure.prod_apply hm]
  simp_rw [hslice]
  simp

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDirectionCapRotation
