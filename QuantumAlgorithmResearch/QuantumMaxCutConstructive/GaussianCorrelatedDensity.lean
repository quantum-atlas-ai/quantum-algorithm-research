import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianBaseDensity
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDominance
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DensityTransport
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair.Basic
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair

/-!
# Actual negative-correlated Gaussian pair density

For `0 <= r < 1`, the map `(x,z) -> (x,-r*x + sqrt(1-r^2)*z)` is an
explicit continuous linear equivalence. Its lower triangular block matrix
has determinant `sqrt(1-r^2)^3`. The inverse determinant rescales the base
Lebesgue measure, and the proved base Gaussian density is transported through
the public measurable-equivalence density theorem.

It does not assume a density
identity, a sphere formula, or a direction distribution. The singular endpoint
`r = 1` is intentionally outside the Lebesgue-density theorem.
-/

open MeasureTheory Matrix
open scoped BigOperators ENNReal

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianCorrelatedDensity

open GaussianPairModel

noncomputable section

def corrScale (r : ℝ) : ℝ := Real.sqrt (1 - r ^ 2)

theorem corrScale_pos (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < corrScale r :=
  Real.sqrt_pos.mpr (GaussianDominance.one_sub_sq_pos r hr0 hr1)

theorem corrScale_sq (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    corrScale r ^ 2 = 1 - r ^ 2 :=
  Real.sq_sqrt (GaussianDominance.one_sub_sq_pos r hr0 hr1).le

/-- The actual correlation map, including its explicit inverse. -/
def correlatedLinearEquiv (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (E × E) ≃ₗ[ℝ] (E × E) where
  toFun p := (p.1, (-r) • p.1 + corrScale r • p.2)
  invFun p := (p.1, (corrScale r)⁻¹ • (p.2 + r • p.1))
  left_inv p := by
    apply Prod.ext
    · rfl
    · change (corrScale r)⁻¹ • (((-r) • p.1 + corrScale r • p.2) + r • p.1) = p.2
      have hc : (-r) • p.1 + corrScale r • p.2 + r • p.1 = corrScale r • p.2 := by
        module
      rw [hc, smul_smul, inv_mul_cancel₀ (corrScale_pos r hr0 hr1).ne', one_smul]
  right_inv p := by
    apply Prod.ext
    · rfl
    · change (-r) • p.1 + corrScale r • ((corrScale r)⁻¹ • (p.2 + r • p.1)) = p.2
      rw [smul_smul, mul_inv_cancel₀ (corrScale_pos r hr0 hr1).ne', one_smul]
      module
  map_add' p q := by
    apply Prod.ext
    · rfl
    · change (-r) • (p.1 + q.1) + corrScale r • (p.2 + q.2) =
        ((-r) • p.1 + corrScale r • p.2) + ((-r) • q.1 + corrScale r • q.2)
      module
  map_smul' a p := by
    apply Prod.ext
    · rfl
    · change (-r) • (a • p.1) + corrScale r • (a • p.2) =
        a • ((-r) • p.1 + corrScale r • p.2)
      module

@[simp]
theorem correlatedLinearEquiv_apply (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (p : E × E) :
    correlatedLinearEquiv r hr0 hr1 p = (p.1, (-r) • p.1 + corrScale r • p.2) := rfl

@[simp]
theorem correlatedLinearEquiv_symm_apply
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (p : E × E) :
    (correlatedLinearEquiv r hr0 hr1).symm p =
      (p.1, (corrScale r)⁻¹ • (p.2 + r • p.1)) := rfl

def correlatedContinuousLinearEquiv (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (E × E) ≃L[ℝ] (E × E) where
  toLinearEquiv := correlatedLinearEquiv r hr0 hr1
  continuous_toFun := by
    change Continuous (fun p : E × E => (p.1, (-r) • p.1 + corrScale r • p.2))
    fun_prop
  continuous_invFun := by
    change Continuous (fun p : E × E => (p.1, (corrScale r)⁻¹ • (p.2 + r • p.1)))
    fun_prop

def correlatedMeasurableEquiv (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (E × E) ≃ᵐ (E × E) where
  toEquiv := (correlatedLinearEquiv r hr0 hr1).toEquiv
  measurable_toFun := by
    change Measurable (fun p : E × E => (p.1, (-r) • p.1 + corrScale r • p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : E × E => (p.1, (corrScale r)⁻¹ • (p.2 + r • p.1)))
    fun_prop

theorem correlatedMap_neg_eq (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    correlatedMap (-r) = correlatedMeasurableEquiv r hr0 hr1 := by
  funext p
  simp [correlatedMap, correlatedSecond, correlatedMeasurableEquiv,
    correlatedLinearEquiv, corrScale]

/-- The determinant is obtained from the actual product-basis matrix. -/
theorem correlatedLinearEquiv_det (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    LinearMap.det (correlatedLinearEquiv r hr0 hr1).toLinearMap = corrScale r ^ 3 := by
  let b : Module.Basis (Fin 3) ℝ E := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmatrix :
      LinearMap.toMatrix (b.prod b) (b.prod b)
          (correlatedLinearEquiv r hr0 hr1).toLinearMap =
        Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0
          ((-r) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
          (corrScale r • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, correlatedLinearEquiv,
        Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (b.prod b), hmatrix]
  simp

/-- The pushforward of the actual Lebesgue measure has the inverse Jacobian
factor, not the determinant itself. -/
theorem correlatedMeasurableEquiv_map_volume
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (volume : Measure (E × E)).map (correlatedMeasurableEquiv r hr0 hr1) =
      ENNReal.ofReal ((corrScale r ^ 3)⁻¹) • (volume : Measure (E × E)) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure E) := by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]
    exact isAddHaarMeasure_basis_addHaar _
  letI : Measure.IsAddHaarMeasure (volume : Measure (E × E)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure E).prod (volume : Measure E))
    infer_instance
  have hc := corrScale_pos r hr0 hr1
  have hd : LinearMap.det (correlatedLinearEquiv r hr0 hr1).toLinearMap ≠ 0 := by
    rw [correlatedLinearEquiv_det r hr0 hr1]
    exact pow_ne_zero 3 hc.ne'
  have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (E × E)) (f := (correlatedLinearEquiv r hr0 hr1).toLinearMap) hd
  rw [correlatedLinearEquiv_det r hr0 hr1,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le 3))] at hmap
  exact hmap

/-- Squared norm of the explicit inverse, before applying `exp`. -/
theorem inverse_norm_square (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (x y : E) :
    ‖x‖ ^ 2 + ‖(corrScale r)⁻¹ • (y + r • x)‖ ^ 2 =
      (‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * r * inner ℝ x y) / (1 - r ^ 2) := by
  have hc := corrScale_pos r hr0 hr1
  have hv := GaussianDominance.one_sub_sq_pos r hr0 hr1
  have hscaled : ‖(corrScale r)⁻¹ • (y + r • x)‖ ^ 2 =
      (corrScale r ^ 2)⁻¹ * ‖y + r • x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), mul_pow, inv_pow]
  have hsum : ‖y + r • x‖ ^ 2 =
      ‖y‖ ^ 2 + 2 * r * inner ℝ x y + r ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hr0,
      mul_pow, real_inner_comm y x]
    ring
  rw [hscaled, hsum, corrScale_sq r hr0 hr1]
  apply (eq_div_iff hv.ne').2
  calc
    _ = ‖x‖ ^ 2 * (1 - r ^ 2) +
        (‖y‖ ^ 2 + 2 * r * inner ℝ x y + r ^ 2 * ‖x‖ ^ 2) *
          ((1 - r ^ 2)⁻¹ * (1 - r ^ 2)) := by ring
    _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * r * inner ℝ x y := by
      rw [inv_mul_cancel₀ hv.ne', mul_one]
      ring

/-- The inverse determinant times the transported true base pdf is exactly
the previously defined negative-correlation density expression. -/
theorem jacobian_basePDF_eq_corrDensity
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (p : E × E) :
    (corrScale r ^ 3)⁻¹ *
        GaussianBaseDensity.basePDF ((correlatedMeasurableEquiv r hr0 hr1).symm p) =
      GaussianDominance.corrDensity r p.1 p.2 := by
  rw [GaussianBaseDensity.basePDF_eq]
  change (corrScale r ^ 3)⁻¹ *
      (Real.exp (-(‖p.1‖ ^ 2 + ‖(corrScale r)⁻¹ • (p.2 + r • p.1)‖ ^ 2) / 2) /
        (2 * Real.pi) ^ 3) = _
  rw [inverse_norm_square r hr0 hr1 p.1 p.2]
  have hexponent :
      -((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + 2 * r * inner ℝ p.1 p.2) / (1 - r ^ 2)) / 2 =
        -((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + 2 * r * inner ℝ p.1 p.2) /
          (2 * (1 - r ^ 2))) := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  rw [hexponent]
  have hcube : corrScale r ^ 3 = (1 - r ^ 2) * Real.sqrt (1 - r ^ 2) := by
    calc
      corrScale r ^ 3 = corrScale r ^ 2 * corrScale r := by ring
      _ = (1 - r ^ 2) * Real.sqrt (1 - r ^ 2) := by
        rw [corrScale_sq r hr0 hr1]
        rfl
  rw [hcube]
  unfold GaussianDominance.corrDensity
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- Identification of the actual negative-correlated pair law with the
explicit density. The singular endpoint is excluded by the actual inverse. -/
theorem correlatedLaw_neg_withDensity (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    correlatedLaw (-r) = (volume : Measure (E × E)).withDensity
      (fun p => ENNReal.ofReal (GaussianDominance.corrDensity r p.1 p.2)) := by
  unfold correlatedLaw
  rw [correlatedMap_neg_eq r hr0 hr1, GaussianBaseDensity.baseMeasure_withDensity_product]
  rw [QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair.map_withDensity_measurableEquiv
    (correlatedMeasurableEquiv r hr0 hr1) (volume : Measure (E × E))
    (fun p => ENNReal.ofReal (GaussianBaseDensity.basePDF p))
    GaussianBaseDensity.measurable_basePDF.ennreal_ofReal]
  rw [correlatedMeasurableEquiv_map_volume r hr0 hr1, withDensity_smul_measure]
  have hdensity : Measurable (fun p : E × E => ENNReal.ofReal
      (GaussianBaseDensity.basePDF ((correlatedMeasurableEquiv r hr0 hr1).symm p))) := by
    simpa only [Function.comp_def] using
      ((GaussianBaseDensity.measurable_basePDF.comp
        (correlatedMeasurableEquiv r hr0 hr1).symm.measurable).ennreal_ofReal)
  rw [← withDensity_smul (ENNReal.ofReal ((corrScale r ^ 3)⁻¹)) hdensity]
  apply congrArg (fun f : E × E → ℝ≥0∞ => (volume : Measure (E × E)).withDensity f)
  funext p
  change ENNReal.ofReal ((corrScale r ^ 3)⁻¹) *
      ENNReal.ofReal (GaussianBaseDensity.basePDF
        ((correlatedMeasurableEquiv r hr0 hr1).symm p)) = _
  rw [← ENNReal.ofReal_mul
    (inv_nonneg.mpr (pow_nonneg (corrScale_pos r hr0 hr1).le 3))]
  rw [jacobian_basePDF_eq_corrDensity r hr0 hr1 p]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianCorrelatedDensity
