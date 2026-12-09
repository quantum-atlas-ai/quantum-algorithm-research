import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianBaseDensity
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDominance
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.DensityTransport
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair.Basic
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair

/-!
# The actual scaled independent Gaussian pair law

The positive scalar map is an explicit linear and measurable equivalence on
the actual six-dimensional pair space.  Its inverse Jacobian transports the
proved base Gaussian density to `scaledIndependentDensity`.

Positive scaling preserves the total direction function, including at zero.
Consequently every measurable real test function of the direction inner
product has the same integral in the scaled law and the actual base law.
Bounded tests are independently integrable under both probability measures.
-/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianScaledLaw

open GaussianPairModel

noncomputable section

def scalePair (c : ℝ) (p : E × E) : E × E := (c • p.1, c • p.2)

@[fun_prop]
theorem measurable_scalePair (c : ℝ) : Measurable (scalePair c) := by
  unfold scalePair
  fun_prop

def scalarPairLinearEquiv (c : ℝ) (hc : 0 < c) : (E × E) ≃ₗ[ℝ] (E × E) where
  toFun := scalePair c
  invFun := scalePair c⁻¹
  left_inv p := by
    apply Prod.ext
    · change c⁻¹ • (c • p.1) = p.1
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    · change c⁻¹ • (c • p.2) = p.2
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  right_inv p := by
    apply Prod.ext
    · change c • (c⁻¹ • p.1) = p.1
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    · change c • (c⁻¹ • p.2) = p.2
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  map_add' p q := by
    apply Prod.ext
    · exact smul_add c p.1 q.1
    · exact smul_add c p.2 q.2
  map_smul' a p := by
    apply Prod.ext
    · exact smul_comm c a p.1
    · exact smul_comm c a p.2

def scalarPairMeasurableEquiv (c : ℝ) (hc : 0 < c) : (E × E) ≃ᵐ (E × E) where
  toEquiv := (scalarPairLinearEquiv c hc).toEquiv
  measurable_toFun := measurable_scalePair c
  measurable_invFun := measurable_scalePair c⁻¹

@[simp]
theorem scalarPairMeasurableEquiv_apply (c : ℝ) (hc : 0 < c) (p : E × E) :
    scalarPairMeasurableEquiv c hc p = scalePair c p := rfl

@[simp]
theorem scalarPairMeasurableEquiv_symm_apply (c : ℝ) (hc : 0 < c) (p : E × E) :
    (scalarPairMeasurableEquiv c hc).symm p = scalePair c⁻¹ p := rfl

theorem finrank_pair : Module.finrank ℝ (E × E) = 6 := by
  simp [E, Module.finrank_prod]

theorem scalarPairLinearEquiv_det (c : ℝ) (hc : 0 < c) :
    LinearMap.det (scalarPairLinearEquiv c hc).toLinearMap = c ^ 6 := by
  have hlinear : (scalarPairLinearEquiv c hc).toLinearMap =
      c • (LinearMap.id : (E × E) →ₗ[ℝ] (E × E)) := by
    apply LinearMap.ext
    intro p
    rfl
  rw [hlinear, LinearMap.det_smul, LinearMap.det_id, finrank_pair, mul_one]

/-- The actual product Lebesgue measure is Haar; its scalar pushforward carries
the inverse determinant factor.  No Haar identity is assumed. -/
theorem scalarPairMeasurableEquiv_map_volume (c : ℝ) (hc : 0 < c) :
    (volume : Measure (E × E)).map (scalarPairMeasurableEquiv c hc) =
      ENNReal.ofReal ((c ^ 6)⁻¹) • (volume : Measure (E × E)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure E) := by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]
    exact isAddHaarMeasure_basis_addHaar _
  let : Measure.IsAddHaarMeasure (volume : Measure (E × E)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure E).prod (volume : Measure E))
    infer_instance
  have hdet : LinearMap.det (scalarPairLinearEquiv c hc).toLinearMap ≠ 0 := by
    rw [scalarPairLinearEquiv_det]
    exact pow_ne_zero 6 hc.ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (E × E)) (f := (scalarPairLinearEquiv c hc).toLinearMap) hdet
  rw [scalarPairLinearEquiv_det c hc,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le 6))] at hmap
  exact hmap

def shrinkScale (r : ℝ) : ℝ := Real.sqrt (1 - r)

theorem shrinkScale_pos (r : ℝ) (hr1 : r < 1) : 0 < shrinkScale r := by
  unfold shrinkScale
  exact Real.sqrt_pos.2 (by linarith)

theorem shrinkScale_sq (r : ℝ) (hr1 : r < 1) : shrinkScale r ^ 2 = 1 - r := by
  unfold shrinkScale
  exact Real.sq_sqrt (by linarith)

theorem shrinkScale_six (r : ℝ) (hr1 : r < 1) : shrinkScale r ^ 6 = (1 - r) ^ 3 := by
  calc
    shrinkScale r ^ 6 = (shrinkScale r ^ 2) ^ 3 := by ring
    _ = (1 - r) ^ 3 := by rw [shrinkScale_sq r hr1]

def scaledLaw (r : ℝ) : Measure (E × E) := baseMeasure.map (scalePair (shrinkScale r))

instance scaledLaw_isProbabilityMeasure (r : ℝ) : IsProbabilityMeasure (scaledLaw r) := by
  unfold scaledLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_scalePair (shrinkScale r)).aemeasurable).2 inferInstance

theorem inverse_norm_square (r : ℝ) (hr1 : r < 1) (p : E × E) :
    ‖(shrinkScale r)⁻¹ • p.1‖ ^ 2 + ‖(shrinkScale r)⁻¹ • p.2‖ ^ 2 =
      (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / (1 - r) := by
  have hc := shrinkScale_pos r hr1
  rw [norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hc.le), mul_pow, mul_pow, inv_pow,
    shrinkScale_sq r hr1]
  simp only [div_eq_mul_inv]
  ring

theorem jacobian_basePDF_eq_scaledDensity (r : ℝ) (hr1 : r < 1) (p : E × E) :
    (shrinkScale r ^ 6)⁻¹ * GaussianBaseDensity.basePDF
      ((scalarPairMeasurableEquiv (shrinkScale r) (shrinkScale_pos r hr1)).symm p) =
        GaussianDominance.scaledIndependentDensity r p.1 p.2 := by
  rw [GaussianBaseDensity.basePDF_eq]
  change (shrinkScale r ^ 6)⁻¹ *
    (Real.exp (-(‖(shrinkScale r)⁻¹ • p.1‖ ^ 2 + ‖(shrinkScale r)⁻¹ • p.2‖ ^ 2) / 2) /
      (2 * Real.pi) ^ 3) = _
  rw [inverse_norm_square r hr1 p]
  have hexponent : -((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / (1 - r)) / 2 =
      -((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / (2 * (1 - r))) := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  rw [hexponent, shrinkScale_six r hr1]
  unfold GaussianDominance.scaledIndependentDensity
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- Actual law-to-density identity.  The stronger domain `r < 1` includes the
required range `0 <= r < 1`. -/
theorem scaledLaw_withDensity (r : ℝ) (hr1 : r < 1) :
    scaledLaw r = (volume : Measure (E × E)).withDensity
      (fun p => ENNReal.ofReal (GaussianDominance.scaledIndependentDensity r p.1 p.2)) := by
  let e := scalarPairMeasurableEquiv (shrinkScale r) (shrinkScale_pos r hr1)
  have he : scalePair (shrinkScale r) = e := rfl
  unfold scaledLaw
  rw [he, GaussianBaseDensity.baseMeasure_withDensity_product]
  rw [QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair.map_withDensity_measurableEquiv e (volume : Measure (E × E))
    (fun p => ENNReal.ofReal (GaussianBaseDensity.basePDF p))
    GaussianBaseDensity.measurable_basePDF.ennreal_ofReal]
  rw [scalarPairMeasurableEquiv_map_volume (shrinkScale r) (shrinkScale_pos r hr1),
    withDensity_smul_measure]
  have hdensity : Measurable (fun p : E × E =>
      ENNReal.ofReal (GaussianBaseDensity.basePDF (e.symm p))) :=
    (GaussianBaseDensity.measurable_basePDF.comp e.symm.measurable).ennreal_ofReal
  rw [← withDensity_smul (ENNReal.ofReal ((shrinkScale r ^ 6)⁻¹)) hdensity]
  apply congrArg (fun f : E × E → ℝ≥0∞ => (volume : Measure (E × E)).withDensity f)
  funext p
  change ENNReal.ofReal ((shrinkScale r ^ 6)⁻¹) *
    ENNReal.ofReal (GaussianBaseDensity.basePDF (e.symm p)) = _
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (shrinkScale_pos r hr1).le 6))]
  exact congrArg ENNReal.ofReal (jacobian_basePDF_eq_scaledDensity r hr1 p)

/-- Positive scaling leaves the total normalization unchanged, including its
chosen value at zero. -/
theorem direction_smul_pos (c : ℝ) (hc : 0 < c) (v : E) :
    direction (c • v) = direction v := by
  classical
  by_cases hv : v = 0
  · subst v
    simp
  have hcv : c • v ≠ 0 := smul_ne_zero hc.ne' hv
  rw [direction, ite_eq_right hcv, direction, ite_eq_right hv, norm_smul,
    Real.norm_of_nonneg hc.le, _root_.mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem directionInner_scalePair (c : ℝ) (hc : 0 < c) (p : E × E) :
    directionInner (scalePair c p) = directionInner p := by
  simp only [directionInner, scalePair, direction_smul_pos c hc]

/-- Every measurable real test of the actual direction inner product is
preserved by the positive scaling pushforward. -/
theorem integral_directionTest_scaledLaw (r : ℝ) (hr1 : r < 1)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ p, f (directionInner p) ∂scaledLaw r) =
      ∫ p, f (directionInner p) ∂baseMeasure := by
  change (∫ p, (f ∘ directionInner) p ∂baseMeasure.map (scalePair (shrinkScale r))) =
    ∫ p, f (directionInner p) ∂baseMeasure
  rw [integral_map (measurable_scalePair (shrinkScale r)).aemeasurable
    (hf.comp measurable_directionInner).aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => congrArg f
    (directionInner_scalePair (shrinkScale r) (shrinkScale_pos r hr1) p)

/-- Bounded measurable direction tests are genuinely integrable for any
finite pair measure, hence for each of the actual probability laws above. -/
theorem integrable_bounded_directionTest (μ : Measure (E × E)) [IsFiniteMeasure μ]
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f t‖ ≤ C) :
    Integrable (fun p => f (directionInner p)) μ := by
  refine (integrable_const C).mono' (hf.comp measurable_directionInner).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun p => hbound (directionInner p) (directionInner_mem_Icc p)

theorem integrable_bounded_directionTest_baseMeasure (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f t‖ ≤ C) :
    Integrable (fun p => f (directionInner p)) baseMeasure :=
  integrable_bounded_directionTest baseMeasure f hf C hbound

theorem integrable_bounded_directionTest_scaledLaw (r : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f t‖ ≤ C) :
    Integrable (fun p => f (directionInner p)) (scaledLaw r) :=
  integrable_bounded_directionTest (scaledLaw r) f hf C hbound

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianScaledLaw
