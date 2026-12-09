import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalConvolvedTimeLaw
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Temperature scaling of the dimensionless convolved law

The Gaussian and normalized sech *physical* clocks individually scale by
multiplication by β from their unit-temperature laws. The /β in the actual
convolution pushforward then cancels this dilation exactly.
-/

open MeasureTheory ProbabilityTheory
open scoped Topology

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Multiplication by β sends the unit phase Gaussian (variance 1/8) to
the phase Gaussian of variance β²/8. -/
theorem ckgPhaseMeasure_map_unit_scale (β : ℝ) :
    (ckgPhaseMeasure 1).map (fun t => β*t) = ckgPhaseMeasure β := by
  unfold ckgPhaseMeasure
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  change β^2 * ((1:ℝ)^2/8) = β^2/8
  ring

private theorem normalizedSech_density_scale {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    2*sechTimeDensity 1 u = β*(2*sechTimeDensity β (β*u)) := by
  unfold sechTimeDensity
  rw [show 2*Real.pi*(β*u)/β = 2*Real.pi*u by field_simp]
  simp only [one_mul, div_one]
  field_simp [hβ.ne', (Real.cosh_pos _).ne']

/-- The full-mass physical sech clock is the dilation of its unit-scale
version; pointwise scaling of a density alone would miss the Jacobian. -/
theorem normalizedPhysicalSechLaw_map_unit_scale {β : ℝ} (hβ : 0 < β) :
    (normalizedPhysicalSechLaw 1).map (fun t => β*t) = normalizedPhysicalSechLaw β := by
  letI := normalizedPhysicalSechLaw_probability (β := 1) (by norm_num)
  letI := normalizedPhysicalSechLaw_probability hβ
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hm : Measurable (fun t : ℝ => β*t) := by fun_prop
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
    integral_normalizedPhysicalSechLaw (by norm_num : (0:ℝ)<1), integral_normalizedPhysicalSechLaw hβ]
  let g := fun t : ℝ => (2*sechTimeDensity β t)*f t
  calc
    _ = ∫ u : ℝ, β*g (β*u) := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      dsimp only [g]
      rw [normalizedSech_density_scale hβ]
      ring
    _ = β*(∫ u : ℝ, g (β*u)) := integral_const_mul _ _
    _ = ∫ t : ℝ, g t := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hβ), smul_eq_mul]
      field_simp

/-- At every positive inverse temperature the actual dimensionless CKG
convolved probability measure equals its unit clock. Physical evaluation
of an atom or function still uses time βu. -/
theorem physicalConvolvedTimeLaw_eq_unit {β : ℝ} (hβ : 0 < β) :
    physicalConvolvedTimeLaw β = physicalConvolvedTimeLaw 1 := by
  letI := normalizedPhysicalSechLaw_probability (β := 1) (by norm_num)
  have hm : Measurable (fun t : ℝ => β*t) := by fun_prop
  unfold physicalConvolvedTimeLaw
  rw [← ckgPhaseMeasure_map_unit_scale β, ← normalizedPhysicalSechLaw_map_unit_scale hβ,
    Measure.map_prod_map _ _ hm hm, Measure.map_map (by fun_prop) (hm.prodMap hm)]
  congr 1
  funext st
  change (β*st.2+β*st.1)/β = (st.2+st.1)/1
  field_simp [hβ.ne']

end QuantumAlgorithmResearch.GibbsParentHamiltonian
