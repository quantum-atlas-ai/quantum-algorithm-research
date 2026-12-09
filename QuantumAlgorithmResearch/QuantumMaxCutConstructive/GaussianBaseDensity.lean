import QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair.Basic
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair

/-!
# Actual coordinate, Euclidean, and independent-pair Gaussian densities

The finite-coordinate measure is the actual `Measure.pi` of standard real
Gaussians. Equality with a density is proved on measurable rectangles using
integrable products. The public measurable-equivalence transport then moves
the density to `EuclideanSpace`, and the product-density theorem gives the
independent pair law already defined in `GaussianPairModel`.

The six-dimensional expression uses `norm x ^ 2 + norm z ^ 2`, with the
Euclidean norm of each three-dimensional factor. It does not identify this
sum with the square of the default product-space norm.

The proof assumes neither a
Gaussian density identity nor any uniform direction distribution.
-/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianBaseDensity

open GaussianPairModel

noncomputable section

def coordinatePDF (x : Fin 3 → ℝ) : ℝ :=
  ∏ i : Fin 3, gaussianPDFReal 0 1 (x i)

def euclideanPDF (x : E) : ℝ := coordinatePDF (WithLp.ofLp x)

def basePDF (p : E × E) : ℝ := euclideanPDF p.1 * euclideanPDF p.2

theorem coordinatePDF_nonneg (x : Fin 3 → ℝ) : 0 ≤ coordinatePDF x :=
  Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)

@[fun_prop]
theorem measurable_coordinatePDF : Measurable coordinatePDF := by
  unfold coordinatePDF gaussianPDFReal
  fun_prop

/-- Integrability is inherited from the true one-dimensional Gaussian pdfs. -/
theorem integrable_coordinatePDF :
    Integrable coordinatePDF (volume : Measure (Fin 3 → ℝ)) :=
  Integrable.fintype_prod (fun _ : Fin 3 => integrable_gaussianPDFReal 0 1)

/-- Rectangle comparison proves the actual finite-coordinate Gaussian law
equals the product density relative to coordinate Lebesgue measure. -/
theorem coordinate_gaussian_withDensity :
    (Measure.pi fun _ : Fin 3 => gaussianReal 0 1) =
      (volume : Measure (Fin 3 → ℝ)).withDensity
        (fun x => ENNReal.ofReal (coordinatePDF x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_coordinatePDF.restrict
    (Filter.Eventually.of_forall coordinatePDF_nonneg)]
  have hprod : (∫ x in Set.univ.pi s, coordinatePDF x) =
      ∏ i : Fin 3, ∫ y in s i, gaussianPDFReal 0 1 y := by
    change (∫ x : Fin 3 → ℝ, ∏ i : Fin 3, gaussianPDFReal 0 1 (x i)
      ∂((Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict (Set.univ.pi s))) = _
    rw [Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (fun _ : Fin 3 => gaussianPDFReal 0 1)
  rw [hprod, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _hi
    exact (gaussianReal_apply_eq_integral 0 (by norm_num : (1 : NNReal) ≠ 0) (s i)).symm
  · intro i _hi
    exact integral_nonneg (gaussianPDFReal_nonneg 0 1)

theorem euclideanPDF_nonneg (x : E) : 0 ≤ euclideanPDF x :=
  coordinatePDF_nonneg (WithLp.ofLp x)

@[fun_prop]
theorem measurable_euclideanPDF : Measurable euclideanPDF := by
  exact measurable_coordinatePDF.comp (WithLp.measurable_ofLp 2 (Fin 3 → ℝ))

/-- The standard Gaussian on the exact Euclidean space used by the pair model
has the transported coordinate density. -/
theorem gamma_withDensity_coordinates :
    gamma = (volume : Measure E).withDensity
      (fun x => ENNReal.ofReal (euclideanPDF x)) := by
  unfold gamma
  rw [← map_pi_eq_stdGaussian (ι := Fin 3), coordinate_gaussian_withDensity]
  let e : (Fin 3 → ℝ) ≃ᵐ E := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hvolume : (volume : Measure (Fin 3 → ℝ)).map e = (volume : Measure E) :=
    (PiLp.volume_preserving_toLp (Fin 3)).map_eq
  have htransport := QuantumAlgorithmResearch.QuantumMaxCut.GaussianPair.map_withDensity_measurableEquiv e
    (volume : Measure (Fin 3 → ℝ))
    (fun x => ENNReal.ofReal (coordinatePDF x)) measurable_coordinatePDF.ennreal_ofReal
  rw [hvolume] at htransport
  exact htransport

/-- The componentwise Gaussian expression has the expected Euclidean norm
in its exponent. No fractional-power normalization is needed here. -/
theorem euclideanPDF_eq (x : E) :
    euclideanPDF x = Real.exp (-‖x‖ ^ 2 / 2) / (Real.sqrt (2 * Real.pi)) ^ 3 := by
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    simpa only [Fin.sum_univ_three] using EuclideanSpace.real_norm_sq_eq x
  unfold euclideanPDF coordinatePDF
  simp only [Fin.prod_univ_three, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  change ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 0) ^ 2 / 2)) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 1) ^ 2 / 2)) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x 2) ^ 2 / 2)) = _
  calc
    _ = ((Real.sqrt (2 * Real.pi))⁻¹) ^ 3 *
        ((Real.exp (-(x 0) ^ 2 / 2) * Real.exp (-(x 1) ^ 2 / 2)) *
          Real.exp (-(x 2) ^ 2 / 2)) := by ring
    _ = Real.exp (-‖x‖ ^ 2 / 2) / (Real.sqrt (2 * Real.pi)) ^ 3 := by
      rw [← Real.exp_add, ← Real.exp_add, hnorm, inv_pow]
      have hexponent :
          (-(x 0) ^ 2 / 2 + -(x 1) ^ 2 / 2) + -(x 2) ^ 2 / 2 =
            -((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) / 2 := by ring
      rw [hexponent]
      ring

theorem basePDF_nonneg (p : E × E) : 0 ≤ basePDF p :=
  mul_nonneg (euclideanPDF_nonneg p.1) (euclideanPDF_nonneg p.2)

@[fun_prop]
theorem measurable_basePDF : Measurable basePDF :=
  (measurable_euclideanPDF.comp measurable_fst).mul
    (measurable_euclideanPDF.comp measurable_snd)

/-- A genuine independent-pair law, obtained by multiplying the two transported
Gaussian densities rather than postulating a six-dimensional pdf. -/
theorem baseMeasure_withDensity_product :
    baseMeasure = (volume : Measure (E × E)).withDensity
      (fun p => ENNReal.ofReal (basePDF p)) := by
  unfold baseMeasure
  rw [gamma_withDensity_coordinates]
  rw [prod_withDensity measurable_euclideanPDF.ennreal_ofReal
    measurable_euclideanPDF.ennreal_ofReal]
  apply congrArg (fun f : E × E → ℝ≥0∞ => (volume : Measure (E × E)).withDensity f)
  funext p
  exact (ENNReal.ofReal_mul (euclideanPDF_nonneg p.1)).symm

/-- Closed form of the six-dimensional independent-pair density. -/
theorem basePDF_eq (p : E × E) :
    basePDF p = Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) / (2 * Real.pi) ^ 3 := by
  rw [basePDF, euclideanPDF_eq, euclideanPDF_eq, div_mul_div_comm]
  have hden : (Real.sqrt (2 * Real.pi)) ^ 3 * (Real.sqrt (2 * Real.pi)) ^ 3 =
      (2 * Real.pi) ^ 3 := by
    calc
      _ = ((Real.sqrt (2 * Real.pi)) ^ 2) ^ 3 := by ring
      _ = (2 * Real.pi) ^ 3 := by rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
  rw [hden, ← Real.exp_add]
  congr 1
  congr 1
  ring

/-- The actual base measure from `GaussianPairModel` has the normalized
six-dimensional Gaussian density with respect to product Lebesgue measure. -/
theorem baseMeasure_withDensity :
    baseMeasure = (volume : Measure (E × E)).withDensity
      (fun p => ENNReal.ofReal
        (Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) / (2 * Real.pi) ^ 3)) := by
  rw [baseMeasure_withDensity_product]
  apply congrArg (fun f : E × E → ℝ≥0∞ => (volume : Measure (E × E)).withDensity f)
  funext p
  rw [basePDF_eq]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianBaseDensity
