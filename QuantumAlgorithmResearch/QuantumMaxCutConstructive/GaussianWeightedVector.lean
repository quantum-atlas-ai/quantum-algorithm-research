import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianWeightedPair
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
/-!
# Draft: genuine three-dimensional weighted Gaussian moments

Coordinate independence is obtained by
actual measure-preserving equivalences, rather than assumed in the statements.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianWeightedVector

open GaussianTilt GaussianPairModel

noncomputable section

abbrev CoordinateSpace := Fin 3 → ℝ × ℝ

def coordinateLaw : Measure CoordinateSpace := Measure.pi (fun _ : Fin 3 => nu.prod nu)

instance coordinateLaw_isProbabilityMeasure : IsProbabilityMeasure coordinateLaw := by
  unfold coordinateLaw
  infer_instance

def coordinateEquiv : CoordinateSpace ≃ᵐ (E × E) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 3)).trans
    ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).prodCongr
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

@[simp]
theorem coordinateEquiv_fst (p : CoordinateSpace) (i : Fin 3) :
    (coordinateEquiv p).1 i = (p i).1 := rfl

@[simp]
theorem coordinateEquiv_snd (p : CoordinateSpace) (i : Fin 3) :
    (coordinateEquiv p).2 i = (p i).2 := rfl

private theorem measurePreserving_toLp :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (Measure.pi (fun _ : Fin 3 => nu)) gamma := by
  refine ⟨(MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable, ?_⟩
  change (Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)).map (WithLp.toLp 2) =
    stdGaussian (EuclideanSpace ℝ (Fin 3))
  exact map_pi_eq_stdGaussian

/-- The actual pair of vector Gaussians is the image of the independent
coordinate-pair product measure. -/
theorem measurePreserving_coordinateEquiv :
    MeasurePreserving coordinateEquiv coordinateLaw baseMeasure := by
  have hp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 3)
    (fun _ => nu) (fun _ => nu)
  exact (measurePreserving_toLp.prod measurePreserving_toLp).comp hp

def baseKernel (s a b : ℝ) (p : E × E) : ℝ :=
  Real.exp (-a ^ 2 * ‖p.1‖ ^ 2 - b ^ 2 * ‖correlatedSecond s p‖ ^ 2)

def baseCrossKernel (s a b : ℝ) (p : E × E) : ℝ :=
  inner ℝ p.1 (correlatedSecond s p) * baseKernel s a b p

theorem correlatedSecond_coordinate (s : ℝ) (p : CoordinateSpace) (i : Fin 3) :
    correlatedSecond s (coordinateEquiv p) i =
      s * (p i).1 + Real.sqrt (1 - s ^ 2) * (p i).2 := rfl

theorem norm_fst_coordinates (p : CoordinateSpace) :
    ‖(coordinateEquiv p).1‖ ^ 2 = ∑ i : Fin 3, (p i).1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem norm_second_coordinates (s : ℝ) (p : CoordinateSpace) :
    ‖correlatedSecond s (coordinateEquiv p)‖ ^ 2 =
      ∑ i : Fin 3, (s * (p i).1 + Real.sqrt (1 - s ^ 2) * (p i).2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem inner_coordinates (s : ℝ) (p : CoordinateSpace) :
    inner ℝ (coordinateEquiv p).1 (correlatedSecond s (coordinateEquiv p)) =
      ∑ i : Fin 3, (p i).1 *
        (s * (p i).1 + Real.sqrt (1 - s ^ 2) * (p i).2) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply]
  rfl

theorem baseKernel_coordinates (s a b : ℝ) (p : CoordinateSpace) :
    baseKernel s a b (coordinateEquiv p) =
      ∏ i : Fin 3,
        GaussianWeightedPair.kernel s (Real.sqrt (1 - s ^ 2)) a b (p i) := by
  unfold baseKernel
  rw [norm_fst_coordinates, norm_second_coordinates]
  unfold GaussianWeightedPair.kernel
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_sub_distrib]

def coordinateFactor (s sigma a b : ℝ) (i j : Fin 3) (q : ℝ × ℝ) : ℝ :=
  if j = i then GaussianWeightedPair.crossKernel s sigma a b q
  else GaussianWeightedPair.kernel s sigma a b q

theorem baseCrossKernel_coordinates (s a b : ℝ) (p : CoordinateSpace) :
    baseCrossKernel s a b (coordinateEquiv p) =
      ∑ i : Fin 3, ∏ j : Fin 3,
        coordinateFactor s (Real.sqrt (1 - s ^ 2)) a b i j (p j) := by
  unfold baseCrossKernel
  rw [inner_coordinates, baseKernel_coordinates]
  simp [Fin.sum_univ_succ, Fin.prod_univ_succ, coordinateFactor,
    GaussianWeightedPair.crossKernel]
  ring

theorem integrable_coordinate_product (s sigma a b : ℝ) :
    Integrable (fun p : CoordinateSpace =>
      ∏ i : Fin 3, GaussianWeightedPair.kernel s sigma a b (p i)) coordinateLaw := by
  exact Integrable.fintype_prod (fun _ => GaussianWeightedPair.integrable_kernel s sigma a b)

theorem integrable_coordinate_cross_product (s sigma a b : ℝ) (i : Fin 3) :
    Integrable (fun p : CoordinateSpace =>
      ∏ j : Fin 3, coordinateFactor s sigma a b i j (p j)) coordinateLaw := by
  apply Integrable.fintype_prod
  intro j
  change Integrable (fun q : ℝ × ℝ =>
    if j = i then GaussianWeightedPair.crossKernel s sigma a b q
    else GaussianWeightedPair.kernel s sigma a b q) (nu.prod nu)
  by_cases hji : j = i
  · simp only [if_pos hji]
    exact GaussianWeightedPair.integrable_crossKernel s sigma a b
  · simp only [if_neg hji]
    exact GaussianWeightedPair.integrable_kernel s sigma a b

/-- Joint integrability on the actual vector-Gaussian product measure. -/
theorem integrable_baseKernel (s a b : ℝ) : Integrable (baseKernel s a b) baseMeasure := by
  apply (measurePreserving_coordinateEquiv.integrable_comp_emb
    coordinateEquiv.measurableEmbedding).mp
  change Integrable (fun p => baseKernel s a b (coordinateEquiv p)) coordinateLaw
  simpa only [baseKernel_coordinates] using
    integrable_coordinate_product s (Real.sqrt (1 - s ^ 2)) a b

/-- Cross-kernel integrability follows from three genuine independent products
of integrable one-dimensional pair kernels. -/
theorem integrable_baseCrossKernel (s a b : ℝ) :
    Integrable (baseCrossKernel s a b) baseMeasure := by
  apply (measurePreserving_coordinateEquiv.integrable_comp_emb
    coordinateEquiv.measurableEmbedding).mp
  change Integrable (fun p => baseCrossKernel s a b (coordinateEquiv p)) coordinateLaw
  have hsum := integrable_finsetSum (Finset.univ : Finset (Fin 3))
    (fun i _ => integrable_coordinate_cross_product s (Real.sqrt (1 - s ^ 2)) a b i)
  simpa only [baseCrossKernel_coordinates] using hsum

private theorem inverse_sqrt_square (D : ℝ) (hD : 0 < D) :
    (Real.sqrt D)⁻¹ ^ 2 = D⁻¹ := by
  have hroot : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsquare := Real.sq_sqrt hD.le
  field_simp [ne_of_gt hD, ne_of_gt hroot]
  nlinarith only [hsquare]

theorem integral_coordinate_product (s sigma a b : ℝ) :
    (∫ p : CoordinateSpace, ∏ i : Fin 3,
      GaussianWeightedPair.kernel s sigma a b (p i) ∂coordinateLaw) =
      1 / (GaussianWeightedPair.pairDet s sigma a b *
        Real.sqrt (GaussianWeightedPair.pairDet s sigma a b)) := by
  unfold coordinateLaw
  rw [integral_fintype_prod_eq_prod]
  simp_rw [GaussianWeightedPair.integral_kernel]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsquare := inverse_sqrt_square (GaussianWeightedPair.pairDet s sigma a b)
    (GaussianWeightedPair.pairDet_pos s sigma a b)
  calc
    (Real.sqrt (GaussianWeightedPair.pairDet s sigma a b))⁻¹ ^ 3 =
        (Real.sqrt (GaussianWeightedPair.pairDet s sigma a b))⁻¹ ^ 2 *
          (Real.sqrt (GaussianWeightedPair.pairDet s sigma a b))⁻¹ := by ring
    _ = _ := by
      rw [hsquare]
      simp only [one_div, mul_inv_rev]
      ring

theorem integral_coordinate_cross_product (s sigma a b : ℝ) (i : Fin 3) :
    (∫ p : CoordinateSpace, ∏ j : Fin 3,
      coordinateFactor s sigma a b i j (p j) ∂coordinateLaw) =
      (s / (GaussianWeightedPair.pairDet s sigma a b *
        Real.sqrt (GaussianWeightedPair.pairDet s sigma a b))) *
          (Real.sqrt (GaussianWeightedPair.pairDet s sigma a b))⁻¹ ^ 2 := by
  unfold coordinateLaw
  rw [integral_fintype_prod_eq_prod]
  fin_cases i <;>
    simp [Fin.prod_univ_succ, coordinateFactor, GaussianWeightedPair.integral_kernel,
      GaussianWeightedPair.integral_crossKernel] <;> ring

theorem integral_coordinate_cross_sum (s sigma a b : ℝ) :
    (∫ p : CoordinateSpace, ∑ i : Fin 3, ∏ j : Fin 3,
      coordinateFactor s sigma a b i j (p j) ∂coordinateLaw) =
      3 * s / (GaussianWeightedPair.pairDet s sigma a b ^ 2 *
        Real.sqrt (GaussianWeightedPair.pairDet s sigma a b)) := by
  rw [integral_finsetSum (Finset.univ : Finset (Fin 3))
    (fun i _ => integrable_coordinate_cross_product s sigma a b i)]
  simp_rw [integral_coordinate_cross_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsquare := inverse_sqrt_square (GaussianWeightedPair.pairDet s sigma a b)
    (GaussianWeightedPair.pairDet_pos s sigma a b)
  rw [hsquare]
  have hD := GaussianWeightedPair.pairDet_pos s sigma a b
  have hroot := Real.sqrt_pos.mpr hD
  field_simp [ne_of_gt hD, ne_of_gt hroot]
  ring

/-- Three-dimensional zeroth moment under the genuine `baseMeasure`.
Here `standardDet s a b = 1+2a²+2b²+4(1-s²)a²b²`. -/
theorem integral_baseKernel (s a b : ℝ) (hs : |s| < 1) :
    (∫ p, baseKernel s a b p ∂baseMeasure) =
      1 / (GaussianWeightedPair.standardDet s a b *
        Real.sqrt (GaussianWeightedPair.standardDet s a b)) := by
  rw [← measurePreserving_coordinateEquiv.integral_comp' (baseKernel s a b)]
  simp_rw [baseKernel_coordinates]
  rw [integral_coordinate_product,
    GaussianWeightedPair.pairDet_eq_standardDet s a b hs]

/-- Three-dimensional cross moment under the genuine `baseMeasure`.
No assumption of coordinate independence occurs in the theorem's inputs. -/
theorem integral_baseCrossKernel (s a b : ℝ) (hs : |s| < 1) :
    (∫ p, baseCrossKernel s a b p ∂baseMeasure) =
      3 * s / (GaussianWeightedPair.standardDet s a b ^ 2 *
        Real.sqrt (GaussianWeightedPair.standardDet s a b)) := by
  rw [← measurePreserving_coordinateEquiv.integral_comp' (baseCrossKernel s a b)]
  simp_rw [baseCrossKernel_coordinates]
  rw [integral_coordinate_cross_sum,
    GaussianWeightedPair.pairDet_eq_standardDet s a b hs]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianWeightedVector
