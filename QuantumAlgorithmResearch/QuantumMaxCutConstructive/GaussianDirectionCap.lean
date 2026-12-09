import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianPairModel
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDiskMass
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Positive first-axis caps of an actual standard Gaussian direction

The proof starts from the actual coordinate product Gaussian law. It splits
off coordinate zero, evaluates the remaining two coordinates by the proved
open-disk mass, and integrates two Gaussian kernels on the positive half-line.
The arbitrary value assigned to `direction 0` is removed only by its proved
Gaussian null event. No sphere-uniform or direction-uniform law is assumed.

It addresses only `0 < t < 1`
and the fixed `unitAxis`; rotations, endpoints, and a full uniform law are
separate consumers, not hypotheses of this result.
-/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDirectionCap

open GaussianPairModel GaussianDiskMass

noncomputable section

local instance nu_probability : IsProbabilityMeasure nu := by
  unfold nu
  infer_instance

def capCoeff (t : ℝ) : ℝ := (1 - t ^ 2) / t ^ 2

def kernel (t z : ℝ) : ℝ := 1 - Real.exp (-(capCoeff t * z ^ 2) / 2)

def axisCap (t : ℝ) : Set E := {v | t < inner ℝ unitAxis (direction v)}

def axisCone (t : ℝ) : Set E :=
  {v | 0 < v 0 ∧ (v 1) ^ 2 + (v 2) ^ 2 < capCoeff t * (v 0) ^ 2}

def splitCone (t : ℝ) : Set (ℝ × (Fin 2 → ℝ)) :=
  {p | 0 < p.1 ∧ (p.2 0) ^ 2 + (p.2 1) ^ 2 < capCoeff t * p.1 ^ 2}

theorem capCoeff_nonneg (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : 0 ≤ capCoeff t := by
  have hp : 0 < (1 - t) * (1 + t) := mul_pos (by linarith) (by linarith)
  have hn : 0 < 1 - t ^ 2 := by nlinarith [hp]
  exact (div_pos hn (pow_pos ht0 2)).le

theorem kernel_mem_Icc (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (z : ℝ) :
    kernel t z ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ capCoeff t * z ^ 2 := mul_nonneg (capCoeff_nonneg t ht0 ht1) (sq_nonneg z)
  have he : Real.exp (-(capCoeff t * z ^ 2) / 2) ≤ 1 := by
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hepos := Real.exp_pos (-(capCoeff t * z ^ 2) / 2)
  constructor
  · dsimp [kernel]
    linarith
  · dsimp [kernel]
    linarith

theorem integrable_kernel (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    Integrable (kernel t) nu := by
  have hc : Continuous (kernel t) := by unfold kernel; fun_prop
  exact ⟨hc.aestronglyMeasurable,
    HasFiniteIntegral.of_mem_Icc 0 1
      (Filter.Eventually.of_forall (kernel_mem_Icc t ht0 ht1))⟩

theorem measurableSet_splitCone (t : ℝ) : MeasurableSet (splitCone t) := by
  change MeasurableSet
    ({p : ℝ × (Fin 2 → ℝ) | 0 < p.1} ∩
      {p : ℝ × (Fin 2 → ℝ) | (p.2 0) ^ 2 + (p.2 1) ^ 2 < capCoeff t * p.1 ^ 2})
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

theorem measurableSet_axisCone (t : ℝ) : MeasurableSet (axisCone t) := by
  change MeasurableSet
    ({v : E | 0 < v 0} ∩
      {v : E | (v 1) ^ 2 + (v 2) ^ 2 < capCoeff t * (v 0) ^ 2})
  exact (measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

theorem inner_unitAxis (v : E) : inner ℝ unitAxis v = v 0 := by
  have he : unitAxis = EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [he]
  exact EuclideanSpace.basisFun_inner (ι := Fin 3) (𝕜 := ℝ) v 0

/-- A purely real, positive-denominator reformulation of a normalized cap. -/
private theorem positive_ratio_cap_iff (t n x q : ℝ)
    (ht : 0 < t) (hn : 0 < n) (hnorm : n ^ 2 = x ^ 2 + q) :
    t < x / n ↔ 0 < x ∧ q < ((1 - t ^ 2) / t ^ 2) * x ^ 2 := by
  have ht2 : 0 < t ^ 2 := pow_pos ht 2
  have hfrac : ((1 - t ^ 2) / t ^ 2) * x ^ 2 = ((1 - t ^ 2) * x ^ 2) / t ^ 2 := by ring
  rw [lt_div_iff₀ hn, hfrac, lt_div_iff₀ ht2]
  have hs := congrArg (fun a : ℝ => t ^ 2 * a) hnorm
  constructor
  · intro hlin
    have hx : 0 < x := lt_trans (mul_pos ht hn) hlin
    refine ⟨hx, ?_⟩
    have hprod : 0 < (x - t * n) * (x + t * n) :=
      mul_pos (sub_pos.mpr hlin) (by positivity)
    nlinarith [hs, hprod]
  · rintro ⟨hx, hq⟩
    by_contra hnot
    have hge : x ≤ t * n := le_of_not_gt hnot
    have hprod : 0 ≤ (t * n - x) * (t * n + x) :=
      mul_nonneg (sub_nonneg.mpr hge) (by positivity)
    nlinarith [hs, hprod]

theorem axisCap_iff_axisCone_of_ne_zero
    (t : ℝ) (ht : 0 < t) (v : E) (hv : v ≠ 0) :
    v ∈ axisCap t ↔ v ∈ axisCone t := by
  have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 + ((v 1) ^ 2 + (v 2) ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring
  have hproj : inner ℝ unitAxis (direction v) = v 0 / ‖v‖ := by
    rw [direction, if_neg hv, inner_smul_right, inner_unitAxis]
    ring
  change t < inner ℝ unitAxis (direction v) ↔
    0 < v 0 ∧ (v 1) ^ 2 + (v 2) ^ 2 < capCoeff t * (v 0) ^ 2
  rw [hproj]
  exact positive_ratio_cap_iff t ‖v‖ (v 0) ((v 1) ^ 2 + (v 2) ^ 2)
    ht (norm_pos_iff.mpr hv) hnorm

/-- Transfer the already proved real-plane disk law to a two-coordinate
`Measure.pi` without assuming a radial distribution. -/
theorem pi_two_disk_mass (A : ℝ) (hA : 0 ≤ A) :
    (Measure.pi fun _ : Fin 2 => nu) {y : Fin 2 → ℝ | (y 0) ^ 2 + (y 1) ^ 2 < A} =
      ENNReal.ofReal (1 - Real.exp (-A / 2)) := by
  have he := measurePreserving_piFinTwo (fun _ : Fin 2 => nu)
  calc
    _ = (nu.prod nu) (openDisk A) :=
      he.measure_preimage (measurableSet_openDisk A).nullMeasurableSet
    _ = ENNReal.ofReal (1 - Real.exp (-A / 2)) :=
      gaussian_plane_open_disk_mass A hA

/-- The three-coordinate cone is evaluated by an actual product-measure
slice and the proved disk law. -/
theorem splitCone_mass_eq_kernel_integral (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (nu.prod (Measure.pi fun _ : Fin 2 => nu)) (splitCone t) =
      ENNReal.ofReal (∫ z in Ioi (0 : ℝ), kernel t z ∂nu) := by
  have hslice (z : ℝ) :
      (Measure.pi fun _ : Fin 2 => nu) (Prod.mk z ⁻¹' splitCone t) =
        (Ioi (0 : ℝ)).indicator (fun z => ENNReal.ofReal (kernel t z)) z := by
    by_cases hz : 0 < z
    · have hset : Prod.mk z ⁻¹' splitCone t =
          {y : Fin 2 → ℝ | (y 0) ^ 2 + (y 1) ^ 2 < capCoeff t * z ^ 2} := by
        ext y
        simp [splitCone, hz]
      rw [hset, pi_two_disk_mass (capCoeff t * z ^ 2)
        (mul_nonneg (capCoeff_nonneg t ht0 ht1) (sq_nonneg z))]
      simp [kernel, hz]
    · have hset : Prod.mk z ⁻¹' splitCone t = ∅ := by
        ext y
        simp [splitCone, hz]
      simp [hset, hz]
  rw [Measure.prod_apply (measurableSet_splitCone t)]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioi]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_kernel t ht0 ht1).restrict
    (Filter.Eventually.of_forall fun z => (kernel_mem_Icc t ht0 ht1 z).1)).symm

/-- Restricting the actual one-dimensional Gaussian integral to the positive
half-line introduces its true pdf, not a conditional-law assumption. -/
private theorem nu_halfline_integral (f : ℝ → ℝ) :
    (∫ z in Ioi (0 : ℝ), f z ∂nu) =
      ∫ z in Ioi (0 : ℝ), gaussianPDFReal 0 1 z * f z := by
  rw [← integral_indicator measurableSet_Ioi]
  unfold nu
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    by_cases hz : 0 < z <;> simp [hz, smul_eq_mul]

private theorem gaussian_weighted_kernel (t z : ℝ) (ht : 0 < t) :
    gaussianPDFReal 0 1 z * kernel t z =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-(1 / 2 : ℝ) * z ^ 2) -
          Real.exp (-(1 / (2 * t ^ 2)) * z ^ 2)) := by
  have hexp : -z ^ 2 / 2 + -(capCoeff t * z ^ 2) / 2 =
      -(1 / (2 * t ^ 2)) * z ^ 2 := by
    unfold capCoeff
    field_simp [ht.ne']
    ring
  have hfirst : -z ^ 2 / 2 = -(1 / 2 : ℝ) * z ^ 2 := by ring
  simp only [gaussianPDFReal, kernel, NNReal.coe_one, mul_one, sub_zero]
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-z ^ 2 / 2) -
          Real.exp (-z ^ 2 / 2) * Real.exp (-(capCoeff t * z ^ 2) / 2)) := by ring
    _ = _ := by rw [← Real.exp_add, hexp, hfirst]

/-- The remaining scalar integral is a difference of two positive-parameter
Gaussian half-line integrals. Both are explicitly integrable. -/
theorem kernel_halfline_integral (t : ℝ) (ht : 0 < t) :
    (∫ z in Ioi (0 : ℝ), kernel t z ∂nu) = (1 - t) / 2 := by
  rw [nu_halfline_integral]
  have hfun : (fun z : ℝ => gaussianPDFReal 0 1 z * kernel t z) =
      (fun z => (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-(1 / 2 : ℝ) * z ^ 2) -
          Real.exp (-(1 / (2 * t ^ 2)) * z ^ 2))) := by
    funext z
    exact gaussian_weighted_kernel t z ht
  rw [hfun, integral_const_mul]
  have hi0 : IntegrableOn (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have hi1 : IntegrableOn (fun z : ℝ => Real.exp (-(1 / (2 * t ^ 2)) * z ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * t ^ 2))).integrableOn
  rw [integral_sub hi0 hi1, integral_gaussian_Ioi, integral_gaussian_Ioi]
  have hs0 : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = Real.sqrt (2 * Real.pi) := by
    congr 1
    ring
  have hs1 : Real.sqrt (Real.pi / (1 / (2 * t ^ 2))) = Real.sqrt (2 * Real.pi) * t := by
    have hin : Real.pi / (1 / (2 * t ^ 2)) = (2 * Real.pi) * t ^ 2 := by
      field_simp [ht.ne']
    rw [hin, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq ht.le]
  rw [hs0, hs1]
  have hc : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne'
  field_simp [hc]

/-- The genuine three-dimensional standard Gaussian first-axis cap, with
the arbitrary zero-vector direction removed by its actual null-event proof. -/
theorem gamma_axis_direction_cap (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    gamma {v : E | t < inner ℝ unitAxis (direction v)} =
      ENNReal.ofReal ((1 - t) / 2) := by
  have hae : axisCap t =ᵐ[gamma] axisCone t := by
    filter_upwards [gamma_ae_ne_zero] with v hv
    exact propext (axisCap_iff_axisCone_of_ne_zero t ht0 v hv)
  let e : (Fin 3 → ℝ) ≃ᵐ (ℝ × (Fin 2 → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => nu) (0 : Fin 3)
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → E) ⁻¹' axisCone t = e ⁻¹' splitCone t := by
    ext v
    rfl
  change gamma (axisCap t) = _
  calc
    gamma (axisCap t) = gamma (axisCone t) := measure_congr hae
    _ = (Measure.pi fun _ : Fin 3 => nu)
        ((WithLp.toLp 2 : (Fin 3 → ℝ) → E) ⁻¹' axisCone t) := by
      unfold gamma
      rw [← map_pi_eq_stdGaussian (ι := Fin 3)]
      exact Measure.map_apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ))
        (measurableSet_axisCone t)
    _ = (nu.prod (Measure.pi fun _ : Fin 2 => nu)) (splitCone t) := by
      rw [hpre]
      exact he.measure_preimage (measurableSet_splitCone t).nullMeasurableSet
    _ = ENNReal.ofReal (∫ z in Ioi (0 : ℝ), kernel t z ∂nu) :=
      splitCone_mass_eq_kernel_integral t ht0 ht1
    _ = ENNReal.ofReal ((1 - t) / 2) := by rw [kernel_halfline_integral t ht0]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDirectionCap
