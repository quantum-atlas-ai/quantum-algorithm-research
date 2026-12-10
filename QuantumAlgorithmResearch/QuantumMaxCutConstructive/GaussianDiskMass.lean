import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Open-disk mass of two independent actual standard Gaussians

The measure is the product of `gaussianReal 0 1`, not a postulated radial
distribution. The proof uses the product density, the two-dimensional polar
change of variables, and the antiderivative of `r * exp (-r^2 / 2)`.

No exponential, chi-square, sphere-uniform, or direction-uniform law is assumed.
The measure identity and radial integral are proved independently.
No spherical-direction or correlated-pair law is inferred from this theorem.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDiskMass

noncomputable section

def nu : Measure ℝ := gaussianReal 0 1

def openDisk (A : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < A}

def planePDF (p : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2

theorem measurableSet_openDisk (A : ℝ) : MeasurableSet (openDisk A) := by
  change MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < A}
  exact (isOpen_lt
    (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2))
    continuous_const).measurableSet

theorem planePDF_nonneg (p : ℝ × ℝ) : 0 ≤ planePDF p :=
  mul_nonneg (gaussianPDFReal_nonneg 0 1 p.1) (gaussianPDFReal_nonneg 0 1 p.2)

/-- Global integrability is supplied by the actual normalized Gaussian
densities, not inferred from the formal value of a Bochner integral. -/
theorem integrable_planePDF : Integrable planePDF (volume : Measure (ℝ × ℝ)) :=
  (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)

theorem planePDF_eq (p : ℝ × ℝ) :
    planePDF p = (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
  simp only [planePDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  calc
    _ = ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 *
        (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) := by ring
    _ = (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
      rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi), ← Real.exp_add]
      congr 1
      congr 1
      ring

/-- The real product-Gaussian law is its nonnegative plane density. -/
theorem planeGaussian_withDensity :
    nu.prod nu = (volume : Measure (ℝ × ℝ)).withDensity
      (fun p => ENNReal.ofReal (planePDF p)) := by
  unfold nu
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
  rw [prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1)]
  apply congrArg (fun f : ℝ × ℝ → ℝ≥0∞ => (volume : Measure (ℝ × ℝ)).withDensity f)
  funext p
  change ENNReal.ofReal (gaussianPDFReal 0 1 p.1) *
      ENNReal.ofReal (gaussianPDFReal 0 1 p.2) =
    ENNReal.ofReal (gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2)
  exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 p.1)).symm

private theorem radial_antiderivative (r : ℝ) :
    HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2))
      (r * Real.exp (-r ^ 2 / 2)) r := by
  have hd := (((hasDerivAt_id r).pow 2).neg.div_const 2).exp.neg
  convert hd using 1
  · rfl
  · simp only [id_eq, Pi.neg_apply, Pi.pow_apply]
    ring

/-- The radial integral includes `A = 0` and has no probabilistic premise. -/
theorem radial_open_integral (A : ℝ) (hA : 0 ≤ A) :
    (∫ r in Ioo (0 : ℝ) (Real.sqrt A), r * Real.exp (-r ^ 2 / 2)) =
      1 - Real.exp (-A / 2) := by
  have hcont : Continuous (fun r : ℝ => r * Real.exp (-r ^ 2 / 2)) := by fun_prop
  calc
    _ = ∫ r in (0 : ℝ)..Real.sqrt A, r * Real.exp (-r ^ 2 / 2) := by
      rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg A), integral_Ioc_eq_integral_Ioo]
    _ = 1 - Real.exp (-A / 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => radial_antiderivative r) (hcont.intervalIntegrable 0 (Real.sqrt A))]
      simp [Real.sq_sqrt hA, sub_eq_add_neg, add_comm]

private theorem polar_squared_radius (p : ℝ × ℝ) :
    (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
  change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2
  calc
    _ = p.1 ^ 2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) := by ring
    _ = p.1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Evaluate the genuine product density on the open disk via the polar
Jacobian. This is a set integral with respect to two-dimensional Lebesgue measure. -/
theorem planePDF_openDisk_integral (A : ℝ) (hA : 0 ≤ A) :
    (∫ p in openDisk A, planePDF p) = 1 - Real.exp (-A / 2) := by
  let f : ℝ × ℝ → ℝ := (openDisk A).indicator planePDF
  let g : ℝ → ℝ := (Ioo (0 : ℝ) (Real.sqrt A)).indicator
    (fun r => r * Real.exp (-r ^ 2 / 2) / (2 * Real.pi))
  have hrad : (∫ r in Ioi (0 : ℝ), g r) =
      (1 - Real.exp (-A / 2)) / (2 * Real.pi) := by
    change (∫ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) (Real.sqrt A)).indicator
      (fun r => r * Real.exp (-r ^ 2 / 2) / (2 * Real.pi)) r) = _
    rw [setIntegral_indicator measurableSet_Ioo]
    have hset : Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) (Real.sqrt A) =
        Ioo (0 : ℝ) (Real.sqrt A) :=
      inter_eq_right.mpr (fun _ h => h.1)
    rw [hset, integral_div, radial_open_integral A hA]
  have hangle : (∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    simp only [smul_eq_mul, mul_one, sub_neg_eq_add, two_mul]
  calc
    (∫ p in openDisk A, planePDF p) = ∫ p, f p :=
      (integral_indicator (measurableSet_openDisk A)).symm
    _ = ∫ p in polarCoord.target, p.1 • f (polarCoord.symm p) :=
      (integral_comp_polarCoord_symm f).symm
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, g p.1 * (1 : ℝ) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hr : 0 < p.1 := hp.1
      have hmem : polarCoord.symm p ∈ openDisk A ↔ p.1 ^ 2 < A := by
        change (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 < A ↔ _
        rw [polar_squared_radius]
      have hradmem : p.1 ∈ Ioo (0 : ℝ) (Real.sqrt A) ↔ p.1 ^ 2 < A := by
        simp only [mem_Ioo, hr, true_and]
        exact Real.lt_sqrt hr.le
      change p.1 * (openDisk A).indicator planePDF (polarCoord.symm p) =
        (Ioo (0 : ℝ) (Real.sqrt A)).indicator
          (fun r => r * Real.exp (-r ^ 2 / 2) / (2 * Real.pi)) p.1 * 1
      by_cases hsq : p.1 ^ 2 < A
      · rw [indicator_of_mem (hmem.mpr hsq), indicator_of_mem (hradmem.mpr hsq),
          planePDF_eq, polar_squared_radius]
        ring
      · rw [indicator_of_notMem (fun h => hsq (hmem.mp h)),
          indicator_of_notMem (fun h => hsq (hradmem.mp h))]
        simp
    _ = (∫ r in Ioi (0 : ℝ), g r) *
        (∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) :=
      setIntegral_prod_mul g (fun _ : ℝ => (1 : ℝ)) (Ioi 0) (Ioo (-Real.pi) Real.pi)
    _ = 1 - Real.exp (-A / 2) := by
      rw [hrad, hangle]
      exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) Real.pi_pos.ne')

/-- The actual law of two independent standard normal coordinates has the
claimed open-disk probability. No radial distribution law is assumed. -/
theorem gaussian_plane_open_disk_mass (A : ℝ) (hA : 0 ≤ A) :
    (nu.prod nu) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < A} =
      ENNReal.ofReal (1 - Real.exp (-A / 2)) := by
  change (nu.prod nu) (openDisk A) = _
  rw [planeGaussian_withDensity, withDensity_apply _ (measurableSet_openDisk A)]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_planePDF.restrict
    (Filter.Eventually.of_forall planePDF_nonneg)]
  rw [planePDF_openDisk_integral A hA]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianDiskMass
