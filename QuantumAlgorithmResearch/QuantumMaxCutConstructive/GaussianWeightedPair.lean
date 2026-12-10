import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTilt
import Mathlib.MeasureTheory.Integral.Prod
/-!
# Draft: actual weighted Gaussian-pair integrals

Joint integrability is proved
before Fubini. All expectations use the actual product of standard Gaussian
measures, and the formulas reuse the proved one-dimensional tilt moments.
-/

open MeasureTheory ProbabilityTheory

set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianWeightedPair

open GaussianTilt

noncomputable section

def kernel (s sigma a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-a ^ 2 * p.1 ^ 2 - b ^ 2 * (s * p.1 + sigma * p.2) ^ 2)

def crossKernel (s sigma a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * (s * p.1 + sigma * p.2) * kernel s sigma a b p

def pairDet (s sigma a b : ℝ) : ℝ :=
  (1 + 2 * a ^ 2) * conditionalPrecision b sigma + 2 * b ^ 2 * s ^ 2

def outerPrecision (s sigma a b : ℝ) : ℝ :=
  1 + 2 * a ^ 2 + 2 * b ^ 2 * s ^ 2 / conditionalPrecision b sigma

theorem outerPrecision_pos (s sigma a b : ℝ) : 0 < outerPrecision s sigma a b := by
  have hC := conditionalPrecision_pos b sigma
  unfold outerPrecision
  positivity

theorem pairDet_pos (s sigma a b : ℝ) : 0 < pairDet s sigma a b := by
  have hC := conditionalPrecision_pos b sigma
  unfold pairDet
  positivity

theorem precision_product (s sigma a b : ℝ) :
    conditionalPrecision b sigma * outerPrecision s sigma a b = pairDet s sigma a b := by
  unfold outerPrecision pairDet
  field_simp [ne_of_gt (conditionalPrecision_pos b sigma)]

theorem outer_weight_eq (s sigma a b x : ℝ) :
    Real.exp (-a ^ 2 * x ^ 2) * conditionalFactor b s sigma x =
      tilt (outerPrecision s sigma a b) 0 x := by
  unfold conditionalFactor tilt
  rw [← Real.exp_add]
  congr 1
  unfold outerPrecision
  ring

theorem sqrt_precision_product (s sigma a b : ℝ) :
    (Real.sqrt (conditionalPrecision b sigma))⁻¹ *
        (Real.sqrt (outerPrecision s sigma a b))⁻¹ =
      (Real.sqrt (pairDet s sigma a b))⁻¹ := by
  calc
    (Real.sqrt (conditionalPrecision b sigma))⁻¹ *
        (Real.sqrt (outerPrecision s sigma a b))⁻¹ =
        (Real.sqrt (conditionalPrecision b sigma) *
          Real.sqrt (outerPrecision s sigma a b))⁻¹ := by
      rw [mul_inv_rev]
      ring
    _ = _ := by
      rw [← Real.sqrt_mul (conditionalPrecision_pos b sigma).le, precision_product]

theorem norm_kernel_le_one (s sigma a b : ℝ) (p : ℝ × ℝ) :
    ‖kernel s sigma a b p‖ ≤ 1 := by
  unfold kernel
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  have h1 : 0 ≤ a ^ 2 * p.1 ^ 2 := by positivity
  have h2 : 0 ≤ b ^ 2 * (s * p.1 + sigma * p.2) ^ 2 := by positivity
  linarith only [h1, h2]

/-- This is joint integrability on the genuine product measure. -/
theorem integrable_kernel (s sigma a b : ℝ) :
    Integrable (kernel s sigma a b) (nu.prod nu) := by
  apply (integrable_const (1 : ℝ)).mono'
  · unfold kernel
    fun_prop
  · exact Filter.Eventually.of_forall (norm_kernel_le_one s sigma a b)

private theorem integrable_nu_id : Integrable (fun x : ℝ => x) nu := by
  unfold nu
  exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1)

private theorem integrable_nu_square : Integrable (fun x : ℝ => x ^ 2) nu := by
  unfold nu
  simpa only [id_eq] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

private theorem integrable_raw_cross (s sigma : ℝ) :
    Integrable (fun p : ℝ × ℝ => p.1 * (s * p.1 + sigma * p.2)) (nu.prod nu) := by
  have hsq := integrable_nu_square.comp_fst nu
  have hprod := integrable_nu_id.mul_prod integrable_nu_id
  have h := (hsq.const_mul s).add (hprod.const_mul sigma)
  apply h.congr
  exact Filter.Eventually.of_forall fun p => by
    dsimp only [Pi.add_apply]
    ring

/-- The raw cross term has a finite Gaussian second-moment bound; multiplying
by the kernel of norm at most one preserves its joint integrability. -/
theorem integrable_crossKernel (s sigma a b : ℝ) :
    Integrable (crossKernel s sigma a b) (nu.prod nu) := by
  apply (integrable_raw_cross s sigma).norm.mono'
  · unfold crossKernel kernel
    fun_prop
  · exact Filter.Eventually.of_forall fun p => by
      unfold crossKernel
      rw [norm_mul]
      calc
        ‖p.1 * (s * p.1 + sigma * p.2)‖ * ‖kernel s sigma a b p‖ ≤
            ‖p.1 * (s * p.1 + sigma * p.2)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_kernel_le_one s sigma a b p) (norm_nonneg _)
        _ = _ := mul_one _

theorem integral_kernel_inner (s sigma a b x : ℝ) :
    (∫ z, kernel s sigma a b (x, z) ∂nu) =
      (Real.sqrt (conditionalPrecision b sigma))⁻¹ *
        tilt (outerPrecision s sigma a b) 0 x := by
  have hfun : (fun z => kernel s sigma a b (x, z)) =
      (fun z => Real.exp (-a ^ 2 * x ^ 2) *
        Real.exp (-b ^ 2 * (s * x + sigma * z) ^ 2)) := by
    funext z
    unfold kernel
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, integral_const_mul, integral_conditional_weight]
  calc
    Real.exp (-a ^ 2 * x ^ 2) *
        ((Real.sqrt (conditionalPrecision b sigma))⁻¹ * conditionalFactor b s sigma x) =
        (Real.sqrt (conditionalPrecision b sigma))⁻¹ *
          (Real.exp (-a ^ 2 * x ^ 2) * conditionalFactor b s sigma x) := by ring
    _ = _ := by rw [outer_weight_eq]

/-- Zeroth tilted moment for an arbitrary real linear second coordinate. -/
theorem integral_kernel (s sigma a b : ℝ) :
    (∫ p, kernel s sigma a b p ∂nu.prod nu) = (Real.sqrt (pairDet s sigma a b))⁻¹ := by
  rw [integral_prod _ (integrable_kernel s sigma a b)]
  simp_rw [integral_kernel_inner]
  rw [integral_const_mul,
    integral_tilt (outerPrecision s sigma a b) (outerPrecision_pos s sigma a b)]
  exact sqrt_precision_product s sigma a b

theorem integral_crossKernel_inner (s sigma a b x : ℝ) :
    (∫ z, crossKernel s sigma a b (x, z) ∂nu) =
      ((s / conditionalPrecision b sigma) * (Real.sqrt (conditionalPrecision b sigma))⁻¹) *
        (tilt (outerPrecision s sigma a b) 0 x * x ^ 2) := by
  have hfun : (fun z => crossKernel s sigma a b (x, z)) =
      (fun z => (x * Real.exp (-a ^ 2 * x ^ 2)) *
        ((s * x + sigma * z) * Real.exp (-b ^ 2 * (s * x + sigma * z) ^ 2))) := by
    funext z
    unfold crossKernel kernel
    dsimp only
    rw [show -a ^ 2 * x ^ 2 - b ^ 2 * (s * x + sigma * z) ^ 2 =
        -a ^ 2 * x ^ 2 + (-b ^ 2 * (s * x + sigma * z) ^ 2) by ring]
    rw [Real.exp_add]
    ring
  rw [hfun, integral_const_mul, integral_conditional_weight_mul_affine]
  calc
    (x * Real.exp (-a ^ 2 * x ^ 2)) *
        ((s * x / conditionalPrecision b sigma) *
          (Real.sqrt (conditionalPrecision b sigma))⁻¹ * conditionalFactor b s sigma x) =
        ((s / conditionalPrecision b sigma) *
          (Real.sqrt (conditionalPrecision b sigma))⁻¹) *
          ((Real.exp (-a ^ 2 * x ^ 2) * conditionalFactor b s sigma x) * x ^ 2) := by ring
    _ = _ := by rw [outer_weight_eq]

/-- Cross tilted moment, using the genuine Gaussian second moment after the
conditional first moment has been integrated. -/
theorem integral_crossKernel (s sigma a b : ℝ) :
    (∫ p, crossKernel s sigma a b p ∂nu.prod nu) =
      s / (pairDet s sigma a b * Real.sqrt (pairDet s sigma a b)) := by
  rw [integral_prod _ (integrable_crossKernel s sigma a b)]
  simp_rw [integral_crossKernel_inner]
  rw [integral_const_mul,
    integral_tilt_mul_square (outerPrecision s sigma a b) (outerPrecision_pos s sigma a b)]
  have hzero : (0 : ℝ) ^ 2 + (outerPrecision s sigma a b)⁻¹ =
      (outerPrecision s sigma a b)⁻¹ := by norm_num
  rw [hzero]
  calc
    ((s / conditionalPrecision b sigma) * (Real.sqrt (conditionalPrecision b sigma))⁻¹) *
        ((Real.sqrt (outerPrecision s sigma a b))⁻¹ * (outerPrecision s sigma a b)⁻¹) =
        (s / (conditionalPrecision b sigma * outerPrecision s sigma a b)) *
          ((Real.sqrt (conditionalPrecision b sigma))⁻¹ *
            (Real.sqrt (outerPrecision s sigma a b))⁻¹) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (s / pairDet s sigma a b) * (Real.sqrt (pairDet s sigma a b))⁻¹ := by
      rw [precision_product, sqrt_precision_product]
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

def standardDet (s a b : ℝ) : ℝ :=
  1 + 2 * a ^ 2 + 2 * b ^ 2 + 4 * (1 - s ^ 2) * a ^ 2 * b ^ 2

theorem one_sub_sq_pos (s : ℝ) (hs : |s| < 1) : 0 < 1 - s ^ 2 := by
  have hlo : -1 < s := (abs_lt.mp hs).1
  have hhi : s < 1 := (abs_lt.mp hs).2
  have hprod : 0 < (1 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
  nlinarith only [hprod]

theorem pairDet_eq_standardDet (s a b : ℝ) (hs : |s| < 1) :
    pairDet s (Real.sqrt (1 - s ^ 2)) a b = standardDet s a b := by
  unfold pairDet conditionalPrecision standardDet
  rw [Real.sq_sqrt (one_sub_sq_pos s hs).le]
  ring

/-- Integrability of the actual correlated-pair zeroth kernel. -/
theorem integrable_standard_kernel (s a b : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      Real.exp (-a ^ 2 * p.1 ^ 2 -
        b ^ 2 * (s * p.1 + Real.sqrt (1 - s ^ 2) * p.2) ^ 2)) (nu.prod nu) :=
  integrable_kernel s (Real.sqrt (1 - s ^ 2)) a b

/-- Integrability of the actual correlated-pair weighted cross kernel. -/
theorem integrable_standard_crossKernel (s a b : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      p.1 * (s * p.1 + Real.sqrt (1 - s ^ 2) * p.2) *
        Real.exp (-a ^ 2 * p.1 ^ 2 -
          b ^ 2 * (s * p.1 + Real.sqrt (1 - s ^ 2) * p.2) ^ 2)) (nu.prod nu) :=
  integrable_crossKernel s (Real.sqrt (1 - s ^ 2)) a b

/-- R08 (9), zeroth moment, on the actual independent standard Gaussian pair. -/
theorem integral_standard_kernel (s a b : ℝ) (hs : |s| < 1) :
    (∫ p : ℝ × ℝ,
      Real.exp (-a ^ 2 * p.1 ^ 2 -
        b ^ 2 * (s * p.1 + Real.sqrt (1 - s ^ 2) * p.2) ^ 2) ∂nu.prod nu) =
      1 / Real.sqrt (1 + 2 * a ^ 2 + 2 * b ^ 2 +
        4 * (1 - s ^ 2) * a ^ 2 * b ^ 2) := by
  change (∫ p, kernel s (Real.sqrt (1 - s ^ 2)) a b p ∂nu.prod nu) = _
  rw [integral_kernel, pairDet_eq_standardDet s a b hs]
  simp only [standardDet, one_div]

/-- R08 (9), cross moment, on the actual independent standard Gaussian pair. -/
theorem integral_standard_crossKernel (s a b : ℝ) (hs : |s| < 1) :
    (∫ p : ℝ × ℝ,
      p.1 * (s * p.1 + Real.sqrt (1 - s ^ 2) * p.2) *
        Real.exp (-a ^ 2 * p.1 ^ 2 -
          b ^ 2 * (s * p.1 + Real.sqrt (1 - s ^ 2) * p.2) ^ 2) ∂nu.prod nu) =
      s / ((1 + 2 * a ^ 2 + 2 * b ^ 2 + 4 * (1 - s ^ 2) * a ^ 2 * b ^ 2) *
        Real.sqrt (1 + 2 * a ^ 2 + 2 * b ^ 2 +
          4 * (1 - s ^ 2) * a ^ 2 * b ^ 2)) := by
  change (∫ p, crossKernel s (Real.sqrt (1 - s ^ 2)) a b p ∂nu.prod nu) = _
  rw [integral_crossKernel, pairDet_eq_standardDet s a b hs]
  rfl

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianWeightedPair
