import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Genuine one-dimensional Gaussian tilting

The statements concern actual
Gaussian measures, not a postulated moment formula. The precision parameter
may be any positive real: no bound of the tilt by one is assumed.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTilt

noncomputable section

def nu : Measure ℝ := gaussianReal 0 1

instance nu_isProbabilityMeasure : IsProbabilityMeasure nu := by
  unfold nu
  infer_instance

def inverseVariance (C : ℝ) (hC : 0 < C) : ℝ≥0 :=
  ⟨C⁻¹, (inv_pos.mpr hC).le⟩

@[simp]
theorem coe_inverseVariance (C : ℝ) (hC : 0 < C) :
    (inverseVariance C hC : ℝ) = C⁻¹ := rfl

theorem inverseVariance_ne_zero (C : ℝ) (hC : 0 < C) :
    inverseVariance C hC ≠ 0 := by
  intro hz
  have hz' : (inverseVariance C hC : ℝ) = 0 := by rw [hz]; rfl
  exact (ne_of_gt (inv_pos.mpr hC)) hz'

def tilt (C m z : ℝ) : ℝ :=
  Real.exp (-(C - 1) * z ^ 2 / 2 + C * m * z - C * m ^ 2 / 2)

@[fun_prop]
theorem measurable_tilt (C m : ℝ) : Measurable (tilt C m) := by
  unfold tilt
  fun_prop

/-- Pointwise equality of the actual weighted standard density and a scaled
Gaussian density; valid for every positive precision. -/
theorem density_mul_tilt (C : ℝ) (hC : 0 < C) (m z : ℝ) :
    gaussianPDFReal 0 1 z * tilt C m z =
      (Real.sqrt C)⁻¹ * gaussianPDFReal m (inverseVariance C hC) z := by
  have hCne : C ≠ 0 := ne_of_gt hC
  have hsqrt : Real.sqrt C ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC)
  have hnormalization :
      (Real.sqrt C)⁻¹ * (Real.sqrt (2 * Real.pi * C⁻¹))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_inv,
      mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
  have hexponent :
      -z ^ 2 / 2 + (-(C - 1) * z ^ 2 / 2 + C * m * z - C * m ^ 2 / 2) =
        -(z - m) ^ 2 / (2 * C⁻¹) := by
    field_simp [hCne]
    ring
  unfold gaussianPDFReal tilt
  simp only [coe_inverseVariance, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add, hexponent, ← mul_assoc, hnormalization]

/-- Integrability is transported through a genuine nonzero Gaussian density. -/
theorem integrable_gaussianReal_iff_pdf_mul (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (f : ℝ → ℝ) :
    Integrable f (gaussianReal m v) ↔
      Integrable (fun z => gaussianPDFReal m v z * f z) volume := by
  rw [gaussianReal_of_var_ne_zero m hv]
  simpa only [toReal_gaussianPDF, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul'
      (μ := volume) (g := f) (measurable_gaussianPDF m v)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top))

/-- The integral transport identity is proved from the density identity. -/
theorem integral_tilt_mul (C : ℝ) (hC : 0 < C) (m : ℝ) (f : ℝ → ℝ) :
    (∫ z, tilt C m z * f z ∂nu) =
      (Real.sqrt C)⁻¹ * ∫ z, f z ∂gaussianReal m (inverseVariance C hC) := by
  unfold nu
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  have heq :
      (fun z => gaussianPDFReal 0 1 z * (tilt C m z * f z)) =
        (fun z => (Real.sqrt C)⁻¹ *
          (gaussianPDFReal m (inverseVariance C hC) z * f z)) := by
    funext z
    rw [← mul_assoc, density_mul_tilt C hC m z]
    ring
  rw [heq, integral_const_mul]
  congr 1
  symm
  simpa only [smul_eq_mul] using
    (integral_gaussianReal_eq_integral_smul
      (f := f) (inverseVariance_ne_zero C hC))

/-- In particular, moment identities below do not rely on a nonintegrable
integral convention: every integrable tilted-Gaussian test transfers. -/
theorem integrable_tilt_mul (C : ℝ) (hC : 0 < C) (m : ℝ) (f : ℝ → ℝ)
    (hf : Integrable f (gaussianReal m (inverseVariance C hC))) :
    Integrable (fun z => tilt C m z * f z) nu := by
  have hd :=
    (integrable_gaussianReal_iff_pdf_mul m (inverseVariance C hC)
      (inverseVariance_ne_zero C hC) f).mp hf
  have hscaled := hd.const_mul ((Real.sqrt C)⁻¹)
  apply (integrable_gaussianReal_iff_pdf_mul 0 1 (by norm_num)
    (fun z => tilt C m z * f z)).mpr
  apply hscaled.congr
  exact Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [← mul_assoc (gaussianPDFReal 0 1 z) (tilt C m z) (f z),
      density_mul_tilt C hC m z]
    ring

private theorem integrable_id_gaussian (m : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ => z) (gaussianReal m v) := by
  exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := m) (v := v) 1)

private theorem integrable_square_gaussian (m : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ => z ^ 2) (gaussianReal m v) := by
  simpa only [id_eq] using (memLp_id_gaussianReal (μ := m) (v := v) 2).integrable_sq

theorem integrable_tilt (C : ℝ) (hC : 0 < C) (m : ℝ) :
    Integrable (tilt C m) nu := by
  simpa only [mul_one] using
    integrable_tilt_mul C hC m (fun _ => 1) (integrable_const 1)

theorem integrable_tilt_mul_id (C : ℝ) (hC : 0 < C) (m : ℝ) :
    Integrable (fun z => tilt C m z * z) nu :=
  integrable_tilt_mul C hC m (fun z => z)
    (integrable_id_gaussian m (inverseVariance C hC))

theorem integrable_tilt_mul_square (C : ℝ) (hC : 0 < C) (m : ℝ) :
    Integrable (fun z => tilt C m z * z ^ 2) nu :=
  integrable_tilt_mul C hC m (fun z => z ^ 2)
    (integrable_square_gaussian m (inverseVariance C hC))

theorem integral_tilt (C : ℝ) (hC : 0 < C) (m : ℝ) :
    (∫ z, tilt C m z ∂nu) = (Real.sqrt C)⁻¹ := by
  simpa using integral_tilt_mul C hC m (fun _ => 1)

theorem integral_tilt_mul_id (C : ℝ) (hC : 0 < C) (m : ℝ) :
    (∫ z, tilt C m z * z ∂nu) = (Real.sqrt C)⁻¹ * m := by
  simpa only [integral_id_gaussianReal] using integral_tilt_mul C hC m (fun z => z)

private theorem integral_square_gaussian (m : ℝ) (v : ℝ≥0) :
    (∫ z : ℝ, z ^ 2 ∂gaussianReal m v) = m ^ 2 + v := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := m) (v := v) 2)
  change ProbabilityTheory.variance id (gaussianReal m v) =
    (∫ z : ℝ, z ^ 2 ∂gaussianReal m v) - (∫ z : ℝ, z ∂gaussianReal m v) ^ 2 at h
  rw [variance_id_gaussianReal, integral_id_gaussianReal] at h
  linarith only [h]

theorem integral_tilt_mul_square (C : ℝ) (hC : 0 < C) (m : ℝ) :
    (∫ z, tilt C m z * z ^ 2 ∂nu) =
      (Real.sqrt C)⁻¹ * (m ^ 2 + C⁻¹) := by
  rw [integral_tilt_mul C hC m, integral_square_gaussian]
  rfl

theorem integrable_tilt_mul_affine (C : ℝ) (hC : 0 < C) (m A B : ℝ) :
    Integrable (fun z => tilt C m z * (A + B * z)) nu := by
  apply integrable_tilt_mul C hC m
  exact (integrable_const A).add
    ((integrable_id_gaussian m (inverseVariance C hC)).const_mul B)

theorem integral_tilt_mul_affine (C : ℝ) (hC : 0 < C) (m A B : ℝ) :
    (∫ z, tilt C m z * (A + B * z) ∂nu) =
      (Real.sqrt C)⁻¹ * (A + B * m) := by
  rw [integral_tilt_mul C hC m]
  rw [integral_add (integrable_const A)
    ((integrable_id_gaussian m (inverseVariance C hC)).const_mul B)]
  rw [integral_const_mul, integral_id_gaussianReal]
  simp

/-! Specialization to the conditional integrals in R08, equations (7) and (8).
Here `sigma` is arbitrary; substituting `sqrt (1-s^2)` happens later. -/

def conditionalPrecision (b sigma : ℝ) : ℝ := 1 + 2 * b ^ 2 * sigma ^ 2

theorem conditionalPrecision_pos (b sigma : ℝ) : 0 < conditionalPrecision b sigma := by
  unfold conditionalPrecision
  positivity

def conditionalCenter (b s sigma x : ℝ) : ℝ :=
  -(2 * b ^ 2 * s * sigma * x) / conditionalPrecision b sigma

def conditionalFactor (b s sigma x : ℝ) : ℝ :=
  Real.exp (-b ^ 2 * s ^ 2 * x ^ 2 / conditionalPrecision b sigma)

theorem conditional_weight_eq (b s sigma x z : ℝ) :
    Real.exp (-b ^ 2 * (s * x + sigma * z) ^ 2) =
      conditionalFactor b s sigma x *
        tilt (conditionalPrecision b sigma) (conditionalCenter b s sigma x) z := by
  unfold conditionalFactor tilt conditionalCenter
  rw [← Real.exp_add]
  congr 1
  field_simp [ne_of_gt (conditionalPrecision_pos b sigma)]
  unfold conditionalPrecision
  ring

theorem conditional_affine_mean (b s sigma x : ℝ) :
    s * x + sigma * conditionalCenter b s sigma x =
      s * x / conditionalPrecision b sigma := by
  unfold conditionalCenter
  field_simp [ne_of_gt (conditionalPrecision_pos b sigma)]
  unfold conditionalPrecision
  ring

theorem integrable_conditional_weight (b s sigma x : ℝ) :
    Integrable (fun z => Real.exp (-b ^ 2 * (s * x + sigma * z) ^ 2)) nu := by
  have h := (integrable_tilt (conditionalPrecision b sigma)
    (conditionalPrecision_pos b sigma) (conditionalCenter b s sigma x)).const_mul
      (conditionalFactor b s sigma x)
  apply h.congr
  exact Filter.Eventually.of_forall fun z => (conditional_weight_eq b s sigma x z).symm

/-- Actual standard-Gaussian conditional zeroth moment, R08 equation (7). -/
theorem integral_conditional_weight (b s sigma x : ℝ) :
    (∫ z, Real.exp (-b ^ 2 * (s * x + sigma * z) ^ 2) ∂nu) =
      (Real.sqrt (conditionalPrecision b sigma))⁻¹ * conditionalFactor b s sigma x := by
  have heq :
      (fun z => Real.exp (-b ^ 2 * (s * x + sigma * z) ^ 2)) =
        (fun z => conditionalFactor b s sigma x *
          tilt (conditionalPrecision b sigma) (conditionalCenter b s sigma x) z) := by
    funext z
    exact conditional_weight_eq b s sigma x z
  rw [heq, integral_const_mul,
    integral_tilt (conditionalPrecision b sigma) (conditionalPrecision_pos b sigma)]
  ring

theorem integrable_conditional_weight_mul_affine (b s sigma x : ℝ) :
    Integrable (fun z => (s * x + sigma * z) *
      Real.exp (-b ^ 2 * (s * x + sigma * z) ^ 2)) nu := by
  have h := (integrable_tilt_mul_affine (conditionalPrecision b sigma)
    (conditionalPrecision_pos b sigma) (conditionalCenter b s sigma x)
      (s * x) sigma).const_mul (conditionalFactor b s sigma x)
  apply h.congr
  exact Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [conditional_weight_eq b s sigma x z]
    ring

/-- Actual standard-Gaussian conditional first moment, R08 equation (8). -/
theorem integral_conditional_weight_mul_affine (b s sigma x : ℝ) :
    (∫ z, (s * x + sigma * z) *
      Real.exp (-b ^ 2 * (s * x + sigma * z) ^ 2) ∂nu) =
        (s * x / conditionalPrecision b sigma) *
          (Real.sqrt (conditionalPrecision b sigma))⁻¹ * conditionalFactor b s sigma x := by
  calc
    (∫ z, (s * x + sigma * z) *
        Real.exp (-b ^ 2 * (s * x + sigma * z) ^ 2) ∂nu) =
        conditionalFactor b s sigma x *
          ∫ z, tilt (conditionalPrecision b sigma) (conditionalCenter b s sigma x) z *
            (s * x + sigma * z) ∂nu := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        dsimp only
        rw [conditional_weight_eq b s sigma x z]
        ring
    _ = conditionalFactor b s sigma x *
        ((Real.sqrt (conditionalPrecision b sigma))⁻¹ *
          (s * x + sigma * conditionalCenter b s sigma x)) := by
      rw [integral_tilt_mul_affine (conditionalPrecision b sigma)
        (conditionalPrecision_pos b sigma)]
    _ = _ := by
      rw [conditional_affine_mean]
      ring

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianTilt
