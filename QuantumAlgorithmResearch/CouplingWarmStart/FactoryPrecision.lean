import QuantumAlgorithmResearch.CouplingWarmStart.FactoryRounding
import Qatlib.Concepts.MixedFidelity.FidelityMetric.MixedFidelity
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Quantitative error of the actual unconditional comparator factory. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

/-- Sharp real two-amplitude pure-state upper bound, without a spectral API. -/
private theorem real_two_pure_distance_le_determinant
    (u v : Fin 2 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    Matrix.traceNorm
      (outerProduct (fun b => (u b : ℂ)) - outerProduct (fun b => (v b : ℂ))) / 2 ≤
        |u 0 * v 1 - u 1 * v 0| := by
  have hcu : Qatlib.Foundations.PureStateMath.Normalized (fun b => (u b : ℂ)) := by
    simpa [Qatlib.Foundations.PureStateMath.Normalized, Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hu
  have hcv : Qatlib.Foundations.PureStateMath.Normalized (fun b => (v b : ℂ)) := by
    simpa [Qatlib.Foundations.PureStateMath.Normalized, Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hv
  have hi : (Qatlib.Foundations.PureStateMath.Inner (fun b => (u b : ℂ)) (fun b => (v b : ℂ))).re =
      u 0 * v 0 + u 1 * v 1 := by
    simp [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Fin.sum_univ_two]
  have hl : (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) =
      (u 0 * v 0 + u 1 * v 1) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 := by ring
  rw [hu, hv] at hl
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.pure_trace_distance_le_re_inner
    (fun b => (u b : ℂ)) (fun b => (v b : ℂ)) hcu hcv
  rw [hi, show 1 - (u 0 * v 0 + u 1 * v 1) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 by nlinarith, Real.sqrt_sq_eq_abs] at h
  exact h

/-- Rounded nonnegative amplitudes retain the sharp inverse-precision bound.
Only algebraic rounding intervals and the actual length r are required. -/
private theorem rounded_two_pure_distance_le_inverse
    (u a : Fin 2 → ℝ) (M r : ℝ) (hM : 0 < M) (hr : 0 < r)
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1)
    (ha : ∀ b, 0 ≤ a b) (hrsq : r ^ 2 = a 0 ^ 2 + a 1 ^ 2)
    (he : ∀ b, 0 ≤ M * u b - a b ∧ M * u b - a b ≤ 1) :
    Matrix.traceNorm
      (outerProduct (fun b => (u b : ℂ)) -
        outerProduct (fun b => ((a b / r : ℝ) : ℂ))) / 2 ≤ 1 / M := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hMne : M ≠ 0 := ne_of_gt hM
  have hv : (a 0 / r) ^ 2 + (a 1 / r) ^ 2 = 1 := by
    field_simp
    nlinarith only [hrsq]
  have h := real_two_pure_distance_le_determinant u (fun b => a b / r) hu hv
  have ha0 : a 0 ≤ r := by nlinarith [ha 0, sq_nonneg (a 1)]
  have ha1 : a 1 ≤ r := by nlinarith [ha 1, sq_nonneg (a 0)]
  have hc : |a 1 * (M * u 0 - a 0) - a 0 * (M * u 1 - a 1)| ≤ r := by
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg (ha 1) (he 0).1,
        mul_nonneg (ha 0) (sub_nonneg.mpr (he 1).2)]
    · nlinarith [mul_nonneg (ha 1) (sub_nonneg.mpr (he 0).2),
        mul_nonneg (ha 0) (he 1).1]
  have hd : u 0 * (a 1 / r) - u 1 * (a 0 / r) =
      (a 1 * (M * u 0 - a 0) - a 0 * (M * u 1 - a 1)) / (M * r) := by
    field_simp
    ring
  have hb : |u 0 * (a 1 / r) - u 1 * (a 0 / r)| ≤ 1 / M := by
    rw [hd, abs_div, abs_of_pos (mul_pos hM hr)]
    calc
      _ ≤ r / (M * r) := div_le_div_of_nonneg_right hc (mul_pos hM hr).le
      _ = 1 / M := by field_simp
  exact h.trans hb

/-- Conservative success mass lower bound without sqrt(2) norm inequalities. -/
private theorem rounded_two_mass_lower
    (u a : Fin 2 → ℝ) (M : ℝ) (hM : 8 ≤ M)
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1)
    (hu01 : ∀ b, 0 ≤ u b ∧ u b ≤ 1) (ha : ∀ b, 0 ≤ a b)
    (he : ∀ b, 0 ≤ M * u b - a b ∧ M * u b - a b ≤ 1) :
    M ^ 2 / 2 ≤ a 0 ^ 2 + a 1 ^ 2 := by
  have hM0 : 0 ≤ M := by linarith
  have hb (b : Fin 2) : M ^ 2 * u b ^ 2 - 2 * M ≤ a b ^ 2 := by
    have hsum : 0 ≤ M * u b + a b :=
      add_nonneg (mul_nonneg hM0 (hu01 b).1) (ha b)
    have htop : M * u b + a b ≤ 2 * M := by
      nlinarith [mul_nonneg hM0 (sub_nonneg.mpr (hu01 b).2), (he b).1]
    have hg : 0 ≤ (1 - (M * u b - a b)) * (M * u b + a b) :=
      mul_nonneg (sub_nonneg.mpr (he b).2) hsum
    nlinarith only [hg, htop]
  have hunit : M ^ 2 * u 0 ^ 2 + M ^ 2 * u 1 ^ 2 = M ^ 2 := by
    rw [← mul_add, hu, mul_one]
  have hlarge : 0 ≤ M * (M - 8) := mul_nonneg hM0 (sub_nonneg.mpr hM)
  nlinarith [hb 0, hb 1]

/-- The actual hard retry count has failure mass at most inverse precision. -/
private theorem retry_four_geometric (h : ℕ) :
    (3 / 4 : ℝ) ^ (4 * h) ≤ (1 / 2 : ℝ) ^ h := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) h


/-- Two integer thresholds from a rational Bernoulli numerator/denominator. -/
def factoryRationalThresholds (a d h : ℕ) (b : Bool) : ℕ :=
  factoryAmplitudeThreshold (if b then a else d-a) d h

noncomputable def factoryRationalAmplitude (a d : ℕ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.sqrt ((d-a : ℕ) / (d : ℝ)) else Real.sqrt ((a : ℝ) / d)

theorem factoryRationalThresholds_le (a d h : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    ∀ b, factoryRationalThresholds a d h b ≤ 2 ^ h := by
  intro b
  cases b
  · exact factoryAmplitudeThreshold_le (d-a) d h hd (Nat.sub_le _ _)
  · exact factoryAmplitudeThreshold_le a d h hd ha

theorem factoryRationalAmplitude_unit (a d : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    factoryRationalAmplitude a d 0 ^ 2 + factoryRationalAmplitude a d 1 ^ 2 = 1 := by
  change Real.sqrt ((d-a : ℕ) / (d : ℝ)) ^ 2 + Real.sqrt ((a : ℝ) / d) ^ 2 = 1
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_sub ha]
  field_simp [ne_of_gt (show (0 : ℝ) < d by exact_mod_cast hd)]
  ring

theorem factoryRationalAmplitude_bounds (a d : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    ∀ i, 0 ≤ factoryRationalAmplitude a d i ∧ factoryRationalAmplitude a d i ≤ 1 := by
  intro i
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  fin_cases i
  · change 0 ≤ Real.sqrt ((d-a : ℕ) / (d : ℝ)) ∧ Real.sqrt ((d-a : ℕ) / (d : ℝ)) ≤ 1
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr
      ((div_le_one hdR).mpr (by exact_mod_cast Nat.sub_le d a))⟩
  · change 0 ≤ Real.sqrt ((a : ℝ) / d) ∧ Real.sqrt ((a : ℝ) / d) ≤ 1
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr
      ((div_le_one hdR).mpr (by exact_mod_cast ha))⟩

theorem factoryRationalThresholds_rounding (a d h : ℕ) (hd : 0 < d) :
    ∀ i : Fin 2,
      0 ≤ (2 ^ h : ℝ) * factoryRationalAmplitude a d i -
        factoryRationalThresholds a d h (boolEquivFin2.symm i) ∧
      (2 ^ h : ℝ) * factoryRationalAmplitude a d i -
        factoryRationalThresholds a d h (boolEquivFin2.symm i) ≤ 1 := by
  intro i
  fin_cases i
  · change 0 ≤ (2 ^ h : ℝ) * Real.sqrt ((d-a : ℕ) / (d : ℝ)) - factoryAmplitudeThreshold (d-a) d h ∧
      (2 ^ h : ℝ) * Real.sqrt ((d-a : ℕ) / (d : ℝ)) - factoryAmplitudeThreshold (d-a) d h ≤ 1
    have hb := factoryAmplitudeThreshold_spec (d-a) d h hd
    constructor <;> linarith
  · change 0 ≤ (2 ^ h : ℝ) * Real.sqrt ((a : ℝ) / d) - factoryAmplitudeThreshold a d h ∧
      (2 ^ h : ℝ) * Real.sqrt ((a : ℝ) / d) - factoryAmplitudeThreshold a d h ≤ 1
    have hb := factoryAmplitudeThreshold_spec a d h hd
    constructor <;> linarith

private theorem factory_success_coefficient (h : ℕ) :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ (2*h+1) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (2*h+1) =
      1 / (2 * ((2 : ℂ)^h)^2) := by
  rw [← mul_pow, inv_sqrt2_mul_self]
  rw [show 2*h+1 = h*2+1 by omega, pow_succ, pow_mul]
  simp only [inv_pow]
  field_simp

/-- Exact density coefficient derived from the actual successful column. -/
theorem factorySuccessDensity_coefficient (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b, A b ≤ 2 ^ h) :
    factorySuccessDensity h A =
      (((1 / (2 * ((2 : ℝ)^h)^2) : ℝ) : ℂ)) • outerProduct (fun b => (A b : ℂ)) := by
  rw [factorySuccessDensity_eq_outer]
  ext b c
  simp only [outerProduct_apply, Matrix.smul_apply, factorySuccessVector_formula h A hA,
    map_mul, map_pow, map_inv₀, map_natCast, Complex.conj_ofReal]
  have he := factory_success_coefficient h
  push_cast
  rw [smul_eq_mul]
  calc
    _ = (A b : ℂ) * (A c : ℂ) *
        (((Real.sqrt 2 : ℂ)⁻¹) ^ (2*h+1) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (2*h+1)) := by ring
    _ = _ := by rw [he]; ring

/-- Its successful mass is not an assumed probability. -/
theorem factorySuccessMass_formula (h : ℕ) (A : Bool → ℕ) (hA : ∀ b, A b ≤ 2 ^ h) :
    factorySuccessMass h A = ((A false : ℝ)^2 + (A true : ℝ)^2) /
      (2 * ((2 : ℝ)^h)^2) := by
  have ht : Matrix.trace (factorySuccessDensity h A) =
      ((((A false : ℝ)^2 + (A true : ℝ)^2) / (2 * ((2 : ℝ)^h)^2) : ℝ) : ℂ) := by
    rw [factorySuccessDensity_coefficient h A hA, Matrix.trace_smul, trace_outerProduct]
    simp only [smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    simp only [Fintype.sum_bool, Complex.norm_natCast]
    ring
  rw [factorySuccessMass, ht, Complex.ofReal_re]


noncomputable def factoryThresholdEnergy (A : Bool → ℕ) : ℝ :=
  (A false : ℝ)^2 + (A true : ℝ)^2

noncomputable def factoryThresholdUnit (A : Bool → ℕ) (i : Fin 2) : ℝ :=
  (A (boolEquivFin2.symm i) : ℝ) / Real.sqrt (factoryThresholdEnergy A)

theorem factoryRationalThresholds_energy_lower (a d h : ℕ) (hd : 0 < d)
    (ha : a ≤ d) (hh : 3 ≤ h) :
    (2 ^ h : ℝ)^2 / 2 ≤ factoryThresholdEnergy (factoryRationalThresholds a d h) := by
  have hM : (8 : ℝ) ≤ 2 ^ h := by
    have hb := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hh
    norm_num at hb ⊢
    exact hb
  exact rounded_two_mass_lower (factoryRationalAmplitude a d)
    (fun i => (factoryRationalThresholds a d h (boolEquivFin2.symm i) : ℝ))
    (2 ^ h) hM (factoryRationalAmplitude_unit a d hd ha)
    (factoryRationalAmplitude_bounds a d hd ha) (fun _ => by positivity)
    (factoryRationalThresholds_rounding a d h hd)

theorem factoryRationalThresholds_mass_lower (a d h : ℕ) (hd : 0 < d)
    (ha : a ≤ d) (hh : 3 ≤ h) :
    1 / 4 ≤ factorySuccessMass h (factoryRationalThresholds a d h) := by
  rw [factorySuccessMass_formula h _ (factoryRationalThresholds_le a d h hd ha)]
  have he := factoryRationalThresholds_energy_lower a d h hd ha hh
  dsimp [factoryThresholdEnergy] at he
  apply (le_div_iff₀ (by positivity : 0 < 2 * ((2 : ℝ)^h)^2)).mpr
  nlinarith

theorem factoryThresholdUnit_unit (A : Bool → ℕ) (hS : 0 < factoryThresholdEnergy A) :
    factoryThresholdUnit A 0 ^ 2 + factoryThresholdUnit A 1 ^ 2 = 1 := by
  have hr : 0 < Real.sqrt (factoryThresholdEnergy A) := Real.sqrt_pos.mpr hS
  have hs := Real.sq_sqrt hS.le
  change ((A false : ℝ) / _) ^ 2 + ((A true : ℝ) / _) ^ 2 = 1
  field_simp [ne_of_gt hr]
  dsimp [factoryThresholdEnergy] at hs ⊢
  nlinarith only [hs]

private theorem factory_real_outer_rescale (v : Fin 2 → ℝ) (r : ℝ) (hr : r ≠ 0) :
    outerProduct (fun i => (v i : ℂ)) =
      ((r^2 : ℝ) : ℂ) • outerProduct (fun i => ((v i / r : ℝ) : ℂ)) := by
  ext i j
  simp only [outerProduct_apply, Matrix.smul_apply, Complex.ofReal_div,
    Complex.ofReal_pow, map_div₀, Complex.conj_ofReal, smul_eq_mul]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp

/-- The actual successful branch is its derived mass times the normalized
threshold direction. This equality is used only when that mass is positive. -/
theorem factorySuccessDensity_normalized (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b, A b ≤ 2 ^ h) (hS : 0 < factoryThresholdEnergy A) :
    (factorySuccessDensity h A).submatrix boolEquivFin2.symm boolEquivFin2.symm =
      (factorySuccessMass h A : ℂ) • outerProduct (fun i => (factoryThresholdUnit A i : ℂ)) := by
  have hr : Real.sqrt (factoryThresholdEnergy A) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hS)
  have hs := Real.sq_sqrt hS.le
  have ho := factory_real_outer_rescale
    (fun i => (A (boolEquivFin2.symm i) : ℝ)) (Real.sqrt (factoryThresholdEnergy A)) hr
  rw [hs] at ho
  have hc : (factorySuccessDensity h A).submatrix boolEquivFin2.symm boolEquivFin2.symm =
      (((1 / (2 * ((2 : ℝ)^h)^2) : ℝ) : ℂ)) •
        outerProduct (fun i => (A (boolEquivFin2.symm i) : ℂ)) := by
    rw [factorySuccessDensity_coefficient h A hA]
    rfl
  rw [hc]
  have he : outerProduct (fun i => (A (boolEquivFin2.symm i) : ℂ)) =
      ((factoryThresholdEnergy A : ℝ) : ℂ) •
        outerProduct (fun i => (factoryThresholdUnit A i : ℂ)) := by
    exact ho
  rw [he, smul_smul, factorySuccessMass_formula h A hA]
  congr 1
  dsimp [factoryThresholdEnergy]
  push_cast
  ring

/-- Sharp successful-direction error from the literal integer thresholds. -/
theorem factoryThresholdUnit_error (a d h : ℕ) (hd : 0 < d) (ha : a ≤ d) (hh : 3 ≤ h) :
    Matrix.traceNorm
      (outerProduct (fun i => (factoryRationalAmplitude a d i : ℂ)) -
        outerProduct (fun i => (factoryThresholdUnit (factoryRationalThresholds a d h) i : ℂ))) / 2 ≤
      1 / (2 ^ h : ℝ) := by
  have he := factoryRationalThresholds_energy_lower a d h hd ha hh
  have hS : 0 < factoryThresholdEnergy (factoryRationalThresholds a d h) := by
    have hp : (0 : ℝ) < (2 ^ h)^2 / 2 := by positivity
    linarith
  exact rounded_two_pure_distance_le_inverse (factoryRationalAmplitude a d)
    (fun i => (factoryRationalThresholds a d h (boolEquivFin2.symm i) : ℝ))
    (2 ^ h) (Real.sqrt (factoryThresholdEnergy (factoryRationalThresholds a d h)))
    (by positivity) (Real.sqrt_pos.mpr hS) (factoryRationalAmplitude_unit a d hd ha)
    (fun _ => by positivity) (Real.sq_sqrt hS.le)
    (factoryRationalThresholds_rounding a d h hd)


/-- All measured exits, including final fallback, as one unconditional state. -/
theorem factoryEnvironment_mixture (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b, A b ≤ 2 ^ h) (hS : 0 < factoryThresholdEnergy A) (L : ℕ) :
    factoryEnvironment h A L =
      (((1 - (1 - factorySuccessMass h A)^L : ℝ) : ℂ)) •
        outerProduct (fun i => (factoryThresholdUnit A i : ℂ)) +
      ((((1 - factorySuccessMass h A)^L : ℝ) : ℂ)) • outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) := by
  induction L with
  | zero => simp [factoryEnvironment_zero]
  | succ L ih =>
    have hstep : factoryEnvironment h A (L+1) =
        (factorySuccessDensity h A).submatrix boolEquivFin2.symm boolEquivFin2.symm +
        (((1 - factorySuccessMass h A : ℝ) : ℂ)) • factoryEnvironment h A L := rfl
    rw [hstep, factorySuccessDensity_normalized h A hA hS, ih]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [pow_succ]
    ring

private theorem factory_pure_distance_le_one (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) :
    Matrix.traceNorm (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) - outerProduct q) / 2 ≤ 1 := by
  have hqN : Matrix.traceNorm (outerProduct q) = 1 := by
    have he := (outerProduct_posSemidef q).traceNorm_eq_trace
    rw [(outerProduct_density hq).2] at he
    simpa using congrArg Complex.re he
  have h0N : Matrix.traceNorm (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))) = 1 := by
    have he := (outerProduct_posSemidef (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))).traceNorm_eq_trace
    rw [(outerProduct_density (normalized_ket (0 : Fin 2))).2] at he
    simpa using congrArg Complex.re he
  have hn := Matrix.traceNorm_add_le (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))) (-outerProduct q)
  rw [← sub_eq_add_neg, Matrix.traceNorm_neg, hqN, h0N] at hn
  linarith

/-- Quantitative conditional direction plus actual total failure mass; neither
outcome is postselected away. -/
theorem factoryEnvironment_error_of_direction (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b, A b ≤ 2 ^ h) (hS : 0 < factoryThresholdEnergy A)
    (q : Fin 2 → ℂ) (hq : Qatlib.Foundations.PureStateMath.Normalized q) (δ : ℝ) (L : ℕ)
    (hdir : Matrix.traceNorm (outerProduct q -
      outerProduct (fun i => (factoryThresholdUnit A i : ℂ))) / 2 ≤ δ) :
    Matrix.traceNorm (factoryEnvironment h A L - outerProduct q) / 2 ≤
      δ + (1 - factorySuccessMass h A)^L := by
  let f := (1 - factorySuccessMass h A)^L
  let V := outerProduct (fun i => (factoryThresholdUnit A i : ℂ))
  let Q := outerProduct q
  let F := outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2))
  have hf0 : 0 ≤ f := pow_nonneg (sub_nonneg.mpr (factorySuccessMass_le_one h A)) _
  have hf1 : f ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (factorySuccessMass_le_one h A))
    (by have hp := factorySuccessMass_nonneg h A; linarith)
  have hv : Matrix.traceNorm (V-Q) / 2 ≤ δ := by
    have he : V-Q = -(Q-V) := by abel
    rw [he, Matrix.traceNorm_neg]
    exact hdir
  have hδ : 0 ≤ δ := (div_nonneg (Matrix.traceNorm_nonneg _) (by norm_num)).trans hv
  have hF : Matrix.traceNorm (F-Q) / 2 ≤ 1 := factory_pure_distance_le_one q hq
  have hm : factoryEnvironment h A L - Q =
      (((1-f : ℝ) : ℂ)) • (V-Q) + ((f : ℂ)) • (F-Q) := by
    rw [factoryEnvironment_mixture h A hA hS L]
    ext i j
    dsimp only [V,Q,F,f]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hc := Matrix.traceNorm_convex (V-Q) (F-Q) (1-f) ⟨by linarith, by linarith⟩
  have hw : 1-(1-f) = f := by ring
  rw [hw] at hc
  have hwC : (1 : ℂ) - ((1-f : ℝ) : ℂ) = (f : ℂ) := by push_cast; ring
  rw [hwC] at hc
  rw [hm]
  have hd := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hf1)
  have hb := mul_le_mul_of_nonneg_left hF hf0
  have hfδ := mul_nonneg hf0 hδ
  change Matrix.traceNorm _ / 2 ≤ δ + f
  linarith

/-- Literal integer thresholds and all 4h attempts yield the sharp 2/M bound. -/
theorem factoryRationalEnvironment_error (a d h : ℕ) (hd : 0 < d)
    (ha : a ≤ d) (hh : 3 ≤ h) :
    Matrix.traceNorm
      (factoryEnvironment h (factoryRationalThresholds a d h) (4*h) -
        outerProduct (fun i => (factoryRationalAmplitude a d i : ℂ))) / 2 ≤
      2 / (2 ^ h : ℝ) := by
  have hA := factoryRationalThresholds_le a d h hd ha
  have hS : 0 < factoryThresholdEnergy (factoryRationalThresholds a d h) :=
    lt_of_lt_of_le (by positivity) (factoryRationalThresholds_energy_lower a d h hd ha hh)
  have hq : Qatlib.Foundations.PureStateMath.Normalized (fun i => (factoryRationalAmplitude a d i : ℂ)) := by
    simpa [Qatlib.Foundations.PureStateMath.Normalized, Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      factoryRationalAmplitude_unit a d hd ha
  have hb := factoryEnvironment_error_of_direction h _ hA hS _ hq
    (1 / (2 ^ h : ℝ)) (4*h) (factoryThresholdUnit_error a d h hd ha hh)
  have hf : (1 - factorySuccessMass h (factoryRationalThresholds a d h))^(4*h) ≤
      1 / (2 ^ h : ℝ) := by
    calc
      _ ≤ (3 / 4 : ℝ)^(4*h) := pow_le_pow_left₀
        (sub_nonneg.mpr (factorySuccessMass_le_one h _))
        (by have hp := factoryRationalThresholds_mass_lower a d h hd ha hh; linarith) _
      _ ≤ (1 / 2 : ℝ)^h := retry_four_geometric h
      _ = _ := by simp
  calc
    _ ≤ 1 / (2 ^ h : ℝ) + 1 / (2 ^ h : ℝ) := by linarith only [hb, hf]
    _ = _ := by ring


/-- The rounded amplitudes target the original source environment, not a new
normalized-state specification with an unrelated parameter. -/
theorem factoryRationalAmplitude_source (a d : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    (fun i => (factoryRationalAmplitude a d i : ℂ)) = Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment ((a : ℝ) / d) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have he : ((d-a : ℕ) : ℝ) / d = 1 - (a : ℝ) / d := by
    rw [Nat.cast_sub ha]
    field_simp
  funext i
  fin_cases i <;> simp [factoryRationalAmplitude, Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment, he]

/-- Actual uniform-vertex source calls now consume the proved arithmetic
factory error. No per-call environment-error certificate remains as input.
The finite selector/native interpreter/resource bridges remain separate. -/
theorem hcRationalFactoryRun_error {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0 < n) (a d h : ℕ) (hd : 0 < d)
    (ha : a ≤ d) (hh : 3 ≤ h) (m : ℕ)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1) :
    let p := (a : ℝ) / d
    let hq := Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment_normalized p (by positivity)
      ((div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast ha))
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcFactoryChannel G hn h (factoryRationalThresholds a d h) (4*h)) m).map ρ -
        (hcFullRun (fun _ => hcFullAverageChannel G (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p) hq hn) m).map ρ) / 2 ≤
      (m : ℝ) * (2 / (2 ^ h : ℝ)) := by
  dsimp only
  apply hcFactoryRun_error G hn h (factoryRationalThresholds a d h) (4*h)
    (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment ((a : ℝ) / d)) _ (2 / (2 ^ h : ℝ)) m _ ρ hρ htρ
  rw [← factoryRationalAmplitude_source a d hd ha]
  exact factoryRationalEnvironment_error a d h hd ha hh


/-- The controller's rational fugacity and Bernoulli parameter are distinct,
and this identity connects their actual values. -/
theorem hcFugacityProbability_nat_ratio (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    hcFugacityProbability ((u : ℝ) / v) = (u : ℝ) / ((u+v : ℕ) : ℝ) := by
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hv
  have hsR : ((u+v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : u+v ≠ 0)
  dsimp [hcFugacityProbability]
  push_cast at hsR ⊢
  field_simp
  ring

/-- Same-source graph consumer at the actual rational fugacity λ=u/v.
The known-environment error is derived from the integer factory, for every
physical input density and every number of calls. -/
theorem hcRationalFactoryRun_fugacity_error {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0 < n) (u v h : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hh : 3 ≤ h) (m : ℕ) (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1) :
    let lam := (u : ℝ) / v
    let hlam : 0 < lam := div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcFactoryChannel G hn h (factoryRationalThresholds u (u+v) h) (4*h)) m).map ρ -
        (hcFullRun (fun _ => hcPhysicalChannel G lam hlam hn) m).map ρ) / 2 ≤
      (m : ℝ) * (2 / (2 ^ h : ℝ)) := by
  have hb := hcRationalFactoryRun_error G hn u (u+v) h (by omega) (by omega) hh m ρ hρ htρ
  simpa only [hcPhysicalChannel, hcFugacityProbability_nat_ratio u v hu hv] using hb

end QuantumAlgorithmResearch.CouplingWarmStart
