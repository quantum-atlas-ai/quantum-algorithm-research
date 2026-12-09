import QuantumAlgorithmResearch.QuantumMaxCutConstructive.UniformGaussianBins
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.ConditionalProbability
set_option backward.isDefEq.respectTransparency false
/-!
# Integrating the actual rational Gaussian table

The Gaussian kernel is globally one-Lipschitz, and its unnormalized truncated
mass is at least one for `T ≥ 2`. These analytic facts bound the error between
each genuine bin integral and the actual rational Taylor-reciprocal weight.
The same integrals are then identified with the conditional Gaussian bin law.
No quadrature-error or normalization-error certificate is an input premise.
-/

set_option autoImplicit false

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Set
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.UniformGaussianBins

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianBinIntegration

noncomputable section

/-- The unnormalized standard Gaussian density. -/
def gaussianKernel (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 2))

theorem gaussianKernel_pos (x : ℝ) : 0 < gaussianKernel x := Real.exp_pos _

theorem gaussianKernel_nonneg (x : ℝ) : 0 ≤ gaussianKernel x := (gaussianKernel_pos x).le

theorem gaussianKernel_hasDerivAt (x : ℝ) :
    HasDerivAt gaussianKernel (-x * gaussianKernel x) x := by
  have h := (((hasDerivAt_id x).pow 2).div_const (2 : ℝ)).neg.exp
  convert h using 1
  · funext y
    simp [gaussianKernel]
  · simp [gaussianKernel]
    ring

theorem gaussianKernel_continuous : Continuous gaussianKernel :=
  continuous_iff_continuousAt.mpr (fun x => (gaussianKernel_hasDerivAt x).continuousAt)

theorem gaussianKernel_derivative_bound (x : ℝ) :
    ‖-x * gaussianKernel x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (gaussianKernel_pos x)]
  have hx : |x| ≤ Real.exp (x ^ 2 / 2) := by
    have he := Real.add_one_le_exp (x ^ 2 / 2)
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  calc
    |x| * gaussianKernel x ≤ Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right hx (gaussianKernel_nonneg x)
    _ = 1 := by rw [← Real.exp_add]; simp

/-- A single global constant covers both the origin and the tails. -/
theorem gaussianKernel_lipschitz : LipschitzWith 1 gaussianKernel := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun x => (gaussianKernel_hasDerivAt x).differentiableAt)
  intro x
  change ‖deriv gaussianKernel x‖ ≤ (1 : ℝ)
  rw [(gaussianKernel_hasDerivAt x).deriv]
  exact gaussianKernel_derivative_bound x

theorem gaussianKernel_abs_sub_le (x y : ℝ) :
    |gaussianKernel x - gaussianKernel y| ≤ |x - y| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    gaussianKernel_lipschitz.dist_le_mul x y

theorem gaussianKernel_ge_half {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ gaussianKernel x := by
  have hs : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
  have he := Real.add_one_le_exp (-(x ^ 2 / 2))
  change (1 / 2 : ℝ) ≤ Real.exp (-(x ^ 2 / 2))
  linarith

/-- The unnormalized integral on the actual truncation interval. -/
def truncatedKernelMass (T : ℝ) : ℝ := ∫ x in -T..T, gaussianKernel x

theorem one_le_truncatedKernelMass {T : ℝ} (hT : 2 ≤ T) :
    1 ≤ truncatedKernelMass T := by
  have hsmall : 1 ≤ ∫ x in (-1 : ℝ)..1, gaussianKernel x := by
    calc
      1 = ∫ _ in (-1 : ℝ)..1, (1 / 2 : ℝ) := by
        norm_num [intervalIntegral.integral_const]
      _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num)
        (continuous_const.intervalIntegrable _ _)
        (gaussianKernel_continuous.intervalIntegrable _ _)
        (fun x hx => gaussianKernel_ge_half hx)
  apply hsmall.trans
  exact intervalIntegral.integral_mono_interval (by linarith) (by norm_num) (by linarith)
    (Filter.Eventually.of_forall gaussianKernel_nonneg)
    (gaussianKernel_continuous.intervalIntegrable (-T) T)

/-- Uniform midpoint quadrature with a point approximation, used below only
after deriving that approximation for the actual rational table weight. -/
private theorem interval_midpoint_error {a b z w δ : ℝ} (hab : a ≤ b)
    (hz : z = (a + b) / 2) (hw : |w - gaussianKernel z| ≤ δ) :
    |(∫ x in a..b, gaussianKernel x) - (b - a) * w| ≤
      (b - a) * ((b - a) / 2 + δ) := by
  have hpoint : ∀ x ∈ uIoc a b, ‖gaussianKernel x - w‖ ≤ (b - a) / 2 + δ := by
    intro x hx
    have hx' : a < x ∧ x ≤ b := by simpa only [uIoc_of_le hab, mem_Ioc] using hx
    have hz' : |x - z| ≤ (b - a) / 2 := by
      rw [hz, abs_le]
      constructor <;> linarith [hx'.1, hx'.2]
    rw [Real.norm_eq_abs]
    exact (abs_sub_le (gaussianKernel x) (gaussianKernel z) w).trans
      (add_le_add ((gaussianKernel_abs_sub_le x z).trans hz')
        (by simpa only [abs_sub_comm] using hw))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [intervalIntegral.integral_sub
    (gaussianKernel_continuous.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const] at hi
  simpa only [Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hab),
    mul_comm] using hi

/-- The real integral of the kernel on one actual uniform cell. -/
def cellKernelMass (T : ℚ) (N : ℕ) (j : Fin N) : ℝ :=
  ∫ x in uniformEndpoint T N j.val..uniformEndpoint T N (j.val + 1), gaussianKernel x

theorem cellKernelMass_nonneg {T : ℚ} (hT : 0 ≤ T) (N : ℕ) (j : Fin N) :
    0 ≤ cellKernelMass T N j :=
  intervalIntegral.integral_nonneg_of_forall
    (uniformEndpoint_mono hT N (Nat.le_succ j.val)) gaussianKernel_nonneg

/-- Telescoping adjacent integrals gives the actual total truncated mass. -/
theorem sum_cellKernelMass (T : ℚ) {N : ℕ} (hN : 0 < N) :
    (∑ j : Fin N, cellKernelMass T N j) = truncatedKernelMass (T : ℝ) := by
  unfold cellKernelMass truncatedKernelMass
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∫ x in uniformEndpoint T N k..uniformEndpoint T N (k + 1), gaussianKernel x) N]
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (f := gaussianKernel) (a := uniformEndpoint T N) (n := N)
    (fun k _ => gaussianKernel_continuous.intervalIntegrable _ _)
  simpa only [uniformEndpoint_zero, uniformEndpoint_top T hN] using h

/-- The error uses the actual `ℚ` Taylor reciprocal, not an independently
supplied approximate density. -/
theorem table_cell_integral_error {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (K : ℕ) (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (δ : ℚ) (hδ : (1 / 2 : ℚ) ^ K ≤ δ) (j : Fin N) :
    |cellKernelMass T N j -
      uniformWidth T N * (RationalGaussianDensity.tableWeight T N K j : ℝ)| ≤
      uniformWidth T N * (uniformWidth T N / 2 + (δ : ℝ)) := by
  have hw := RationalGaussianDensity.tableWeight_error_le T hT.le N K hK δ hδ j
  change |(RationalGaussianDensity.tableWeight T N K j : ℝ) -
    gaussianKernel (RationalGaussianDensity.midpoint T N j : ℝ)| ≤ (δ : ℝ) at hw
  have hz : (RationalGaussianDensity.midpoint T N j : ℝ) =
      (uniformEndpoint T N j.val + uniformEndpoint T N (j.val + 1)) / 2 := by
    rw [midpoint_eq_endpoint_add_half_width T hN j, uniformEndpoint_succ]
    ring
  have hi := interval_midpoint_error
    (uniformEndpoint_mono hT.le N (Nat.le_succ j.val)) hz hw
  have hd : uniformEndpoint T N (j.val + 1) - uniformEndpoint T N j.val =
      uniformWidth T N := by rw [uniformEndpoint_succ]; ring
  simpa only [hd, cellKernelMass] using hi

/-- Summing the genuine per-cell errors preserves the R05 budget, with the
stronger coefficient two on the pointwise density error. -/
theorem table_integral_error_sum {T : ℚ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (K : ℕ) (hK : 6 * (T : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ))
    (δ : ℚ) (hδ : (1 / 2 : ℚ) ^ K ≤ δ) :
    (∑ j : Fin N, |cellKernelMass T N j -
      uniformWidth T N * (RationalGaussianDensity.tableWeight T N K j : ℝ)|) ≤
      (T : ℝ) * uniformWidth T N + 2 * (T : ℝ) * (δ : ℝ) := by
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    table_cell_integral_error hT hN K hK δ hδ j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  calc
    _ ≤ (N : ℝ) * (uniformWidth T N * (uniformWidth T N / 2 + (δ : ℝ))) := h
    _ = (uniformWidth T N * (N : ℝ)) * (uniformWidth T N / 2 + (δ : ℝ)) := by ring
    _ = (T : ℝ) * uniformWidth T N + 2 * (T : ℝ) * (δ : ℝ) := by
      rw [uniformWidth_mul_card T hN]
      ring

/-- The Gaussian normalizing constant, separated only for cancellation. -/
def gaussianNormalization : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

theorem gaussianNormalization_pos : 0 < gaussianNormalization := by
  unfold gaussianNormalization
  positivity

theorem gaussianPDFReal_eq_normalization_mul (x : ℝ) :
    gaussianPDFReal 0 1 x = gaussianNormalization * gaussianKernel x := by
  simp [gaussianPDFReal, gaussianNormalization, gaussianKernel, neg_div]

/-- The exact Gaussian mass of an `Ico` interval is the same integral times
the positive normalizing constant. Endpoint conversion uses atomless volume. -/
theorem gaussian_mass_Ico (a b : ℝ) (hab : a ≤ b) :
    (gaussianReal 0 1).real (Ico a b) =
      gaussianNormalization * ∫ x in a..b, gaussianKernel x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  simp_rw [gaussianPDFReal_eq_normalization_mul]
  rw [MeasureTheory.integral_const_mul, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

theorem gaussian_truncation_mass_pos {T : ℝ} (hT : 2 ≤ T) :
    0 < (gaussianReal 0 1).real (Ico (-T) T) := by
  rw [gaussian_mass_Ico (-T) T (by linarith)]
  exact mul_pos gaussianNormalization_pos
    (lt_of_lt_of_le zero_lt_one (one_le_truncatedKernelMass hT))

theorem conditionalGaussian_probability {T : ℝ} (hT : 2 ≤ T) :
    IsProbabilityMeasure (cond (gaussianReal 0 1) (Ico (-T) T)) := by
  apply cond_isProbabilityMeasure
  intro hz
  have hp := gaussian_truncation_mass_pos hT
  simp only [measureReal_def, hz, ENNReal.toReal_zero, lt_self_iff_false] at hp

/-- Conditioning removes the Gaussian normalizing constant from actual
interval masses; the true truncated integral remains in the denominator. -/
theorem conditional_gaussian_interval_mass {T a b : ℝ} (hT : 2 ≤ T) (hab : a ≤ b)
    (hsub : Ico a b ⊆ Ico (-T) T) :
    (cond (gaussianReal 0 1) (Ico (-T) T)).real (Ico a b) =
      (∫ x in a..b, gaussianKernel x) / truncatedKernelMass T := by
  have hZ : 0 < truncatedKernelMass T := lt_of_lt_of_le zero_lt_one (one_le_truncatedKernelMass hT)
  rw [measureReal_def, cond_apply measurableSet_Ico,
    inter_eq_right.mpr hsub, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((gaussianReal 0 1).real (Ico (-T) T))⁻¹ *
    (gaussianReal 0 1).real (Ico a b) = _
  rw [gaussian_mass_Ico (-T) T (by linarith), gaussian_mass_Ico a b hab]
  change (gaussianNormalization * truncatedKernelMass T)⁻¹ *
    (gaussianNormalization * ∫ x in a..b, gaussianKernel x) = _
  field_simp [ne_of_gt gaussianNormalization_pos, ne_of_gt hZ]

/-- The conditional law on the actual half-open cell is the normalized
genuine integral used in the finite normalization argument. -/
theorem conditional_gaussian_cell_mass {T : ℚ} (hT : 2 ≤ T) {N : ℕ} (hN : 0 < N)
    (j : Fin N) :
    (cond (gaussianReal 0 1) (Ico (-(T : ℝ)) (T : ℝ))).real (uniformCell T N j) =
      cellKernelMass T N j / truncatedKernelMass (T : ℝ) := by
  have hT0 : (0 : ℚ) < T := by linarith
  exact conditional_gaussian_interval_mass (by exact_mod_cast hT)
    (uniformEndpoint_mono hT0.le N (Nat.le_succ j.val)) (uniformCell_subset hT0 hN j)

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianBinIntegration
