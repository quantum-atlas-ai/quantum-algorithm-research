module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechIncrementMoment
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.MeasureSpace

@[expose] public section

/-!
# Centered exponential remainders under the physical sech time law

The original density has mass one half. The bounds below use exactly `2g`,
retain the vanishing constant and linear terms, and do not assume a model,
spectral gap or a pointwise comparison. Integrability is proved before
subtracting any integrals. Both estimates vanish at zero growth rate.
-/
open MeasureTheory Set Filter Topology
open scoped Real

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem even_integrable_of_positive_half (f : ℝ → ℝ)
    (hf : ∀ x, f (-x) = f x) (hi : IntegrableOn f (Ioi 0)) : Integrable f := by
  have hleft : IntegrableOn f (Iic 0) := by
    have m : MeasurableEmbedding (fun x : ℝ => -x) :=
      (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    refine (m.integrableOn_map_iff (f := f) (s := Iic (0 : ℝ)) (μ := volume)).mpr ?_
    simp only [Function.comp_def, hf, Set.neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (f := f) (b := 0)).mpr hi
  have h := hleft.union hi
  rwa [Iic_union_Ioi, integrableOn_univ] at h

private theorem centered_exp_tail_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (fun t : ℝ => Real.exp (-d * |t|)) := by
  apply even_integrable_of_positive_half _ (by intro x; rw [abs_neg])
  refine (exp_neg_integrableOn_Ioi 0 hd).congr_fun ?_ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [abs_of_pos hx]

private theorem centered_abs_exp_tail_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (fun t : ℝ => |t| * Real.exp (-d * |t|)) := by
  apply even_integrable_of_positive_half _ (by intro x; rw [abs_neg])
  have h : IntegrableOn (fun x : ℝ => x * Real.exp (-d * x)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
        (b := d) (by norm_num) (by norm_num) hd)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [abs_of_pos hx]

private theorem integral_centered_exp_tail {d : ℝ} (hd : 0 < d) :
    (∫ t : ℝ, Real.exp (-d * |t|)) = 2 / d := by
  rw [integral_comp_abs (f := fun x : ℝ => Real.exp (-d * x)),
    integral_exp_mul_Ioi (a := -d) (by linarith : -d < 0) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

private theorem integral_centered_abs_exp_tail {d : ℝ} (hd : 0 < d) :
    (∫ t : ℝ, |t| * Real.exp (-d * |t|)) = 2 / d ^ 2 := by
  rw [integral_comp_abs (f := fun x : ℝ => x * Real.exp (-d * x))]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := d)
    (by norm_num) hd
  norm_num [Real.rpow_two, Real.Gamma_nat_eq_factorial, neg_mul] at h
  have h' : (∫ x : ℝ in Ioi 0, x * Real.exp (-d * x)) = 1 / d ^ 2 := by
    simpa only [neg_mul, one_div] using h
  rw [h']
  ring

private theorem centered_remainder_nonneg (u : ℝ) :
    0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]

/-- The centered exponential remainder is integrable under the original
normalized physical time law throughout its correct exponential strip. -/
theorem sechTime_centeredExp_integrable {β c : ℝ} (hβ : 0 < β)
    (hc : 0 ≤ c) (hbc : β * c < 2 * Real.pi) :
    Integrable (fun t : ℝ => 2 * sechTimeDensity β t *
      (Real.exp (c * |t|) - 1 - c * |t|)) := by
  have hdom := sechTime_expMoment_integrable hβ hbc
  apply hdom.mono_nonneg
  · have hcont : Continuous (fun t : ℝ => Real.exp (c * |t|) - 1 - c * |t|) := by
      fun_prop
    exact (((sechTimeDensity_continuous hβ).const_mul 2).mul hcont).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => mul_nonneg
      (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
      (centered_remainder_nonneg _)
  · exact Filter.Eventually.of_forall fun t =>
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hc (abs_nonneg t)])
        (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)

/-- A quadratic-in-rate scalar source-time bound, including `c=0`. -/
theorem integral_sechTime_centeredExp_le {β c : ℝ} (hβ : 0 < β)
    (hc : 0 ≤ c) (hbc : β * c < 2 * Real.pi) :
    (∫ t : ℝ, 2 * sechTimeDensity β t *
      (Real.exp (c * |t|) - 1 - c * |t|)) ≤
      2 * β ^ 2 * c ^ 2 / (Real.pi ^ 2 * (2 * Real.pi - β * c)) := by
  let d := 2 * Real.pi / β
  have hd : 0 < d := div_pos (by positivity) hβ
  have hdc : 0 < d - c := by
    dsimp only [d]
    apply sub_pos.mpr
    exact (lt_div_iff₀ hβ).mpr (by nlinarith)
  let f := fun t : ℝ => 2 * sechTimeDensity β t *
    (Real.exp (c * |t|) - 1 - c * |t|)
  let q := fun t : ℝ => (4 / β) *
    (Real.exp (-(d-c) * |t|) - Real.exp (-d * |t|) -
      c * (|t| * Real.exp (-d * |t|)))
  have hf : Integrable f := sechTime_centeredExp_integrable hβ hc hbc
  have hq : Integrable q :=
    (((centered_exp_tail_integrable hdc).sub (centered_exp_tail_integrable hd)).sub
      ((centered_abs_exp_tail_integrable hd).const_mul c)).const_mul (4 / β)
  have hbound (t : ℝ) : f t ≤ q t := by
    have hp := mul_le_mul_of_nonneg_right (sechTimeDensity_le_exp_neg hβ t)
      (centered_remainder_nonneg (c * |t|))
    have he : Real.exp (-d * |t|) * Real.exp (c * |t|) =
        Real.exp (-(d-c)*|t|) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [f, q]
    calc
      _ ≤ 2 * ((2/β)*Real.exp (-d*|t|)*
          (Real.exp (c*|t|)-1-c*|t|)) := by
        have h := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)
        dsimp only [d] at *
        nlinarith only [h]
      _ = _ := by rw [← he]; ring
  have hval : (∫ t : ℝ, q t) =
      2 * β ^ 2 * c ^ 2 / (Real.pi ^ 2 * (2 * Real.pi - β * c)) := by
    have hi1 : Integrable (fun t : ℝ => Real.exp (-(d-c) * |t|) - Real.exp (-d * |t|)) :=
      (centered_exp_tail_integrable hdc).sub (centered_exp_tail_integrable hd)
    have hi2 : Integrable (fun t : ℝ => c * (|t| * Real.exp (-d * |t|))) :=
      (centered_abs_exp_tail_integrable hd).const_mul c
    dsimp only [q]
    rw [integral_const_mul, integral_sub hi1 hi2,
      integral_sub (centered_exp_tail_integrable hdc) (centered_exp_tail_integrable hd),
      integral_const_mul, integral_centered_exp_tail hdc, integral_centered_exp_tail hd,
      integral_centered_abs_exp_tail hd]
    dsimp only [d]
    have hβ0 := ne_of_gt hβ
    have hπ0 := ne_of_gt Real.pi_pos
    have hden : 2 * Real.pi - β * c ≠ 0 := ne_of_gt (sub_pos.mpr hbc)
    field_simp
    ring
  exact (integral_mono hf hq hbound).trans_eq hval

/-- Squaring a positive exponential increment is dominated by a centered
increment at twice the rate, before integrating. -/
theorem exp_increment_sq_le_centered_double (u : ℝ) :
    (Real.exp u - 1) ^ 2 ≤ Real.exp (2 * u) - 1 - 2 * u := by
  have he : Real.exp (2*u) = Real.exp u ^ 2 := by
    rw [show 2*u=u+u by ring, Real.exp_add, pow_two]
  rw [he]
  nlinarith [Real.add_one_le_exp u]

/-- The squared increment is integrable in the squared-gradient strip. -/
theorem sechTime_expIncrementSq_integrable {β κ : ℝ} (hβ : 0 < β)
    (hκ : 0 ≤ κ) (hbk : β * κ < Real.pi) :
    Integrable (fun t : ℝ => 2 * sechTimeDensity β t *
      (Real.exp (κ * |t|) - 1) ^ 2) := by
  have hdom := sechTime_centeredExp_integrable (c := 2*κ) hβ (by positivity) (by nlinarith)
  apply hdom.mono_nonneg
  · have hcont : Continuous (fun t : ℝ => (Real.exp (κ * |t|) - 1) ^ 2) := by
      fun_prop
    exact (((sechTimeDensity_continuous hβ).const_mul 2).mul hcont).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => mul_nonneg
      (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le) (sq_nonneg _)
  · exact Filter.Eventually.of_forall fun t => by
      have h := mul_le_mul_of_nonneg_left (exp_increment_sq_le_centered_double (κ*|t|))
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sechTimeDensity_pos hβ t).le)
      simpa only [mul_assoc] using h

/-- Quadratic scalar moment for a complete filtered gradient's first increment. -/
theorem integral_sechTime_expIncrementSq_le {β κ : ℝ} (hβ : 0 < β)
    (hκ : 0 ≤ κ) (hbk : β * κ < Real.pi) :
    (∫ t : ℝ, 2 * sechTimeDensity β t * (Real.exp (κ * |t|) - 1) ^ 2) ≤
      4 * (β * κ) ^ 2 / (Real.pi ^ 2 * (Real.pi - β * κ)) := by
  have h := integral_mono (sechTime_expIncrementSq_integrable hβ hκ hbk)
    (sechTime_centeredExp_integrable (c := 2*κ) hβ (by positivity) (by nlinarith))
    (fun t => by
      have h := mul_le_mul_of_nonneg_left (exp_increment_sq_le_centered_double (κ*|t|))
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sechTimeDensity_pos hβ t).le)
      simpa only [mul_assoc] using h)
  refine h.trans ?_
  have hb := integral_sechTime_centeredExp_le (c := 2*κ) hβ (by positivity) (by nlinarith)
  convert hb using 1
  have hp := ne_of_gt Real.pi_pos
  have hd := ne_of_gt (sub_pos.mpr hbk)
  field_simp
  ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
