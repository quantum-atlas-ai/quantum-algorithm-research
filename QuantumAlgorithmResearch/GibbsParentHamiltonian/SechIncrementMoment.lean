module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechExponentialMoment
public import Mathlib.MeasureTheory.Measure.MeasureSpace

@[expose] public section

/-!
# Normalized sech exponential moments with the baseline retained

Integrate the positive exponential increment against the actual source
measure, rather than bounding the entire mass by its exponential envelope.
The estimate equals one at zero growth rate and introduces no spectral
or model hypothesis. This is a scalar source-time bound, not by itself a
physical parent comparison.
-/
open MeasureTheory Set Filter Topology
open scoped Real
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Integrability of the even exponential tail on the whole line. -/
private theorem exp_neg_abs_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (fun t : ℝ => Real.exp (-d * |t|)) := by
  have hIoi : IntegrableOn (fun t : ℝ => Real.exp (-d * |t|)) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 hd).congr_fun ?_ measurableSet_Ioi
    intro x hx
    show Real.exp (-d * x) = Real.exp (-d * |x|)
    rw [abs_of_pos hx]
  have hIic : IntegrableOn (fun t : ℝ => Real.exp (-d * |t|)) (Iic 0) := by
    have m : MeasurableEmbedding (fun x : ℝ => -x) :=
      (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    refine (m.integrableOn_map_iff (f := fun x : ℝ => Real.exp (-d * |x|))
      (s := Iic (0 : ℝ)) (μ := volume)).mpr ?_
    simp only [Function.comp_def, abs_neg, Set.neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi
      (f := fun x : ℝ => Real.exp (-d * |x|)) (b := 0)).mpr hIoi
  have hunion : IntegrableOn (fun t : ℝ => Real.exp (-d * |t|)) (Iic 0 ∪ Ioi 0) :=
    hIic.union hIoi
  rw [Iic_union_Ioi, integrableOn_univ] at hunion
  exact hunion

/-- Exact half-line integral of the exponential tail, via the pinned Mathlib identity
`integral_exp_mul_Ioi`. -/
private theorem integral_exp_neg_Ioi_zero {d : ℝ} (hd : 0 < d) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-d * x) = 1 / d := by
  rw [integral_exp_mul_Ioi (a := -d) (by linarith : -d < 0) 0,
    show -d * (0 : ℝ) = 0 by ring, Real.exp_zero]
  field_simp

/-- Exact total mass of the even exponential tail: `∫ exp (-d * |t|) = 2 / d`. -/
private theorem integral_exp_neg_abs {d : ℝ} (hd : 0 < d) :
    ∫ t : ℝ, Real.exp (-d * |t|) = 2 / d := by
  rw [integral_comp_abs (f := fun x : ℝ => Real.exp (-d * x)),
    integral_exp_neg_Ioi_zero hd]
  ring

/-- Integrating the increment keeps the exact mass-one baseline. -/
theorem integral_sechTime_expMoment_le_one_add {β c : ℝ} (hβ : 0 < β)
    (hc : 0 ≤ c) (hbc : β * c < 2 * Real.pi) :
    (∫ t : ℝ, 2 * sechTimeDensity β t * Real.exp (c * |t|)) ≤
      1 + 4 * β * c / (Real.pi * (2 * Real.pi - β * c)) := by
  let d := 2 * Real.pi / β
  have hd : 0 < d := div_pos (by positivity) hβ
  have hdc : 0 < d - c := by
    dsimp only [d]
    apply sub_pos.mpr
    exact (lt_div_iff₀ hβ).mpr (by nlinarith)
  have hi := sechTime_expMoment_integrable hβ hbc
  have hb : Integrable (fun t : ℝ => 2 * sechTimeDensity β t) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      (sechTime_expMoment_integrable (c := 0) hβ (by simpa only [mul_zero] using mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos))
  have hmass : (∫ t : ℝ, 2 * sechTimeDensity β t) = 1 := by
    rw [integral_const_mul, integral_sechTimeDensity hβ]
    norm_num
  let f := fun t : ℝ => 2 * sechTimeDensity β t * (Real.exp (c * |t|) - 1)
  let q := fun t : ℝ => (4 / β) * (Real.exp (-(d-c) * |t|) - Real.exp (-d * |t|))
  have hf : Integrable f := by
    exact (hi.sub hb).congr (Filter.Eventually.of_forall fun t => by
      dsimp only [f, Pi.sub_apply]
      ring)
  have hq : Integrable q := ((exp_neg_abs_integrable hdc).sub (exp_neg_abs_integrable hd)).const_mul _
  have hbound (t : ℝ) : f t ≤ q t := by
    have hp := mul_le_mul_of_nonneg_right
      (sechTimeDensity_le_exp_neg hβ t)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc (abs_nonneg t))))
    have hp2 := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)
    have he : Real.exp (-d * |t|) * Real.exp (c * |t|) = Real.exp (-(d-c)*|t|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [f, q]
    change 2 * sechTimeDensity β t * (Real.exp (c*|t|)-1) ≤ _
    calc
      _ ≤ 2 * ((2/β)*Real.exp (-d*|t|)*(Real.exp (c*|t|)-1)) := by
        dsimp only [d] at *
        nlinarith only [hp2]
      _ = _ := by rw [← he]; ring
  have hval : (∫ t : ℝ, q t) = 4 * β * c / (Real.pi * (2 * Real.pi - β * c)) := by
    dsimp only [q]
    rw [integral_const_mul, integral_sub (exp_neg_abs_integrable hdc) (exp_neg_abs_integrable hd),
      integral_exp_neg_abs hdc, integral_exp_neg_abs hd]
    dsimp only [d]
    have hβ0 := ne_of_gt hβ
    have hπ0 := ne_of_gt Real.pi_pos
    have hden : 2 * Real.pi - β * c ≠ 0 := ne_of_gt (sub_pos.mpr hbc)
    field_simp
    ring
  have heq : (∫ t : ℝ, 2 * sechTimeDensity β t * Real.exp (c*|t|)) = 1 + ∫ t, f t := by
    have he : (fun t : ℝ => 2 * sechTimeDensity β t * Real.exp (c*|t|)) =
        (fun t => 2 * sechTimeDensity β t + f t) := by
      funext t
      dsimp only [f]
      ring
    rw [he, integral_add hb hf, hmass]
  rw [heq]
  have h := (integral_mono hf hq hbound).trans_eq hval
  linarith

/-- Squared gradient-growth specialization, with exact baseline one. -/
theorem integral_sechTime_twoKappa_le_one_add {β κ : ℝ} (hβ : 0 < β)
    (hκ : 0 ≤ κ) (hbk : β * κ < Real.pi) :
    (∫ t : ℝ, 2 * sechTimeDensity β t * Real.exp (2 * κ * |t|)) ≤
      1 + 4 * (β * κ) / (Real.pi * (Real.pi - β * κ)) := by
  have h := integral_sechTime_expMoment_le_one_add (c := 2*κ) hβ (by positivity) (by nlinarith)
  convert h using 1
  congr 1
  have hπ0 := ne_of_gt Real.pi_pos
  have hd : Real.pi - β*κ ≠ 0 := ne_of_gt (sub_pos.mpr hbk)
  field_simp

end QuantumAlgorithmResearch.GibbsParentHamiltonian
