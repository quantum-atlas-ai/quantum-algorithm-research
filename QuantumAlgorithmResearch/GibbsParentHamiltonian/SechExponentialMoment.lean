module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechMoment
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Exponential moment bound for the physical sech time density

The original density has mass one half. For `β > 0`, `c ≥ 0` with `β * c < 2 * π`,
the normalized density `2 * sechTimeDensity β` has a finite exponential moment
`∫ 2 * sechTimeDensity β t * exp (c * |t|) ≤ 8 / (2 * π - β * c)`.

The proof uses the pointwise bound `sechTimeDensity β t ≤ (2 / β) * exp (-(2 * π / β) * |t|)`
from `cosh x ≥ exp |x| / 2` (with `cosh` even), then integrates the exact exponential tail
`exp (-(2 * π / β - c) * |t|)` whose total mass is `2 / d` for `d > 0`.
The consumer corollary with `c = 2 * κ` reads `≤ 4 / (π - β * κ)`.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The exponential half-mass bound: `cosh x ≥ exp |x| / 2`. -/
private theorem exp_abs_half_le_cosh (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x := by
  have hdef : Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 := Real.cosh_eq x
  rcases abs_cases x with h | h
  · rw [h.1, hdef]
    linarith [Real.exp_pos (-x)]
  · rw [h.1, hdef]
    linarith [Real.exp_pos x]

/-- Pointwise exponential decay of the physical density, via the evenness of `cosh`. -/
theorem sechTimeDensity_le_exp_neg {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    sechTimeDensity β t ≤ (2 / β) * Real.exp (-(2 * Real.pi / β) * |t|) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hy : |2 * Real.pi * t / β| = 2 * Real.pi * |t| / β := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hβ]
  have key : Real.exp (2 * Real.pi * |t| / β) / 2 ≤ Real.cosh (2 * Real.pi * t / β) := by
    have h1 := exp_abs_half_le_cosh (2 * Real.pi * t / β)
    rwa [hy] at h1
  have hC : 0 < Real.cosh (2 * Real.pi * t / β) := Real.cosh_pos _
  have hE : 0 < Real.exp (2 * Real.pi * |t| / β) := Real.exp_pos _
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hE0 : Real.exp (2 * Real.pi * |t| / β) ≠ 0 := ne_of_gt hE
  have hC0 : Real.cosh (2 * Real.pi * t / β) ≠ 0 := ne_of_gt hC
  unfold sechTimeDensity
  rw [show -(2 * Real.pi / β) * |t| = -(2 * Real.pi * |t| / β) by ring, Real.exp_neg]
  field_simp
  nlinarith [key, hβ, hE, hC]

/-- Pointwise growth bound for the weighted normalized density. -/
theorem two_mul_sechTimeDensity_mul_exp_le {β c : ℝ} (hβ : 0 < β) (t : ℝ) :    2 * sechTimeDensity β t * Real.exp (c * |t|) ≤
      (4 / β) * Real.exp (-(2 * Real.pi / β - c) * |t|) := by
  have h1 : 2 * sechTimeDensity β t ≤ 2 * ((2 / β) *
      Real.exp (-(2 * Real.pi / β) * |t|)) :=
    mul_le_mul_of_nonneg_left (sechTimeDensity_le_exp_neg hβ t) (by norm_num : (0 : ℝ) ≤ 2)
  have hpos : 0 ≤ Real.exp (c * |t|) := Real.exp_nonneg _
  have hrw : 2 * ((2 / β) * Real.exp (-(2 * Real.pi / β) * |t|)) * Real.exp (c * |t|)
      = (4 / β) * (Real.exp (-(2 * Real.pi / β) * |t|) * Real.exp (c * |t|)) := by
    ring
  have he : Real.exp (-(2 * Real.pi / β) * |t|) * Real.exp (c * |t|)
      = Real.exp (-(2 * Real.pi / β - c) * |t|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc 2 * sechTimeDensity β t * Real.exp (c * |t|)
      ≤ 2 * ((2 / β) * Real.exp (-(2 * Real.pi / β) * |t|)) * Real.exp (c * |t|) :=
        mul_le_mul_of_nonneg_right h1 hpos
    _ = (4 / β) * (Real.exp (-(2 * Real.pi / β) * |t|) * Real.exp (c * |t|)) := hrw
    _ = (4 / β) * Real.exp (-(2 * Real.pi / β - c) * |t|) := by rw [he]

/-- Positivity of the decay rate under `β * c < 2 * π`. -/
private theorem sub_pos_of_mul_lt {β c : ℝ} (hβ : 0 < β) (hbc : β * c < 2 * Real.pi) :
    0 < 2 * Real.pi / β - c := by
  have hrw : 2 * Real.pi / β - c = (2 * Real.pi - β * c) / β := by
    field_simp
  rw [hrw]
  exact div_pos (by linarith) hβ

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

/-- Finiteness of the exponential moment, derived rather than assumed. -/
theorem sechTime_expMoment_integrable {β c : ℝ} (hβ : 0 < β)
    (hbc : β * c < 2 * Real.pi) :
    Integrable (fun t : ℝ => 2 * sechTimeDensity β t * Real.exp (c * |t|)) := by
  have hd : 0 < 2 * Real.pi / β - c := sub_pos_of_mul_lt hβ hbc
  have hg := exp_neg_abs_integrable hd
  refine (hg.const_mul (4 / β)).mono_nonneg ?_ ?_ ?_
  · exact (((sechTimeDensity_continuous hβ).const_mul 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t =>
      mul_nonneg (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
        (Real.exp_nonneg _)
  · exact Filter.Eventually.of_forall fun t =>
      two_mul_sechTimeDensity_mul_exp_le hβ t

/-- The exact source-time exponential moment bound. -/
theorem integral_sechTime_expMoment_le {β c : ℝ} (hβ : 0 < β)
    (hbc : β * c < 2 * Real.pi) :
    (∫ t : ℝ, 2 * sechTimeDensity β t * Real.exp (c * |t|)) ≤
      8 / (2 * Real.pi - β * c) := by
  have hd : 0 < 2 * Real.pi / β - c := sub_pos_of_mul_lt hβ hbc
  have hint := sechTime_expMoment_integrable hβ hbc
  have hdom := (exp_neg_abs_integrable hd).const_mul (4 / β)
  have hne : (2 : ℝ) * Real.pi - β * c ≠ 0 := by linarith
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hfin : (4 / β) * (2 / (2 * Real.pi / β - c)) = 8 / (2 * Real.pi - β * c) := by
    field_simp
    ring
  calc (∫ t : ℝ, 2 * sechTimeDensity β t * Real.exp (c * |t|))
      ≤ ∫ t : ℝ, (4 / β) * Real.exp (-(2 * Real.pi / β - c) * |t|) :=
        integral_mono hint hdom (fun t => two_mul_sechTimeDensity_mul_exp_le hβ t)
    _ = (4 / β) * (2 / (2 * Real.pi / β - c)) := by
        rw [integral_const_mul, integral_exp_neg_abs hd]
    _ = 8 / (2 * Real.pi - β * c) := hfin

/-- Consumer form with growth rate `2 * κ`: bound `4 / (π - β * κ)`. -/
theorem integral_sechTime_twoKappa_le {β κ : ℝ} (hβ : 0 < β)
    (hbk : β * κ < Real.pi) :
    (∫ t : ℝ, 2 * sechTimeDensity β t * Real.exp (2 * κ * |t|)) ≤
      4 / (Real.pi - β * κ) := by
  have hbc : β * (2 * κ) < 2 * Real.pi := by
    rw [show β * (2 * κ) = 2 * (β * κ) by ring]
    nlinarith [hbk]
  have hmain := integral_sechTime_expMoment_le (c := 2 * κ) hβ hbc
  have hne : Real.pi - β * κ ≠ 0 := by
    linarith [Real.pi_pos]
  have hdiv : (8 : ℝ) / (2 * Real.pi - β * (2 * κ))
      = 4 / (Real.pi - β * κ) := by
    rw [show (2 : ℝ) * Real.pi - β * (2 * κ) = 2 * (Real.pi - β * κ) by ring]
    field_simp
    ring
  rw [hdiv] at hmain
  exact hmain

end QuantumAlgorithmResearch.GibbsParentHamiltonian
