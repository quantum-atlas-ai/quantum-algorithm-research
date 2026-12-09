module

public import QuantumAlgorithmResearch.QlsParallelDepth.FourierMass
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

The tent on the unit circle is the normalized autocorrelation of an arc.
Cross Parseval therefore identifies its pointwise series with the squared
box coefficients already used by the scheduled filter.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.PeriodicTent

open FourierMass

local instance unitPeriod : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The unit-period triangle of height one and given fractional half width. -/
noncomputable def tent (h : ℝ) (x : AddCircle (1 : ℝ)) : ℝ :=
  max 0 (1 - ‖x‖ / h)

/-- Every unit-circle monomial has unit modulus and is multiplicative under translation. -/
theorem character_add (k : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier k (x + y) = fourier k x * fourier k y := by
  rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

private noncomputable def arcBox (h : ℝ) : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIoc 1 0 (box h)

/-- The lifted indicator is measured by its fundamental representative. -/
private theorem arcBox_measurable (h : ℝ) : Measurable (arcBox h) := by
  apply (measurable_const.indicator measurableSet_Ioc).comp
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable

private theorem arcBox_memLp (h : ℝ) :
    MemLp (arcBox h) 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  apply MemLp.of_bound (arcBox_measurable h).aestronglyMeasurable 1
  apply ae_of_all
  intro x
  change ‖box h ((AddCircle.equivIoc 1 0 x).val)‖ ≤ 1
  by_cases hx : ((AddCircle.equivIoc 1 0 x).val) ∈ Ioc (0 : ℝ) h <;> simp [box, hx]

/-- Translating the arc by x multiplies its k-th coefficient by the opposite character. -/
private theorem translated_coeff (h : ℝ) (x : AddCircle (1 : ℝ)) (k : ℤ) :
    fourierCoeff (fun t => arcBox h (t - x)) k = fourier (-k) x * fourierCoeff (arcBox h) k := by
  unfold fourierCoeff
  rw [← integral_add_right_eq_self (μ := AddCircle.haarAddCircle) _ x, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [add_sub_cancel_right, character_add, smul_eq_mul, smul_eq_mul]
  ring

private theorem L2_coeff {f : AddCircle (1 : ℝ) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) (k : ℤ) :
    fourierBasis.repr (hf.toLp f) k = fourierCoeff f k := by
  rw [fourierBasis_repr]
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with t ht
  rw [ht]

private theorem correlation_hasSum (h : ℝ) (x : AddCircle (1 : ℝ)) :
    HasSum (fun k : ℤ => (boxWeight h k : ℂ) * fourier k x)
      ((∫ t, star (arcBox h (t - x)) * arcBox h t ∂AddCircle.haarAddCircle) / (h : ℂ)) := by
  let B := arcBox h
  let S := fun t : AddCircle (1 : ℝ) => B (t - x)
  have hB : MemLp B 2 AddCircle.haarAddCircle := arcBox_memLp h
  have hS : MemLp S 2 AddCircle.haarAddCircle := by
    simpa only [S, sub_eq_add_neg, Function.comp_def] using
      hB.comp_measurePreserving (measurePreserving_add_right AddCircle.haarAddCircle (-x))
  let b := hB.toLp B
  let s := hS.toLp S
  have hsum := (innerSL ℂ s).hasSum (hasSum_fourier_series_L2 b)
  have hint : ⟪s, b⟫_ℂ = ∫ t, star (S t) * B t ∂AddCircle.haarAddCircle := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hS, MemLp.coeFn_toLp hB] with t hst hbt
    change ⟪(hS.toLp S) t, (hB.toLp B) t⟫_ℂ = _
    rw [hst, hbt, RCLike.inner_apply', Complex.star_def]
  have hc (k : ℤ) : (innerSL ℂ s) (fourierCoeff b k • fourierLp 2 k) =
      (‖fourierCoeff B k‖ ^ 2 : ℝ) * fourier k x := by
    change ⟪s, fourierCoeff b k • fourierLp 2 k⟫_ℂ = _
    rw [inner_smul_right, ← coe_fourierBasis, ← inner_conj_symm,
      ← fourierBasis.repr_apply_apply, ← fourierBasis_repr, L2_coeff hB, L2_coeff hS,
      translated_coeff, map_mul, ← fourier_neg, neg_neg, ← mul_assoc]
    rw [mul_comm (fourierCoeff B k) (fourier k x), mul_assoc,
      mul_comm (fourierCoeff B k) (starRingEnd ℂ (fourierCoeff B k)), Complex.conj_mul']
    simp only [Complex.ofReal_pow]
    ring
  change HasSum (fun k => (innerSL ℂ s) (fourierCoeff b k • fourierLp 2 k)) ⟪s, b⟫_ℂ at hsum
  rw [hint] at hsum
  simp_rw [hc] at hsum
  have hcoeff (k : ℤ) :
      fourierCoeff B k = fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (box h) k :=
    by simpa only [B, arcBox, zero_add] using
      (fourierCoeff_liftIoc_eq (T := (1 : ℝ)) (a := (0 : ℝ)) (box h) k)
  simpa only [S, B, hcoeff, boxWeight, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow, mul_right_comm] using hsum.div_const (h : ℂ)

private theorem coe_injective_within_one {a b : ℝ} (hab : |a - b| < 1)
    (h : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))) : a = b := by
  have hmin₁ := min_le_left a b
  have hmin₂ := min_le_right a b
  have ha : a ∈ Ico (min a b) (min a b + (1 : ℝ)) := by
    refine ⟨hmin₁, ?_⟩
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith [(abs_lt.mp hab).2]
  have hb : b ∈ Ico (min a b) (min a b + (1 : ℝ)) := by
    refine ⟨hmin₂, ?_⟩
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      linarith [(abs_lt.mp hab).1]
    · rw [min_eq_right h]
      linarith
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico ha hb).1 h

private theorem arcBox_local (h v : ℝ) (hh : h ≤ 1 / 2)
    (hv : -(1 / 2 : ℝ) < v) (hv' : v < h + 1 / 2) :
    arcBox h (v : AddCircle (1 : ℝ)) = box h v := by
  let y := (AddCircle.equivIoc (1 : ℝ) 0 (v : AddCircle (1 : ℝ))).val
  have hy : y ∈ Ioc (0 : ℝ) 1 := by
    simpa [y] using (AddCircle.equivIoc (1 : ℝ) 0 (v : AddCircle (1 : ℝ))).property
  have he : (y : AddCircle (1 : ℝ)) = (v : AddCircle (1 : ℝ)) := AddCircle.coe_equivIoc
  change box h y = box h v
  by_cases hvb : v ∈ Ioc (0 : ℝ) h
  · have hvi : v ∈ Ioc (0 : ℝ) (0 + 1) := by
      exact ⟨hvb.1, by linarith [hvb.2]⟩
    rw [show y = v from (AddCircle.coe_eq_coe_iff_of_mem_Ioc (by simpa using hy) hvi).1 he]
  · have hyb : y ∉ Ioc (0 : ℝ) h := by
      intro hmem
      have hdist : |y - v| < 1 := by
        apply abs_lt.mpr
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      exact hvb (coe_injective_within_one hdist he ▸ hmem)
    simp [box, hyb, hvb]

private theorem correlation_eq_tent (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (x : AddCircle (1 : ℝ)) :
    ((∫ t, star (arcBox h (t - x)) * arcBox h t ∂AddCircle.haarAddCircle) / (h : ℂ)) =
      (tent h x : ℂ) := by
  let y := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) x).val
  have hy : y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
    have hy' := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) x).property
    convert hy' using 1
    norm_num
  have he : (y : AddCircle (1 : ℝ)) = x := AddCircle.coe_equivIoc
  have hr : ‖x‖ = |y| := he ▸ (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).2
    (by norm_num; exact abs_le.mpr ⟨hy.1.le, hy.2⟩)
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← hvol, ← AddCircle.intervalIntegral_preimage _ 0, zero_add,
    intervalIntegral.integral_of_le zero_le_one]
  have hf : (fun t : ℝ => star (arcBox h ((t : AddCircle (1 : ℝ)) - x)) *
      arcBox h (t : AddCircle (1 : ℝ))) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (Ioc 0 h ∩ Ioc y (h + y)).indicator (fun _ => (1 : ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [show arcBox h (t : AddCircle (1 : ℝ)) = box h t from
      AddCircle.liftIoc_coe_apply (by simpa only [zero_add] using ht)]
    by_cases hb : t ∈ Ioc (0 : ℝ) h
    · have hy1 : -(1 / 2 : ℝ) < t - y := by linarith [hb.1, hy.2]
      have hy2 : t - y < h + 1 / 2 := by linarith [hb.2, hy.1]
      rw [← he, ← AddCircle.coe_sub, arcBox_local h _ hh' hy1 hy2]
      have hi : t - y ∈ Ioc (0 : ℝ) h ↔ t ∈ Ioc y (h + y) := by
        simp only [mem_Ioc]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hj : t ∈ Ioc y (h + y)
      · simp [box, hb, hj, hi.2 hj]
      · simp [box, hb, hj, hi.not.mpr hj]
    · simp [box, hb]
  rw [integral_congr_ae hf, integral_indicator (measurableSet_Ioc.inter measurableSet_Ioc),
    Measure.restrict_restrict (measurableSet_Ioc.inter measurableSet_Ioc)]
  have hs : Ioc 0 h ∩ Ioc y (h + y) ⊆ Ioc (0 : ℝ) 1 :=
    Set.inter_subset_left.trans (Ioc_subset_Ioc_right (by linarith))
  rw [Set.inter_eq_left.mpr hs, Ioc_inter_Ioc, integral_const, measureReal_def, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc,
    ENNReal.toReal_ofReal', Complex.real_smul, mul_one, tent, hr]
  rw [← Complex.ofReal_div]
  congr 1
  rw [max_comm (min h (h + y) - max 0 y) 0]
  rw [← max_div_div_right hh.le, zero_div, sub_div]
  congr 1
  by_cases hy0 : 0 ≤ y
  · rw [max_eq_right hy0, min_eq_left (by linarith), abs_of_nonneg hy0, div_self hh.ne']
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_neg (by linarith), add_div, div_self hh.ne',
      zero_div, sub_zero, neg_div]
    ring

/-- The exact squared-sinc Fourier series sums to the compact periodic tent. -/
theorem tent_hasSum (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 2) (x : AddCircle (1 : ℝ)) :
    HasSum (fun k : ℤ => (boxWeight h k : ℂ) * fourier k x) (tent h x : ℂ) := by
  rw [← correlation_eq_tent h hh hh' x]
  exact correlation_hasSum h x

end QuantumAlgorithmResearch.QlsParallelDepth.PeriodicTent
