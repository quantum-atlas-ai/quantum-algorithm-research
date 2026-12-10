module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochPhysical
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochRaw

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Geometry of the continuous dispersion gap
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open scoped BigOperators

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private noncomputable def ramp (u h y : ℝ) : ℝ := max 0 (min h (y-u))

/-- Integrating a positive strip from the origin gives its clipped ramp. -/
private theorem integral_strip (u h y : ℝ) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    (∫ t in (0 : ℝ)..y, strip u (u+h) t) = ramp u h y := by
  rw [intervalIntegral.integral_of_le hy]
  change (∫ t in Set.Ioc 0 y, (Set.Ioc u (u+h)).indicator (1 : ℝ → ℝ) t) = _
  rw [integral_indicator_one measurableSet_Ioc, Measure.real,
    Measure.restrict_apply measurableSet_Ioc]
  have he : Set.Ioc u (u+h) ∩ Set.Ioc 0 y = Set.Ioc u (min (u+h) y) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,⟨_,h₄⟩⟩
      exact ⟨h₁,h₂,h₄⟩
    · rintro ⟨h₁,h₂,h₃⟩
      exact ⟨⟨h₁,h₂⟩,hu.trans_lt h₁,h₃⟩
  rw [he, Real.volume_Ioc]
  unfold ramp
  by_cases hw : u+h ≤ y
  · rw [min_eq_left hw, min_eq_left (by linarith : h ≤ y-u)]
    simp [ENNReal.toReal_ofReal', max_comm]
  · rw [min_eq_right (le_of_not_ge hw), min_eq_right (by linarith : y-u ≤ h)]
    rw [ENNReal.toReal_ofReal', max_comm]

/-- A bounded strip is integrable over any finite interval. -/
private theorem strip_intervalIntegrable (a b c e : ℝ) :
    IntervalIntegrable (strip c e) volume a b :=
  ⟨(intervalIntegrable_const (c := (1 : ℝ)) (a := a) (b := b) (μ := volume)).1.indicator measurableSet_Ioc,
   (intervalIntegrable_const (c := (1 : ℝ)) (a := a) (b := b) (μ := volume)).2.indicator measurableSet_Ioc⟩

/-- A negative strip makes no contribution on a positive integration interval. -/
private theorem negative_strip_zero (u h y : ℝ) (hu : 0 < u) (hy : 0 ≤ y) :
    (∫ t in (0 : ℝ)..y, strip (-u-h) (-u) t) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro t ht
  rw [Set.uIcc_of_le hy] at ht
  have h : t ∉ Set.Ioc (-u-h) (-u) := fun h => by linarith only [hu, ht.1, h.2]
  exact Set.indicator_of_notMem h _

private noncomputable def primitive {M : ℕ} (label : Option (Fin M)) (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, normalProfile label t - 3 / 2

/-- The marked primitive adds the low ramp and subtracts the high ramp. -/
private theorem primitive_mark {M : ℕ} (i : Fin M) (y : ℝ) (hy : 0 ≤ y) :
    primitive (some i) y = primitive (none : Option (Fin M)) y +
      ramp (lowStart i) (exchangeWidth M) y - ramp (lowStart i + 3/8) (exchangeWidth M) y := by
  let u := lowStart i
  let v := u+3/8
  let h := exchangeWidth M
  have hu : 0 < u := by have hl := (low_bounds i).1; dsimp [u]; linarith only [hl]
  have hv : 0 < v := by dsimp [v]; linarith only [hu]
  let f := fun t => normalProfile (none : Option (Fin M)) t - 3/2
  have hf : IntervalIntegrable f volume 0 y := by
    unfold f normalProfile
    exact (intervalIntegrable_const.sub (strip_intervalIntegrable _ _ _ _)).sub intervalIntegrable_const
  have h₁ := strip_intervalIntegrable 0 y u (u+h)
  have h₂ := strip_intervalIntegrable 0 y (-u-h) (-u)
  have h₃ := strip_intervalIntegrable 0 y v (v+h)
  have h₄ := strip_intervalIntegrable 0 y (-v-h) (-v)
  have he : (fun t => normalProfile (some i) t - 3/2) =
      (fun t => f t + strip u (u+h) t + strip (-u-h) (-u) t -
        strip v (v+h) t - strip (-v-h) (-v) t) := by
    funext t
    unfold f normalProfile
    dsimp only [u,v,h]
    ring
  unfold primitive
  rw [he, intervalIntegral.integral_sub (((hf.add h₁).add h₂).sub h₃) h₄,
    intervalIntegral.integral_sub ((hf.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (hf.add h₁) h₂, intervalIntegral.integral_add hf h₁,
    negative_strip_zero u h y hu hy, negative_strip_zero v h y hv hy,
    integral_strip u h y hu.le hy, integral_strip v h y hv.le hy]
  ring

/-- The empty primitive is a negative triangle across the half cell. -/
private theorem primitive_empty {M : ℕ} (y : ℝ) (hy : 0 ≤ y) :
    primitive (none : Option (Fin M)) y = -min y (1/2-y) / 2 := by
  by_cases h : y ≤ 1/4
  · rw [primitive, empty_primitive_low M hy h, min_eq_left (by linarith)]
  · rw [primitive, empty_primitive_high M (by linarith), min_eq_right (by linarith)]
    ring

/-- Only the two positive exchange strips contribute in the positive half. -/
public theorem profile_pos_half {M : ℕ} (i : Fin M) (y : ℝ) (hy : 0 ≤ y) :
    normalProfile (some i) y =
      normalProfile (none : Option (Fin M)) y +
      strip (lowStart i) (lowStart i + exchangeWidth M) y -
      strip (lowStart i + 3/8) (lowStart i + 3/8 + exchangeWidth M) y := by
  have hl := (low_bounds i).1
  simp only [normalProfile, strip]
  rw [Set.indicator_of_notMem (s := Set.Ioc (-lowStart i - exchangeWidth M) (-lowStart i))
      (show y ∉ Set.Ioc (-lowStart i - exchangeWidth M) (-lowStart i) from
        fun h => by linarith only [h.2, hl, hy]),
    Set.indicator_of_notMem (s := Set.Ioc (-(lowStart i+3/8) - exchangeWidth M) (-(lowStart i+3/8)))
      (show y ∉ Set.Ioc (-(lowStart i+3/8) - exchangeWidth M) (-(lowStart i+3/8)) from
        fun h => by linarith only [h.2, hl, hy])]
  ring

/-- The primitive's shift is limited by the strip width and the distances to both ends. -/
private theorem ramp_difference_bounds (u h y : ℝ) (hu : 0 ≤ u) (hh : 0 ≤ h)
    (hupper : u + 3/8 + h ≤ 1/2) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    let change := ramp u h y - ramp (u+3/8) h y
    0 ≤ change ∧ change ≤ h ∧ change ≤ y ∧ change ≤ 1/2-y := by
  let lo := ramp u h y
  let hi := ramp (u+3/8) h y
  have hlo₁ : lo ≤ h := max_le hh (min_le_left _ _)
  have hlo₂ : lo ≤ y := max_le hy ((min_le_right _ _).trans (sub_le_self _ hu))
  have hhi₁ : 0 ≤ hi := le_max_left _ _
  have hor : hi ≤ lo := max_le_max_left _ (min_le_min_left h (by linarith))
  have hup : h - hi ≤ 1/2-y := by
    by_cases hcase : h ≤ y-(u+3/8)
    · change h - max 0 (min h (y-(u+3/8))) ≤ 1/2-y
      rw [min_eq_left hcase, max_eq_right hh]
      linarith only [hy']
    · have hpoint : y-(u+3/8) ≤ hi :=
        (le_of_eq (min_eq_right (le_of_not_ge hcase)).symm).trans (le_max_right _ _)
      linarith only [hpoint, hupper]
  exact ⟨sub_nonneg.mpr hor, by linarith only [hlo₁, hhi₁], by linarith only [hlo₂, hhi₁],
    by linarith only [hup, hlo₁]⟩

/-- The exchange cannot increase the squared primitive on the positive half. -/
private theorem primitive_sq_mark_le {M : ℕ} (i : Fin M) (y : ℝ)
    (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    primitive (some i) y ^ 2 ≤ primitive (none : Option (Fin M)) y ^ 2 := by
  obtain ⟨hl, hr⟩ := low_bounds i
  obtain ⟨h₁, _, h₃, h₄⟩ := ramp_difference_bounds (lowStart i) (exchangeWidth M) y
    (by linarith) (width_pos i).le (by linarith) hy hy'
  change 0 ≤ ramp (lowStart i) (exchangeWidth M) y -
    ramp (lowStart i + 3/8) (exchangeWidth M) y at h₁
  change ramp (lowStart i) (exchangeWidth M) y - ramp (lowStart i + 3/8) (exchangeWidth M) y ≤ y at h₃
  change ramp (lowStart i) (exchangeWidth M) y - ramp (lowStart i + 3/8) (exchangeWidth M) y ≤ 1/2-y at h₄
  have hmin := le_min h₃ h₄
  have he := primitive_empty (M := M) y hy
  have hf := primitive_mark i y hy
  have hcomp : primitive (none : Option (Fin M)) y ≤ primitive (some i) y ∧
      primitive (some i) y ≤ -(primitive (none : Option (Fin M)) y) := by
    constructor <;> linarith only [he,hf,h₁,hmin]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hcomp.1) (sub_nonneg.mpr hcomp.2)]

/-- The half-open strip indicator is measurable. -/
private theorem strip_measurable (u v : ℝ) : Measurable (strip u v) :=
  measurable_const.indicator measurableSet_Ioc

/-- The coefficient is a finite combination of measurable strip indicators. -/
private theorem profile_measurable {M : ℕ} (label : Option (Fin M)) :
    Measurable (normalProfile label) := by
  cases label with
  | none => exact measurable_const.sub (strip_measurable _ _)
  | some i =>
    exact (((((measurable_const.sub (strip_measurable _ _)).add (strip_measurable _ _)).add
      (strip_measurable _ _)).sub (strip_measurable _ _)).sub (strip_measurable _ _))

/-- A strip indicator has nonnegative values. -/
private theorem strip_nonneg (u v y : ℝ) : 0 ≤ strip u v y := by
  by_cases h : y ∈ Set.Ioc u v <;> simp [strip, h]

/-- The empty half-cell conductivity lies between one and two. -/
private theorem empty_bounds (M : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    1 ≤ normalProfile (none : Option (Fin M)) y ∧ normalProfile (none : Option (Fin M)) y ≤ 2 := by
  by_cases h : y ≤ 1 / 4
  · rw [normalEmpty_low M ⟨by linarith, h⟩]
    norm_num
  · rw [normalEmpty_high M (lt_of_not_ge h)]
    norm_num

/-- The exchange decreases the coefficient on the positive high strip. -/
private theorem high_strip_values {M : ℕ} (i : Fin M) (y : ℝ)
    (hy : y ∈ Set.Ioc (lowStart i + 3/8) (lowStart i + 3/8 + exchangeWidth M)) :
    normalProfile (none : Option (Fin M)) y = 2 ∧ normalProfile (some i) y = 1 := by
  obtain ⟨hl,hr⟩ := low_bounds i
  have hpos : 0 ≤ y := by linarith only [hl,hy.1]
  have heq := normalEmpty_high M (by linarith only [hl, hy.1] : (1 : ℝ)/4 < y)
  have hn : y ∉ Set.Ioc (lowStart i) (lowStart i + exchangeWidth M) := fun h => by
    linarith only [hl,hr,hy.1,h.2]
  rw [profile_pos_half i y hpos, heq, strip, Set.indicator_of_notMem hn, strip,
    Set.indicator_of_mem hy]
  norm_num

/-- Every material is uniformly positive on the positive half cell. -/
private theorem profile_lower_half {M : ℕ} (label : Option (Fin M)) (y : ℝ) (hy : 0 ≤ y) :
    1 ≤ normalProfile label y := by
  cases label with
  | none => exact (empty_bounds M y hy).1
  | some i =>
    by_cases hh : y ∈ Set.Ioc (lowStart i+3/8) (lowStart i+3/8+exchangeWidth M)
    · rw [(high_strip_values i y hh).2]
    · rw [profile_pos_half i y hy]
      have hs : strip (lowStart i + 3/8) (lowStart i + 3/8 + exchangeWidth M) y = 0 :=
        Set.indicator_of_notMem hh _
      linarith only [hs, (empty_bounds M y hy).1, strip_nonneg (lowStart i) (lowStart i+exchangeWidth M) y]

private noncomputable def zeroDensity {M : ℕ} (label : Option (Fin M)) (y : ℝ) :=
  primitive label y ^ 2 / normalProfile label y

/-- The bounded squared primitive divided by the coefficient is integrable. -/
private theorem zeroDensity_integrable {M : ℕ} (label : Option (Fin M)) :
    IntervalIntegrable (zeroDensity label) volume 0 (1/2) := by
  let F := fun y : ℝ => -min y (1/2-y) / 2
  let regular : ℝ → ℝ := match label with
    | none => F
    | some i => fun y => F y + ramp (lowStart i) (exchangeWidth M) y -
        ramp (lowStart i+3/8) (exchangeWidth M) y
  have hC : Continuous regular := by
    cases label with
    | none => change Continuous F; unfold F; fun_prop
    | some i => change Continuous (fun y => F y + ramp _ _ y - ramp _ _ y)
                unfold F ramp
                fun_prop
  have hEq (y : ℝ) (hy : 0 ≤ y) : primitive label y = regular y := by
    cases label with
    | none => exact primitive_empty y hy
    | some i => rw [primitive_mark i y hy, primitive_empty y hy]
  have hAE : (zeroDensity label) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (1/2))]
      fun y => regular y ^ 2 / normalProfile label y := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Filter.Eventually.of_forall fun y hy => by unfold zeroDensity; rw [hEq y hy.1.le]
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
  apply (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact ((hC.measurable.pow_const _).div (profile_measurable label)).aestronglyMeasurable.congr hAE.symm
  · apply (ae_restrict_iff' measurableSet_Ioc).mpr
    apply Filter.Eventually.of_forall
    intro y hy
    have hzero : primitive (none : Option (Fin M)) y ^ 2 ≤ 1 := by
      rw [primitive_empty y hy.1.le]
      have hb : 0 ≤ min y (1/2-y) := le_min hy.1.le (by linarith only [hy.2])
      have hb' : min y (1/2-y) ≤ 1/2 := (min_le_left _ _).trans hy.2
      have hm := mul_nonneg (sub_nonneg.mpr hb') hb
      nlinarith only [hm,hb']
    have hsq : primitive label y ^ 2 ≤ 1 := by
      cases label with
      | none => exact hzero
      | some i => exact (primitive_sq_mark_le i y hy.1.le hy.2).trans hzero
    have hq := profile_lower_half label y hy.1.le
    unfold zeroDensity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith : 0 ≤ normalProfile label y))]
    exact (div_le_iff₀ (by linarith : 0 < normalProfile label y)).2 (by linarith)


/-- The gain in the middle interval dominates the possible loss at the high strip. -/
private theorem halfCell_density_gap {M : ℕ} (i : Fin M) (hM : 16 ≤ M)
    (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    (3 * exchangeWidth M / 64) * strip (1/8) (3/8) y -
      (1/2048) * strip (lowStart i+3/8) (lowStart i+3/8+exchangeWidth M) y ≤
    zeroDensity (none : Option (Fin M)) y - zeroDensity (some i) y := by
  let u := lowStart i
  let v := u+3/8
  let h := exchangeWidth M
  obtain ⟨hu, hu'⟩ := low_bounds i
  change 1/16 ≤ u at hu
  change u+h ≤ 1/8 at hu'
  have hh : 0 < h := width_pos i
  have hh' : h ≤ 1/32 := by
    have hm : (16 : ℝ) ≤ M := by exact_mod_cast hM
    unfold h exchangeWidth
    apply (div_le_iff₀ (show 0 < (16 : ℝ) * M by positivity)).2
    linarith only [hm]
  have he₁ := (empty_bounds M y hy).1
  have he₂ := (empty_bounds M y hy).2
  have hsq := primitive_sq_mark_le i y hy hy'
  by_cases high : y ∈ Set.Ioc v (v+h)
  · have hmid : y ∉ Set.Ioc (1/8 : ℝ) (3/8) := fun hm => by
      have hv : u+3/8 < y := high.1
      linarith only [hu,hv,hm.2]
    have hyl : (7 : ℝ)/16 ≤ y := by
      have hv : u+3/8 < y := high.1
      linarith only [hu,hv]
    have hz := high_strip_values i y high
    have hf := empty_primitive_high M (show (1 : ℝ)/4 ≤ y by linarith only [hyl])
    have hcap : primitive (none : Option (Fin M)) y ^ 2 ≤ (1 : ℝ)/1024 := by
      change primitive (none : Option (Fin M)) y = _ at hf
      rw [hf]
      have hab : |y / 2 - 1 / 4| ≤ (1 : ℝ)/32 := abs_le.mpr
        ⟨by linarith only [hyl], by linarith only [hy']⟩
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs] at hpow
      norm_num at hpow
      exact hpow
    unfold zeroDensity
    change (3*h/64) * strip (1/8) (3/8) y - (1/2048) * strip v (v+h) y ≤ _
    simp only [strip, Set.indicator_of_notMem hmid, Set.indicator_of_mem high, mul_zero,
      mul_one]
    rw [hz.1, hz.2]
    linarith only [hcap,hsq]
  · have hzero : strip v (v+h) y = 0 := Set.indicator_of_notMem high _
    have hnormal : normalProfile (some i) y =
        normalProfile (none : Option (Fin M)) y + strip u (u+h) y := by
      rw [profile_pos_half i y hy]
      change _ + strip u (u+h) y - strip v (v+h) y = _
      rw [hzero, sub_zero]
    have hqpos : 0 < normalProfile (none : Option (Fin M)) y := by linarith only [he₁]
    by_cases middle : y ∈ Set.Ioc (1/8 : ℝ) (3/8)
    · have hnotLo : y ∉ Set.Ioc u (u+h) := fun hb => by linarith only [hu',hb.2,middle.1]
      have hq : normalProfile (some i) y = normalProfile (none : Option (Fin M)) y := by
        rw [hnormal, show strip u (u+h) y = 0 from Set.indicator_of_notMem hnotLo _, add_zero]
      have hshift : primitive (some i) y = primitive (none : Option (Fin M)) y + h := by
        rw [primitive_mark i y hy]
        change _ + ramp u h y - ramp v h y = _
        have hl : ramp u h y = h := by
          unfold ramp
          rw [min_eq_left (by linarith only [hu',middle.1] : h ≤ y-u), max_eq_right hh.le]
        have hhg : ramp v h y = 0 := by
          unfold ramp
          exact max_eq_left ((min_le_right _ _).trans (by dsimp [v]; linarith only [hu,middle.2]))
        rw [hl, hhg, sub_zero]
      have hf₀ : primitive (none : Option (Fin M)) y ≤ -(1 : ℝ)/16 := by
        rw [primitive_empty y hy]
        have hmin : (1 : ℝ)/8 ≤ min y (1/2-y) :=
          le_min middle.1.le (by linarith only [middle.2])
        linarith only [hmin]
      have hdiff : 3*h/32 ≤ primitive (none : Option (Fin M)) y ^ 2 -
          primitive (some i) y ^ 2 := by
        rw [hshift]
        have haux : 0 ≤ (-2 * primitive (none : Option (Fin M)) y - h - 3/32) * h :=
          mul_nonneg (by linarith only [hf₀,hh']) hh.le
        nlinarith only [haux]
      change (3*h/64) * strip (1/8) (3/8) y - (1/2048) * strip v (v+h) y ≤ _
      rw [hzero, mul_zero, sub_zero, show strip (1/8) (3/8) y = 1 from Set.indicator_of_mem middle _,
        mul_one]
      unfold zeroDensity
      rw [hq, ← sub_div]
      apply (le_div_iff₀ hqpos).2
      have hmul := mul_le_mul_of_nonneg_left he₂ (show 0 ≤ 3*h/64 by positivity)
      linarith only [hdiff, hmul]
    · change (3*h/64) * strip (1/8) (3/8) y - (1/2048) * strip v (v+h) y ≤ _
      rw [hzero, show strip (1/8) (3/8) y = 0 from Set.indicator_of_notMem middle _,
        mul_zero, mul_zero, sub_zero]
      apply sub_nonneg.mpr
      unfold zeroDensity
      have hq := le_add_of_nonneg_right (strip_nonneg u (u+h) y) (a := normalProfile (none : Option (Fin M)) y)
      rw [← hnormal] at hq
      exact (div_le_div_of_nonneg_left (sq_nonneg _) hqpos hq).trans
        (div_le_div_of_nonneg_right hsq hqpos.le)

/-- The continuous zero-mode exchange contributes at least 23h/2048 to
the energy difference on the actual material family. -/
public theorem zeroModeEnergy_gap {M : ℕ} (i : Fin M) (hM : 16 ≤ M) :
    23 * exchangeWidth M / 2048 ≤ zeroModeEnergy (none : Option (Fin M)) - zeroModeEnergy (some i) := by
  let u := lowStart i
  let v := u+3/8
  let h := exchangeWidth M
  have hu := (low_bounds i).1
  have hu' := (low_bounds i).2
  have hh : 0 ≤ h := (width_pos i).le
  have hv : 0 ≤ v := by
    change 1/16 ≤ u at hu
    unfold v
    linarith only [hu]
  have hv' : v+h ≤ 1/2 := by
    change u+h ≤ 1/8 at hu'
    unfold v
    linarith only [hu']
  have hl := (strip_intervalIntegrable 0 (1/2) (1/8) (3/8)).const_mul (3*h/64)
  have hs := (strip_intervalIntegrable 0 (1/2) v (v+h)).const_mul (1/2048)
  have hf := zeroDensity_integrable (none : Option (Fin M))
  have hg := zeroDensity_integrable (some i)
  have hInt := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1/2)
    (hl.sub hs) (hf.sub hg) (fun y hy => halfCell_density_gap i hM y hy.1 hy.2)
  rw [intervalIntegral.integral_sub hl hs, intervalIntegral.integral_sub hf hg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show (3/8 : ℝ) = 1/8+1/4 by norm_num, integral_strip _ _ _ (by norm_num) (by norm_num),
    integral_strip v h _ hv (by norm_num)] at hInt
  have hR : ramp v h (1/2) = h := by
    unfold ramp
    rw [min_eq_left (by linarith only [hv'] : h ≤ 1/2-v), max_eq_right hh]
  rw [hR] at hInt
  norm_num [ramp] at hInt
  change 23*h/2048 ≤
    (2 * (8194 / 8193 : ℝ)^2 / (8193 / 8192)) * (∫ y in (0 : ℝ)..1/2, zeroDensity (none : Option (Fin M)) y) -
      (2 * (8194 / 8193 : ℝ)^2 / (8193 / 8192)) * (∫ y in (0 : ℝ)..1/2, zeroDensity (some i) y)
  rw [← mul_sub]
  have hbase : 23*h/2048 ≤ (∫ y in (0 : ℝ)..1/2, zeroDensity (none : Option (Fin M)) y) -
      (∫ y in (0 : ℝ)..1/2, zeroDensity (some i) y) := by linarith only [hInt]
  have hh' : 0 ≤ 23*h/2048 := by positivity
  exact hbase.trans (le_mul_of_one_le_left (hh'.trans hbase) (by norm_num))


/-- Cross-tested positive modes and the explicit zero-mode geometry give
the cubic dispersion gap with the same constant for all candidate indices. -/
public theorem labeled_dispersion_gap {M : ℕ} (i : Fin M) (hM : 16 ≤ M) (emptyEnergy : ℝ)
    (modes : ∀ (a : Fin M) (j : ℕ), 0 < j → SeparatedMode a j) :
    exchangeWidth M / 512 ≤
      -(labeledEnergy emptyEnergy modes (some i) / (2 * Real.sqrt (4097 / 2731))) -
      -(labeledEnergy emptyEnergy modes none / (2 * Real.sqrt (4097 / 2731))) := by
  let h := exchangeWidth M
  let c := Real.sqrt (4097 / 2731 : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 2 := by
    unfold c
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hh : 0 ≤ h := (width_pos i).le
  have ht := abs_le.mp (separatedMode_fixed_cutoff i (modes i))
  have h0 : modeDifference i (modes i) 0 ≤ -(23*h/2048) := by
    have hg := zeroModeEnergy_gap i hM
    simp only [modeDifference, Nat.lt_irrefl, dite_false]
    change 23*h/2048 ≤ _ at hg
    linarith only [hg]
  have h1 := (le_abs_self _).trans (separatedMode_quartic i (modes i) 1 (by decide))
  have h2 := (le_abs_self _).trans (separatedMode_quartic i (modes i) 2 (by decide))
  have h3 := (le_abs_self _).trans (separatedMode_quartic i (modes i) 3 (by decide))
  have h4 := (le_abs_self _).trans (separatedMode_quartic i (modes i) 4 (by decide))
  have hfinite : (∑ j ∈ Finset.range 5, modeDifference i (modes i) j) ≤ -h/128 - h/1048576 := by
    simp only [show (5 : ℕ) = 4+1 by decide, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num at h1 h2 h3 h4
    change 0 ≤ exchangeWidth M at hh
    dsimp only [h] at h0 ⊢
    linarith only [h0,h1,h2,h3,h4,hh]
  have hE : (∑' j, modeDifference i (modes i) j) ≤ -h/128 := by
    have ht' := ht.2
    change _ ≤ h/1048576 at ht'
    linarith only [ht', hfinite]
  simp only [labeledEnergy]
  change h/512 ≤ -((emptyEnergy + _) / (2*c)) - -(emptyEnergy / (2*c))
  rw [← neg_div, sub_neg_eq_add, ← add_div, show -(emptyEnergy + (∑' j, modeDifference i (modes i) j)) + emptyEnergy =
    -(∑' j, modeDifference i (modes i) j) by ring]
  apply (le_div_iff₀ (by positivity : 0 < 2*c)).2
  have hm := mul_le_mul_of_nonneg_left hc' (show 0 ≤ h/256 by positivity)
  nlinarith only [hm, hE]

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
