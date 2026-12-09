module

public import QuantumAlgorithmResearch.QlsParallelDepth.PeriodicTent
public import QuantumAlgorithmResearch.QlsParallelDepth.SignalFilter
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

Each additional squared sinc is the characteristic function of the difference
of two independent uniform points in an interval. This gives the stopband,
zero-phase mass and exact Fourier series of the same retained coefficients.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.PeriodicFilter

open PeriodicTent

local instance unitPeriod : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The normalized Lebesgue interval used by the smoothing measure. -/
noncomputable def uniform (a : ℝ) : Measure ℝ :=
  (ENNReal.ofReal a)⁻¹ • volume.restrict (Ioc 0 a)

/-- The interval distribution has unit mass for every positive width. -/
theorem uniform_probability {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (uniform a) := by
  constructor
  rw [uniform, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, sub_zero]
  change (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal a = 1
  rw [ENNReal.inv_mul_cancel (by simp [ha]) ENNReal.ofReal_ne_top]

private theorem uniform_support (a : ℝ) : ∀ᵐ x ∂uniform a, x ∈ Ioc 0 a :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

/-- Smooth a real periodic function by a difference of two independent uniform draws. -/
noncomputable def blur (a : ℝ) (f : AddCircle (1 : ℝ) → ℝ) (x : AddCircle (1 : ℝ)) : ℝ :=
  ∫ t : ℝ × ℝ, f (x + ((t.1 - t.2 : ℝ) : AddCircle (1 : ℝ))) ∂(uniform a).prod (uniform a)

private theorem shift_support {a : ℝ} (ha : 0 < a) :
    ∀ᵐ t : ℝ × ℝ ∂(uniform a).prod (uniform a),
      t.1 ∈ Ioc 0 a ∧ t.2 ∈ Ioc 0 a := by
  let _ := uniform_probability ha
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
  filter_upwards [uniform_support a] with t ht
  filter_upwards [uniform_support a] with s hs
  exact ⟨ht, hs⟩

private theorem norm_shift {a : ℝ} (ha : a ≤ 1 / 2) {s t : ℝ}
    (hs : s ∈ Ioc 0 a) (ht : t ∈ Ioc 0 a) :
    ‖((s - t : ℝ) : AddCircle (1 : ℝ))‖ ≤ a := by
  have hh : |s - t| ≤ a := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).2 (by simpa using hh.trans ha)]
  exact hh

private theorem blur_measurable {a : ℝ} (ha : 0 < a) {f : AddCircle (1 : ℝ) → ℝ}
    (hf : Measurable f) : Measurable (blur a f) := by
  let _ := uniform_probability ha
  have hm : Measurable (fun p : AddCircle (1 : ℝ) × (ℝ × ℝ) =>
      f (p.1 + ((p.2.1 - p.2.2 : ℝ) : AddCircle (1 : ℝ)))) :=
    hf.comp (measurable_fst.add ((AddCircle.continuous_mk' (1 : ℝ)).measurable.comp
      (measurable_fst.comp measurable_snd |>.sub (measurable_snd.comp measurable_snd))))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem blur_between {a lo hi : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    {f : AddCircle (1 : ℝ) → ℝ} (hf : Measurable f) (hbd : ∀ x, f x ∈ Icc 0 1)
    (x : AddCircle (1 : ℝ)) (hval : ∀ y, ‖y‖ ≤ a → lo ≤ f (x + y) ∧ f (x + y) ≤ hi) :
    lo ≤ blur a f x ∧ blur a f x ≤ hi := by
  let _ := uniform_probability ha
  let μ := (uniform a).prod (uniform a)
  let f' := fun p : ℝ × ℝ => f (x + ((p.1 - p.2 : ℝ) : AddCircle (1 : ℝ)))
  have hfi : Integrable f' μ := by
    apply Integrable.of_bound
      (hf.comp (measurable_const.add ((AddCircle.continuous_mk' (1 : ℝ)).measurable.comp
        (measurable_fst.sub measurable_snd)))).aestronglyMeasurable 1
    apply ae_of_all
    intro p
    change ‖f (x + ((p.1 - p.2 : ℝ) : AddCircle (1 : ℝ)))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hbd _).1]
    exact (hbd _).2
  have hv : ∀ᵐ p ∂μ, lo ≤ f' p ∧ f' p ≤ hi := by
    filter_upwards [shift_support ha] with p hp
    exact hval _ (norm_shift ha' hp.1 hp.2)
  have hleft := integral_mono_ae (integrable_const lo) hfi (hv.mono fun _ h => h.1)
  have hright := integral_mono_ae hfi (integrable_const hi) (hv.mono fun _ h => h.2)
  exact ⟨by simpa [blur, μ, f'] using hleft, by simpa [blur, μ, f'] using hright⟩

/-- The fractional width of smoothing stage j in the implemented LCU weights. -/
noncomputable def width (u j : ℕ) : ℝ :=
  2 / (Real.pi * (u : ℝ) * ((j + 1 : ℕ) : ℝ))

/-- The total radius added by all the smoothing stages. -/
noncomputable def radius (u J : ℕ) : ℝ := ∑ j ∈ Finset.range J, width u j

/-- The periodic filter after all scheduled smoothing stages. -/
noncomputable def filter (h : ℝ) (u : ℕ) : ℕ → AddCircle (1 : ℝ) → ℝ
  | 0 => tent h
  | J + 1 => blur (width u J) (filter h u J)

private theorem width_pos {u : ℕ} (hu : 0 < u) (j : ℕ) : 0 < width u j := by
  unfold width
  positivity

private theorem width_small {u : ℕ} (hu : 0 < u) (j : ℕ) : width u j ≤ 1 := by
  have hu' : 1 ≤ (u : ℝ) := by exact_mod_cast hu
  have hj : 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + 1 by omega)
  have hp : 2 ≤ Real.pi := Real.two_le_pi
  unfold width
  apply (div_le_iff₀ (by positivity)).2
  rw [one_mul]
  have hπ : Real.pi ≤ Real.pi * (u : ℝ) := le_mul_of_one_le_right Real.pi_pos.le hu'
  exact hp.trans (hπ.trans (le_mul_of_one_le_right (by positivity) hj))

private theorem char_mean (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (k : ℤ) :
    (∫ t, fourier k (t : AddCircle (1 : ℝ)) ∂uniform a) =
      fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (FourierMass.box a) (-k) / (a : ℂ) := by
  rw [uniform, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le,
    FourierMass.boxCoeff_eq_integral a ha ha', intervalIntegral.integral_of_le ha.le,
    Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem blur_char (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (k : ℤ)
    (x : AddCircle (1 : ℝ)) :
    (∫ t : ℝ × ℝ, fourier k (x + ((t.1 - t.2 : ℝ) : AddCircle (1 : ℝ)))
      ∂(uniform a).prod (uniform a)) =
      (Real.sinc (Real.pi * (k : ℝ) * a) ^ 2 : ℝ) * fourier k x := by
  let _ := uniform_probability ha
  let μ := uniform a
  let c := fun t : ℝ => fourier k (t : AddCircle (1 : ℝ))
  have hc (t : ℝ × ℝ) :
      fourier k (x + ((t.1 - t.2 : ℝ) : AddCircle (1 : ℝ))) =
        fourier k x * (c t.1 * (starRingEnd ℂ) (c t.2)) := by
    rw [character_add, AddCircle.coe_sub, sub_eq_add_neg, character_add]
    unfold c
    congr 2
    rw [fourier_apply, zsmul_neg, ← neg_zsmul, ← fourier_apply, fourier_neg]
  simp_rw [hc]
  rw [integral_const_mul, integral_prod_mul c (fun t => (starRingEnd ℂ) (c t)), integral_conj,
    mul_comm (∫ t, c t ∂μ),
    Complex.conj_mul']
  have he : ‖∫ t, c t ∂μ‖ ^ 2 = Real.sinc (Real.pi * (k : ℝ) * a) ^ 2 := by
    rw [char_mean a ha ha' k, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha, div_pow]
    have hw := FourierMass.boxWeight_eq_sinc a ha ha' (-k)
    rw [FourierMass.boxWeight, Int.cast_neg, mul_neg, neg_mul, Real.sinc_neg] at hw
    field_simp [ha.ne'] at hw ⊢
    exact hw
  rw [← Complex.ofReal_pow, he, mul_comm]

private theorem blur_hasSum (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (f : AddCircle (1 : ℝ) → ℝ) (c : ℤ → ℂ) (hc : Summable fun k => ‖c k‖)
    (hf : ∀ x, HasSum (fun k : ℤ => c k * fourier k x) (f x : ℂ))
    (x : AddCircle (1 : ℝ)) :
    HasSum (fun k : ℤ => (c k * (Real.sinc (Real.pi * (k : ℝ) * a) ^ 2 : ℝ)) * fourier k x)
      (blur a f x : ℂ) := by
  let _ := uniform_probability ha
  let μ := (uniform a).prod (uniform a)
  let F (k : ℤ) (t : ℝ × ℝ) := c k * fourier k (x + ((t.1 - t.2 : ℝ) : AddCircle (1 : ℝ)))
  have hnorm (k : ℤ) (t : ℝ × ℝ) : ‖F k t‖ = ‖c k‖ := by
    dsimp only [F]
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  have hFi (k : ℤ) : Integrable (F k) μ := by
    apply Integrable.of_bound
      ((measurable_const.mul ((fourier k).continuous.measurable.comp
        (measurable_const.add ((AddCircle.continuous_mk' (1 : ℝ)).measurable.comp
          (measurable_fst.sub measurable_snd))))).aestronglyMeasurable) ‖c k‖
    exact ae_of_all _ fun t => (hnorm k t).le
  have hFsum : Summable (fun k => ∫ t, ‖F k t‖ ∂μ) := by
    simp_rw [hnorm, integral_const, probReal_univ, one_smul]
    exact hc
  have h := hasSum_integral_of_summable_integral_norm hFi hFsum
  have he (t : ℝ × ℝ) : (∑' k, F k t) = (f (x + ((t.1 - t.2 : ℝ) : AddCircle (1 : ℝ))) : ℂ) :=
    (hf _).tsum_eq
  have hterm (k : ℤ) : (∫ t, F k t ∂μ) =
      (c k * (Real.sinc (Real.pi * (k : ℝ) * a) ^ 2 : ℝ)) * fourier k x := by
    simp only [F, μ, integral_const_mul, blur_char _ ha ha', mul_assoc]
  simp_rw [hterm, he] at h
  unfold blur
  rw [← integral_complex_ofReal]
  exact h


private theorem radius_nonneg (u J : ℕ) (hu : 0 < u) : 0 ≤ radius u J :=
  Finset.sum_nonneg fun j _ => (width_pos hu j).le

/-- Smoothing preserves the unit mass bound, adds its support radii, and
decreases the central height by at most the total added radius over the base width. -/
theorem filter_bounds (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 2) (u J : ℕ) (hu : 0 < u)
    (hr : radius u J ≤ h / 2) :
    Measurable (filter h u J) ∧
      (∀ x, filter h u J x ∈ Icc 0 1) ∧
      (∀ x, 1 - (‖x‖ + radius u J) / h ≤ filter h u J x) ∧
      (∀ x, h + radius u J ≤ ‖x‖ → filter h u J x = 0) := by
  induction J with
  | zero =>
    have hz : radius u 0 = 0 := by simp [radius]
    refine ⟨(continuous_const.max
      (continuous_const.sub (continuous_norm.div_const h))).measurable, ?_, ?_, ?_⟩
    · intro x
      exact ⟨le_max_left _ _, max_le (by norm_num) (by have := div_nonneg (norm_nonneg x) hh.le; linarith)⟩
    · simp [filter, hz, tent]
    · intro x hx
      have hd : 1 ≤ ‖x‖ / h := (le_div_iff₀ hh).2 (by simpa [hz] using hx)
      exact max_eq_left (by linarith)
  | succ J ih =>
    have he : radius u (J + 1) = radius u J + width u J := by
      simp [radius, Finset.sum_range_succ]
    have hw := width_pos hu J
    have hsm : width u J ≤ 1 / 2 := by linarith [radius_nonneg u J hu]
    obtain ⟨hm, hb, hl, hs⟩ := ih (by linarith)
    refine ⟨blur_measurable hw hm, fun x => blur_between hw hsm hm hb x (fun y _ => hb (x + y)), ?_, ?_⟩
    · intro x
      apply (blur_between hw hsm hm hb x (hi := 1) ?_).1
      intro y hy
      refine ⟨?_, (hb (x + y)).2⟩
      have hyx : ‖x + y‖ + radius u J ≤ ‖x‖ + radius u (J + 1) := by
        linarith [norm_add_le x y]
      linarith [hl (x + y), div_le_div_of_nonneg_right hyx hh.le]
    · intro x hx
      have hval : ∀ y, ‖y‖ ≤ width u J → 0 ≤ filter h u J (x + y) ∧
          filter h u J (x + y) ≤ 0 := by
        intro y hy
        have htri := norm_sub_le (x + y) y
        rw [add_sub_cancel_right] at htri
        rw [hs (x + y) (by linarith)]
        exact ⟨le_rfl, le_rfl⟩
      exact le_antisymm (blur_between hw hsm hm hb x hval).2 (blur_between hw hsm hm hb x hval).1

/-- The passband is the actual central filter value, and the stopband is exactly zero. -/
theorem pass_stop (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 2) (u J : ℕ) (hu : 0 < u)
    (hr : radius u J ≤ h / 2) :
    1 / 2 ≤ filter h u J 0 ∧ filter h u J 0 ≤ 1 ∧
      ∀ x, h + radius u J ≤ ‖x‖ → filter h u J x = 0 := by
  obtain ⟨_, hb, hl, hs⟩ := filter_bounds h hh hh' u J hu hr
  have hd : radius u J / h ≤ 1 / 2 := (div_le_iff₀ hh).2 (by linarith)
  exact ⟨by linarith [show 1 - radius u J / h ≤ filter h u J 0 by simpa using hl 0],
    (hb 0).2, hs⟩

private theorem coefficient_succ (h : ℝ) (u J : ℕ) (hu : 0 < u) (k : ℤ) :
    ScheduledFilter.coefficient h u (J + 1) k = ScheduledFilter.coefficient h u J k *
      Real.sinc (Real.pi * (k : ℝ) * width u J) ^ 2 := by
  have hex : Real.pi * (((k.natAbs : ℕ) : ℝ)) * width u J =
      2 * (((k.natAbs : ℕ) : ℝ)) / ((u : ℝ) * ((J + 1 : ℕ) : ℝ)) := by
    unfold width
    have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
    have hj : ((J + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero]
  have he : Real.sinc (Real.pi * (k : ℝ) * width u J) =
      Real.sinc (Real.pi * (((k.natAbs : ℕ) : ℝ)) * width u J) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    by_cases hk : (0 : ℝ) ≤ (k : ℝ)
    · rw [abs_of_nonneg hk]
    · rw [abs_of_neg (lt_of_not_ge hk), mul_neg, neg_mul, Real.sinc_neg]
  rw [he, hex]
  simp [ScheduledFilter.coefficient, FilterLcu.windowedCoeff, Finset.prod_range_succ, mul_assoc]

private theorem coefficient_summable (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (u J : ℕ) (hu : 0 < u) :
    Summable fun k : ℤ => ‖(ScheduledFilter.coefficient h u J k : ℂ)‖ := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (FourierMass.boxWeight_hasSum h hh hh1).summable
  intro k
  have he : FourierMass.boxWeight h (k.natAbs : ℤ) = FourierMass.boxWeight h k := by
    cases k with
    | ofNat n => rfl
    | negSucc n => exact (FourierMass.boxWeight_neg h hh hh1 ((n + 1 : ℕ) : ℤ)).symm
  have hb : 0 ≤ FourierMass.boxWeight h (k.natAbs : ℤ) := by
    unfold FourierMass.boxWeight
    exact div_nonneg (sq_nonneg _) hh.le
  obtain ⟨hn, hc⟩ := FilterLcu.windowedCoeff_bounds u J k.natAbs hu (fun j => FourierMass.boxWeight h (j : ℤ)) hb
  unfold ScheduledFilter.coefficient
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  exact hc.trans (by rw [← he]; exact mul_le_of_le_one_right hb (by apply pow_le_one₀ <;> norm_num))

/-- The infinite series of the scheduled LCU coefficients is the actual compact filter. -/
theorem filter_hasSum (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 2) (u J : ℕ) (hu : 0 < u)
    (x : AddCircle (1 : ℝ)) :
    HasSum (fun k : ℤ => (ScheduledFilter.coefficient h u J k : ℂ) * fourier k x)
      (filter h u J x : ℂ) := by
  have hh1 : h ≤ 1 := by linarith
  induction J generalizing x with
  | zero =>
    have he (k : ℤ) : FourierMass.boxWeight h (k.natAbs : ℤ) = FourierMass.boxWeight h k := by
      cases k with
      | ofNat n => rfl
      | negSucc n => exact (FourierMass.boxWeight_neg h hh hh1 ((n + 1 : ℕ) : ℤ)).symm
    simpa only [filter, ScheduledFilter.coefficient, FilterLcu.windowedCoeff, Finset.range_zero,
      Finset.prod_empty, mul_one, he] using tent_hasSum h hh hh' x
  | succ J ih =>
    have h := blur_hasSum (width u J) (width_pos hu J) (width_small hu J) (filter h u J)
      (fun k => (ScheduledFilter.coefficient h u J k : ℂ)) (coefficient_summable h hh hh1 u J hu) ih x
    simpa only [filter, coefficient_succ _ _ _ hu, Complex.ofReal_mul] using h

private theorem fourier_nat_pow (n : ℕ) (x : AddCircle (1 : ℝ)) :
    fourier (n : ℤ) x = fourier 1 x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- Signed powers of the unit walk eigenvalue agree with the circle characters. -/
theorem phasePower_character (k : ℤ) (x : AddCircle (1 : ℝ)) :
    SignalFilter.phasePower (fourier 1 x) k = fourier k x := by
  cases k with
  | ofNat n =>
    have hn : ¬ (n : ℤ) < 0 := by omega
    simpa [SignalFilter.phasePower, hn] using (fourier_nat_pow n x).symm
  | negSucc n =>
    have hk : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
    simp only [SignalFilter.phasePower, Int.negSucc_lt_zero, ite_true, Int.natAbs_negSucc]
    rw [hk, fourier_neg, fourier_nat_pow, map_pow, Complex.star_def]

/-- Uniform approximation of the compact periodic filter at actual unit phases. -/
theorem response_error (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 2) (u J : ℕ) (hu : 0 < u)
    (x : AddCircle (1 : ℝ)) :
    ‖SignalFilter.response h u J (fourier 1 x) - (filter h u J x : ℂ)‖ ≤ (1 / 4 : ℝ) ^ J := by
  exact SignalFilter.response_tail h hh (by linarith) u J hu _ _
    (by rw [fourier_apply, Circle.norm_coe])
    (by simpa only [phasePower_character] using filter_hasSum h hh hh' u J hu x)

end QuantumAlgorithmResearch.QlsParallelDepth.PeriodicFilter
