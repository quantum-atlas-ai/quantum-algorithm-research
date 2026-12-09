import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockCubicExact
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The variance-matched two-time rule on the complete physical clock
Taylor expansion is used only for a scalar observable. Both the moment and the
mass of the continuous measure come from the normalized Gaussian–sech clock. -/

open Set MeasureTheory
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private noncomputable def clockCubic (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  f 0 + iteratedDeriv 1 f 0*u + (iteratedDeriv 2 f 0/2)*u^2 + (iteratedDeriv 3 f 0/6)*u^3

private theorem clockCubic_error {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {B c : ℝ} (hc : 0≤c) (hB : 0≤B) (h4 : ∀ u, |iteratedDeriv 4 f u| ≤ B*Real.exp (c*|u|))
    (x : ℝ) : |f x-clockCubic f x| ≤ (B/24)*(|x|^4*Real.exp (c*|x|)) := by
  by_cases hzx : 0=x
  · subst x; simp [clockCubic]
  have hu : UniqueDiffOn ℝ (uIcc 0 x) := uniqueDiffOn_Icc (by grind)
  have hd (j : ℕ) (hj : j≤4) : iteratedDerivWithin j f (uIcc 0 x) 0 = iteratedDeriv j f 0 := by
    apply iteratedDerivWithin_eq_iteratedDeriv hu _ left_mem_uIcc
    exact (hf.of_le (by exact_mod_cast hj : (j:WithTop ℕ∞) ≤ 4)).contDiffAt
  have ht : taylorWithinEval f 3 (uIcc 0 x) 0 x = clockCubic f x := by
    rw [taylorWithinEval_succ f 2, taylorWithinEval_succ f 1, taylorWithinEval_succ f 0]
    norm_num [clockCubic,hd 1 (by decide),hd 2 (by decide),hd 3 (by decide),smul_eq_mul]
    ring
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=3) hzx hf.contDiffOn
  rw [ht] at he
  have hy' := uIoo_subset_uIcc_self hy
  have hyx : |y|≤|x| := by
    rcases le_total 0 x with h|h
    · rw [uIcc_of_le h] at hy'; rw [abs_of_nonneg hy'.1,abs_of_nonneg h]; exact hy'.2
    · rw [uIcc_of_ge h] at hy'; rw [abs_of_nonpos hy'.2,abs_of_nonpos h]; linarith [hy'.1]
  have hD := (h4 y).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyx hc)) hB)
  norm_num at he
  rw [he,abs_div,abs_mul,abs_pow]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right hD (pow_nonneg (abs_nonneg x) 4)]

/-- Error of the two physical-clock samples in terms of a growing fourth derivative.
Integrability of the observable is a consequence, not an input. -/
theorem varianceClock_twoTime_growth_error {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    {B c : ℝ} (hc : 0≤c) (hct : c<2*Real.pi) (hB : 0≤B)
    (h4 : ∀ u, |iteratedDeriv 4 f u| ≤ B*Real.exp (c*|u|)) :
    |(f varianceClockRadius+f (-varianceClockRadius))/2 -
      ∫ u, f u ∂physicalConvolvedTimeLaw 1| ≤
      (B/24)*(varianceClockRadius^4*Real.exp (c*varianceClockRadius) +
      (8*Real.exp (Real.pi^2/4))*24/(2*Real.pi-c)^5) := by
  let μ := physicalConvolvedTimeLaw 1
  letI : IsProbabilityMeasure μ := physicalConvolvedTimeLaw_probability (by norm_num)
  let R := fun x => f x-clockCubic f x
  let g := fun x : ℝ => |x|^4*Real.exp (c*|x|)
  have h : ∀ x, |R x|≤(B/24)*g x := clockCubic_error hf hc hB h4
  have hm := varianceClock_exp_abs_moment 4 hct
  have hi : Integrable (fun x => (B/24)*g x) μ := hm.1.const_mul _
  have hR : Integrable R μ := hi.mono' ((hf.continuous.sub (show Continuous (clockCubic f) by unfold clockCubic; fun_prop)).aestronglyMeasurable) (by
    filter_upwards [] with x; exact (Real.norm_eq_abs _).le.trans (h x))
  have hP : Integrable (clockCubic f) μ := by
    have h1 : Integrable (fun x : ℝ => x) μ := by simpa [μ] using varianceClock_unit_pow_integrable 1
    exact (((integrable_const _).add (h1.const_mul _)).add ((varianceClock_unit_pow_integrable 2).const_mul _)).add
      ((varianceClock_unit_pow_integrable 3).const_mul _)
  have hfI : (∫ u, f u ∂μ)=(∫ u, R u ∂μ)+(∫ u, clockCubic f u ∂μ) := by
    rw [← integral_add hR hP]; apply integral_congr_ae; filter_upwards [] with x; dsimp [R]; ring
  have hQ := varianceClock_cubic_exact (f 0) (iteratedDeriv 1 f 0) (iteratedDeriv 2 f 0/2) (iteratedDeriv 3 f 0/6)
  change (clockCubic f varianceClockRadius+clockCubic f (-varianceClockRadius))/2 =
    ∫ u, clockCubic f u ∂μ at hQ
  have hI := norm_integral_le_integral_norm (μ:=μ) R
  have hJ := integral_mono hR.norm hi (fun x => (Real.norm_eq_abs _).le.trans (h x))
  rw [integral_const_mul] at hJ
  rw [Real.norm_eq_abs] at hI
  have hM := mul_le_mul_of_nonneg_left hm.2 (show 0≤B/24 by positivity)
  change |(f varianceClockRadius+f (-varianceClockRadius))/2-(∫u, f u ∂μ)|≤_
  rw [hfI,← hQ]
  have he : (f varianceClockRadius+f (-varianceClockRadius))/2 -
      ((∫ u, R u ∂μ)+(clockCubic f varianceClockRadius+clockCubic f (-varianceClockRadius))/2) =
      (R varianceClockRadius+R (-varianceClockRadius))/2-(∫ u, R u ∂μ) := by dsimp [R]; ring
  rw [he]
  have hr : 0 ≤ varianceClockRadius := by unfold varianceClockRadius; positivity
  have hp := h varianceClockRadius
  have hn := h (-varianceClockRadius)
  simp only [g,abs_neg,abs_of_nonneg hr] at hp hn
  have ha := abs_add_le (R varianceClockRadius) (R (-varianceClockRadius))
  have hb := abs_sub ( (R varianceClockRadius+R (-varianceClockRadius))/2 ) (∫u, R u ∂μ)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  norm_num [Nat.factorial] at hM
  linarith only [hb,ha,hp,hn,hI,hJ,hM]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
