module

public import QuantumAlgorithmResearch.QlsParallelDepth.FilterLcu
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

Parseval normalization for the box autocorrelation used as the base window.
The variable `h` is the fractional length of the box on a circle of period one.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.FourierMass

/-- The interval of fractional length `h`, viewed as an indicator. -/
noncomputable def box (h : ℝ) : ℝ → ℂ :=
  (Ioc 0 h).indicator (fun _ => 1)

/-- The base weight is the squared box Fourier coefficient normalized by its width. -/
noncomputable def boxWeight (h : ℝ) (k : ℤ) : ℝ :=
  ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (box h) k‖ ^ 2 / h

/-- The box Fourier weights have total mass one by Parseval on the unit interval. -/
theorem boxWeight_hasSum (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) :
    HasSum (boxWeight h) 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]; simp⟩
  have hL2 : MemLp (box h) 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (memLp_const (1 : ℂ)).indicator measurableSet_Ioc.nullMeasurableSet
  have hpoint : (fun x => ‖box h x‖ ^ 2) = (Ioc 0 h).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ Ioc (0 : ℝ) h <;> simp [box, hx]
  have hnorm : (∫ x in (0 : ℝ)..1, ‖box h x‖ ^ 2) = h := by
    rw [hpoint, intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Ioc_subset_Ioc_right hh1), integral_const]
    simp [measureReal_def, Real.volume_Ioc, hh.le]
  have hsum := hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ) < 1) hL2
  rw [hnorm, sub_zero, inv_one, one_smul] at hsum
  unfold boxWeight
  simp_rw [div_eq_mul_inv]
  simpa only [mul_inv_cancel₀ hh.ne'] using hsum.mul_right h⁻¹

/-- Every finite signed-frequency truncation of the normalized box autocorrelation
consumes at most unit mass. -/
theorem boxWeight_sum_le_one (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (s : Finset ℤ) :
    ∑ k ∈ s, boxWeight h k ≤ 1 := by
  have hsum := boxWeight_hasSum h hh hh1
  rw [← hsum.tsum_eq]
  exact hsum.summable.sum_le_tsum s (fun _ _ => div_nonneg (sq_nonneg _) hh.le)


/-- The signed Fourier coefficient of the box is the integral over its support. -/
theorem boxCoeff_eq_integral (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (k : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (box h) k =
      ∫ x in (0 : ℝ)..h, Complex.exp ((Complex.I * ((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * x) := by
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hh.le]
  have hfun : (fun x : ℝ => (fourier (-k) (x : AddCircle (1 : ℝ))) • box h x) =
      (Ioc 0 h).indicator
        (fun x => Complex.exp ((Complex.I * ((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * x)) := by
    funext x
    by_cases hx : x ∈ Ioc (0 : ℝ) h
    · simp only [box, indicator_of_mem hx, smul_eq_mul, mul_one, fourier_coe_apply,
        Complex.ofReal_one, div_one, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat, Complex.ofReal_intCast]
      congr 1
      ring
    · simp [box, hx]
  rw [hfun, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Ioc_subset_Ioc_right hh1)]

/-- The normalized box Fourier energy is the squared-sinc coefficient of the base window. -/
theorem boxWeight_eq_sinc (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (k : ℤ) :
    boxWeight h k = h * Real.sinc (Real.pi * (k : ℝ) * h) ^ 2 := by
  rw [boxWeight, boxCoeff_eq_integral h hh hh1]
  by_cases hk : k = 0
  · subst k
    simp [Real.sinc_zero, pow_two, hh.ne']
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  let a := -2 * Real.pi * (k : ℝ)
  have ha : a ≠ 0 := by dsimp [a]; exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hkR
  have hz : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha)
  change ‖∫ x in (0 : ℝ)..h, Complex.exp ((Complex.I * (a : ℂ)) * x)‖ ^ 2 / h = _
  rw [integral_exp_mul_complex hz, Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_div,
    norm_mul Complex.I, Complex.norm_I, one_mul, mul_assoc Complex.I, ← Complex.ofReal_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    div_pow, sq_abs, sq_abs, Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hkR) hh.ne')]
  have hhalf : a * h / 2 = -(Real.pi * (k : ℝ) * h) := by dsimp [a]; ring
  rw [hhalf, Real.sin_neg]
  dsimp [a]
  field_simp [Real.pi_ne_zero, hkR, hh.ne']


/-- Positive and negative Fourier frequencies contribute equally to the base mass. -/
theorem boxWeight_neg (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (k : ℤ) :
    boxWeight h (-k) = boxWeight h k := by
  rw [boxWeight_eq_sinc h hh hh1, boxWeight_eq_sinc h hh hh1]
  simp [Int.cast_neg, mul_neg, neg_mul]

/-- The zero mode and the doubled positive modes of any finite truncation weigh
at most one. -/
theorem folded_boxWeight_sum_le_one (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (s : Finset ℕ) :
    ∑ k ∈ s, FilterLcu.mult k * boxWeight h k ≤ 1 := by
  let pos : ℕ ↪ ℤ := ⟨fun j => (j : ℤ), by
    intro i j hij
    change (i : ℤ) = (j : ℤ) at hij
    exact_mod_cast hij⟩
  let neg : ℕ ↪ ℤ := ⟨fun j => -(j : ℤ), by
    intro i j hij
    exact_mod_cast (neg_injective hij)⟩
  have hd : Disjoint (s.map pos) ((s.erase 0).map neg) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hk
    obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp hk'
    have hj0 := Finset.ne_of_mem_erase hj
    change (i : ℤ) = k at hi
    change -(j : ℤ) = k at hj'
    omega
  calc
    _ = (∑ k ∈ s.map pos ∪ (s.erase 0).map neg, boxWeight h k) := by
      rw [Finset.sum_union hd, Finset.sum_map, Finset.sum_map]
      change _ = (∑ j ∈ s, boxWeight h (j : ℤ)) + ∑ j ∈ s.erase 0, boxWeight h (-(j : ℤ))
      simp_rw [boxWeight_neg h hh hh1]
      have herase : s.erase 0 = s.filter (fun j => j ≠ 0) := by
        ext j
        simp [and_comm]
      rw [herase, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = 0
      · simp [FilterLcu.mult, hj]
      · simp [FilterLcu.mult, hj, two_mul]
    _ ≤ 1 := boxWeight_sum_le_one h hh hh1 _

/-- The explicit base window supplies the normalized input to the LCU construction. -/
theorem base_filter_zero_le_one (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (cap : ℕ) :
    FilterLcu.filterValue (fun k => boxWeight h k) cap 0 ≤ 1 := by
  simpa [FilterLcu.filterValue] using folded_boxWeight_sum_le_one h hh hh1 (Finset.range (cap + 1))

end QuantumAlgorithmResearch.QlsParallelDepth.FourierMass
