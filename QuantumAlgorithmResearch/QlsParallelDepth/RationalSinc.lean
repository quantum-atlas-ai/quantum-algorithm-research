module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Complex.Trigonometric

/-!

Compute a rational lower enclosure for the squared sinc factors.
Only the proof interprets inputs and outputs as real numbers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.RationalSinc

/-- Imaginary sign of the positive imaginary unit raised to a power. -/
def imagSign (k : ℕ) : ℤ :=
  match k % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

private theorem imagSign_exact (k : ℕ) : (imagSign k : ℝ) = (Complex.I ^ k).im := by
  have hk : k = k % 4 + 4 * (k / 4) := (Nat.mod_add_div k 4).symm
  conv_rhs => rw [hk, pow_add, pow_mul]
  have h : Complex.I ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [h, one_pow, mul_one]
  have hr := Nat.mod_lt k (by decide : 0 < 4)
  interval_cases hk' : k % 4 <;> simp [imagSign, hk', pow_succ]

/-- The running rational sum of the imaginary terms of the exponential
Taylor series uses only a public term count. -/
def sinSum (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sinSum x n + (imagSign n : ℚ) * x ^ n / (n.factorial : ℚ)

private theorem cast_sum (x : ℚ) (n : ℕ) :
    (sinSum x n : ℝ) =
      (∑ k ∈ Finset.range n, ((x : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)).im := by
  induction n with
  | zero => simp [sinSum]
  | succ k ih =>
    rw [sinSum, Finset.sum_range_succ]
    push_cast
    rw [ih, imagSign_exact]
    have h : (((x : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)).im =
        (Complex.I ^ k).im * (x : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [mul_pow, ← Complex.ofReal_ratCast, ← Complex.ofReal_pow, Complex.div_natCast_im]
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, mul_comm ((x : ℝ) ^ k)]
    rw [Complex.add_im, h]

/-- The bound is rational and matches the geometric Taylor-tail bound. -/
def remainder (x : ℚ) (n : ℕ) : ℚ := 2 * |x| ^ n / (n.factorial : ℚ)

theorem sin_error (x : ℚ) (n : ℕ) (h : 2 * |x| ≤ (n : ℚ) + 1) :
    |(sinSum x n : ℝ) - Real.sin (x : ℝ)| ≤ (remainder x n : ℝ) := by
  have hn : 2 * |(x : ℝ)| ≤ (n : ℝ) + 1 := by exact_mod_cast h
  let z : ℂ := (x : ℂ) * Complex.I
  have hz : ‖z‖ = |(x : ℝ)| := by
    unfold z
    rw [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  have hr : ‖z‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n.succ : ℝ))).2
    rw [hz, Nat.cast_succ]
    linarith
  have he := (Complex.abs_im_le_norm (Complex.exp z - ∑ k ∈ Finset.range n, z ^ k / (k.factorial : ℂ))).trans
    (Complex.exp_bound' hr)
  have hi : (Complex.exp z).im = Real.sin (x : ℝ) := by
    simp [z, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  rw [Complex.sub_im, hi, ← cast_sum x n, abs_sub_comm, hz] at he
  unfold remainder
  push_cast
  exact he.trans_eq (by ring)

/-- Certified lower magnitude of sinc. Zero is handled exactly. -/
def lowerMagnitude (x : ℚ) (n : ℕ) : ℚ :=
  if x = 0 then 1 else max 0 ((|sinSum x n| - remainder x n) / |x|)

/-- Each emitted rational factor is nonnegative and below the ideal
factor. The loss is bounded even when the Taylor approximation changes
the sign of the sine. -/
theorem lowerMagnitude_error (x : ℚ) (n : ℕ) (h : 2 * |x| ≤ (n : ℚ) + 1) :
    let y := (lowerMagnitude x n : ℝ)
    let δ := if x = 0 then 0 else (2 * remainder x n / |x| : ℚ)
    0 ≤ y ∧ y ≤ |Real.sinc (x : ℝ)| ∧ |Real.sinc (x : ℝ)| - y ≤ (δ : ℝ) := by
  by_cases hx : x = 0
  · subst x
    simp [lowerMagnitude]
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have hP : 0 < |(x : ℝ)| := abs_pos.2 hx'
  rw [show Real.sinc (x : ℝ) = Real.sin (x : ℝ) / (x : ℝ) from Real.sinc_of_ne_zero hx', abs_div]
  simp only [lowerMagnitude, hx, ite_false, Rat.cast_max, Rat.cast_zero, Rat.cast_div,
    Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_abs]
  have he := abs_abs_sub_abs_le_abs_sub (a := (sinSum x n : ℝ)) (b := Real.sin (x : ℝ))
  have hr := (abs_le.mp (he.trans (sin_error x n h)))
  refine ⟨le_max_left _ _, max_le (div_nonneg (abs_nonneg _) hP.le) ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ hP.le
    linarith
  · apply (sub_le_sub_left (le_max_right 0 _) _).trans
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hP.le
    linarith

/-- The rational squared factor and its one-sided loss. -/
theorem square_error (x : ℚ) (n : ℕ) (h : 2 * |x| ≤ (n : ℚ) + 1) :
    let y := (lowerMagnitude x n : ℝ)
    let δ := if x = 0 then 0 else (4 * remainder x n / |x| : ℚ)
    0 ≤ y ^ 2 ∧ y ^ 2 ≤ Real.sinc (x : ℝ) ^ 2 ∧ Real.sinc (x : ℝ) ^ 2 - y ^ 2 ≤ (δ : ℝ) := by
  obtain ⟨hy, hu, hd⟩ := lowerMagnitude_error x n h
  let y := (lowerMagnitude x n : ℝ)
  let z := Real.sinc (x : ℝ)
  have hz : |z| ≤ 1 := Real.abs_sinc_le_one _
  refine ⟨sq_nonneg _, ?_, ?_⟩
  · rw [← sq_abs z]
    exact pow_le_pow_left₀ hy hu _
  · change z ^ 2 - y ^ 2 ≤ _
    rw [← sq_abs z, sq_sub_sq, mul_comm]
    change |z| - y ≤ _ at hd
    have hsum : |z| + y ≤ 2 := by linarith
    calc
      _ ≤ (|z| - y) * 2 := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hu)
      _ ≤ _ := by
        by_cases hx : x = 0
        · simp only [hx, ite_true, Rat.cast_zero] at hd ⊢
          linarith only [hd]
        · simp only [hx, ite_false, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_abs] at hd ⊢
          exact (mul_le_mul_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end QuantumAlgorithmResearch.QlsParallelDepth.RationalSinc
