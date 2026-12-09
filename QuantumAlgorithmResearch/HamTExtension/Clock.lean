module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate
open Finset Complex

namespace HamTExtension

@[expose] public noncomputable section

/-- The common phase at the real clock time. -/
def clockPhase (s : ℝ) : ℂ := Complex.exp (-(↑(Real.pi * s) * I))

/-- The displaced Fourier phase at a clock position. -/
def clockPoint {N : ℕ} [NeZero N] (s : ℝ) (j : ZMod N) : ℂ :=
  clockPhase s * ZMod.stdAddChar j

/-- Position amplitudes with the normalization factor omitted. -/
def clockSum {N : ℕ} [NeZero N] (M : ℕ) (s : ℝ) (j : ZMod N) : ℂ :=
  ∑ l ∈ range M, clockPoint s j ^ l

/-- Squared position amplitudes of the normalized Fourier clock. -/
def clockWeight {N : ℕ} [NeZero N] (M : ℕ) (s : ℝ) (j : ZMod N) : ℝ :=
  Complex.normSq (clockSum M s j) / ((M : ℝ) * N)

/-- The common phase has absolute value one. -/
private theorem norm_clockPhase (s : ℝ) : ‖clockPhase s‖ = 1 := by
  simp [clockPhase, Complex.norm_exp, Complex.mul_re]

/-- The displaced Fourier phase has absolute value one. -/
private theorem norm_clockPoint {N : ℕ} [NeZero N] (s : ℝ) (j : ZMod N) :
    ‖clockPoint s j‖ = 1 := by
  simp [clockPoint, norm_clockPhase, ZMod.stdAddChar_apply]

/-- Orthogonality of the discrete characters, with the normalization left visible. -/
private theorem char_sum {N : ℕ} [NeZero N] (b : ZMod N) :
    ∑ j : ZMod N, ZMod.stdAddChar (b * j) = if b = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

/-- Multiplication by a bounded frequency gives orthogonal modes even at a non-grid time. -/
private theorem mode_pair_sum {N : ℕ} [NeZero N] (s : ℝ) {a b : ℕ}
    (ha : a < N) (hb : b < N) :
    ∑ j : ZMod N, clockPoint s j ^ a * conj (clockPoint s j ^ b) =
      if a = b then (N : ℂ) else 0 := by
  have hmode (k : ℕ) (j : ZMod N) :
      clockPoint s j ^ k = clockPhase s ^ k * ZMod.stdAddChar ((k : ZMod N) * j) := by
    rw [clockPoint, mul_pow, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  by_cases hab : a = b
  · subst b
    simp only [ite_true]
    have hterm (j : ZMod N) : clockPoint s j ^ a * conj (clockPoint s j ^ a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_clockPoint, one_pow,
        one_pow, ofReal_one]
    simp only [hterm, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · have hcast : (a : ZMod N) - b ≠ 0 := by
      intro h
      apply hab
      have he := congrArg ZMod.val (sub_eq_zero.mp h)
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using he
    have hterm (j : ZMod N) :
        clockPoint s j ^ a * conj (clockPoint s j ^ b) =
          (clockPhase s ^ a * conj (clockPhase s ^ b)) *
            ZMod.stdAddChar (((a : ZMod N) - (b : ZMod N)) * j) := by
      rw [hmode a, hmode b, map_mul (starRingEnd ℂ), sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul,
        AddChar.map_neg_eq_inv, Complex.inv_eq_conj]
      · ring
      · simp [ZMod.stdAddChar_apply]
    simp only [hterm, ← mul_sum, char_sum, ite_eq_right hab, ite_eq_right hcast, mul_zero]

/-- After multiplying by one extra phase, exactly the adjacent frequencies survive. -/
private theorem clock_sum_shifted {M N : ℕ} [NeZero N] (hMN : M < N)
    (s : ℝ) (r : ℕ) (hr : r ≤ 1) :
    ∑ j : ZMod N, (clockSum M s j * conj (clockSum M s j)) * clockPoint s j ^ r =
      (↑(M - r) : ℂ) * N := by
  calc
    _ = ∑ b ∈ range M, ∑ a ∈ range M,
          ∑ j : ZMod N, clockPoint s j ^ (a + r) * conj (clockPoint s j ^ b) := by
      simp only [clockSum, map_sum, sum_mul, mul_sum, pow_add]
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro j hj
      ring
    _ = ∑ a ∈ range M, ∑ b ∈ range M,
          ∑ j : ZMod N, clockPoint s j ^ (a + r) * conj (clockPoint s j ^ b) := sum_comm
    _ = ∑ a ∈ range M, if a + r < M then (N : ℂ) else 0 := by
      apply sum_congr rfl
      intro a ha
      have ha' := mem_range.mp ha
      have haN : a + r < N := by omega
      calc
        _ = ∑ b ∈ range M, if a + r = b then (N : ℂ) else 0 := by
          apply sum_congr rfl
          intro b hb
          exact mode_pair_sum s haN (lt_trans (mem_range.mp hb) hMN)
        _ = _ := by
          rw [Finset.sum_ite_eq]
          simp only [mem_range]
    _ = _ := by
      rw [← sum_filter]
      have hfilter : (range M).filter (fun a => a + r < M) = range (M - r) := by
        ext a
        simp only [mem_filter, mem_range]
        omega
      simp [hfilter]

/-- The first moment is independent of the real time, provided the shifted modes do not alias. -/
theorem clock_first_moment {M N : ℕ} [NeZero N] (hM : 0 < M) (hMN : M < N) (s : ℝ) :
    ∑ j : ZMod N, (clockWeight M s j : ℂ) * clockPoint s j =
      (↑(M - 1) : ℂ) / M := by
  have h := clock_sum_shifted hMN s 1 le_rfl
  simp only [pow_one] at h
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  calc
    _ = (∑ j : ZMod N, (clockSum M s j * conj (clockSum M s j)) * clockPoint s j) /
        ((M : ℂ) * N) := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro j hj
      simp only [clockWeight, ofReal_div, ofReal_mul, ofReal_natCast, ← Complex.mul_conj]
      ring
    _ = _ := by rw [h]; field_simp

/-- The displaced position probabilities sum to one. -/
theorem clock_weight_sum {M N : ℕ} [NeZero N] (hM : 0 < M) (hMN : M < N) (s : ℝ) :
    ∑ j : ZMod N, clockWeight M s j = 1 := by
  have h := clock_sum_shifted hMN s 0 (by omega)
  simp only [pow_zero, mul_one, Nat.sub_zero, Complex.mul_conj] at h
  have h' : ∑ j : ZMod N, Complex.normSq (clockSum M s j) = (M : ℝ) * N := by
    exact_mod_cast h
  have hp : (M : ℝ) * N ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr (NeZero.ne N))
  simp only [clockWeight, ← sum_div, h', div_self hp]

/-- Squared chord distance to the moving center has mean (1/(2M)) on the half-chord scale. -/
theorem clock_half_chord_mean {M N : ℕ} [NeZero N] (hM : 0 < M) (hMN : M < N) (s : ℝ) :
    ∑ j : ZMod N, clockWeight M s j * ((1 - (clockPoint s j).re) / 2) =
      1 / (2 * (M : ℝ)) := by
  have h := congrArg Complex.re (clock_first_moment hM hMN s)
  change Complex.re (∑ j : ZMod N, (clockWeight M s j : ℂ) * clockPoint s j) =
    Complex.re ((↑(M - 1) : ℂ) / M) at h
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div] at h
  simp only [← mul_div_assoc, mul_sub, mul_one, ← sum_div, sum_sub_distrib,
    clock_weight_sum hM hMN s, h, Nat.cast_sub (Nat.one_le_of_lt hM), Nat.cast_one]
  have hMp : (M : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end

end HamTExtension
