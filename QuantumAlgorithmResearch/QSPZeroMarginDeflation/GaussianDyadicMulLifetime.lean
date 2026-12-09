module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPrimitiveLifetimeModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmetic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual radix state and suspended-frame bounds, with unchanged scan fees. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem mul_live_bit (x y : ℕ) (bit : Bool) (hb : x = 0 → bit = true) :
    gaussianNaturalMulLive (Nat.bit bit x) y = gaussianMulLiveStep y x bit (gaussianNaturalMulLive x y) := by
  unfold gaussianNaturalMulLive
  rw [Nat.binaryRec_eq bit x (.inr hb)]

theorem gaussian_natural_mul_live_previous (x y : ℕ) :
    (gaussianNaturalMulLive x y).previous = gaussianNaturalMul x y := by
  induction x using Nat.binaryRec' with
  | zero => rfl
  | bit bit x hb ih =>
    rw [mul_live_bit x y bit hb]
    dsimp only [gaussianMulLiveStep]
    rw [ih]
    unfold gaussianNaturalMul
    rw [Nat.binaryRec_eq bit x (.inr hb)]

theorem gaussian_signed_mul_live_previous (x y : ℤ) :
    (gaussianSignedMulLive x y).previous = gaussianSignedMul x y := by
  simp only [gaussianSignedMulLive, gaussianSignedMul, gaussian_natural_mul_live_previous]

private theorem mul_live_product_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size (by simp) (by simp)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

private theorem mul_live_step_bound (x y : ℕ) (bit : Bool) (hb : x = 0 → bit = true) :
    (gaussianMulLiveStep y x bit (gaussianNaturalMulLive x y)).peak ≤
      max (x.size + y.size + 4 + (gaussianNaturalMulLive x y).peak)
        (16 * ((Nat.bit bit x).size + y.size + 4)) := by
  have hc := gaussian_natural_mul_value x y
  have hp : (gaussianNaturalMul x y).value.size ≤ x.size + y.size := by rw [hc.1]; exact mul_live_product_bits x y
  have ha := gaussian_integer_add_bits ((gaussianNaturalMul x y).value : ℤ)
    ((gaussianNaturalMul x y).value : ℤ) (x.size + y.size) (x.size + y.size)
    (by simpa only [Int.natAbs_natCast] using hp) (by simpa only [Int.natAbs_natCast] using hp)
  have hdouble : ((gaussianNaturalMul x y).value + (gaussianNaturalMul x y).value).size ≤ x.size + y.size + 1 := by
    simpa only [← Nat.cast_add, Int.natAbs_natCast, max_self] using ha
  have hvalue : ((gaussianNaturalMul x y).value + (gaussianNaturalMul x y).value + (if bit then y else 0)).size ≤
      (Nat.bit bit x).size + y.size := by
    rw [hc.1]
    have he : x * y + x * y + (if bit then y else 0) = Nat.bit bit x * y := by cases bit <;> simp [Nat.bit] <;> ring
    rw [he]; exact mul_live_product_bits _ _
  have hn : (Nat.bit bit x).size = x.size + 1 := Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)
  have hr : (gaussianNaturalMul x y).rounds.size ≤ x.size := by rw [hc.2]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hr' : ((gaussianNaturalMul x y).rounds + 1).size ≤ x.size + 1 := by rw [hc.2]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  dsimp only [gaussianMulLiveStep]
  rw [gaussian_natural_mul_live_previous]
  apply max_le_max (le_refl _)
  cases bit <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.size_zero] at * <;> omega

theorem gaussian_natural_mul_live_peak (x y : ℕ) :
    (gaussianNaturalMulLive x y).peak ≤ 16 * (x.size + 1) * (x.size + y.size + 4) := by
  induction x using Nat.binaryRec' with
  | zero => simp [gaussianNaturalMulLive]
  | bit bit x hb ih =>
    rw [mul_live_bit x y bit hb]
    apply (mul_live_step_bound x y bit hb).trans
    rw [Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)]
    apply max_le <;> nlinarith only [ih, Nat.zero_le x.size, Nat.zero_le y.size]

/-- G329: whole old record and the actual recursive word-slot bound. -/
theorem gaussian_natural_mul_live_certificate (x y : ℕ) :
    (gaussianNaturalMulLive x y).previous = gaussianNaturalMul x y ∧
    (gaussianNaturalMulLive x y).peak ≤ 16 * (x.size + 1) * (x.size + y.size + 4) :=
  ⟨gaussian_natural_mul_live_previous x y, gaussian_natural_mul_live_peak x y⟩

/-- G330: both input signs share the single new magnitude recursion. -/
theorem gaussian_signed_mul_live_certificate (x y : ℤ) :
    (gaussianSignedMulLive x y).previous = gaussianSignedMul x y ∧
    (gaussianSignedMulLive x y).peak ≤ 64 * (x.natAbs.size + y.natAbs.size + 4) ^ 2 := by
  refine ⟨gaussian_signed_mul_live_previous x y, ?_⟩
  have hp := gaussian_natural_mul_live_peak x.natAbs y.natAbs
  have hm := mul_live_product_bits x.natAbs y.natAbs
  have hr : x.natAbs.size.size ≤ x.natAbs.size := Nat.size_le.mpr Nat.lt_two_pow_self
  dsimp only [gaussianSignedMulLive]
  rw [gaussian_natural_mul_live_previous]
  simp only [(gaussian_natural_mul_value _ _).1, (gaussian_natural_mul_value _ _).2]
  split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast, add_max, max_le_iff] <;>
    constructor <;> nlinarith only [hp, hm, hr, Nat.zero_le x.natAbs.size, Nat.zero_le y.natAbs.size]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
