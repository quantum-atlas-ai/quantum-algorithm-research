module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmetic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Erasure and operand-sensitive envelopes of the shared scan primitives.
These are declared scans and the actual binary kernels, not host timing. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_scan_nat_mul_value (x y : ℕ) :
    (gaussianScanNatMul x y).value = x * y := by
  simp only [gaussianScanNatMul, (gaussian_signed_mul_certificate (x : ℤ) (y : ℤ)).1,
    Int.natAbs_mul, Int.natAbs_natCast]

theorem gaussian_scan_int_mul_value (x y : ℤ) :
    (gaussianScanIntMul x y).value = x * y := (gaussian_signed_mul_certificate x y).1

theorem gaussian_scan_pow2_value (e : ℕ) :
    (gaussianScanNatPow2 e).value = 2 ^ e := by
  change (1 : ℕ) <<< e = 2 ^ e
  exact Nat.one_shiftLeft e

theorem gaussian_scan_int_div_value (x : ℤ) (D : ℕ) :
    (gaussianScanIntDiv x D).value = x / (D : ℤ) := by
  dsimp only [gaussianScanIntDiv]
  rw [(gaussian_charged_signed_certificate x D).1, (gaussian_signed_division_correct x D).1]

private theorem scan_nat_mul_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size
    (by simp) (by simp)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

theorem gaussian_scan_nat_mul_charge (x y : ℕ) :
    (gaussianScanNatMul x y).charge ≤ 128 * (x.size + y.size + 2) ^ 2 := by
  let S := x.size + y.size + 2
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hs : S ≤ S ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hS (by decide : 1 ≤ 2)
  have h := (gaussian_signed_mul_certificate (x : ℤ) (y : ℤ)).2.2
  simp only [Int.natAbs_natCast] at h
  have hb : (gaussianSignedMul (x : ℤ) (y : ℤ)).value.natAbs.size ≤ x.size + y.size := by
    rw [(gaussian_signed_mul_certificate (x : ℤ) (y : ℤ)).1]
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using scan_nat_mul_bits x y
  change (gaussianSignedMul (x : ℤ) (y : ℤ)).charge + x.size + y.size +
    (gaussianSignedMul (x : ℤ) (y : ℤ)).value.natAbs.size + 3 ≤ 128 * S ^ 2
  change (gaussianSignedMul (x : ℤ) (y : ℤ)).charge ≤ 64 * S ^ 2 at h
  have hcopy : x.size + y.size + (gaussianSignedMul (x : ℤ) (y : ℤ)).value.natAbs.size + 3 ≤ 3 * S := by
    dsimp only [S]
    omega
  nlinarith only [h, hcopy, hs]

theorem gaussian_scan_int_mul_charge (x y : ℤ) :
    (gaussianScanIntMul x y).charge ≤ 128 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := by
  let S := x.natAbs.size + y.natAbs.size + 2
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hs : S ≤ S ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hS (by decide : 1 ≤ 2)
  have h := (gaussian_signed_mul_certificate x y).2.2
  have hb : (gaussianSignedMul x y).value.natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
    rw [(gaussian_signed_mul_certificate x y).1]
    exact gaussian_integer_mul_bits x y _ _ (le_refl _) (le_refl _)
  change (gaussianSignedMul x y).charge + (gaussianSignedMul x y).value.natAbs.size + 1 ≤ 128 * S ^ 2
  change (gaussianSignedMul x y).charge ≤ 64 * S ^ 2 at h
  have hcopy : (gaussianSignedMul x y).value.natAbs.size + 1 ≤ S := by dsimp [S]; omega
  nlinarith only [h, hcopy, hs]

theorem gaussian_scan_int_div_charge (x : ℤ) (D : ℕ) :
    (gaussianScanIntDiv x D).charge ≤ 128 * (x.natAbs.size + D.size + 2) ^ 2 := by
  let S := x.natAbs.size + D.size + 2
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hs : S ≤ S ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hS (by decide : 1 ≤ 2)
  have h := (gaussian_charged_signed_certificate x D).2
  have hv : (gaussianChargedSignedDivision x D).value.quotient = x / (D : ℤ) := by
    rw [(gaussian_charged_signed_certificate x D).1, (gaussian_signed_division_correct x D).1]
  have hb : (gaussianChargedSignedDivision x D).value.quotient.natAbs.size ≤ x.natAbs.size := by
    rw [hv]
    by_cases hD : D = 0
    · subst D; simp
    · exact gaussian_integer_div_bits x D _ (by omega) (le_refl _)
  change (gaussianChargedSignedDivision x D).charge +
    (gaussianChargedSignedDivision x D).value.quotient.natAbs.size + 1 ≤ 128 * S ^ 2
  change (gaussianChargedSignedDivision x D).charge ≤ 64 * S ^ 2 at h
  have hcopy : (gaussianChargedSignedDivision x D).value.quotient.natAbs.size + 1 ≤ S := by dsimp [S]; omega
  nlinarith only [h, hcopy, hs]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
