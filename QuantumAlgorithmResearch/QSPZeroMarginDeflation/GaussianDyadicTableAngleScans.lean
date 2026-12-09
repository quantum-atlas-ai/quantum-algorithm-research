import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableEntryScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFullExpScans
set_option backward.isDefEq.respectTransparency false
/-! All angle products and the signed final quotient are the charged results. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_scan_phase_angle_value (pi : GaussianLogFraction) (p level j : ℕ) :
    (gaussianScanPhaseAngle pi p level j).value = gaussianIntegerPhaseAngle pi p level j := by
  simp only [gaussianScanPhaseAngle, gaussianScanNatAdd, gaussian_scan_pow2_value, gaussian_scan_nat_mul_value,
    gaussianScanNatCast, gaussian_scan_int_mul_value, gaussian_scan_int_div_value,
    gaussianIntegerPhaseAngle, Nat.cast_pow, Nat.cast_ofNat]

private theorem entry_mul_fee (S : ℕ) (hS : 1 ≤ S) (x y : ℤ)
    (hx : x.natAbs.size ≤ S) (hy : y.natAbs.size ≤ S) :
    (gaussianScanIntMul x y).charge ≤ 2048 * S ^ 2 := by
  calc
    _ ≤ 128 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := gaussian_scan_int_mul_charge x y
    _ ≤ 128 * (4 * S) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = _ := by ring

private theorem entry_nmul_fee (S x y : ℕ) (hS : 1 ≤ S) (hx : x.size ≤ S) (hy : y.size ≤ S) :
    (gaussianScanNatMul x y).charge ≤ 2048 * S ^ 2 := by
  calc
    _ ≤ 128 * (x.size + y.size + 2) ^ 2 := gaussian_scan_nat_mul_charge x y
    _ ≤ 128 * (4 * S) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = _ := by ring

private theorem entry_nmul_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size (by simp) (by simp)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

/-- G293: arbitrary fraction and indices; even zero denominators are total. -/
theorem gaussian_scan_phase_angle_certificate (pi : GaussianLogFraction) (p level j : ℕ) :
    let r := gaussianScanPhaseAngle pi p level j
    let S := p + level + j.size + pi.numerator.natAbs.size + pi.denominator.size + 16
    r.value = gaussianIntegerPhaseAngle pi p level j ∧ r.value.natAbs.size ≤ S ∧
    r.charge ≤ 65536 * S ^ 2 := by
  let S := p + level + j.size + pi.numerator.natAbs.size + pi.denominator.size + 16
  let twice := -2 * pi.numerator
  let num := twice * (j : ℤ)
  let scaled := (2 : ℤ) ^ p * num
  let den := pi.denominator * 2 ^ (level + 1)
  have hS : 16 ≤ S := by dsimp only [S]; omega
  have hp : p + 1 ≤ S := by dsimp only [S]; omega
  have hl : level + 2 ≤ S := by dsimp only [S]; omega
  have hj : j.size ≤ S := by dsimp only [S]; omega
  have hn : pi.numerator.natAbs.size ≤ S := by dsimp only [S]; omega
  have hd : pi.denominator.size ≤ S := by dsimp only [S]; omega
  have high : ((2 : ℤ) ^ p).natAbs.size = p + 1 := by norm_num [Int.natAbs_pow, Nat.size_pow]
  have low : (2 ^ (level + 1)).size = level + 2 := by simp only [Nat.size_pow]
  have ht : twice.natAbs.size ≤ 2 + pi.numerator.natAbs.size :=
    gaussian_integer_mul_bits (-2) pi.numerator 2 pi.numerator.natAbs.size (by decide) (le_refl _)
  have hnum : num.natAbs.size ≤ 2 + pi.numerator.natAbs.size + j.size :=
    gaussian_integer_mul_bits twice (j : ℤ) _ _ ht (by simp)
  have hscaled : scaled.natAbs.size ≤ S := by
    have h := gaussian_integer_mul_bits ((2 : ℤ) ^ p) num (p + 1) _ high.le hnum
    exact h.trans (by dsimp only [S]; omega)
  have hden : den.size ≤ S := by
    have h := entry_nmul_bits pi.denominator (2 ^ (level + 1))
    rw [low] at h
    exact h.trans (by dsimp only [S]; omega)
  have hq : (scaled / (den : ℤ)).natAbs.size ≤ S :=
    (Nat.size_le_size (Int.natAbs_ediv_le_natAbs scaled (den : ℤ))).trans hscaled
  have hout : (gaussianScanPhaseAngle pi p level j).value.natAbs.size ≤ S := by
    rw [gaussian_scan_phase_angle_value]; exact hq
  refine ⟨gaussian_scan_phase_angle_value pi p level j, hout, ?_⟩
  have hm1 := entry_mul_fee S (by omega) (-2) pi.numerator ((by decide : (-2 : ℤ).natAbs.size ≤ 2).trans (by omega)) hn
  have hm2 := entry_mul_fee S (by omega) twice (j : ℤ)
    (ht.trans (by dsimp only [S]; omega)) (by simpa only [Int.natAbs_natCast] using hj)
  have hm3 := entry_mul_fee S (by omega) ((2 : ℤ) ^ p) num (high.le.trans hp)
    (hnum.trans (by dsimp only [S]; omega))
  have hm4 := entry_nmul_fee S pi.denominator (2 ^ (level + 1)) (by omega) hd (low.le.trans hl)
  have hdiv : (gaussianScanIntDiv scaled den).charge ≤ 2048 * S ^ 2 := by
    calc
      _ ≤ 128 * (scaled.natAbs.size + den.size + 2) ^ 2 := gaussian_scan_int_div_charge scaled den
      _ ≤ 128 * (4 * S) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have hps : p.size ≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hls : level.size ≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have his : (level + 1).size ≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hpw : (2 ^ p).size ≤ S := by simp only [Nat.size_pow]; exact hp
  have hlin : S ≤ S ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ S) (by decide : 1 ≤ 2)
  simp only [gaussianScanPhaseAngle, gaussianScanNatAdd, gaussian_scan_pow2_value, gaussian_scan_nat_mul_value,
    gaussianScanNatCast, gaussian_scan_int_mul_value, gaussian_scan_int_div_value, Nat.cast_pow, Nat.cast_ofNat]
  dsimp only [gaussianScanNatPow2]
  simp only [show (1 : ℕ).size = 1 by decide]
  dsimp only [twice, num, scaled, den] at hm1 hm2 hm3 hm4 hdiv hq
  change _ ≤ 65536 * S ^ 2
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
