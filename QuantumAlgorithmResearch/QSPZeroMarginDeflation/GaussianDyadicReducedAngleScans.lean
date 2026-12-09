import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionScans
set_option backward.isDefEq.respectTransparency false
/-! The actual paid Machin fraction, signed reduction and final scaled
quotient produce the original reduced angle. The full FFT driver is separate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_scan_reduced_angle_value (a b : ℕ) (y : ℤ) :
    (gaussianScanReducedAngle a y b).value = gaussianReducedAngle a y b := by
  simp only [gaussianScanReducedAngle, gaussianReducedAngle, gaussianScanNatSize,
    gaussianScanNatAdd, gaussian_scan_pi_value, (gaussian_counted_pi_correct _).1,
    gaussian_scan_phase_reduction_value, gaussian_scan_pow2_value, gaussianScanNatCast,
    gaussian_scan_int_mul_value, gaussian_scan_int_div_value, Nat.cast_pow, Nat.cast_ofNat]

private def angle_scan_fee (a b : ℕ) (y : ℤ) : ℕ :=
  let K := b + y.natAbs.size + 2
  let pi := gaussianIntegerPi K
  let r := gaussianPhaseReduction a y pi
  let u := (2 : ℤ) ^ (b + 3) * r.remainder
  (gaussianScanNatSize y.natAbs).charge + (gaussianScanNatAdd b y.natAbs.size).charge +
    (gaussianScanNatAdd (b + y.natAbs.size) 2).charge + (gaussianScanPi K).charge +
    (gaussianScanPhaseReduction a y pi).charge + (gaussianScanNatAdd b 3).charge +
    (gaussianScanNatPow2 (b + 3)).charge + (gaussianScanNatCast (2 ^ (b + 3))).charge +
    (gaussianScanIntMul ((2 : ℤ) ^ (b + 3)) r.remainder).charge +
    (gaussianScanIntDiv u r.denominator).charge +
    8 * (a.size + b.size + y.natAbs.size + (u / (r.denominator : ℤ)).natAbs.size + 8)

private theorem angle_scan_fee_eq (a b : ℕ) (y : ℤ) :
    (gaussianScanReducedAngle a y b).charge = angle_scan_fee a b y := by
  simp only [gaussianScanReducedAngle, angle_scan_fee, gaussianScanNatSize, gaussianScanNatAdd,
    gaussian_scan_pi_value, (gaussian_counted_pi_correct _).1, gaussian_scan_phase_reduction_value,
    gaussian_scan_pow2_value, gaussianScanNatCast, gaussian_scan_int_mul_value,
    gaussian_scan_int_div_value, Nat.cast_pow, Nat.cast_ofNat]

/-- G274: input-dependent total scalar fee, with no local word premise. -/
theorem gaussian_scan_reduced_angle_certificate (a b : ℕ) (y : ℤ) :
    let r := gaussianScanReducedAngle a y b
    r.value = gaussianReducedAngle a y b ∧
    r.charge ≤ (2 : ℕ) ^ 40 * (a + b + y.natAbs.size + 80) ^ 5 := by
  refine ⟨gaussian_scan_reduced_angle_value a b y, ?_⟩
  let U := a + b + y.natAbs.size + 80
  let K := b + y.natAbs.size + 2
  let pi := gaussianIntegerPi K
  let r := gaussianPhaseReduction a y pi
  let R := a + y.natAbs.size + pi.numerator.natAbs.size + pi.denominator.size + 8
  let u := (2 : ℤ) ^ (b + 3) * r.remainder
  have hU : 80 ≤ U := by dsimp only [U]; omega
  have hK : K + 8 ≤ U := by dsimp only [K, U]; omega
  have h12 : U ≤ U ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ U) (by decide : 1 ≤ 2)
  have h25 : U ^ 2 ≤ U ^ 5 := pow_le_pow_right₀ (by omega : 1 ≤ U) (by decide)
  have h45 : U ^ 4 ≤ U ^ 5 := pow_le_pow_right₀ (by omega : 1 ≤ U) (by decide)
  have hpi := gaussian_integer_pi_bits K
  have hpb : gaussianPiBits K ≤ 16 * U ^ 2 := hpi.2.2.2.trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hK 2))
  have hpn : pi.numerator.natAbs.size ≤ 16 * U ^ 2 := hpi.1.trans hpb
  have hpd : pi.denominator.size ≤ 16 * U ^ 2 := hpi.2.1.trans hpb
  have hcoords : a + y.natAbs.size + 8 ≤ U := by dsimp only [U]; omega
  have hR : R ≤ 64 * U ^ 2 := by
    dsimp only [R]
    nlinarith only [hpn, hpd, hcoords, h12]
  have hred := gaussian_scan_phase_reduction_certificate a y pi
  have hrem : r.remainder.natAbs.size ≤ 64 * U ^ 2 := by
    have h := hred.2.2.2.1
    rw [hred.1] at h
    exact h.trans hR
  have hden : r.denominator.size ≤ 64 * U ^ 2 := by
    have h := hred.2.2.2.2
    rw [hred.1] at h
    exact h.trans hR
  have hredfee : (gaussianScanPhaseReduction a y pi).charge ≤ (2 : ℕ) ^ 29 * U ^ 4 := by
    calc
      _ ≤ 131072 * R ^ 2 := hred.2.1
      _ ≤ 131072 * (64 * U ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR 2)
      _ = _ := by ring
  have hpifee : (gaussianScanPi K).charge ≤ (2 : ℕ) ^ 30 * U ^ 5 :=
    (gaussian_scan_pi_certificate K).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK 5))
  have hb : b + 4 ≤ U := by dsimp only [U]; omega
  have hscale : ((2 : ℤ) ^ (b + 3)).natAbs.size ≤ U := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, Nat.size_pow, Nat.add_assoc] using hb
  have hu : u.natAbs.size ≤ 128 * U ^ 2 := by
    have h := gaussian_integer_mul_bits ((2 : ℤ) ^ (b + 3)) r.remainder U (64 * U ^ 2) hscale hrem
    exact h.trans (by nlinarith only [h12])
  have hquot : (u / (r.denominator : ℤ)).natAbs.size ≤ 128 * U ^ 2 :=
    (Nat.size_le_size (Int.natAbs_ediv_le_natAbs u (r.denominator : ℤ))).trans hu
  have hm : (gaussianScanIntMul ((2 : ℤ) ^ (b + 3)) r.remainder).charge ≤ (2 : ℕ) ^ 21 * U ^ 4 := by
    calc
      _ ≤ 128 * (((2 : ℤ) ^ (b + 3)).natAbs.size + r.remainder.natAbs.size + 2) ^ 2 :=
        gaussian_scan_int_mul_charge ((2 : ℤ) ^ (b + 3)) r.remainder
      _ ≤ 128 * (128 * U ^ 2) ^ 2 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by nlinarith only [hscale, hrem, h12, hU]) 2)
      _ = _ := by ring
  have hd : (gaussianScanIntDiv u r.denominator).charge ≤ (2 : ℕ) ^ 23 * U ^ 4 := by
    calc
      _ ≤ 128 * (u.natAbs.size + r.denominator.size + 2) ^ 2 := gaussian_scan_int_div_charge u r.denominator
      _ ≤ 128 * (256 * U ^ 2) ^ 2 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by nlinarith only [hu, hden, hU]) 2)
      _ = _ := by ring
  have hy : y.natAbs.size ≤ U := by dsimp only [U]; omega
  have hys : y.natAbs.size.size ≤ U := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hy
  have has : a.size ≤ U := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp only [U]; omega)
  have hbs : b.size ≤ U := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hbms : (b + y.natAbs.size).size ≤ U :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp only [U]; omega)
  have hps : (b + 3).size ≤ U := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hpw : (2 ^ (b + 3)).size ≤ U := by simpa only [Nat.size_pow, Nat.add_assoc] using hb
  have hlinear : y.natAbs.size + 1 + 4 * (b.size + y.natAbs.size.size + 2) +
      4 * ((b + y.natAbs.size).size + 2 + 2) + 4 * (b.size + 2 + 2) +
      (b + 3 + (b + 3).size + 3) + ((2 ^ (b + 3)).size + 1) +
      8 * (a.size + b.size + y.natAbs.size + (u / (r.denominator : ℤ)).natAbs.size + 8) ≤ 2048 * U ^ 2 := by
    nlinarith only [hy, hys, has, hbs, hbms, hps, hpw, hquot, hb, h12, hU]
  rw [angle_scan_fee_eq]
  dsimp only [angle_scan_fee, gaussianScanNatSize, gaussianScanNatAdd, gaussianScanNatPow2, gaussianScanNatCast]
  simp only [show (2 : ℕ).size = 2 by decide, show (3 : ℕ).size = 2 by decide]
  dsimp only [u, r, pi, K] at hpifee hredfee hm hd hlinear
  change _ ≤ (2 : ℕ) ^ 40 * U ^ 5
  norm_num at hpifee hredfee hm hd ⊢
  nlinarith only [hpifee, hredfee, hm, hd, hlinear, h25, h45, Nat.zero_le (U ^ 5)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
