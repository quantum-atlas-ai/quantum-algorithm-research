import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPhaseScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPiScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitResourcesModel
set_option backward.isDefEq.respectTransparency false
/-! Full-value erasure and operand-sensitive scan bounds for signed reduction.
The work lists occur only in proofs. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

theorem gaussian_scan_signed_divmod_value (x modulus : ℤ) :
    (gaussianScanSignedDivMod x modulus).value = (x / modulus, x % modulus) := by
  simp only [gaussianScanSignedDivMod, (gaussian_charged_signed_certificate x modulus.natAbs).1,
    (gaussian_signed_division_correct x modulus.natAbs).1,
    (gaussian_signed_division_correct x modulus.natAbs).2.1]
  by_cases hn : modulus < 0
  · simp only [if_pos hn, gaussianScanIntNeg]
    rw [Int.natCast_natAbs, abs_of_neg hn, Int.ediv_neg, Int.emod_neg, neg_neg]
  · simp only [if_neg hn]
    rw [Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt hn)]

/-- G255: all three fields, for arbitrary signed and zero finite fractions. -/
theorem gaussian_scan_phase_reduction_value (a : ℕ) (y : ℤ) (pi : GaussianLogFraction) :
    (gaussianScanPhaseReduction a y pi).value = gaussianPhaseReduction a y pi := by
  simp only [gaussianScanPhaseReduction, gaussianScanNatAdd, gaussian_scan_pow2_value,
    gaussianScanNatCast, gaussian_scan_int_mul_value, gaussian_scan_signed_divmod_value,
    gaussian_scan_nat_mul_value, Nat.cast_pow, Nat.cast_ofNat, gaussianPhaseReduction]

/-- G257: the actual shared scanned pi supplies the actual reduction. -/
theorem gaussian_scan_reduced_angle_value (a : ℕ) (y : ℤ) (b : ℕ) :
    (gaussianScanReducedAngle a y b).value = gaussianReducedAngle a y b := by
  simp only [gaussianScanReducedAngle, gaussianScanNatSize, gaussianScanNatAdd,
    gaussian_scan_integer_pi_value, gaussian_scan_phase_reduction_value,
    gaussian_scan_pow2_value, gaussianScanNatCast, gaussian_scan_int_mul_value,
    gaussian_scan_int_div_value, Nat.cast_pow, Nat.cast_ofNat, gaussianReducedAngle]

private theorem size_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem divmod_fee (x modulus : ℤ) (W : ℕ)
    (hx : x.natAbs.size ≤ W) (hm : modulus.natAbs.size ≤ W)
    (hq : (gaussianScanSignedDivMod x modulus).value.1.natAbs.size ≤ W)
    (hr : (gaussianScanSignedDivMod x modulus).value.2.natAbs.size ≤ W) :
    (gaussianScanSignedDivMod x modulus).charge ≤ 1024 * (W + 8) ^ 2 := by
  have hq' : (gaussianChargedSignedDivision x modulus.natAbs).value.quotient.natAbs.size ≤ W := by
    by_cases hn : modulus < 0 <;>
      simpa only [gaussianScanSignedDivMod, if_pos, if_neg, hn, gaussianScanIntNeg,
        ite_true, ite_false, Int.natAbs_neg] using hq
  have hr' : (gaussianChargedSignedDivision x modulus.natAbs).value.remainder.natAbs.size ≤ W := hr
  have hd : (gaussianChargedSignedDivision x modulus.natAbs).charge ≤ 256 * (W + 8) ^ 2 := by
    calc
      _ ≤ 64 * (x.natAbs.size + modulus.natAbs.size + 2) ^ 2 :=
        (gaussian_charged_signed_certificate x modulus.natAbs).2
      _ ≤ 64 * (2 * (W + 8)) ^ 2 := by gcongr; omega
      _ = _ := by ring
  have hl : W + 8 ≤ (W + 8) ^ 2 := by nlinarith
  dsimp only [gaussianScanSignedDivMod]
  split_ifs <;> simp only [gaussianScanIntNeg, Int.natAbs_neg] <;>
    nlinarith only [hd, hl, hx, hm, hq', hr']

private theorem int_mul_fee (x y : ℤ) (W : ℕ)
    (hx : x.natAbs.size ≤ W) (hy : y.natAbs.size ≤ W) :
    (gaussianScanIntMul x y).charge ≤ 512 * (W + 8) ^ 2 := by
  calc
    _ ≤ 128 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := gaussian_scan_int_mul_charge x y
    _ ≤ 128 * (2 * (W + 8)) ^ 2 := by gcongr; omega
    _ = _ := by ring

private theorem nat_mul_fee (x y W : ℕ) (hx : x.size ≤ W) (hy : y.size ≤ W) :
    (gaussianScanNatMul x y).charge ≤ 512 * (W + 8) ^ 2 := by
  calc
    _ ≤ 128 * (x.size + y.size + 2) ^ 2 := gaussian_scan_nat_mul_charge x y
    _ ≤ 128 * (2 * (W + 8)) ^ 2 := by gcongr; omega
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
private theorem reduction_fee (a K W : ℕ) (y : ℤ)
    (h : ∀ z ∈ gaussianPhaseReductionWork a K y, z.natAbs.size ≤ W) :
    (gaussianScanPhaseReduction a y (gaussianIntegerPi K)).charge ≤ 16384 * (W + 8) ^ 2 := by
  let pi := gaussianIntegerPi K
  let r := gaussianPhaseReduction a y pi
  have hy : y.natAbs.size ≤ W := h _ (by simp [gaussianPhaseReductionWork])
  have hn : pi.numerator.natAbs.size ≤ W := h _ (by simp [gaussianPhaseReductionWork, pi])
  have hd : pi.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (pi.denominator : ℤ) (by simp [gaussianPhaseReductionWork, pi])
  have hp : (2 ^ a : ℕ).size ≤ W := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] using
      h ((2 : ℤ) ^ a) (by simp [gaussianPhaseReductionWork])
  have hp' : (2 ^ (a + 1) : ℕ).size ≤ W := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] using
      h ((2 : ℤ) ^ (a + 1)) (by simp [gaussianPhaseReductionWork])
  have ha : a + 2 ≤ W := by simpa only [Nat.size_pow] using hp'
  have has : a.size ≤ W := (size_self a).trans (by omega)
  have haps : (a + 1).size ≤ W := (size_self (a + 1)).trans (by omega)
  have hnum : (y * pi.denominator).natAbs.size ≤ W := h _ (by simp [gaussianPhaseReductionWork, pi])
  have hmod : ((2 : ℤ) ^ (a + 1) * pi.numerator).natAbs.size ≤ W :=
    h _ (by simp [gaussianPhaseReductionWork, pi])
  have hq : r.quotient.natAbs.size ≤ W := h _ (by simp [gaussianPhaseReductionWork, r, pi])
  have hr : r.remainder.natAbs.size ≤ W := h _ (by simp [gaussianPhaseReductionWork, r, pi])
  have hden : r.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (r.denominator : ℤ) (by simp [gaussianPhaseReductionWork, r, pi])
  have m1 := int_mul_fee y pi.denominator W hy (by simpa only [Int.natAbs_natCast] using hd)
  have m2 := int_mul_fee ((2 : ℤ) ^ (a + 1)) pi.numerator W
    (by simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] using hp') hn
  have m3 := nat_mul_fee (2 ^ a) pi.denominator W hp hd
  have dv := divmod_fee (y * pi.denominator) ((2 : ℤ) ^ (a + 1) * pi.numerator) W hnum hmod
    (by rw [gaussian_scan_signed_divmod_value]; exact hq)
    (by rw [gaussian_scan_signed_divmod_value]; exact hr)
  have hcopy : 8 * (a.size + y.natAbs.size + pi.numerator.natAbs.size + pi.denominator.size +
      (a + 1).size + (2 ^ a : ℕ).size + (2 ^ (a + 1) : ℕ).size +
      (y * pi.denominator).natAbs.size + ((2 : ℤ) ^ (a + 1) * pi.numerator).natAbs.size +
      r.quotient.natAbs.size + r.remainder.natAbs.size + r.denominator.size + 8) ≤
      128 * (W + 8) := by omega
  have hl : W + 8 ≤ (W + 8) ^ 2 := by nlinarith
  simp only [gaussianScanPhaseReduction, gaussianScanNatAdd, gaussian_scan_pow2_value,
    gaussianScanNatCast, gaussian_scan_int_mul_value, gaussian_scan_signed_divmod_value,
    gaussian_scan_nat_mul_value, Nat.cast_pow, Nat.cast_ofNat]
  change 4 * (a.size + (1 : ℕ).size + 2) + (gaussianScanNatPow2 a).charge +
    (gaussianScanNatPow2 (a + 1)).charge + (pi.denominator.size + 1) +
    ((2 ^ (a + 1) : ℕ).size + 1) + (gaussianScanIntMul y pi.denominator).charge +
    (gaussianScanIntMul ((2 : ℤ) ^ (a + 1)) pi.numerator).charge +
    (gaussianScanSignedDivMod (y * pi.denominator) ((2 : ℤ) ^ (a + 1) * pi.numerator)).charge +
    (gaussianScanNatMul (2 ^ a) pi.denominator).charge +
    8 * (a.size + y.natAbs.size + pi.numerator.natAbs.size + pi.denominator.size +
      (a + 1).size + (2 ^ a : ℕ).size + (2 ^ (a + 1) : ℕ).size +
      (y * pi.denominator).natAbs.size + ((2 : ℤ) ^ (a + 1) * pi.numerator).natAbs.size +
      r.quotient.natAbs.size + r.remainder.natAbs.size + r.denominator.size + 8) ≤ _
  simp only [gaussianScanNatPow2]
  norm_num only [show (1 : ℕ).size = 1 by decide]
  nlinarith only [m1, m2, m3, dv, hcopy, hl, has, haps, ha, hd, hp']

/-- G256: original work operands, with power writing and all copies included. -/
theorem gaussian_scan_phase_reduction_charge (a K W : ℕ) (y : ℤ)
    (h : ∀ z ∈ gaussianPhaseReductionWork a K y, z.natAbs.size ≤ W) :
    (gaussianScanPhaseReduction a y (gaussianIntegerPi K)).charge ≤
      32768 * (W + a + K + 32) ^ 2 := by
  exact (reduction_fee a K W y h).trans (by gcongr <;> omega)

set_option maxHeartbeats 1200000 in
private theorem angle_finish_fee (a : ℕ) (y : ℤ) (b W : ℕ)
    (hr : ∀ z ∈ gaussianPhaseReductionWork a (b + y.natAbs.size + 2) y, z.natAbs.size ≤ W)
    (ha : ∀ z ∈ gaussianReducedAngleWork a y b, z.natAbs.size ≤ W) :
    let K := b + y.natAbs.size + 2
    (gaussianScanReducedAngle a y b).charge ≤ (gaussianScanIntegerPi K).charge +
      (gaussianScanPhaseReduction a y (gaussianIntegerPi K)).charge + 16384 * (W + 8) ^ 2 := by
  let K := b + y.natAbs.size + 2
  let pi := gaussianIntegerPi K
  let r := gaussianPhaseReduction a y pi
  have hy : y.natAbs.size ≤ W := hr _ (by simp [gaussianPhaseReductionWork])
  have hn : pi.numerator.natAbs.size ≤ W := hr _ (by simp [gaussianPhaseReductionWork, pi, K])
  have hd : pi.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hr (pi.denominator : ℤ)
      (by simp [gaussianPhaseReductionWork, pi, K])
  have hq : r.quotient.natAbs.size ≤ W := hr _ (by simp [gaussianPhaseReductionWork, r, pi, K])
  have hrem : r.remainder.natAbs.size ≤ W := ha _ (by simp [gaussianReducedAngleWork, r, pi, K])
  have hden : r.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using ha (r.denominator : ℤ)
      (by simp [gaussianReducedAngleWork, r, pi, K])
  have hp : (2 ^ (b + 3) : ℕ).size ≤ W := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] using
      ha ((2 : ℤ) ^ (b + 3)) (by simp [gaussianReducedAngleWork])
  have hb : b + 4 ≤ W := by simpa only [Nat.size_pow] using hp
  have hexp : a + 1 ≤ W := by
    have hh := hr ((2 : ℤ) ^ a) (by simp [gaussianPhaseReductionWork])
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl, Nat.size_pow] using hh
  have hs : (a.size ≤ W) ∧ (b.size ≤ W) ∧ (y.natAbs.size.size ≤ W) ∧
      ((b + y.natAbs.size).size ≤ 2 * W) ∧ (K.size ≤ 2 * W + 2) ∧
      ((b + 3).size ≤ W) := by
    have h1 := size_self a
    have h2 := size_self b
    have h3 := size_self y.natAbs.size
    have h4 := size_self (b + y.natAbs.size)
    have h5 := size_self K
    have h6 := size_self (b + 3)
    omega
  obtain ⟨has, hbs, hss, hbase, hK, hps⟩ := hs
  have hscaled : ((2 : ℤ) ^ (b + 3) * r.remainder).natAbs.size ≤ W :=
    ha _ (by simp [gaussianReducedAngleWork, r, pi, K])
  have hout : (gaussianReducedAngle a y b).natAbs.size ≤ W := ha _ (by simp [gaussianReducedAngleWork])
  have m1 := int_mul_fee ((2 : ℤ) ^ (b + 3)) r.remainder W
    (by simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] using hp) hrem
  have m2 : (gaussianScanIntDiv ((2 : ℤ) ^ (b + 3) * r.remainder) r.denominator).charge ≤
      512 * (W + 8) ^ 2 := by
    calc
      _ ≤ 128 * (((2 : ℤ) ^ (b + 3) * r.remainder).natAbs.size + r.denominator.size + 2) ^ 2 :=
        gaussian_scan_int_div_charge _ _
      _ ≤ 128 * (2 * (W + 8)) ^ 2 :=
        Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have hcopy : 8 * (a.size + y.natAbs.size + b.size + y.natAbs.size.size +
      (b + y.natAbs.size).size + K.size + pi.numerator.natAbs.size + pi.denominator.size +
      r.quotient.natAbs.size + r.remainder.natAbs.size + r.denominator.size + (b + 3).size +
      (2 ^ (b + 3) : ℕ).size + ((2 : ℤ) ^ (b + 3) * r.remainder).natAbs.size +
      (gaussianReducedAngle a y b).natAbs.size + 16) ≤ 256 * (W + 8) := by omega
  have hl : W + 8 ≤ (W + 8) ^ 2 := by nlinarith
  simp only [gaussianScanReducedAngle, gaussianScanNatSize, gaussianScanNatAdd,
    gaussian_scan_integer_pi_value, gaussian_scan_phase_reduction_value,
    gaussian_scan_pow2_value, gaussianScanNatCast, gaussian_scan_int_mul_value,
    gaussian_scan_int_div_value, Nat.cast_pow, Nat.cast_ofNat]
  change y.natAbs.size + 1 + 4 * (b.size + y.natAbs.size.size + 2) +
    4 * ((b + y.natAbs.size).size + (2 : ℕ).size + 2) + (gaussianScanIntegerPi K).charge +
    (gaussianScanPhaseReduction a y pi).charge + 4 * (b.size + (3 : ℕ).size + 2) +
    (gaussianScanNatPow2 (b + 3)).charge + ((2 ^ (b + 3) : ℕ).size + 1) +
    (gaussianScanIntMul ((2 : ℤ) ^ (b + 3)) r.remainder).charge +
    (gaussianScanIntDiv ((2 : ℤ) ^ (b + 3) * r.remainder) r.denominator).charge +
    8 * (a.size + y.natAbs.size + b.size + y.natAbs.size.size +
      (b + y.natAbs.size).size + K.size + pi.numerator.natAbs.size + pi.denominator.size +
      r.quotient.natAbs.size + r.remainder.natAbs.size + r.denominator.size + (b + 3).size +
      (2 ^ (b + 3) : ℕ).size + ((2 : ℤ) ^ (b + 3) * r.remainder).natAbs.size +
      (gaussianReducedAngle a y b).natAbs.size + 16) ≤ _
  simp only [gaussianScanNatPow2]
  norm_num only [show (2 : ℕ).size = 2 by decide, show (3 : ℕ).size = 2 by decide]
  nlinarith only [m1, m2, hcopy, hl, hy, hbs, hss, hbase, hb, hps, hp]

/-- G258: complete production fee, with exactly the original five work lists. -/
theorem gaussian_scan_reduced_angle_charge (a : ℕ) (y : ℤ) (b W : ℕ) :
    let K := b + y.natAbs.size + 2
    (∀ i : ℕ, i < K + 3 → ∀ z ∈ gaussianAtanIntegerWork 5 i, z.natAbs.size ≤ W) →
    (∀ i : ℕ, i < K + 3 → ∀ z ∈ gaussianAtanIntegerWork 239 i, z.natAbs.size ≤ W) →
    (∀ z ∈ gaussianPiWork K, z.natAbs.size ≤ W) →
    (∀ z ∈ gaussianPhaseReductionWork a K y, z.natAbs.size ≤ W) →
    (∀ z ∈ gaussianReducedAngleWork a y b, z.natAbs.size ≤ W) →
    (gaussianScanReducedAngle a y b).charge ≤
      1048576 * (K + 4) * (W + a + b + K + 32) ^ 2 := by
  dsimp only
  let K := b + y.natAbs.size + 2
  let S := W + a + b + K + 32
  intro h5 hc hp hr ha
  have hpi := (gaussian_scan_integer_pi_certificate K W).2 ⟨h5, hc, hp⟩
  have hred := reduction_fee a K W y hr
  have hfinish := angle_finish_fee a y b W hr ha
  change (gaussianScanReducedAngle a y b).charge ≤ (gaussianScanIntegerPi K).charge +
    (gaussianScanPhaseReduction a y (gaussianIntegerPi K)).charge + 16384 * (W + 8) ^ 2 at hfinish
  have hsize : (K + 4).size ≤ K + 4 := size_self _
  have hpword : W + (K + 4).size + 16 ≤ S := by dsimp only [S]; omega
  have hword : W + 8 ≤ S := by dsimp only [S]; omega
  have hp' : (gaussianScanIntegerPi K).charge ≤ 262144 * (K + 4) * S ^ 2 :=
    hpi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpword 2))
  have hr' : (gaussianScanPhaseReduction a y (gaussianIntegerPi K)).charge ≤ 16384 * S ^ 2 :=
    hred.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hword 2))
  have ht : 16384 * (W + 8) ^ 2 ≤ 16384 * S ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hword 2)
  let T := (K + 4) * S ^ 2
  have hT : S ^ 2 ≤ T := Nat.le_mul_of_pos_left _ (by omega)
  have hpT : (gaussianScanIntegerPi K).charge ≤ 262144 * T := by
    simpa only [T, Nat.mul_assoc] using hp'
  have hrT : (gaussianScanPhaseReduction a y (gaussianIntegerPi K)).charge ≤ 16384 * T :=
    hr'.trans (Nat.mul_le_mul_left _ hT)
  have htT : 16384 * (W + 8) ^ 2 ≤ 16384 * T := ht.trans (Nat.mul_le_mul_left _ hT)
  change (gaussianScanReducedAngle a y b).charge ≤ 1048576 * (K + 4) * S ^ 2
  rw [Nat.mul_assoc]
  change (gaussianScanReducedAngle a y b).charge ≤ 1048576 * T
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
