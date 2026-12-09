import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitExp
set_option backward.isDefEq.respectTransparency false
/-! Total signed reduction and paid pi-to-angle execution. All integer
values are supplied by the charged calls; reference programs are proof-only. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem reduction_rem_bits (x y : ℤ) :
    (x % y).natAbs.size ≤ max x.natAbs.size y.natAbs.size := by
  by_cases hy : y = 0
  · subst y; simp
  have hr0 := Int.emod_nonneg x hy
  have hr := Int.emod_lt x hy
  have habs : (x % y).natAbs ≤ y.natAbs := by
    have h : ((x % y).natAbs : ℤ) ≤ (y.natAbs : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_nonneg hr0]
      exact hr.le
    exact_mod_cast h
  exact (Nat.size_le_size habs).trans (le_max_right _ _)

theorem gaussian_scan_int_divmod_value (x y : ℤ) :
    (gaussianScanIntDivMod x y).value = (x / y, x % y) := by
  dsimp only [gaussianScanIntDivMod]
  rw [(gaussian_charged_signed_certificate x y.natAbs).1,
    (gaussian_signed_division_correct x y.natAbs).1, (gaussian_signed_division_correct x y.natAbs).2.1]
  by_cases hy : y < 0
  · have ha : (y.natAbs : ℤ) = -y := by rw [Int.natCast_natAbs, abs_of_neg hy]
    simp only [if_pos hy, gaussianScanIntNeg, ha, Int.ediv_neg, Int.emod_neg, neg_neg]
  · have ha : (y.natAbs : ℤ) = y := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
    simp only [if_neg hy, ha]

/-- G272: both signed fields and their word bounds, with one actual divmod. -/
theorem gaussian_scan_int_divmod_certificate (x y : ℤ) :
    let r := gaussianScanIntDivMod x y
    r.value = (x / y, x % y) ∧
    r.charge ≤ 2048 * (x.natAbs.size + y.natAbs.size + 4) ^ 2 ∧
    r.value.1.natAbs.size ≤ x.natAbs.size ∧
    r.value.2.natAbs.size ≤ max x.natAbs.size y.natAbs.size := by
  have hqo : (gaussianScanIntDivMod x y).value.1.natAbs.size ≤ x.natAbs.size := by
    rw [gaussian_scan_int_divmod_value]
    exact Nat.size_le_size (Int.natAbs_ediv_le_natAbs x y)
  have hro : (gaussianScanIntDivMod x y).value.2.natAbs.size ≤ max x.natAbs.size y.natAbs.size := by
    rw [gaussian_scan_int_divmod_value]
    exact reduction_rem_bits x y
  refine ⟨gaussian_scan_int_divmod_value x y, ?_, hqo, hro⟩
  let r := gaussianChargedSignedDivision x y.natAbs
  let q : GaussianScanResult ℤ := if y < 0 then gaussianScanIntNeg r.value.quotient
    else ⟨r.value.quotient, r.value.quotient.natAbs.size + 1⟩
  have hq : r.value.quotient.natAbs.size ≤ x.natAbs.size := by
    rw [show r.value = gaussianSignedDivision x y.natAbs from (gaussian_charged_signed_certificate x y.natAbs).1,
      (gaussian_signed_division_correct x y.natAbs).1]
    exact Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
  have hr : r.value.remainder.natAbs.size ≤ max x.natAbs.size y.natAbs.size := by
    rw [show r.value = gaussianSignedDivision x y.natAbs from (gaussian_charged_signed_certificate x y.natAbs).1,
      (gaussian_signed_division_correct x y.natAbs).2.1]
    simpa only [Int.natAbs_natCast] using reduction_rem_bits x (y.natAbs : ℤ)
  have hqv : q.value.natAbs.size ≤ x.natAbs.size := by
    dsimp only [q]; split_ifs <;> simp only [gaussianScanIntNeg, Int.natAbs_neg] <;> exact hq
  have hqc : q.charge ≤ 2 * (x.natAbs.size + 1) := by
    dsimp only [q]; split_ifs <;> simp only [gaussianScanIntNeg] <;> omega
  let S := x.natAbs.size + y.natAbs.size + 4
  have hs : S ≤ S ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by dsimp only [S]; omega : 1 ≤ S) (by decide : 1 ≤ 2)
  have hd : r.charge ≤ 64 * S ^ 2 :=
    (gaussian_charged_signed_certificate x y.natAbs).2.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2))
  have hl : q.charge + 2 * (y.natAbs.size + 1) +
      8 * (x.natAbs.size + y.natAbs.size + q.value.natAbs.size + r.value.remainder.natAbs.size + 4) ≤ 40 * S := by
    dsimp only [S]; omega
  change r.charge + q.charge + 2 * (y.natAbs.size + 1) +
    8 * (x.natAbs.size + y.natAbs.size + q.value.natAbs.size + r.value.remainder.natAbs.size + 4) ≤ 2048 * S ^ 2
  nlinarith only [hd, hl, hs]

theorem gaussian_scan_phase_reduction_value (a : ℕ) (y : ℤ) (pi : GaussianLogFraction) :
    (gaussianScanPhaseReduction a y pi).value = gaussianPhaseReduction a y pi := by
  simp only [gaussianScanPhaseReduction, gaussianPhaseReduction, gaussianScanNatAdd,
    gaussian_scan_pow2_value, gaussianScanNatCast, gaussian_scan_int_mul_value,
    gaussian_scan_nat_mul_value, gaussian_scan_int_divmod_value, Nat.cast_pow, Nat.cast_ofNat]

private theorem reduction_nat_mul_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size (by simp) (by simp)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

private theorem reduction_mul_fee (R : ℕ) (hR : 8 ≤ R) (x z : ℤ) (hx : x.natAbs.size ≤ R) (hz : z.natAbs.size ≤ R) :
    (gaussianScanIntMul x z).charge ≤ 2048 * R ^ 2 := by
  calc
    _ ≤ 128 * (x.natAbs.size + z.natAbs.size + 2) ^ 2 := gaussian_scan_int_mul_charge x z
    _ ≤ 128 * (4 * R) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = _ := by ring

private theorem reduction_nmul_fee (R x z : ℕ) (hR : 8 ≤ R) (hlow : x.size ≤ R) (hpd : z.size ≤ R) : (gaussianScanNatMul x z).charge ≤ 2048 * R ^ 2 := by
  calc
    _ ≤ 128 * (x.size + z.size + 2) ^ 2 := gaussian_scan_nat_mul_charge x z
    _ ≤ 128 * (4 * R) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    _ = _ := by ring

/-- G273: arbitrary supplied fraction, including zero or negative numerator. -/
theorem gaussian_scan_phase_reduction_certificate (a : ℕ) (y : ℤ) (pi : GaussianLogFraction) :
    let r := gaussianScanPhaseReduction a y pi
    let R := a + y.natAbs.size + pi.numerator.natAbs.size + pi.denominator.size + 8
    r.value = gaussianPhaseReduction a y pi ∧ r.charge ≤ 131072 * R ^ 2 ∧
    r.value.quotient.natAbs.size ≤ R ∧ r.value.remainder.natAbs.size ≤ R ∧ r.value.denominator.size ≤ R := by
  let R := a + y.natAbs.size + pi.numerator.natAbs.size + pi.denominator.size + 8
  let n := y * (pi.denominator : ℤ)
  let M := (2 : ℤ) ^ (a + 1) * pi.numerator
  have hR : 8 ≤ R := by dsimp only [R]; omega
  have hy : y.natAbs.size ≤ R := by dsimp only [R]; omega
  have hpn : pi.numerator.natAbs.size ≤ R := by dsimp only [R]; omega
  have hpd : pi.denominator.size ≤ R := by dsimp only [R]; omega
  have hpow : ((2 : ℤ) ^ (a + 1)).natAbs.size ≤ a + 2 := by norm_num [Int.natAbs_pow, Nat.size_pow]
  have hn : n.natAbs.size ≤ R := (gaussian_integer_mul_bits y (pi.denominator : ℤ)
    y.natAbs.size pi.denominator.size (le_refl _) (by simp)).trans (by dsimp only [R]; omega)
  have hM : M.natAbs.size ≤ R := (gaussian_integer_mul_bits ((2 : ℤ) ^ (a + 1)) pi.numerator
    (a + 2) pi.numerator.natAbs.size hpow (le_refl _)).trans (by dsimp only [R]; omega)
  have hD : (2 ^ a * pi.denominator).size ≤ R := by
    have h := reduction_nat_mul_bits (2 ^ a) pi.denominator
    simp only [Nat.size_pow] at h
    dsimp only [R]; omega
  have hq : (n / M).natAbs.size ≤ R := (Nat.size_le_size (Int.natAbs_ediv_le_natAbs n M)).trans hn
  have hr : (n % M).natAbs.size ≤ R := (reduction_rem_bits n M).trans (max_le hn hM)
  have hqout : (gaussianScanPhaseReduction a y pi).value.quotient.natAbs.size ≤ R := by
    rw [gaussian_scan_phase_reduction_value]; exact hq
  have hrout : (gaussianScanPhaseReduction a y pi).value.remainder.natAbs.size ≤ R := by
    rw [gaussian_scan_phase_reduction_value]; exact hr
  have hdout : (gaussianScanPhaseReduction a y pi).value.denominator.size ≤ R := by
    rw [gaussian_scan_phase_reduction_value]; exact hD
  refine ⟨gaussian_scan_phase_reduction_value a y pi, ?_, hqout, hrout, hdout⟩
  have ha : a + 2 ≤ R := by dsimp only [R]; omega
  have has : a.size ≤ R := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hai : (a + 1).size ≤ R := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hlow : (2 ^ a).size ≤ R := by simp only [Nat.size_pow]; omega
  have hhigh : (2 ^ (a + 1)).size ≤ R := by simp only [Nat.size_pow]; omega
  have hm1 := reduction_mul_fee R hR y (pi.denominator : ℤ) hy (by simpa only [Int.natAbs_natCast] using hpd)
  have hm2 := reduction_mul_fee R hR ((2 : ℤ) ^ (a + 1)) pi.numerator (hpow.trans ha) hpn
  have hnmul := reduction_nmul_fee R (2 ^ a) pi.denominator hR hlow hpd
  have hdiv : (gaussianScanIntDivMod n M).charge ≤ 32768 * R ^ 2 := by
    calc
      _ ≤ 2048 * (n.natAbs.size + M.natAbs.size + 4) ^ 2 := (gaussian_scan_int_divmod_certificate n M).2.1
      _ ≤ 2048 * (4 * R) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have hlin : R ≤ R ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ R) (by decide : 1 ≤ 2)
  simp only [gaussianScanPhaseReduction, gaussianScanNatAdd, gaussian_scan_pow2_value,
    gaussianScanNatCast, gaussian_scan_int_mul_value, gaussian_scan_nat_mul_value,
    gaussian_scan_int_divmod_value, Nat.cast_pow, Nat.cast_ofNat]
  dsimp only [gaussianScanNatPow2]
  simp only [show (1 : ℕ).size = 1 by decide]
  dsimp only [n, M] at hq hr hdiv
  change _ ≤ 131072 * R ^ 2
  nlinarith only [hm1, hm2, hnmul, hdiv, hy, hpn, hpd, ha, has, hai, hlow, hhigh, hq, hr, hD, hlin, hR]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
