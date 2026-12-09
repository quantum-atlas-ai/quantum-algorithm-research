import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableAngleScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem table_generation_angle_previous (pi : GaussianLogFraction) (p level j : ℕ) :
    (tableGenerationAngle pi p level j).previous = gaussianScanPhaseAngle pi p level j := by
  simp only [tableGenerationAngle, gaussianScanPhaseAngle, gaussian_scan_nat_mul_live_previous,
    gaussian_scan_int_mul_live_previous, gaussian_scan_int_div_live_previous]

theorem table_generation_sequence_last (xs : List (ℕ × ℕ)) (out : ℕ) :
    out ≤ gaussianNumericSequencePeak (xs ++ [(out, out)]) := by
  induction xs with
  | nil => simp [gaussianNumericSequencePeak]
  | cons x xs ih => exact (ih.trans (Nat.le_add_left _ _)).trans (le_max_right _ _)

theorem table_generation_angle_resident (pi : GaussianLogFraction) (p level j : ℕ) :
    let r := tableGenerationAngle pi p level j
    p.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size + 5 ≤ r.peak ∧
    tableGenerationWord r.previous.value ≤ r.peak := by
  dsimp only [tableGenerationAngle]
  refine ⟨by omega, ?_⟩
  exact (table_generation_sequence_last _ _).trans (Nat.le_add_left _ _)

private theorem angle_nat_product_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size (by simp) (by simp)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

theorem table_generation_angle_bound (pi : GaussianLogFraction) (p level j : ℕ) :
    (tableGenerationAngle pi p level j).peak ≤
      (2 : ℕ)^20 * (p + level + j.size + pi.numerator.natAbs.size + pi.denominator.size + 16)^2 := by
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
    have h := angle_nat_product_bits pi.denominator (2 ^ (level + 1))
    rw [low] at h
    exact h.trans (by dsimp only [S]; omega)
  have hq : (scaled / (den : ℤ)).natAbs.size ≤ S :=
    (Nat.size_le_size (Int.natAbs_ediv_le_natAbs scaled (den : ℤ))).trans hscaled
  have hout : (gaussianScanPhaseAngle pi p level j).value.natAbs.size ≤ S := by
    rw [gaussian_scan_phase_angle_value]; exact hq
  have imul (a b : ℤ) (ha : a.natAbs.size ≤ S) (hb : b.natAbs.size ≤ S) :
      (gaussianScanIntMulLive a b).peak ≤ 8192 * S^2 := by
    have h := gaussian_scan_int_mul_live_peak a b
    have hm := Nat.pow_le_pow_left (show a.natAbs.size + b.natAbs.size + 4 ≤ 4*S by omega) 2
    nlinarith only [h,hm,Nat.zero_le (S^2)]
  have nmul (a b : ℕ) (ha : a.size ≤ S) (hb : b.size ≤ S) :
      (gaussianScanNatMulLive a b).peak ≤ 8192 * S^2 := by
    have h := (gaussian_scan_nat_mul_live_certificate a b).2.1
    have hm := Nat.pow_le_pow_left (show a.size + b.size + 4 ≤ 4*S by omega) 2
    nlinarith only [h,hm]
  have m1 := nmul pi.denominator (2^(level+1)) hd (low.le.trans hl)
  have m2 := imul (-2) pi.numerator ((show (-2 : ℤ).natAbs.size ≤ 2 by decide).trans (by omega)) hn
  have m3 := imul twice (j : ℤ) (ht.trans (by dsimp only [S]; omega)) (by simpa using hj)
  have m4 := imul ((2:ℤ)^p) num (high.le.trans hp) (hnum.trans (by dsimp only [S]; omega))
  have dv : (gaussianScanIntDivLive scaled den).peak ≤ 8192*S^2 := by
    have h := gaussian_scan_int_div_live_peak scaled den
    have hm := Nat.pow_le_pow_left (show scaled.natAbs.size + den.size + 4 ≤ 4*S by omega) 2
    nlinarith only [h,hm,Nat.zero_le (S^2)]
  have hps : p.size ≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hls : level.size ≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have his : (level+1).size ≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have htS : twice.natAbs.size ≤ S := ht.trans (by dsimp only [S]; omega)
  have hnS : num.natAbs.size ≤ S := hnum.trans (by dsimp only [S]; omega)
  have hlin : S ≤ S^2 := by nlinarith only [hS]
  dsimp only [twice,num,scaled,den] at *
  dsimp only [tableGenerationAngle]
  simp only [gaussianScanNatAdd, gaussian_scan_pow2_value, gaussianScanNatCast,
    gaussian_scan_nat_mul_live_previous, gaussian_scan_nat_mul_value,
    gaussian_scan_int_mul_live_previous, gaussian_scan_int_mul_value,
    gaussian_scan_int_div_live_previous, gaussian_scan_int_div_value,
    tableGenerationWord, Int.natAbs_natCast, Nat.cast_pow, Nat.cast_ofNat,
    gaussianNumericSequencePeak, List.cons_append, List.nil_append, Nat.size_pow]
  change _ ≤ (2 : ℕ)^20 * S^2
  norm_num only [show (2 : ℕ)^20 = 1048576 by decide]
  omega

/-- G469: actual angle arithmetic, unchanged ledger and non-vacuous coverage. -/
theorem table_generation_angle_certificate : ∀ (pi : GaussianLogFraction) (p level j : ℕ),
  let r := tableGenerationAngle pi p level j
  let S := p + level + j.size + pi.numerator.natAbs.size + pi.denominator.size + 16
  r.previous = gaussianScanPhaseAngle pi p level j ∧
  p.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size + 5 ≤ r.peak ∧
  tableGenerationWord r.previous.value ≤ r.peak ∧ r.peak ≤ (2 : ℕ)^20*S^2 := by
  intro pi p level j
  exact ⟨table_generation_angle_previous pi p level j,
    (table_generation_angle_resident pi p level j).1,
    (table_generation_angle_resident pi p level j).2, table_generation_angle_bound pi p level j⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
