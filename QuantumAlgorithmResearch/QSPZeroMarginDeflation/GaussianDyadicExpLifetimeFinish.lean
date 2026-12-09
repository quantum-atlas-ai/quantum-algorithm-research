import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLifetimeData
set_option backward.isDefEq.respectTransparency false
/-! The final live products and quotients retain only completed numerical slots. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_exp_finish_live_peak (b n h W : ℕ) (r : GaussianExpIntegerState)
    (q : GaussianIntegerSquareResult)
    (hrw : gaussianExpStateWords r ≤ 7 * (W + 16))
    (hqw : gaussianSquareStateWords q ≤ 5 * (W + 16))
    (hb : b + 1 ≤ W) (hn : n.size ≤ W) (hh : h.size ≤ W)
    (hrm : r.multiplications.size ≤ W + 4) (hra : r.additions.size ≤ W + 4)
    (hqm : q.multiplications.size ≤ W + 4) (hqa : q.additions.size ≤ W + 4)
    (hw : ∀ z ∈ [q.value.numerator.1, q.value.numerator.2, (q.value.denominator : ℤ),
      (2 : ℤ) ^ b, (2 : ℤ) ^ b * q.value.numerator.1, (2 : ℤ) ^ b * q.value.numerator.2,
      ((2 : ℤ) ^ b * q.value.numerator.1) / (q.value.denominator : ℤ),
      ((2 : ℤ) ^ b * q.value.numerator.2) / (q.value.denominator : ℤ)], z.natAbs.size ≤ W) :
    (gaussianExpFinishLive b n h r q).peak ≤ 16384 * (W + 32) ^ 2 := by
  simp only [List.forall_mem_cons] at hw
  rcases hw with ⟨h1, h2, hD', hs, hp1, hp2, ho1, ho2'⟩
  have hD : q.value.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hD'
  have ho2 := ho2'.1

  have hm0 := gaussian_exp_lifetime_nat_add_bits r.multiplications q.multiplications (W + 4) hrm hqm
  have hmul := gaussian_exp_lifetime_nat_add_bits (r.multiplications + q.multiplications) 2 (W + 5) hm0
    (by rw [show (2 : ℕ).size = 2 by decide]; omega)
  have hadd := gaussian_exp_lifetime_nat_add_bits r.additions q.additions (W + 4) hra hqa
  have hbs : b.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have imul (x y : ℤ) (hx : x.natAbs.size ≤ W) (hy : y.natAbs.size ≤ W) :
      (gaussianScanIntMulLive x y).peak ≤ 512 * (W + 32) ^ 2 := by
    have hp := gaussian_scan_int_mul_live_peak x y
    have harg : x.natAbs.size + y.natAbs.size + 4 ≤ 2 * (W + 32) := by omega
    have hsq := Nat.pow_le_pow_left harg 2
    nlinarith only [hp, hsq]
  have idiv (x : ℤ) (hx : x.natAbs.size ≤ W) :
      (gaussianScanIntDivLive x q.value.denominator).peak ≤ 1024 * (W + 32) ^ 2 := by
    have hp := gaussian_scan_int_div_live_peak x q.value.denominator
    have harg : x.natAbs.size + q.value.denominator.size + 4 ≤ 2 * (W + 32) := by omega
    have hsq := Nat.pow_le_pow_left harg 2
    nlinarith only [hp, hsq]
  have hm1 := imul ((2 : ℤ) ^ b) q.value.numerator.1 hs h1
  have hm2 := imul ((2 : ℤ) ^ b) q.value.numerator.2 hs h2
  have hd1 := idiv ((2 : ℤ) ^ b * q.value.numerator.1) hp1
  have hd2 := idiv ((2 : ℤ) ^ b * q.value.numerator.2) hp2
  have hpow : (2 ^ b).size ≤ W := by simp only [Nat.size_pow]; omega
  have hlin : W + 32 ≤ (W + 32) ^ 2 := by nlinarith only [Nat.zero_le W]
  dsimp only [gaussianExpFinishLive]
  simp only [gaussian_scan_int_mul_live_previous, gaussian_scan_int_mul_value,
    gaussian_scan_int_div_live_previous, gaussian_scan_int_div_value,
    gaussian_scan_pow2_value, gaussianScanNatCast, gaussianScanNatAdd,
    Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_pow,
    show (2 : ℤ).natAbs = 2 by rfl, show (2 : ℕ).size = 2 by decide, gaussianExpResultWords,
    gaussianNumericSequencePeak, List.cons_append, List.nil_append]
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
