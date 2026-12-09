import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLifetime
set_option backward.isDefEq.respectTransparency false
/-! Parameter and returned-word bounds derived from the original exp work list. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_exp_lifetime_counter_bits (c n W : ℕ) (hc : c.size ≤ 4) (hn : n.size ≤ W) :
    (c * n).size ≤ W + 4 := by
  have h := gaussian_integer_mul_bits (c : ℤ) (n : ℤ) 4 W
    (by simpa only [Int.natAbs_natCast] using hc)
    (by simpa only [Int.natAbs_natCast] using hn)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast, Nat.add_comm] using h

theorem gaussian_exp_lifetime_parameters (a B b W : ℕ) (x : GaussianDyadicScalar)
    (hw : GaussianExpWorkBounded a x B b W) :
    let h := gaussianExpScale B
    let n := gaussianExpTerms B (b + 2)
    a + h + 1 ≤ W ∧ b + 1 ≤ W ∧ n.size ≤ W ∧ B.size ≤ W := by
  let h := gaussianExpScale B
  let n := gaussianExpTerms B (b + 2)
  have hn : 0 < n := by dsimp only [n, gaussianExpTerms]; omega
  have ht := hw.1 0 hn
  have hD : (2 ^ (a + h)).size ≤ W := by
    simpa only [Int.natAbs_natCast] using ht ((2 ^ (a + h) : ℕ) : ℤ)
      (by simp [gaussianExpIntegerWork, h])
  have ha : a + h + 1 ≤ W := by simpa only [Nat.size_pow] using hD
  have hf := hw.2.2
  have hb : b + 1 ≤ W := by
    have hh := hf ((2 : ℤ) ^ b) (by simp [gaussianIntegerExpWork])
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, Nat.size_pow] using hh
  have hn1 : n - 1 + 1 = n := by omega
  have hnw : n.size ≤ W := by
    have hh := hw.1 (n - 1) (by change n - 1 < n; omega) ((n - 1 + 1 : ℕ) : ℤ)
      (by simp [gaussianExpIntegerWork])
    simpa only [hn1, Int.natAbs_natCast] using hh
  have hB : B.size ≤ W := by
    have hh := Nat.size_le_size (show B ≤ B + 1 by omega)
    dsimp only [h, gaussianExpScale] at ha
    omega
  exact ⟨ha, hb, hnw, hB⟩

theorem gaussian_exp_lifetime_nat_add_bits (x y W : ℕ) (hx : x.size ≤ W) (hy : y.size ≤ W) :
    (x + y).size ≤ W + 1 := by
  have h := gaussian_integer_add_bits (x : ℤ) (y : ℤ) W W
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [← Nat.cast_add, Int.natAbs_natCast, max_self] using h

theorem gaussian_exp_setup_live_peak (a B b W : ℕ)
    (ha : a + gaussianExpScale B + 1 ≤ W) (hb : b + 1 ≤ W)
    (hn : (gaussianExpTerms B (b + 2)).size ≤ W) (hB : B.size ≤ W) :
    (gaussianExpSetupLive a B b).peak ≤ 64 * (W + 16) := by
  let h := gaussianExpScale B
  let n := gaussianExpTerms B (b + 2)
  change a + h + 1 ≤ W at ha
  change n.size ≤ W at hn
  have hhs : h.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have has : a.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hbs : b.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hB1 : (B + 1).size ≤ W := by dsimp only [h, gaussianExpScale] at ha; omega
  have hbits : ((B + 1).size).size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hB1
  have hpow : (2 ^ h).size ≤ W := by simp only [Nat.size_pow]; omega
  have hn_eq : n = b + 2 + (2 ^ h + 2 ^ h) + h + 3 := by
    simp only [n, h, gaussianExpTerms, two_mul]
  have hn1 : (b + 2 + (2 ^ h + 2 ^ h) + h).size ≤ W := by
    apply (Nat.size_le_size (Nat.le_add_right _ 3)).trans
    simpa only [hn_eq] using hn
  have hn0 : (b + 2 + (2 ^ h + 2 ^ h)).size ≤ W :=
    (Nat.size_le_size (Nat.le_add_right _ h)).trans hn1
  have hp : (b + 2).size ≤ W :=
    (Nat.size_le_size (Nat.le_add_right _ (2 ^ h + 2 ^ h))).trans hn0
  have ht : (2 ^ h + 2 ^ h).size ≤ W :=
    (Nat.size_le_size (Nat.le_add_left _ (b + 2))).trans hn0
  have hah : (a + h).size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hden : (2 ^ (a + h)).size ≤ W := by simp only [Nat.size_pow]; omega
  dsimp only [gaussianExpSetupLive]
  simp only [gaussianScanNatAdd, gaussianScanNatSize, gaussian_scan_pow2_value,
    gaussianExpSetupWords, gaussianNumericSequencePeak, List.cons_append, List.nil_append]
  simp only [n, gaussianExpTerms, two_mul] at hn
  simp only [h, n, gaussianExpScale, gaussianExpTerms, two_mul, Nat.add_assoc] at *
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
