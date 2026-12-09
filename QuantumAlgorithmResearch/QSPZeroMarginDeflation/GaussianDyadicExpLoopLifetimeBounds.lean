import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLoopLifetime
set_option backward.isDefEq.respectTransparency false
/-! Old actual-data audits bound the live Taylor frames and one active step. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem exp_live_nat_product_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size (by simp) (by simp)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

private theorem exp_live_counter_bits (c n : ℕ) (hc : c ≤ 8) : (c * n).size ≤ n.size + 4 := by
  have h := exp_live_nat_product_bits c n
  have hh := Nat.size_le_size hc
  have he : (8 : ℕ).size = 4 := by decide
  omega

private theorem exp_sequence_twelve_bound (V inputs state j scale cast power re im nr ni den muls adds out p1 p2 p3 p4 p5 : ℕ)
    (_hV : 1 ≤ V) (hi : inputs ≤ 8 * V) (hs : state ≤ 7 * V)
    (hj : j ≤ 7 * V) (hsc : scale ≤ 7 * V) (hc : cast ≤ 7 * V) (hp : power ≤ 7 * V)
    (hr : re ≤ 7 * V) (him : im ≤ 7 * V) (hnr : nr ≤ 7 * V) (hni : ni ≤ 7 * V)
    (hd : den ≤ 7 * V) (hm : muls ≤ 7 * V) (ha : adds ≤ 7 * V) (ho : out ≤ 7 * V)
    (h1 : p1 ≤ 8192 * V ^ 2) (h2 : p2 ≤ 8192 * V ^ 2) (h3 : p3 ≤ 8192 * V ^ 2)
    (h4 : p4 ≤ 8192 * V ^ 2) (h5 : p5 ≤ 8192 * V ^ 2) :
    inputs + state + gaussianNumericSequencePeak [(j, j), (scale, p1), (cast, cast), (power, p2),
      (re, re), (im, im), (nr, p3), (ni, p4), (den, p5), (muls, muls), (adds, adds), (out, out)] ≤ 65536 * V ^ 2 := by
  have hv : V ≤ V ^ 2 := by nlinarith only [_hV]
  dsimp only [gaussianNumericSequencePeak]
  omega

private theorem exp_live_step_bound (x : GaussianDyadicScalar) (D n W : ℕ)
    (hw : ∀ z ∈ gaussianExpIntegerWork x D n, z.natAbs.size ≤ W) :
    (gaussianExpLoopLiveStep x D n (gaussianExpLoopLive x D n)).peak ≤
      max (x.1.natAbs.size + x.2.natAbs.size + D.size + n.size + 6 + (gaussianExpLoopLive x D n).peak)
        (65536 * (W + (n + 1).size + 16) ^ 2) := by
  let r := gaussianExpIntegerRun x D n
  let out := gaussianExpIntegerRun x D (n + 1)
  let scale := (n + 1) * D
  have hx1 : x.1.natAbs.size ≤ W := hw _ (by simp [gaussianExpIntegerWork])
  have hx2 : x.2.natAbs.size ≤ W := hw _ (by simp [gaussianExpIntegerWork])
  have hD : D.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hw (D : ℤ) (by simp [gaussianExpIntegerWork])
  have hj : (n + 1).size ≤ W := by
    simpa only [Int.natAbs_natCast] using hw ((n + 1 : ℕ) : ℤ) (by simp [gaussianExpIntegerWork])
  have hpr : r.power.1.natAbs.size ≤ W := hw _ (by simp [gaussianExpIntegerWork, r])
  have hpi : r.power.2.natAbs.size ≤ W := hw _ (by simp [gaussianExpIntegerWork, r])
  have hnr : r.numerator.1.natAbs.size ≤ W := hw _ (by simp [gaussianExpIntegerWork, r])
  have hni : r.numerator.2.natAbs.size ≤ W := hw _ (by simp [gaussianExpIntegerWork, r])
  have hd : r.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hw (r.denominator : ℤ) (by simp [gaussianExpIntegerWork, r])
  have hs : scale.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hw (scale : ℤ) (by simp [gaussianExpIntegerWork, scale])
  have hsr : (r.numerator.1 + r.power.1).natAbs.size ≤ W :=
    hw _ (by simp [gaussianExpIntegerWork, gaussianScalarAdd, r])
  have hsi : (r.numerator.2 + r.power.2).natAbs.size ≤ W :=
    hw _ (by simp [gaussianExpIntegerWork, gaussianScalarAdd, r])
  have hopr : out.power.1.natAbs.size ≤ W := by
    simpa only [out, gaussianExpIntegerRun] using
      hw (gaussianIntegerMul r.power x).1 (by simp [gaussianExpIntegerWork, r])
  have hopi : out.power.2.natAbs.size ≤ W := by
    simpa only [out, gaussianExpIntegerRun] using
      hw (gaussianIntegerMul r.power x).2 (by simp [gaussianExpIntegerWork, r])
  have honr : out.numerator.1.natAbs.size ≤ W := by
    simpa only [out, gaussianExpIntegerRun] using
      hw (gaussianIntegerScale scale (gaussianScalarAdd r.numerator r.power)).1
        (by simp [gaussianExpIntegerWork, r, scale])
  have honi : out.numerator.2.natAbs.size ≤ W := by
    simpa only [out, gaussianExpIntegerRun] using
      hw (gaussianIntegerScale scale (gaussianScalarAdd r.numerator r.power)).2
        (by simp [gaussianExpIntegerWork, r, scale])
  have hod : out.denominator.size ≤ W := by
    simpa only [out, gaussianExpIntegerRun, Int.natAbs_natCast] using
      hw ((scale * r.denominator : ℕ) : ℤ) (by simp [gaussianExpIntegerWork, r, scale])
  have hidx : n.size ≤ (n + 1).size := Nat.size_le_size (by omega)
  have hm : r.multiplications.size ≤ (n + 1).size + 4 := by
    rw [show r.multiplications = 8 * n from (gaussian_exp_loop_counter_values x D n).1]
    exact (exp_live_counter_bits 8 n (by decide)).trans (by omega)
  have ha : r.additions.size ≤ (n + 1).size + 4 := by
    rw [show r.additions = 4 * n from (gaussian_exp_loop_counter_values x D n).2]
    exact (exp_live_counter_bits 4 n (by decide)).trans (by omega)
  have hom : out.multiplications.size ≤ (n + 1).size + 4 := by
    rw [show out.multiplications = 8 * (n + 1) from (gaussian_exp_loop_counter_values x D (n + 1)).1]
    exact exp_live_counter_bits 8 (n + 1) (by decide)
  have hoa : out.additions.size ≤ (n + 1).size + 4 := by
    rw [show out.additions = 4 * (n + 1) from (gaussian_exp_loop_counter_values x D (n + 1)).2]
    exact exp_live_counter_bits 4 (n + 1) (by decide)
  let U := W + (n + 1).size + 16
  have hstate : gaussianExpStateWords r ≤ 7 * U := by
    dsimp only [gaussianExpStateWords, gaussianExpStateScan, U]; omega
  have houtput : gaussianExpStateWords out ≤ 7 * U := by
    dsimp only [gaussianExpStateWords, gaussianExpStateScan, U]; omega
  have nmul (a b : ℕ) (ha : a.size ≤ W) (hb : b.size ≤ W) :
      (gaussianScanNatMulLive a b).peak ≤ 8192 * U ^ 2 := by
    have hh := (gaussian_scan_nat_mul_live_certificate a b).2.1
    have harg : a.size + b.size + 4 ≤ 2 * U := by dsimp only [U]; omega
    have hp := Nat.pow_le_pow_left harg 2
    nlinarith only [hh, hp, Nat.zero_le (U ^ 2)]
  have imul (a b : ℤ) (ha : a.natAbs.size ≤ W) (hb : b.natAbs.size ≤ W) :
      (gaussianScanIntMulLive a b).peak ≤ 8192 * U ^ 2 := by
    have hh := gaussian_scan_int_mul_live_peak a b
    have harg : a.natAbs.size + b.natAbs.size + 4 ≤ 2 * U := by dsimp only [U]; omega
    have hp := Nat.pow_le_pow_left harg 2
    nlinarith only [hh, hp, Nat.zero_le (U ^ 2)]
  have m1 := nmul (n + 1) D hj hD
  have m2 : (gaussianScanComplexMulLive r.power x).peak ≤ 8192 * U ^ 2 := by
    have hh := gaussian_scan_complex_mul_live_peak r.power x W ⟨hpr, hpi⟩ ⟨hx1, hx2⟩
    have hp : (W + 8) ^ 2 ≤ U ^ 2 := by dsimp only [U]; gcongr <;> omega
    nlinarith only [hh, hp, Nat.zero_le (U ^ 2)]
  have hsZ : (scale : ℤ).natAbs.size ≤ W := by simpa only [Int.natAbs_natCast] using hs
  have m3 := imul (scale : ℤ) (r.numerator.1 + r.power.1) hsZ hsr
  have m4 := imul (scale : ℤ) (r.numerator.2 + r.power.2) hsZ hsi
  have m5 := nmul scale r.denominator hs hd
  dsimp only [gaussianExpLoopLiveStep]
  simp only [gaussian_exp_loop_live_previous, gaussian_scan_exp_loop_value,
    gaussian_scan_complex_mul_live_previous, gaussian_scan_complex_mul_value,
    gaussian_scan_int_mul_live_previous, gaussian_scan_int_mul_value,
    gaussian_scan_nat_mul_live_previous, gaussian_scan_nat_mul_value,
    gaussianScanNatAdd, gaussianScanNatCast, gaussianScanIntAdd, Int.natAbs_natCast]
  apply max_le_max (le_refl _)
  refine exp_sequence_twelve_bound U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by dsimp only [U]; omega) (by dsimp only [U]; omega) hstate
    (by dsimp only [U]; omega) (by exact (Nat.add_le_add_right hs 1).trans (by dsimp only [U]; omega))
    (by exact (Nat.add_le_add_right hs 1).trans (by dsimp only [U]; omega)) ?_
    (by exact (Nat.add_le_add_right hsr 1).trans (by dsimp only [U]; omega))
    (by exact (Nat.add_le_add_right hsi 1).trans (by dsimp only [U]; omega)) ?_ ?_
    ?_ ?_ ?_ houtput m1 m2 m3 m4 m5
  · change out.power.1.natAbs.size + out.power.2.natAbs.size + 2 ≤ 7 * U
    dsimp only [U]; omega
  · change out.numerator.1.natAbs.size + 1 ≤ 7 * U
    dsimp only [U]; omega
  · change out.numerator.2.natAbs.size + 1 ≤ 7 * U
    dsimp only [U]; omega
  · change out.denominator.size + 1 ≤ 7 * U
    dsimp only [U]; omega
  · change out.multiplications.size + 1 ≤ 7 * U
    dsimp only [U]; omega
  · change out.additions.size + 1 ≤ 7 * U
    dsimp only [U]; omega


/-- Frames accumulate linearly; only one quadratic step workspace is active. -/
theorem gaussian_exp_loop_live_peak (x : GaussianDyadicScalar) (D n W : ℕ)
    (hx : GaussianScalarBits x W) (hD : D.size ≤ W)
    (hw : ∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x D i, z.natAbs.size ≤ W) :
    (gaussianExpLoopLive x D n).peak ≤
      16 * (n + 1) * (W + n.size + 16) + 65536 * (W + n.size + 16) ^ 2 := by
  induction n with
  | zero =>
    simp only [gaussianExpLoopLive, Nat.size_zero, Nat.add_zero, Nat.zero_add, mul_one]
    nlinarith only [hx.1, hx.2, hD, Nat.zero_le ((W + 16) ^ 2)]
  | succ n ih =>
    have hi := ih (fun i hi => hw i (by omega))
    let U := W + (n + 1).size + 16
    have hmono : W + n.size + 16 ≤ U := by
      dsimp only [U]
      have h : n.size ≤ (n + 1).size := Nat.size_le_size (by omega)
      omega
    have hi' : (gaussianExpLoopLive x D n).peak ≤ 16 * (n + 1) * U + 65536 * U ^ 2 :=
      hi.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hmono)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmono 2)))
    have hf : x.1.natAbs.size + x.2.natAbs.size + D.size + n.size + 6 ≤ 16 * U := by
      dsimp only [U]
      have hh : n.size ≤ (n + 1).size := Nat.size_le_size (by omega)
      obtain ⟨hx1, hx2⟩ := hx
      omega
    change (gaussianExpLoopLiveStep x D n (gaussianExpLoopLive x D n)).peak ≤
      16 * (n + 1 + 1) * U + 65536 * U ^ 2
    apply (exp_live_step_bound x D n W (hw n (by omega))).trans
    change max (_ + (gaussianExpLoopLive x D n).peak) (65536 * U ^ 2) ≤ _
    apply max_le
    · nlinarith only [hi', hf]
    · exact Nat.le_add_left _ _

/-- G396: one actual state supplies the old charge and the new lifetime certificate. -/
theorem gaussian_exp_loop_live_certificate : ∀ (x : GaussianDyadicScalar) (D n W : ℕ),
  GaussianScalarBits x W → D.size ≤ W →
  (∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x D i, z.natAbs.size ≤ W) →
  let r := gaussianExpLoopLive x D n
  r.previous.value = gaussianExpIntegerRun x D n ∧
  r.previous.charge ≤ 32768 * (n + 1) * (W + n.size + 8) ^ 2 ∧
  r.peak ≤ 16 * (n + 1) * (W + n.size + 16) + 65536 * (W + n.size + 16) ^ 2 := by
  intro x D n W hx hD hw
  have heq := gaussian_exp_loop_live_previous x D n
  refine ⟨?_, ?_, gaussian_exp_loop_live_peak x D n W hx hD hw⟩
  · rw [heq]; exact gaussian_scan_exp_loop_value x D n
  · rw [heq]; exact gaussian_scan_exp_loop_charge x D n W hx hD hw

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
