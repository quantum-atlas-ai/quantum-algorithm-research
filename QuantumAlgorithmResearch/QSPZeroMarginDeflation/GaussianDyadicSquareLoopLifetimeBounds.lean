import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSquareLoopLifetime
set_option backward.isDefEq.respectTransparency false
/-! Original square work bounds control the actual live restoration recursion. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem square_live_nat_product_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size (by simp) (by simp)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

private theorem square_live_counter_bits (c n : ℕ) (hc : c ≤ 8) : (c * n).size ≤ n.size + 4 := by
  have h := square_live_nat_product_bits c n
  have hh := Nat.size_le_size hc
  have he : (8 : ℕ).size = 4 := by decide
  omega

private theorem square_sequence_six_bound (U inputs state index num den muls adds out pn pd : ℕ)
    (hi : inputs ≤ 8 * U) (hs : state ≤ 5 * U)
    (hj : index ≤ 5 * U) (hn : num ≤ 5 * U) (hd : den ≤ 5 * U)
    (hm : muls ≤ 5 * U) (ha : adds ≤ 5 * U) (ho : out ≤ 5 * U)
    (hpn : pn ≤ 8192 * U ^ 2) (hpd : pd ≤ 8192 * U ^ 2) :
    inputs + state + gaussianNumericSequencePeak [(index, index), (num, pn), (den, pd),
      (muls, muls), (adds, adds), (out, out)] ≤ 65536 * U ^ 2 := by
  have hlin : U ≤ U ^ 2 := by nlinarith
  dsimp only [gaussianNumericSequencePeak]
  omega

private theorem square_live_step_bound (x : GaussianIntegerFraction) (h W : ℕ)
    (hx : GaussianFractionBits x W)
    (hw : ∀ z ∈ gaussianIntegerSquareWork x h, z.natAbs.size ≤ W) :
    (gaussianSquareLoopLiveStep x h (gaussianSquareLoopLive x h)).peak ≤
      max (x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + h.size + 5 +
        (gaussianSquareLoopLive x h).peak) (65536 * (W + (h + 1).size + 16) ^ 2) := by
  let r := gaussianIntegerSquareRun x h
  let out := gaussianIntegerSquareRun x (h + 1)
  have hr : r.value.numerator.1.natAbs.size ≤ W := hw _ (by simp [gaussianIntegerSquareWork, r])
  have hi : r.value.numerator.2.natAbs.size ≤ W := hw _ (by simp [gaussianIntegerSquareWork, r])
  have hd : r.value.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hw (r.value.denominator : ℤ)
      (by simp [gaussianIntegerSquareWork, r])
  have hor : out.value.numerator.1.natAbs.size ≤ W := by
    simpa only [out, gaussianIntegerSquareRun] using
      hw (gaussianIntegerMul r.value.numerator r.value.numerator).1 (by simp [gaussianIntegerSquareWork, r])
  have hoi : out.value.numerator.2.natAbs.size ≤ W := by
    simpa only [out, gaussianIntegerSquareRun] using
      hw (gaussianIntegerMul r.value.numerator r.value.numerator).2 (by simp [gaussianIntegerSquareWork, r])
  have hod : out.value.denominator.size ≤ W := by
    simpa only [out, gaussianIntegerSquareRun, ← Nat.cast_mul, Int.natAbs_natCast] using
      hw ((r.value.denominator * r.value.denominator : ℕ) : ℤ) (by simp [gaussianIntegerSquareWork, r])
  have hidx : h.size ≤ (h + 1).size := Nat.size_le_size (by omega)
  have hm : r.multiplications.size ≤ (h + 1).size + 4 := by
    rw [show r.multiplications = 5 * h from (gaussian_square_loop_counter_values x h).1]
    exact (square_live_counter_bits 5 h (by decide)).trans (by omega)
  have ha : r.additions.size ≤ (h + 1).size + 4 := by
    rw [show r.additions = 2 * h from (gaussian_square_loop_counter_values x h).2]
    exact (square_live_counter_bits 2 h (by decide)).trans (by omega)
  have hom : out.multiplications.size ≤ (h + 1).size + 4 := by
    rw [show out.multiplications = 5 * (h + 1) from (gaussian_square_loop_counter_values x (h + 1)).1]
    exact square_live_counter_bits 5 (h + 1) (by decide)
  have hoa : out.additions.size ≤ (h + 1).size + 4 := by
    rw [show out.additions = 2 * (h + 1) from (gaussian_square_loop_counter_values x (h + 1)).2]
    exact square_live_counter_bits 2 (h + 1) (by decide)
  let U := W + (h + 1).size + 16
  have hstate : gaussianSquareStateWords r ≤ 5 * U := by
    dsimp only [gaussianSquareStateWords, gaussianSquareStateScan, U]; omega
  have houtput : gaussianSquareStateWords out ≤ 5 * U := by
    dsimp only [gaussianSquareStateWords, gaussianSquareStateScan, U]; omega
  have pn : (gaussianScanComplexMulLive r.value.numerator r.value.numerator).peak ≤ 8192 * U ^ 2 := by
    have hh := gaussian_scan_complex_mul_live_peak r.value.numerator r.value.numerator W ⟨hr, hi⟩ ⟨hr, hi⟩
    have hp : (W + 8) ^ 2 ≤ U ^ 2 := by dsimp only [U]; gcongr <;> omega
    nlinarith only [hh, hp, Nat.zero_le (U ^ 2)]
  have pd : (gaussianScanNatMulLive r.value.denominator r.value.denominator).peak ≤ 8192 * U ^ 2 := by
    have hh := (gaussian_scan_nat_mul_live_certificate r.value.denominator r.value.denominator).2.1
    have hp := Nat.pow_le_pow_left (show r.value.denominator.size + r.value.denominator.size + 4 ≤ 2 * U by dsimp only [U]; omega) 2
    nlinarith only [hh, hp, Nat.zero_le (U ^ 2)]
  dsimp only [gaussianSquareLoopLiveStep]
  simp only [gaussian_square_loop_live_previous, gaussian_scan_square_loop_value,
    gaussian_scan_complex_mul_live_previous, gaussian_scan_complex_mul_value,
    gaussian_scan_nat_mul_live_previous, gaussian_scan_nat_mul_value, gaussianScanNatAdd]
  apply max_le_max (le_refl _)
  refine square_sequence_six_bound U _ _ _ _ _ _ _ _ _ _ ?_ hstate (by dsimp only [U]; omega) ?_ ?_ ?_ ?_ houtput pn pd
  · obtain ⟨⟨hx1, hx2⟩, hxD⟩ := hx
    dsimp only [U]; omega
  · change out.value.numerator.1.natAbs.size + out.value.numerator.2.natAbs.size + 2 ≤ 5 * U
    dsimp only [U]; omega
  · change out.value.denominator.size + 1 ≤ 5 * U
    dsimp only [U]; omega
  · change out.multiplications.size + 1 ≤ 5 * U
    dsimp only [U]; omega
  · change out.additions.size + 1 ≤ 5 * U
    dsimp only [U]; omega

/-- Frames accumulate linearly; only one quadratic step workspace is active. -/
theorem gaussian_square_loop_live_peak (x : GaussianIntegerFraction) (n W : ℕ)
    (hx : GaussianFractionBits x W)
    (hw : ∀ i : ℕ, i < n → ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ W) :
    (gaussianSquareLoopLive x n).peak ≤
      16 * (n + 1) * (W + n.size + 16) + 65536 * (W + n.size + 16) ^ 2 := by
  induction n with
  | zero =>
    simp only [gaussianSquareLoopLive, Nat.size_zero, Nat.add_zero, Nat.zero_add, mul_one]
    nlinarith only [hx.1.1, hx.1.2, hx.2, Nat.zero_le ((W + 16) ^ 2)]
  | succ n ih =>
    have hi := ih (fun i hi => hw i (by omega))
    let U := W + (n + 1).size + 16
    have hmono : W + n.size + 16 ≤ U := by
      dsimp only [U]
      have h : n.size ≤ (n + 1).size := Nat.size_le_size (by omega)
      omega
    have hi' : (gaussianSquareLoopLive x n).peak ≤ 16 * (n + 1) * U + 65536 * U ^ 2 :=
      hi.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hmono)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmono 2)))
    have hf : x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + n.size + 5 ≤ 16 * U := by
      dsimp only [U]
      have hh : n.size ≤ (n + 1).size := Nat.size_le_size (by omega)
      obtain ⟨⟨hx1, hx2⟩, hxD⟩ := hx
      omega
    change (gaussianSquareLoopLiveStep x n (gaussianSquareLoopLive x n)).peak ≤
      16 * (n + 1 + 1) * U + 65536 * U ^ 2
    apply (square_live_step_bound x n W hx (hw n (by omega))).trans
    change max (_ + (gaussianSquareLoopLive x n).peak) (65536 * U ^ 2) ≤ _
    apply max_le
    · nlinarith only [hi', hf]
    · exact Nat.le_add_left _ _

/-- G399: unchanged numerical result and fees, with the same live recursion. -/
theorem gaussian_square_loop_live_certificate : ∀ (x : GaussianIntegerFraction) (h W : ℕ),
  GaussianFractionBits x W →
  (∀ i : ℕ, i < h → ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ W) →
  let r := gaussianSquareLoopLive x h
  r.previous.value = gaussianIntegerSquareRun x h ∧
  r.previous.charge ≤ 32768 * (h + 1) * (W + h.size + 8) ^ 2 ∧
  r.peak ≤ 16 * (h + 1) * (W + h.size + 16) + 65536 * (W + h.size + 16) ^ 2 := by
  intro x h W hx hw
  have heq := gaussian_square_loop_live_previous x h
  refine ⟨?_, ?_, gaussian_square_loop_live_peak x h W hx hw⟩
  · rw [heq]; exact gaussian_scan_square_loop_value x h
  · rw [heq]; exact gaussian_scan_square_loop_charge x h W hx hw

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
