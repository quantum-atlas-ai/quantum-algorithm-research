import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
set_option backward.isDefEq.respectTransparency false
/-! Exact erasure and scan bounds for the executed exponential loops. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_scan_complex_mul_value (x y : GaussianDyadicScalar) :
    (gaussianScanComplexMul x y).value = gaussianIntegerMul x y := by
  simp only [gaussianScanComplexMul, gaussian_scan_int_mul_value,
    gaussianScanIntSub, gaussianScanIntAdd, gaussianIntegerMul]

theorem gaussian_scan_exp_loop_value (x : GaussianDyadicScalar) (D n : ℕ) :
    (gaussianScanExpLoop x D n).value = gaussianExpIntegerRun x D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gaussianScanExpLoop, ih, gaussianScanNatAdd, gaussian_scan_nat_mul_value,
      gaussianScanNatCast, gaussian_scan_complex_mul_value, gaussianScanIntAdd,
      gaussian_scan_int_mul_value, gaussianExpIntegerRun, gaussianIntegerScale, gaussianScalarAdd]

theorem gaussian_scan_square_loop_value (x : GaussianIntegerFraction) (h : ℕ) :
    (gaussianScanSquareLoop x h).value = gaussianIntegerSquareRun x h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [gaussianScanSquareLoop, ih, gaussianScanNatAdd, gaussian_scan_complex_mul_value,
      gaussian_scan_nat_mul_value, gaussianIntegerSquareRun]

theorem gaussian_loop_scan_integer_exp_value (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianLoopScanIntegerExp a x B b).value = gaussianCountedIntegerExp a x B b := by
  simp only [gaussianLoopScanIntegerExp, gaussian_scan_exp_loop_value,
    gaussian_scan_square_loop_value, gaussianCountedIntegerExp]

/-- G245: all old data and production counters, including the real consumer. -/
theorem gaussian_exp_scan_erasure :
    (∀ (x : GaussianDyadicScalar) (D n : ℕ),
      (gaussianScanExpLoop x D n).value = gaussianExpIntegerRun x D n) ∧
    (∀ (x : GaussianIntegerFraction) (h : ℕ),
      (gaussianScanSquareLoop x h).value = gaussianIntegerSquareRun x h) ∧
    (∀ (a B b : ℕ) (x : GaussianDyadicScalar),
      (gaussianLoopScanIntegerExp a x B b).value = gaussianCountedIntegerExp a x B b) :=
  ⟨gaussian_scan_exp_loop_value, gaussian_scan_square_loop_value, gaussian_loop_scan_integer_exp_value⟩

private theorem exp_scan_imul (x y : ℤ) (W : ℕ)
    (hx : x.natAbs.size ≤ W) (hy : y.natAbs.size ≤ W) :
    (gaussianScanIntMul x y).charge ≤ 512 * (W + 1) ^ 2 := by
  calc
    _ ≤ 128 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := gaussian_scan_int_mul_charge x y
    _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
    _ = _ := by ring

private theorem exp_scan_nmul (x y : ℕ) (W : ℕ) (hx : x.size ≤ W) (hy : y.size ≤ W) :
    (gaussianScanNatMul x y).charge ≤ 512 * (W + 1) ^ 2 := by
  calc
    _ ≤ 128 * (x.size + y.size + 2) ^ 2 := gaussian_scan_nat_mul_charge x y
    _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
    _ = _ := by ring

theorem gaussian_scan_complex_mul_charge (x y : GaussianDyadicScalar) (W : ℕ)
    (hx : GaussianScalarBits x W) (hy : GaussianScalarBits y W) :
    (gaussianScanComplexMul x y).charge ≤ 4096 * (W + 2) ^ 2 := by
  have m1 := exp_scan_imul x.1 y.1 W hx.1 hy.1
  have m2 := exp_scan_imul x.2 y.2 W hx.2 hy.2
  have m3 := exp_scan_imul x.1 y.2 W hx.1 hy.2
  have m4 := exp_scan_imul x.2 y.1 W hx.2 hy.1
  have b1 := gaussian_integer_mul_bits x.1 y.1 W W hx.1 hy.1
  have b2 := gaussian_integer_mul_bits x.2 y.2 W W hx.2 hy.2
  have b3 := gaussian_integer_mul_bits x.1 y.2 W W hx.1 hy.2
  have b4 := gaussian_integer_mul_bits x.2 y.1 W W hx.2 hy.1
  simp only [gaussianScanComplexMul, gaussian_scan_int_mul_value, gaussianScanIntSub, gaussianScanIntAdd]
  nlinarith only [m1, m2, m3, m4, b1, b2, b3, b4]

private theorem exp_scan_nat_product_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size (by simp) (by simp)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

private theorem exp_scan_counters (x : GaussianDyadicScalar) (D n : ℕ) :
    (gaussianExpIntegerRun x D n).multiplications = 8 * n ∧
    (gaussianExpIntegerRun x D n).additions = 4 * n := by
  induction n with
  | zero => simp [gaussianExpIntegerRun]
  | succ n ih =>
    change (gaussianExpIntegerRun x D n).multiplications + 8 = 8 * (n + 1) ∧
      (gaussianExpIntegerRun x D n).additions + 4 = 4 * (n + 1)
    rw [ih.1, ih.2]; constructor <;> omega

private theorem square_scan_counters (x : GaussianIntegerFraction) (h : ℕ) :
    (gaussianIntegerSquareRun x h).multiplications = 5 * h ∧
    (gaussianIntegerSquareRun x h).additions = 2 * h := by
  induction h with
  | zero => simp [gaussianIntegerSquareRun]
  | succ h ih =>
    change (gaussianIntegerSquareRun x h).multiplications + 5 = 5 * (h + 1) ∧
      (gaussianIntegerSquareRun x h).additions + 2 = 2 * (h + 1)
    rw [ih.1, ih.2]; constructor <;> omega

private theorem exp_scan_counter_bits (c n : ℕ) (hc : c ≤ 8) : (c * n).size ≤ n.size + 4 := by
  have h := exp_scan_nat_product_bits c n
  have hh := Nat.size_le_size hc
  have he : (8 : ℕ).size = 4 := by decide
  omega

private theorem square_scan_step_charge (x : GaussianIntegerFraction) (h W : ℕ)
    (hw : ∀ z ∈ gaussianIntegerSquareWork x h, z.natAbs.size ≤ W) :
    (gaussianScanSquareLoop x (h + 1)).charge ≤
      (gaussianScanSquareLoop x h).charge + 32768 * (W + (h + 1).size + 8) ^ 2 := by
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
    rw [show r.multiplications = 5 * h from (square_scan_counters x h).1]
    exact (exp_scan_counter_bits 5 h (by decide)).trans (by omega)
  have ha : r.additions.size ≤ (h + 1).size + 4 := by
    rw [show r.additions = 2 * h from (square_scan_counters x h).2]
    exact (exp_scan_counter_bits 2 h (by decide)).trans (by omega)
  have hom : out.multiplications.size ≤ (h + 1).size + 4 := by
    rw [show out.multiplications = 5 * (h + 1) from (square_scan_counters x (h + 1)).1]
    exact exp_scan_counter_bits 5 (h + 1) (by decide)
  have hoa : out.additions.size ≤ (h + 1).size + 4 := by
    rw [show out.additions = 2 * (h + 1) from (square_scan_counters x (h + 1)).2]
    exact exp_scan_counter_bits 2 (h + 1) (by decide)
  let U := W + (h + 1).size + 8
  have hc : 8 * ((h + 1).size + gaussianSquareStateScan r + gaussianSquareStateScan out + 8) ≤ 128 * U := by
    dsimp only [gaussianSquareStateScan, U]; omega
  have hm1 := gaussian_scan_complex_mul_charge r.value.numerator r.value.numerator W ⟨hr, hi⟩ ⟨hr, hi⟩
  have hm2 := exp_scan_nmul r.value.denominator r.value.denominator W hd hd
  have hl : (gaussianScanNatAdd h 1).charge + (gaussianScanNatAdd r.multiplications 5).charge +
      (gaussianScanNatAdd r.additions 2).charge ≤ 128 * U := by
    dsimp only [gaussianScanNatAdd, U]
    rw [show (1 : ℕ).size = 1 by decide, show (5 : ℕ).size = 3 by decide,
      show (2 : ℕ).size = 2 by decide]
    omega
  have hs1 : (W + 2) ^ 2 ≤ U ^ 2 := by dsimp [U]; gcongr <;> omega
  have hs2 : (W + 1) ^ 2 ≤ U ^ 2 := by dsimp [U]; gcongr <;> omega
  have hu : U ≤ U ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ U by dsimp [U]; omega) (by decide : 1 ≤ 2)
  simp only [gaussianScanSquareLoop, gaussian_scan_square_loop_value,
    gaussian_scan_complex_mul_value, gaussian_scan_nat_mul_value, gaussianScanNatAdd]
  change (gaussianScanSquareLoop x h).charge + 4 * (h.size + (1 : ℕ).size + 2) +
    (gaussianScanComplexMul r.value.numerator r.value.numerator).charge +
    (gaussianScanNatMul r.value.denominator r.value.denominator).charge +
    4 * (r.multiplications.size + (5 : ℕ).size + 2) +
    4 * (r.additions.size + (2 : ℕ).size + 2) +
    8 * ((h + 1).size + gaussianSquareStateScan r + gaussianSquareStateScan out + 8) ≤
    (gaussianScanSquareLoop x h).charge + 32768 * U ^ 2
  dsimp only [gaussianScanNatAdd] at hl
  nlinarith only [hm1, hm2, hl, hc, hs1, hs2, hu]

/-- G247: the index word and both old production counters are paid explicitly. -/
theorem gaussian_scan_square_loop_charge (x : GaussianIntegerFraction) (h W : ℕ)
    (hx : GaussianFractionBits x W)
    (hw : ∀ i : ℕ, i < h → ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ W) :
    (gaussianScanSquareLoop x h).charge ≤ 32768 * (h + 1) * (W + h.size + 8) ^ 2 := by
  induction h with
  | zero =>
    have hu : W + 8 ≤ (W + 8) ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ W + 8 by omega) (by decide : 1 ≤ 2)
    simp only [gaussianScanSquareLoop, Nat.size_zero, Nat.zero_add, Nat.add_zero, mul_one]
    nlinarith only [hx.1.1, hx.1.2, hx.2, hu]
  | succ h ih =>
    have hh := ih (fun i hi => hw i (by omega))
    have hs := square_scan_step_charge x h W (hw h (by omega))
    have ht : (gaussianScanSquareLoop x h).charge ≤
        32768 * (h + 1) * (W + (h + 1).size + 8) ^ 2 := by
      exact hh.trans (by gcongr; exact Nat.size_le_size (by omega))
    change (gaussianScanSquareLoop x (h + 1)).charge ≤
      32768 * (h + 1 + 1) * (W + (h + 1).size + 8) ^ 2
    nlinarith only [hs, ht]

private theorem exp_scan_step_charge (x : GaussianDyadicScalar) (D n W : ℕ)
    (hw : ∀ z ∈ gaussianExpIntegerWork x D n, z.natAbs.size ≤ W) :
    (gaussianScanExpLoop x D (n + 1)).charge ≤
      (gaussianScanExpLoop x D n).charge + 32768 * (W + (n + 1).size + 8) ^ 2 := by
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
    rw [show r.multiplications = 8 * n from (exp_scan_counters x D n).1]
    exact (exp_scan_counter_bits 8 n (by decide)).trans (by omega)
  have ha : r.additions.size ≤ (n + 1).size + 4 := by
    rw [show r.additions = 4 * n from (exp_scan_counters x D n).2]
    exact (exp_scan_counter_bits 4 n (by decide)).trans (by omega)
  have hom : out.multiplications.size ≤ (n + 1).size + 4 := by
    rw [show out.multiplications = 8 * (n + 1) from (exp_scan_counters x D (n + 1)).1]
    exact exp_scan_counter_bits 8 (n + 1) (by decide)
  have hoa : out.additions.size ≤ (n + 1).size + 4 := by
    rw [show out.additions = 4 * (n + 1) from (exp_scan_counters x D (n + 1)).2]
    exact exp_scan_counter_bits 4 (n + 1) (by decide)
  let U := W + (n + 1).size + 8
  have hc : 8 * (x.1.natAbs.size + x.2.natAbs.size + D.size + (n + 1).size +
      gaussianExpStateScan r + gaussianExpStateScan out + 8) ≤ 256 * U := by
    dsimp only [gaussianExpStateScan, U]; omega
  have m1 := gaussian_scan_complex_mul_charge r.power x W ⟨hpr, hpi⟩ ⟨hx1, hx2⟩
  have m2 := exp_scan_nmul (n + 1) D W hj hD
  have m3 := exp_scan_nmul scale r.denominator W hs hd
  have hsCast : (scale : ℤ).natAbs.size ≤ W := by simpa only [Int.natAbs_natCast] using hs
  have m4 := exp_scan_imul (scale : ℤ) (r.numerator.1 + r.power.1) W hsCast hsr
  have m5 := exp_scan_imul (scale : ℤ) (r.numerator.2 + r.power.2) W hsCast hsi
  have hl : (gaussianScanNatAdd n 1).charge + (gaussianScanNatCast scale).charge +
      (gaussianScanIntAdd r.numerator.1 r.power.1).charge +
      (gaussianScanIntAdd r.numerator.2 r.power.2).charge +
      (gaussianScanNatAdd r.multiplications 8).charge +
      (gaussianScanNatAdd r.additions 4).charge ≤ 128 * U := by
    dsimp only [gaussianScanNatAdd, gaussianScanNatCast, gaussianScanIntAdd, U]
    rw [show (1 : ℕ).size = 1 by decide, show (8 : ℕ).size = 4 by decide,
      show (4 : ℕ).size = 3 by decide]
    omega
  have hs1 : (W + 2) ^ 2 ≤ U ^ 2 := by dsimp [U]; gcongr <;> omega
  have hs2 : (W + 1) ^ 2 ≤ U ^ 2 := by dsimp [U]; gcongr <;> omega
  have hu : U ≤ U ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ U by dsimp [U]; omega) (by decide : 1 ≤ 2)
  simp only [gaussianScanExpLoop, gaussian_scan_exp_loop_value, gaussianScanNatAdd,
    gaussian_scan_nat_mul_value, gaussianScanNatCast, gaussian_scan_complex_mul_value,
    gaussianScanIntAdd, gaussian_scan_int_mul_value]
  change (gaussianScanExpLoop x D n).charge + 4 * (n.size + (1 : ℕ).size + 2) +
    (gaussianScanNatMul (n + 1) D).charge + (scale.size + 1) +
    (gaussianScanComplexMul r.power x).charge +
    4 * (r.numerator.1.natAbs.size + r.power.1.natAbs.size + 2) +
    4 * (r.numerator.2.natAbs.size + r.power.2.natAbs.size + 2) +
    (gaussianScanIntMul (scale : ℤ) (r.numerator.1 + r.power.1)).charge +
    (gaussianScanIntMul (scale : ℤ) (r.numerator.2 + r.power.2)).charge +
    (gaussianScanNatMul scale r.denominator).charge +
    4 * (r.multiplications.size + (8 : ℕ).size + 2) +
    4 * (r.additions.size + (4 : ℕ).size + 2) +
    8 * (x.1.natAbs.size + x.2.natAbs.size + D.size + (n + 1).size +
      gaussianExpStateScan r + gaussianExpStateScan out + 8) ≤
    (gaussianScanExpLoop x D n).charge + 32768 * U ^ 2
  dsimp only [gaussianScanNatAdd, gaussianScanNatCast, gaussianScanIntAdd] at hl
  nlinarith only [m1, m2, m3, m4, m5, hl, hc, hs1, hs2, hu]

/-- G246: initialization and every complete Taylor step are included. -/
theorem gaussian_scan_exp_loop_charge (x : GaussianDyadicScalar) (D n W : ℕ)
    (hx : GaussianScalarBits x W) (hD : D.size ≤ W)
    (hw : ∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x D i, z.natAbs.size ≤ W) :
    (gaussianScanExpLoop x D n).charge ≤ 32768 * (n + 1) * (W + n.size + 8) ^ 2 := by
  induction n with
  | zero =>
    have hu : W + 8 ≤ (W + 8) ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ W + 8 by omega) (by decide : 1 ≤ 2)
    simp only [gaussianScanExpLoop, Nat.size_zero, Nat.zero_add, Nat.add_zero, mul_one]
    nlinarith only [hx.1, hx.2, hD, hu]
  | succ n ih =>
    have hh := ih (fun i hi => hw i (by omega))
    have hs := exp_scan_step_charge x D n W (hw n (by omega))
    have ht : (gaussianScanExpLoop x D n).charge ≤
        32768 * (n + 1) * (W + (n + 1).size + 8) ^ 2 := by
      exact hh.trans (by gcongr; exact Nat.size_le_size (by omega))
    change (gaussianScanExpLoop x D (n + 1)).charge ≤
      32768 * (n + 1 + 1) * (W + (n + 1).size + 8) ^ 2
    nlinarith only [hs, ht]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
