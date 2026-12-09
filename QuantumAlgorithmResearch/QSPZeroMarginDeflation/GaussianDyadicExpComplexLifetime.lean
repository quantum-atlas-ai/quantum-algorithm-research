import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLoopLifetimeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScans
set_option backward.isDefEq.respectTransparency false
/-! Whole-record division-free complex multiplication and sequential numerical slots. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_scan_complex_mul_live_previous (x y : GaussianDyadicScalar) :
    (gaussianScanComplexMulLive x y).previous = gaussianScanComplexMul x y := by
  simp only [gaussianScanComplexMulLive, gaussianScanComplexMul, gaussian_scan_int_mul_live_previous]

/-- G393: preserve the old record and cover actual input and return pairs. -/
theorem gaussian_scan_complex_mul_live_records (x y : GaussianDyadicScalar) :
    let r := gaussianScanComplexMulLive x y
    r.previous = gaussianScanComplexMul x y ∧
    gaussianExpPairWords x + gaussianExpPairWords y ≤ r.peak ∧
    gaussianExpPairWords r.previous.value ≤ r.peak := by
  refine ⟨gaussian_scan_complex_mul_live_previous x y, ?_, ?_⟩
  · dsimp only [gaussianScanComplexMulLive]
    exact Nat.le_add_right _ _
  · dsimp only [gaussianScanComplexMulLive, gaussianNumericSequencePeak]
    omega

theorem gaussian_scan_complex_mul_live_peak (x y : GaussianDyadicScalar) (W : ℕ)
    (hx : GaussianScalarBits x W) (hy : GaussianScalarBits y W) :
    (gaussianScanComplexMulLive x y).peak ≤ 4096 * (W + 8) ^ 2 := by
  have rr := gaussian_integer_mul_bits x.1 y.1 W W hx.1 hy.1
  have ii := gaussian_integer_mul_bits x.2 y.2 W W hx.2 hy.2
  have ri := gaussian_integer_mul_bits x.1 y.2 W W hx.1 hy.2
  have ir := gaussian_integer_mul_bits x.2 y.1 W W hx.2 hy.1
  have rei : (x.1 * y.1 - x.2 * y.2).natAbs.size ≤ W + W + 1 := by
    have h := gaussian_integer_add_bits (x.1 * y.1) (-(x.2 * y.2)) (W + W) (W + W)
      rr (by simpa only [Int.natAbs_neg] using ii)
    simpa only [← sub_eq_add_neg, max_self] using h
  have imi : (x.1 * y.2 + x.2 * y.1).natAbs.size ≤ W + W + 1 := by
    simpa only [max_self] using gaussian_integer_add_bits (x.1 * y.2) (x.2 * y.1) (W + W) (W + W) ri ir
  have mulbound (a b : ℤ) (ha : a.natAbs.size ≤ W) (hb : b.natAbs.size ≤ W) :
      (gaussianScanIntMulLive a b).peak ≤ 512 * (W + 8) ^ 2 := by
    have h := gaussian_scan_int_mul_live_peak a b
    have hp := Nat.pow_le_pow_left (show a.natAbs.size + b.natAbs.size + 4 ≤ 2 * (W + 8) by omega) 2
    nlinarith only [h, hp]
  have p1 := mulbound x.1 y.1 hx.1 hy.1
  have p2 := mulbound x.2 y.2 hx.2 hy.2
  have p3 := mulbound x.1 y.2 hx.1 hy.2
  have p4 := mulbound x.2 y.1 hx.2 hy.1
  have hs : W + 8 ≤ (W + 8) ^ 2 := by nlinarith
  dsimp only [gaussianScanComplexMulLive, gaussianNumericSequencePeak, gaussianExpPairWords]
  simp only [gaussian_scan_int_mul_live_previous, gaussian_scan_int_mul_value, gaussianScanIntAdd, gaussianScanIntSub]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  omega

/-- G394: unchanged numerical result and old scan fee accompany the new peak. -/
theorem gaussian_scan_complex_mul_live_certificate (x y : GaussianDyadicScalar) (W : ℕ)
    (hx : GaussianScalarBits x W) (hy : GaussianScalarBits y W) :
    let r := gaussianScanComplexMulLive x y
    r.previous.value = gaussianIntegerMul x y ∧
    r.previous.charge ≤ 4096 * (W + 2) ^ 2 ∧ r.peak ≤ 4096 * (W + 8) ^ 2 := by
  refine ⟨?_, ?_, gaussian_scan_complex_mul_live_peak x y W hx hy⟩
  · rw [gaussian_scan_complex_mul_live_previous]
    exact gaussian_scan_complex_mul_value x y
  · rw [gaussian_scan_complex_mul_live_previous]
    exact gaussian_scan_complex_mul_charge x y W hx hy

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
