import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogLoopLifetimeBounds
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPLogLoopLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G366: complete frozen proposition.
example : ∀ (x y : ℕ),
  let r := gaussianScanNatMulLive x y
  r.previous = gaussianScanNatMul x y ∧ r.peak ≤ 512 * (x.size + y.size + 4) ^ 2 ∧
  x.size + y.size + 2 ≤ r.peak ∧ r.previous.value.size + 1 ≤ r.peak :=
  gaussian_scan_nat_mul_live_certificate
#print axioms gaussian_scan_nat_mul_live_certificate

-- G367: complete frozen proposition.
example : ∀ (A D n : ℕ),
  (gaussianLogLoopLive A D n).previous = gaussianScanLogLoop A D n :=
  gaussian_log_loop_live_previous
#print axioms gaussian_log_loop_live_previous

-- G368: complete frozen proposition.
example : ∀ (A D n W : ℕ),
  (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork A D i, z.size ≤ W) →
  (gaussianLogLoopLive A D n).peak ≤ 8 * (n + 1) * (W + 8) + 8192 * (W + 8) ^ 2 :=
  gaussian_log_loop_live_peak
#print axioms gaussian_log_loop_live_peak

-- G369: complete frozen proposition.
example : ∀ (A D n : ℕ),
  let r := gaussianLogLoopLive A D n
  A.size + D.size + n.size + 3 ≤ r.peak ∧ gaussianLogStateWords r.previous.value ≤ r.peak :=
  gaussian_log_loop_live_resident
#print axioms gaussian_log_loop_live_resident

-- G370: complete frozen proposition.
example : ∀ (A D n W : ℕ),
  (∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianLogIntegerWork A D i, z.size ≤ W) →
  let r := gaussianLogLoopLive A D n
  r.previous = gaussianScanLogLoop A D n ∧
  r.previous.value = gaussianLogIntegerRun A D n ∧
  r.previous.charge ≤ 8192 * (n + 1) * (W + 8) ^ 2 ∧
  r.peak ≤ 8 * (n + 1) * (W + 8) + 8192 * (W + 8) ^ 2 :=
  gaussian_log_loop_live_certificate
#print axioms gaussian_log_loop_live_certificate

example : (gaussianLogLoopLive 0 0 0).peak = 12 := by decide
example : (gaussianLogLoopLive 1 2 1).previous.value.denominator = 2 ∧
    (gaussianLogLoopLive 1 2 1).previous.value.numerator = 1 ∧
    (gaussianLogLoopLive 1 2 1).previous.value.multiplications = 6 := by decide
example : (gaussianScanNatMulLive 0 7).previous.value = 0 := by decide
example : (gaussianScanNatMulLive 13 7).previous.value = 91 := by decide
end Qatlib.Tests.QSPLogLoopLifetimeRegression
