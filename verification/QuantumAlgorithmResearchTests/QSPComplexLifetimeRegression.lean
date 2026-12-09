import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicComplexLifetime
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPComplexLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G333: complete frozen type.
example : ∀ (D : ℕ) (x y : GaussianDyadicScalar),
  (gaussianComplexMulLive D x y).previous = gaussianBinaryComplexMul D x y :=
  gaussian_complex_mul_live_previous
#print axioms gaussian_complex_mul_live_previous

-- G334: complete frozen type.
example : ∀ (D W : ℕ) (x y : GaussianDyadicScalar),
  (∀ z ∈ gaussianMulWork (D : ℤ) x y, z.natAbs.size ≤ W) →
  (gaussianComplexMulLive D x y).peak ≤ 16384 * (W + 4) ^ 2 :=
  gaussian_complex_mul_live_peak
#print axioms gaussian_complex_mul_live_peak

-- G335: complete frozen type.
example : ∀ (D : ℕ) (x y : GaussianDyadicScalar),
  let r := gaussianComplexMulLive D x y
  D.size + x.1.natAbs.size + x.2.natAbs.size + y.1.natAbs.size + y.2.natAbs.size + 8 ≤ r.peak ∧
  r.previous.value.1.natAbs.size + r.previous.value.2.natAbs.size + 2 ≤ r.peak :=
  gaussian_complex_mul_live_resident
#print axioms gaussian_complex_mul_live_resident

-- G336: complete frozen type.
example : ∀ (D W : ℕ) (x y : GaussianDyadicScalar),
  (∀ z ∈ gaussianMulWork (D : ℤ) x y, z.natAbs.size ≤ W) →
  let r := gaussianComplexMulLive D x y
  r.previous.value = gaussianScalarMulShared (D : ℤ) x y ∧
  r.previous.charge ≤ 2048 * (W + 1) ^ 2 ∧ r.peak ≤ 16384 * (W + 4) ^ 2 :=
  gaussian_complex_mul_live_certificate
#print axioms gaussian_complex_mul_live_certificate

example : (gaussianComplexMulLive 1 (2, -3) (-4, 5)).previous.value = (7, 22) := by decide
example : (gaussianComplexMulLive 3 (-2, 3) (4, 5)).previous.value = (-8, 0) := by decide
example : (gaussianComplexMulLive 0 (-2, 3) (4, 5)).previous.value = (0, 0) := by decide
example : gaussianComplexLivePeak 1 1 1 1 1 1 1 2 100 100 100 100 100 100 = 106 := by decide
end Qatlib.Tests.QSPComplexLifetimeRegression
