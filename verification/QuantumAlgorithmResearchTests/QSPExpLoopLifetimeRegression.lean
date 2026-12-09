import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpLoopLifetimeBounds
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPExpLoopLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G393: complete frozen literal.
example : ∀ (x y : GaussianDyadicScalar),
  let r := gaussianScanComplexMulLive x y
  r.previous = gaussianScanComplexMul x y ∧
  gaussianExpPairWords x + gaussianExpPairWords y ≤ r.peak ∧
  gaussianExpPairWords r.previous.value ≤ r.peak :=
  gaussian_scan_complex_mul_live_records
#print axioms gaussian_scan_complex_mul_live_records

-- G394: complete frozen literal.
example : ∀ (x y : GaussianDyadicScalar) (W : ℕ),
  GaussianScalarBits x W → GaussianScalarBits y W →
  let r := gaussianScanComplexMulLive x y
  r.previous.value = gaussianIntegerMul x y ∧
  r.previous.charge ≤ 4096 * (W + 2) ^ 2 ∧ r.peak ≤ 4096 * (W + 8) ^ 2 :=
  gaussian_scan_complex_mul_live_certificate
#print axioms gaussian_scan_complex_mul_live_certificate

-- G395: complete frozen literal.
example : ∀ (x : GaussianDyadicScalar) (D n : ℕ),
  (gaussianExpLoopLive x D n).previous = gaussianScanExpLoop x D n :=
  gaussian_exp_loop_live_previous
#print axioms gaussian_exp_loop_live_previous

-- G396: complete frozen literal.
example : ∀ (x : GaussianDyadicScalar) (D n W : ℕ),
  GaussianScalarBits x W → D.size ≤ W →
  (∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork x D i, z.natAbs.size ≤ W) →
  let r := gaussianExpLoopLive x D n
  r.previous.value = gaussianExpIntegerRun x D n ∧
  r.previous.charge ≤ 32768 * (n + 1) * (W + n.size + 8) ^ 2 ∧
  r.peak ≤ 16 * (n + 1) * (W + n.size + 16) + 65536 * (W + n.size + 16) ^ 2 :=
  gaussian_exp_loop_live_certificate
#print axioms gaussian_exp_loop_live_certificate

-- G397: complete frozen literal.
example : ∀ (x : GaussianDyadicScalar) (D n : ℕ),
  let r := gaussianExpLoopLive x D n
  x.1.natAbs.size + x.2.natAbs.size + D.size + n.size + 4 ≤ r.peak ∧
  gaussianExpStateWords r.previous.value ≤ r.peak :=
  gaussian_exp_loop_live_resident
#print axioms gaussian_exp_loop_live_resident

example : (gaussianScanComplexMulLive (2, -3) (-4, 5)).previous.value = (7, 22) := by decide
example (x : GaussianDyadicScalar) (D : ℕ) :
    (gaussianExpLoopLive x D 0).previous.value = ⟨(1, 0), (0, 0), 1, 0, 0⟩ := rfl
example : (gaussianExpLoopLive (2, -3) 7 1).previous.value = ⟨(2, -3), (7, 0), 7, 8, 4⟩ := rfl
example (x : GaussianDyadicScalar) (D n : ℕ) :
    (gaussianExpLoopLive x D (n + 1)).previous.value.power =
      (gaussianScanComplexMulLive (gaussianExpLoopLive x D n).previous.value.power x).previous.value := rfl

end Qatlib.Tests.QSPExpLoopLifetimeRegression
