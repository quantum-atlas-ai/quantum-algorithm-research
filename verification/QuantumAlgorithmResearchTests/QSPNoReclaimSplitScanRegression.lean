import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSplitScans
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimSplitScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- G263: complete literal erasure contract.
example : ∀ (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ),
    (gaussianScanSplitExp a x B b).value = gaussianSplitExp a x B b :=
  gaussian_scan_split_exp_value
#print axioms gaussian_scan_split_exp_value

-- G264: the unchanged original nine scopes, including arbitrary signed data.
example : ∀ (a : ℕ) (x : GaussianDyadicScalar) (B b W : ℕ),
    GaussianSplitAllWorkBounded a x B b W →
    let U := a + b + B + x.2.natAbs.size + 128
    (gaussianScanSplitExp a x B b).charge ≤ 2 ^ 48 * U * (W + U) ^ 2 :=
  gaussian_scan_split_exp_charge
#print axioms gaussian_scan_split_exp_charge

-- G265: only the original real-part promise is supplied by the consumer.
example : ∀ (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ),
    |(gaussianScalarDecode a x).re| ≤ (B : ℝ) →
    let r := gaussianScanSplitExp a x B b
    let U := a + b + B + x.2.natAbs.size + 128
    r.value = gaussianSplitExp a x B b ∧
    ‖gaussianScalarDecode b r.value - Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b ∧
    GaussianScalarBits r.value (b + 2 * B + 3) ∧ r.charge ≤ 2 ^ 84 * U ^ 7 :=
  gaussian_scan_split_exp_certificate
#print axioms gaussian_scan_split_exp_certificate

-- Signed downward divisions, clipping and both product-precision branches.
example : (gaussianScanSplitPhaseFinish 2 (-1, -9)).value = (-1, -2) := by decide
example : (gaussianScanSplitPhaseFinish 0 (-9, 9)).value = (-1, 1) := by decide
example : (gaussianScanSplitProduct 0 0 (-2, 3) (5, -7)).value = (11, 29) := by decide
example : (gaussianScanSplitProduct 2 1 (-7, 9) (11, 13)).value = (-25, 1) := by decide

-- Negative real part and nonzero signed imaginary input.
example (b : ℕ) :
    ‖gaussianScalarDecode b (gaussianScanSplitExp 0 (-1, -1) 1 b).value -
      Complex.exp (gaussianScalarDecode 0 (-1, -1))‖ ≤ 2 / (2 : ℝ) ^ b :=
  (gaussian_scan_split_exp_certificate 0 (-1, -1) 1 b
    (by norm_num [gaussianScalarDecode])).2.1

-- An unbounded imaginary numerator needs no full-modulus promise.
example (a b : ℕ) (y : ℤ) :
    ‖gaussianScalarDecode b (gaussianScanSplitExp a (0, y) 0 b).value -
      Complex.exp (gaussianScalarDecode a (0, y))‖ ≤ 2 / (2 : ℝ) ^ b :=
  (gaussian_scan_split_exp_certificate a (0, y) 0 b
    (by norm_num [gaussianScalarDecode])).2.1

example :
    GaussianScalarBits (gaussianScanSplitExp 0 (1, -((2 : ℤ)^128 + 19)) 1 16).value 21 :=
  (gaussian_scan_split_exp_certificate 0 (1, -((2 : ℤ)^128 + 19)) 1 16
    (by norm_num [gaussianScalarDecode])).2.2.1

-- Zero input at zero precision, without evaluating either exponential loop.
example : (gaussianScanSplitExp 0 (0, 0) 0 0).charge ≤ 2 ^ 84 * 128 ^ 7 :=
  (gaussian_scan_split_exp_certificate 0 (0, 0) 0 0
    (by norm_num [gaussianScalarDecode])).2.2.2

end Qatlib.Tests.QSPNoReclaimSplitScanRegression
