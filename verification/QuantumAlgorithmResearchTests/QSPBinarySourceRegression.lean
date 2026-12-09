import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinarySource
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPBinarySourceRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Complete G222 frozen type.
example : ∀ (e b : ℕ) (n : ℤ),
  let r := gaussianBinarySourceScalar e b n
  r.value = gaussianShortShiftScalar e b n ∧
    r.charge ≤ 2048 * (n.natAbs.size + 1) * (n.natAbs.size + b + e.size + b.size + 8) := gaussian_binary_source_scalar_certificate
#print axioms gaussian_binary_source_scalar_certificate

-- Complete G223 frozen type.
example : ∀ (d b : ℕ) (input : GaussianDyadicArray d),
  let r := gaussianBinarySourceArray d b input
  r.values = Vector.ofFn (gaussianShortShiftReencode (gaussianArrayInput input) b) ∧
    r.charge ≤ 8192 * (gaussianArrayPayload input + b + 8) ^ 2 := gaussian_binary_source_array_certificate
#print axioms gaussian_binary_source_array_certificate

example : (gaussianBinarySourceScalar 0 8 (-3)).value = -768 := by decide
example : (gaussianBinarySourceScalar 4 0 (-3)).value = -1 := by decide
example : (gaussianBinarySourceScalar 4 0 3).value = 0 := by decide
example : (gaussianBinarySourceScalar 4 0 (-17)).value = -2 := by decide
example : (gaussianBinarySourceScalar 4 0 17).value = 1 := by decide
example : (gaussianBinarySourceScalar 8 8 (-17)).value = -17 := by decide
example : (gaussianBinarySourceScalar (2^128) 0 (-1)).value = -1 := by decide
example : (gaussianBinarySourceScalar (2^128) 0 0).value = 0 := by decide
end Qatlib.Tests.QSPBinarySourceRegression
