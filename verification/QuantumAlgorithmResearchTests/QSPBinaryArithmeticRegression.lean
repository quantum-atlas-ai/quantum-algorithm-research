import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmetic
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPBinaryArithmeticRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G216: complete frozen type.
example : ∀ (x y : ℤ),
  let r := gaussianSignedMul x y
  r.value = x * y ∧ r.rounds = x.natAbs.size ∧
    r.charge ≤ 64 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := gaussian_signed_mul_certificate
#print axioms gaussian_signed_mul_certificate

-- G217: complete frozen type.
example : ∀ (D : ℕ) (x y : GaussianDyadicScalar),
  (gaussianBinaryComplexMul D x y).value = gaussianScalarMulShared (D : ℤ) x y ∧
  (∀ W : ℕ, (∀ z ∈ gaussianMulWork (D : ℤ) x y, z.natAbs.size ≤ W) →
    (gaussianBinaryComplexMul D x y).charge ≤ 2048 * (W + 1) ^ 2) := gaussian_binary_complex_certificate
#print axioms gaussian_binary_complex_certificate

example : (gaussianSignedMul (-13) 7).value = -91 := by decide
example : (gaussianSignedMul (-13) (-7)).value = 91 := by decide
example : (gaussianSignedMul 0 (-100)).value = 0 := by decide
example : (gaussianSignedMul (-1) 0).rounds = 1 := by decide
example : (gaussianBinaryComplexMul 7 (-1, 2) (3, -4)).value = (0, 1) := by decide
example : (gaussianBinaryComplexMul 0 (-1, 2) (3, -4)).value = (0, 0) := by decide
example : (gaussianBinaryComplexMul 3 (0, 1) (0, 1)).value = (-1, 0) := by decide
end Qatlib.Tests.QSPBinaryArithmeticRegression
