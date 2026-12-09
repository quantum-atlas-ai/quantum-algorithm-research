import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicMulLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionLifetime
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPPrimitiveLifetimeRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G329: complete frozen type.
example : ∀ (x y : ℕ),
  (gaussianNaturalMulLive x y).previous = gaussianNaturalMul x y ∧
  (gaussianNaturalMulLive x y).peak ≤ 16 * (x.size + 1) * (x.size + y.size + 4) :=
  gaussian_natural_mul_live_certificate
#print axioms gaussian_natural_mul_live_certificate

-- G330: complete frozen type.
example : ∀ (x y : ℤ),
  (gaussianSignedMulLive x y).previous = gaussianSignedMul x y ∧
  (gaussianSignedMulLive x y).peak ≤ 64 * (x.natAbs.size + y.natAbs.size + 4) ^ 2 :=
  gaussian_signed_mul_live_certificate
#print axioms gaussian_signed_mul_live_certificate

-- G331: complete frozen type.
example : ∀ (D n : ℕ),
  (gaussianNaturalDivisionLive D n).previous = gaussianChargedNaturalDivision D n ∧
  (0 < D → (gaussianNaturalDivisionLive D n).peak ≤ 32 * (n.size + 1) * (n.size + D.size + 4)) :=
  gaussian_natural_division_live_certificate
#print axioms gaussian_natural_division_live_certificate

-- G332: complete frozen type.
example : ∀ (n : ℤ) (D : ℕ),
  (gaussianSignedDivisionLive n D).previous = gaussianChargedSignedDivision n D ∧
  (gaussianSignedDivisionLive n D).peak ≤ 128 * (n.natAbs.size + D.size + 4) ^ 2 :=
  gaussian_signed_division_live_certificate
#print axioms gaussian_signed_division_live_certificate

example : (gaussianSignedMulLive (-7) (-5)).previous.value = 35 := by decide
example : (gaussianSignedMulLive (-7) 5).previous.value = -35 := by decide
example : (gaussianSignedMulLive 0 100).previous.rounds = 0 := by decide
example : (gaussianSignedDivisionLive (-7) 3).previous.value.quotient = -3 := by decide
example : (gaussianSignedDivisionLive (-7) 3).previous.value.remainder = 2 := by decide
example : (gaussianSignedDivisionLive (-6) 3).previous.value.remainder = 0 := by decide
example : (gaussianSignedDivisionLive (-7) 0).previous.value.remainder = -7 := rfl
example : (gaussianSignedDivisionLive (-7) 0).previous.value.rounds = 0 := rfl
example (y : ℕ) : (gaussianNaturalMulLive 0 y).peak = y.size + 4 := rfl
example (D : ℕ) : (gaussianNaturalDivisionLive D 0).peak = D.size + 4 := rfl
end Qatlib.Tests.QSPPrimitiveLifetimeRegression
