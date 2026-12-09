import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPrimitiveResidents
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPPrimitiveResidentRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G344: complete frozen type.
example : ∀ (x y : ℕ),
  let r := gaussianNaturalMulLive x y
  x.size + y.size + 2 ≤ r.peak ∧ r.previous.value.size + r.previous.rounds.size + 2 ≤ r.peak :=
  gaussian_natural_mul_live_resident
#print axioms gaussian_natural_mul_live_resident

-- G345: complete frozen type.
example : ∀ (D n : ℕ),
  let r := gaussianNaturalDivisionLive D n
  D.size + n.size + 2 ≤ r.peak ∧
  r.previous.value.quotient.size + r.previous.value.remainder.size + r.previous.value.rounds.size + 3 ≤ r.peak :=
  gaussian_natural_division_live_resident
#print axioms gaussian_natural_division_live_resident

-- G346: complete frozen type.
example : ∀ (x y : ℤ),
  let r := gaussianSignedMulLive x y
  x.natAbs.size + y.natAbs.size + 2 ≤ r.peak ∧
  r.previous.value.natAbs.size + r.previous.rounds.size + 2 ≤ r.peak :=
  gaussian_signed_mul_live_resident
#print axioms gaussian_signed_mul_live_resident

-- G347: complete frozen type.
example : ∀ (n : ℤ) (D : ℕ),
  let r := gaussianSignedDivisionLive n D
  n.natAbs.size + D.size + 2 ≤ r.peak ∧
  r.previous.value.quotient.natAbs.size + r.previous.value.remainder.natAbs.size + r.previous.value.rounds.size + 3 ≤ r.peak :=
  gaussian_signed_division_live_resident
#print axioms gaussian_signed_division_live_resident

example : (gaussianNaturalDivisionLive 0 7).previous.value.quotient = 7 := by decide
example : (gaussianSignedDivisionLive (-127) 0).peak = 22 := rfl

end Qatlib.Tests.QSPPrimitiveResidentRegression
