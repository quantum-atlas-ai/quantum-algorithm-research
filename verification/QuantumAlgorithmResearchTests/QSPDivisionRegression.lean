import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivision
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionCost
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPDivisionRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- G205: exact complete frozen type.
example : ∀ (D n : ℕ), 0 < D →
  let r := gaussianNaturalDivision D n
  r.remainder + D * r.quotient = n ∧ r.remainder < D ∧ r.rounds = n.size := gaussian_natural_division_correct

#print axioms gaussian_natural_division_correct

-- G206: exact complete frozen type.
example : ∀ (n : ℤ) (D : ℕ),
  let r := gaussianSignedDivision n D
  r.quotient = n / (D : ℤ) ∧ r.remainder = n % (D : ℤ) ∧
  r.rounds = if D = 0 then 0 else n.natAbs.size := gaussian_signed_division_correct

#print axioms gaussian_signed_division_correct

-- G207: exact complete frozen type.
example : ∀ (n : ℤ) (D : ℕ), 0 < D →
  ∀ z ∈ gaussianSignedDivisionWork n D,
    z.natAbs.size ≤ max n.natAbs.size D.size + 2 := gaussian_signed_division_work_bits

#print axioms gaussian_signed_division_work_bits

-- G208: exact complete frozen type.
example : ∀ (b : ℕ) (n : ℤ) (D : ℕ),
  gaussianBinaryRound b n D = gaussianRationalRound b ((n : ℚ) / D) ∧
  (gaussianSignedDivision ((2 : ℤ) ^ b * n) D).rounds ≤ b + n.natAbs.size + 1 := gaussian_binary_round_correct

#print axioms gaussian_binary_round_correct

-- G209: exact complete frozen type.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  gaussianBinaryDyadicExp a x B b = gaussianIntegerDyadicExp a x B b ∧
  (‖gaussianScalarDecode a x‖ ≤ (B : ℝ) →
    ‖gaussianScalarDecode b (gaussianBinaryDyadicExp a x B b) -
      Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b) := gaussian_binary_dyadic_exp_correct

#print axioms gaussian_binary_dyadic_exp_correct

-- Negative nonmultiples must round down, not toward zero.
example : gaussianSignedDivision (-1) 7 = ⟨-1, 6, 1⟩ := by decide
example : gaussianSignedDivision (-21) 7 = ⟨-3, 0, 5⟩ := by decide
example : gaussianSignedDivision (-22) 7 = ⟨-4, 6, 5⟩ := by decide
example : gaussianSignedDivision 22 7 = ⟨3, 1, 5⟩ := by decide
example : gaussianSignedDivision 0 7 = ⟨0, 0, 0⟩ := by decide
example : gaussianSignedDivision (-31) 0 = ⟨0, -31, 0⟩ := by decide
example : gaussianSignedDivision 31 1 = ⟨31, 0, 5⟩ := by decide
example : gaussianSignedDivision (-31) 1 = ⟨-31, 0, 5⟩ := by decide
example : gaussianSignedDivision (-1) (2^128) = ⟨-1, (2 : ℤ)^128-1, 1⟩ := by decide

-- The exact threshold does not become a quotient approximation.
example : gaussianNaturalDivision 8 7 = ⟨0, 7, 3⟩ := by decide
example : gaussianNaturalDivision 8 8 = ⟨1, 0, 4⟩ := by decide
example : gaussianNaturalDivision 8 9 = ⟨1, 1, 4⟩ := by decide
example : gaussianBinaryRound 3 (-1) 3 = -3 := by decide
example : gaussianBinaryRound 3 1 3 = 2 := by decide

-- A nonliteral huge signed numerator still consumes the full semantic theorem.
example (m : ℕ) :
    (gaussianSignedDivision (-((2 : ℤ)^m+19)) 239).quotient = (-((2 : ℤ)^m+19)) / 239 ∧
    (gaussianSignedDivision (-((2 : ℤ)^m+19)) 239).remainder = (-((2 : ℤ)^m+19)) % 239 :=
  ⟨(gaussian_signed_division_correct _ _).1, (gaussian_signed_division_correct _ _).2.1⟩

-- The final divisions of the existing finite exp are genuinely replaced.
example (a B b : ℕ) (x : GaussianDyadicScalar) :
    gaussianBinaryDyadicExp a x B b = gaussianIntegerDyadicExp a x B b :=
  (gaussian_binary_dyadic_exp_correct a B b x).1

-- G213: full explicit scan-model contract.
example : ∀ (n : ℤ) (D : ℕ),
  let r := gaussianChargedSignedDivision n D
  r.value = gaussianSignedDivision n D ∧
  r.charge ≤ 64 * (n.natAbs.size + D.size + 2) ^ 2 := gaussian_charged_signed_certificate
#print axioms gaussian_charged_signed_certificate

-- G214: full explicit scan-model contract.
example : ∀ (b : ℕ) (n : ℤ) (D : ℕ),
  let r := gaussianChargedSignedDivision ((2 : ℤ) ^ b * n) D
  r.value.quotient = gaussianBinaryRound b n D ∧
  r.charge ≤ 64 * (b + n.natAbs.size + D.size + 3) ^ 2 := gaussian_charged_round_certificate
#print axioms gaussian_charged_round_certificate

example : (gaussianChargedSignedDivision (-1) 7).value = ⟨-1, 6, 1⟩ := by decide
example : (gaussianChargedSignedDivision (-31) 0).value = ⟨0, -31, 0⟩ := by decide
example : (gaussianChargedSignedDivision 0 0).charge = 1 := by decide

-- G215: real final-exp division data, not external word certificates.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianChargedBinaryExp a x B b
  let W := gaussianIntegerExpBits a x B b
  r.value = gaussianIntegerDyadicExp a x B b ∧
  r.divisionCharge ≤ 512 * (W + 1) ^ 2 ∧ r.radixRounds ≤ 2 * W := gaussian_charged_binary_exp_certificate
#print axioms gaussian_charged_binary_exp_certificate

end Qatlib.Tests.QSPDivisionRegression
