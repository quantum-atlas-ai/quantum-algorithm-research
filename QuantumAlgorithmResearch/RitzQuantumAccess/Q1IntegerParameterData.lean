import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerAngleData
set_option backward.isDefEq.respectTransparency false
/-!
# Actual rounded coarse-parameter data

This is an integer value program, not a total fee certificate. The square uses
the actual binary multiplication, and rounding uses the actual charged signed
quotient. Power writing, numerator/denominator formation and the cosine backend
remain unpaid here; no classical fee is relabeled as a reversible gate cost.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Floor a dyadic evaluation of the exact rational Q1 coarse parameter. -/
def q1DyadicTNumerator (z : ℤ) (b d : ℕ) : ℤ :=
  let square := gaussianSignedMul z z
  let Q := (2 : ℤ)^(2*b)
  let numerator := 3*(Q-square.value)
  let denominator := Q+2*square.value
  (gaussianChargedSignedDivision ((2 : ℤ)^d*numerator) denominator.natAbs).value.quotient

/-- Consume the same executed cosine data, without deciding zero from rounded data. -/
def q1AngleTNumerator (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) : ℤ :=
  q1DyadicTNumerator (q1AngleCosineNumerator N k a p b) b d

end QuantumAlgorithmResearch.RitzQuantumAccess
