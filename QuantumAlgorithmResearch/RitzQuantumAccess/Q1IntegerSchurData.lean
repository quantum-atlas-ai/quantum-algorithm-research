import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerParameterData
set_option backward.isDefEq.respectTransparency false
/-!
# Actual dyadic rational Schur-parameter data

This value program executes the binary square and signed quotient. It does
not provide a full fee ledger for powers, fraction formation, pi/phase, copying
or reversible compilation; mathematical matrix inversion is also separate.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Downward-round the same rational s formula using an actual integer quotient. -/
def q1DyadicSNumerator (z : ℤ) (b d : ℕ) : ℤ :=
  let square := gaussianSignedMul z z
  let Q := (2 : ℤ)^(2*b)
  let numerator := 12*(Q+2*square.value)
  let denominator := 4*Q-square.value
  (gaussianChargedSignedDivision ((2 : ℤ)^d*numerator) denominator.natAbs).value.quotient

def q1AngleSNumerator (N : ℕ) [NeZero N] (k : Fin N) (a p b d : ℕ) : ℤ :=
  q1DyadicSNumerator (q1AngleCosineNumerator N k a p b) b d

end QuantumAlgorithmResearch.RitzQuantumAccess
