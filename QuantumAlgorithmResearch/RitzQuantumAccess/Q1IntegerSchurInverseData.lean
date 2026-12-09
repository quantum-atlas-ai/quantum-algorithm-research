import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurAdjugateData
set_option backward.isDefEq.respectTransparency false
/-!
# Executed finite signed-quotient inverse over integer Schur adjugate data

Given a positive integer denominator `H`, an integer 3x3 matrix `M`, and an
output precision `d`, the program executes `q1IntegerAdjugateScan M`, forms the
signed scaled numerator factor `± 2^d * H`, and executes nine signed binary
divisions by `|det M|`, charging all forming, division, and output copy steps
without invoking noncomputable `Matrix.inverse`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators
set_option autoImplicit false

structure Q1IntegerSchurInverseRun where
  determinant : ℤ
  entries : Matrix (Fin 3) (Fin 3) ℤ
  charge : ℕ

/-- Multiply one adjugate entry by the signed scaled denominator and divide by `|det M|`. -/
def q1IntegerInverseEntryScan (scaledH : ℤ) (divisor : ℕ) (c : ℤ) : GaussianScanResult ℤ :=
  let num := gaussianScanIntMul scaledH c
  let quo := gaussianScanIntDiv num.value divisor
  ⟨quo.value, num.charge + quo.charge + quo.value.natAbs.size + 1⟩

/-- Execute the 3x3 adjugate/determinant scan and nine signed quotient entries at precision `d`. -/
def q1IntegerSchurInverseScan (H : ℤ) (M : Matrix (Fin 3) (Fin 3) ℤ) (d : ℕ) :
    Q1IntegerSchurInverseRun :=
  let adj := q1IntegerAdjugateScan M
  let power := gaussianScanNatPow2 d
  let scale := gaussianScanNatCast power.value
  let negH := gaussianScanIntNeg H
  let signedH : ℤ := if 0 ≤ adj.determinant then H else negH.value
  let scaledH := gaussianScanIntMul scale.value signedH
  let divisor : ℕ := adj.determinant.natAbs
  let entries : Matrix (Fin 3) (Fin 3) ℤ :=
    fun i j => (q1IntegerInverseEntryScan scaledH.value divisor (adj.adjugate i j)).value
  let entryCharges :=
    ∑ i : Fin 3, ∑ j : Fin 3,
      (q1IntegerInverseEntryScan scaledH.value divisor (adj.adjugate i j)).charge
  let setupCopy := H.natAbs.size + adj.determinant.natAbs.size + 2
  ⟨adj.determinant, entries,
    adj.charge + power.charge + scale.charge + negH.charge + scaledH.charge +
    setupCopy + entryCharges⟩

/-- Finite signed-quotient Schur inverse over the executed integer Schur matrix of a frequency pair. -/
def q1AngleSchurInverseScan (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) :
    Q1IntegerSchurInverseRun :=
  let R := q1AngleSchurMatrixScan N j l B
  q1IntegerSchurInverseScan R.denominator R.entries d

end QuantumAlgorithmResearch.RitzQuantumAccess
