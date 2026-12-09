import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurInverseData
set_option backward.isDefEq.respectTransparency false
/-!
# Paid scalar wrappers for `t` and `s` and unified scalar-to-inverse scan ledger

Preserving the frozen `q1DyadicTNumerator` and `q1DyadicSNumerator` value
definitions, this module adds complete scan-charged wrappers `q1DyadicTScan` and
`q1DyadicSScan` that charge every power-of-two shift, cast, binary square,
constant multiplication, numerator/denominator addition/subtraction, divisor
magnitude scan, and signed division. It then combines all six scalar cores
(`t₁, t₂, r₁, r₂, s₁, s₂`), the 3x3 integer Schur assembly, the 3x3 integer
adjugate/determinant, and the nine signed inverse divisions into one retained
pipeline `q1AnglePipelineInverseScan`.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false

/-- Complete scan-charged computation of the dyadic coarse parameter `t`. -/
def q1DyadicTScan (z : ℤ) (b d : ℕ) : GaussianScanResult ℤ :=
  let inputCopy := z.natAbs.size + 1
  let exponent := gaussianScanNatAdd b b
  let powQ := gaussianScanNatPow2 exponent.value
  let Q := gaussianScanNatCast powQ.value
  let square := gaussianScanIntMul z z
  let diff := gaussianScanIntSub Q.value square.value
  let num := gaussianScanIntMul 3 diff.value
  let twoSq := gaussianScanIntMul 2 square.value
  let den := gaussianScanIntAdd Q.value twoSq.value
  let denCopy := den.value.natAbs.size + 1
  let powD := gaussianScanNatPow2 d
  let scale := gaussianScanNatCast powD.value
  let dividend := gaussianScanIntMul scale.value num.value
  let div := gaussianScanIntDiv dividend.value den.value.natAbs
  ⟨div.value, inputCopy + exponent.charge + powQ.charge + Q.charge +
    square.charge + diff.charge + num.charge + twoSq.charge + den.charge +
    denCopy + powD.charge + scale.charge + dividend.charge + div.charge⟩

/-- Complete scan-charged computation of the dyadic Schur parameter `s`. -/
def q1DyadicSScan (z : ℤ) (b d : ℕ) : GaussianScanResult ℤ :=
  let inputCopy := z.natAbs.size + 1
  let exponent := gaussianScanNatAdd b b
  let powQ := gaussianScanNatPow2 exponent.value
  let Q := gaussianScanNatCast powQ.value
  let square := gaussianScanIntMul z z
  let twoSq := gaussianScanIntMul 2 square.value
  let sum := gaussianScanIntAdd Q.value twoSq.value
  let num := gaussianScanIntMul 12 sum.value
  let fourQ := gaussianScanIntMul 4 Q.value
  let den := gaussianScanIntSub fourQ.value square.value
  let denCopy := den.value.natAbs.size + 1
  let powD := gaussianScanNatPow2 d
  let scale := gaussianScanNatCast powD.value
  let dividend := gaussianScanIntMul scale.value num.value
  let div := gaussianScanIntDiv dividend.value den.value.natAbs
  ⟨div.value, inputCopy + exponent.charge + powQ.charge + Q.charge +
    square.charge + twoSq.charge + sum.charge + num.charge + fourQ.charge +
    den.charge + denCopy + powD.charge + scale.charge + dividend.charge + div.charge⟩

def q1AngleTScan (N : ℕ) [NeZero N] (j : Fin N) (a p b d : ℕ) : GaussianScanResult ℤ :=
  q1DyadicTScan (q1AngleCosineNumerator N j a p b) b d

def q1AngleSScan (N : ℕ) [NeZero N] (j : Fin N) (a p b d : ℕ) : GaussianScanResult ℤ :=
  q1DyadicSScan (q1AngleCosineNumerator N j a p b) b d

def q1AngleRScan (N : ℕ) [NeZero N] (j : Fin N) (a p b k d : ℕ) : GaussianScanResult ℤ :=
  q1DyadicRScan (q1AngleCosineNumerator N j a p b) b k d

/-- Unified retained run from the six cosine numerators through `t/r/s`, integer Schur assembly, adjugate, and finite inverse. -/
def q1AnglePipelineInverseScan (N : ℕ) [NeZero N] (j l : Fin N) (B d : ℕ) :
    Q1IntegerSchurInverseRun :=
  let q := 2 * N.size + B + 7
  let t₁ := q1AngleTScan N j q q q q
  let t₂ := q1AngleTScan N l q q q q
  let r₁ := q1AngleRScan N j q q q q q
  let r₂ := q1AngleRScan N l q q q q q
  let s₁ := q1AngleSScan N j q q q q
  let s₂ := q1AngleSScan N l q q q q
  let M := q1IntegerSchurMatrixScan t₁.value t₂.value r₁.value r₂.value s₁.value s₂.value q
  let I := q1IntegerSchurInverseScan M.denominator M.entries d
  ⟨I.determinant, I.entries,
    t₁.charge + t₂.charge + r₁.charge + r₂.charge + s₁.charge + s₂.charge +
    M.charge + I.charge⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
