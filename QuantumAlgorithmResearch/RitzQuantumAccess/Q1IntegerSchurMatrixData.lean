import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerRData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurData
import Mathlib.LinearAlgebra.Matrix.Notation
set_option backward.isDefEq.respectTransparency false
/-!
# Executed integer Schur entries over one shared denominator

Each fixed-degree product is an actual binary scan. The six symmetric words
are formed once, then copied to the nine-entry output. The t/r/s producers,
finite inverse and reversible compilation retain separate fees.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators
set_option autoImplicit false

structure Q1IntegerSchurMatrixRun where
  denominator : ℤ
  entries : Matrix (Fin 3) (Fin 3) ℤ
  charge : ℕ

/-- Integer arithmetic assembles actual coarse elimination, without matrix inverse. -/
def q1IntegerSchurMatrixScan (p₁ p₂ n₁ n₂ m₁ m₂ : ℤ) (q : ℕ) : Q1IntegerSchurMatrixRun :=
  let power := gaussianScanNatPow2 q
  let Q := gaussianScanNatCast power.value
  let P := gaussianScanIntAdd p₁ p₂
  let Q₂ := gaussianScanIntMul Q.value Q.value
  let Q₃ := gaussianScanIntMul Q₂.value Q.value
  let H := gaussianScanIntMul Q₃.value P.value
  let r₁₂ := gaussianScanIntMul n₁ n₁
  let r₂₂ := gaussianScanIntMul n₂ n₂
  let pp := gaussianScanIntMul p₁ p₂
  let nn := gaussianScanIntMul n₁ n₂
  let common := gaussianScanIntMul Q₂.value P.value
  let a₀ := gaussianScanIntAdd p₁ m₂
  let a₁ := gaussianScanIntAdd m₁ p₂
  let a₂ := gaussianScanIntAdd m₁ m₂
  let b₀₀ := gaussianScanIntMul a₀.value common.value
  let b₁₁ := gaussianScanIntMul a₁.value common.value
  let b₂₂ := gaussianScanIntMul a₂.value common.value
  let c₀₀ := gaussianScanIntMul pp.value r₂₂.value
  let c₁₁ := gaussianScanIntMul pp.value r₁₂.value
  let e₁ := gaussianScanIntMul p₁ r₁₂.value
  let e₂ := gaussianScanIntMul p₂ r₂₂.value
  let eSum := gaussianScanIntAdd e₁.value e₂.value
  let c₂₂ := gaussianScanIntMul eSum.value P.value
  let M₀₀ := gaussianScanIntAdd b₀₀.value c₀₀.value
  let M₁₁ := gaussianScanIntAdd b₁₁.value c₁₁.value
  let M₂₂ := gaussianScanIntAdd b₂₂.value c₂₂.value
  let t₀₁ := gaussianScanIntMul pp.value nn.value
  let M₀₁ := gaussianScanIntNeg t₀₁.value
  let pn₁ := gaussianScanIntMul p₁ n₁
  let pn₂ := gaussianScanIntMul p₂ n₂
  let qp := gaussianScanIntMul Q.value P.value
  let M₀₂ := gaussianScanIntMul pn₁.value qp.value
  let M₁₂ := gaussianScanIntMul pn₂.value qp.value
  let entries := !![M₀₀.value,M₀₁.value,M₀₂.value;
    M₀₁.value,M₁₁.value,M₁₂.value;M₀₂.value,M₁₂.value,M₂₂.value]
  let copies := H.value.natAbs.size+1+∑ i : Fin 3,∑ j : Fin 3, ((entries i j).natAbs.size+1)
  ⟨H.value,entries,power.charge+Q.charge+P.charge+Q₂.charge+Q₃.charge+H.charge+
    r₁₂.charge+r₂₂.charge+pp.charge+nn.charge+common.charge+
    a₀.charge+a₁.charge+a₂.charge+b₀₀.charge+b₁₁.charge+b₂₂.charge+
    c₀₀.charge+c₁₁.charge+e₁.charge+e₂.charge+eSum.charge+c₂₂.charge+
    M₀₀.charge+M₁₁.charge+M₂₂.charge+t₀₁.charge+M₀₁.charge+
    pn₁.charge+pn₂.charge+qp.charge+M₀₂.charge+M₁₂.charge+copies⟩

/-- The actual protected frequency consumers provide the integer input words. -/
def q1AngleSchurMatrixScan (N : ℕ) [NeZero N] (j l : Fin N) (B : ℕ) : Q1IntegerSchurMatrixRun :=
  let q := 2*N.size+B+7
  q1IntegerSchurMatrixScan
    (q1AngleTNumerator N j q q q q) (q1AngleTNumerator N l q q q q)
    (q1AngleRNumerator N j q q q q q) (q1AngleRNumerator N l q q q q q)
    (q1AngleSNumerator N j q q q q) (q1AngleSNumerator N l q q q q) q

end QuantumAlgorithmResearch.RitzQuantumAccess
