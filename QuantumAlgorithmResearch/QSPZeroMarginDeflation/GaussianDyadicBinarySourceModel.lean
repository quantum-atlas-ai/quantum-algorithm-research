module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmeticModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicArrayModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Scan-cost interpretation of explicit finite-source conversion. A local
allowance pays exponent arithmetic, magnitude inspection and result copying;
the taken branch pays bit-writing a power and the actual binary primitive.
These are declared scan/array-address costs, not host or GC measurements. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

structure GaussianSourceScalarRun where
  value : ℤ
  charge : ℕ
  deriving Repr, DecidableEq

/-- No huge denominator is formed in the short downward branch. The base
fee includes eight scans allowing for exponent compare/subtract, input width
and a possible m+b-bit result. A binary power writes delta+1 bits. -/
def gaussianBinarySourceScalar (e b : ℕ) (n : ℤ) : GaussianSourceScalarRun :=
  let base := 8 * (n.natAbs.size + e.size + b.size + b + 2)
  if e ≤ b then
    let shift := b - e
    let r := gaussianSignedMul n ((2 : ℤ) ^ shift)
    ⟨r.value, base + (shift + 1) + r.charge⟩
  else if n.natAbs.size ≤ e - b then
    ⟨if n < 0 then -1 else 0, base + 2⟩
  else
    let shift := e - b
    let r := gaussianChargedSignedDivision n (2 ^ shift)
    ⟨r.value.quotient, base + (shift + 1) + r.charge⟩

structure GaussianSourceArrayRun (d : ℕ) where
  values : Vector GaussianDyadicScalar (d + 1)
  charge : ℕ

/-- Each source field is an explicit vector access. Records retain the actual
scalar values and fees; address/read/write allowance is four scans of the
array index per coefficient pair, plus a fixed exponent/target header scan. -/
def gaussianBinarySourceArray (d b : ℕ) (input : GaussianDyadicArray d) : GaussianSourceArrayRun d :=
  let runs := input.coefficients.map (fun z =>
    (gaussianBinarySourceScalar input.precision b z.1, gaussianBinarySourceScalar input.precision b z.2))
  ⟨runs.map (fun r => (r.1.value, r.2.value)),
    input.precision.size + b.size + 2 + (∑ i : Fin (d + 1),
      (runs[i.val].1.charge + runs[i.val].2.charge + 4 * ((d + 1).size + 1)))⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
