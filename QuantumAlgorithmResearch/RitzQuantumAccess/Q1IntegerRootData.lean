import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmeticModel
set_option backward.isDefEq.respectTransparency false
/-!
# Actual integer-only square-root bisection in declared scan semantics

All products execute the existing binary kernels. Add/shift/compare/copy use
explicit scan charges. No host-runtime or reversible-gate cost is asserted.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false

structure Q1RootScanResult where
  lower : ℕ
  charge : ℕ

/-- One actual integer midpoint test; the state is shared rather than recomputed. -/
def q1RootScanStep (A D i : ℕ) (previous : Q1RootScanResult) : Q1RootScanResult :=
  let twice := gaussianScanNatAdd previous.lower previous.lower
  let candidate := gaussianScanNatAdd twice.value 1
  let square := gaussianScanNatMul candidate.value candidate.value
  let lhs := gaussianScanNatMul square.value D
  let doubledIndex := gaussianScanNatAdd i i
  let exponent := gaussianScanNatAdd doubledIndex.value 2
  let power := gaussianScanNatPow2 exponent.value
  let rhs := gaussianScanNatMul A power.value
  let lower := if lhs.value ≤ rhs.value then candidate.value else twice.value
  let compare := 4*(lhs.value.size+rhs.value.size+2)
  let copy := lower.size+1
  let loop := i.size+5
  ⟨lower, previous.charge+twice.charge+candidate.charge+square.charge+lhs.charge+
    doubledIndex.charge+exponent.charge+power.charge+rhs.charge+compare+copy+loop⟩

def q1RootScan (A D : ℕ) : ℕ → Q1RootScanResult
  | 0 => ⟨0,A.size+D.size+2⟩
  | i+1 => q1RootScanStep A D i (q1RootScan A D i)

end QuantumAlgorithmResearch.RitzQuantumAccess
