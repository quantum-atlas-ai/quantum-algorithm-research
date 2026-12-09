module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmeticModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Shared value/scan interpretation for the remaining QSP integer kernels.
Multiplication and division execute the existing binary kernels. Addition,
size, signs, casts and power-of-two writing are declared scan primitives.
These fees do not certify the host runtime or the fee interpreter itself. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

structure GaussianScanResult (α : Type) where
  value : α
  charge : ℕ

def gaussianScanNatAdd (x y : ℕ) : GaussianScanResult ℕ :=
  ⟨x + y, 4 * (x.size + y.size + 2)⟩
def gaussianScanNatSub (x y : ℕ) : GaussianScanResult ℕ :=
  ⟨x - y, 4 * (x.size + y.size + 2)⟩
def gaussianScanNatSize (x : ℕ) : GaussianScanResult ℕ :=
  ⟨x.size, x.size + 1⟩
/-- One bit followed by e zeros; charge reads e and writes e+1 bits. -/
def gaussianScanNatPow2 (e : ℕ) : GaussianScanResult ℕ :=
  ⟨Nat.shiftLeft 1 e, e + e.size + 3⟩
def gaussianScanNatCast (x : ℕ) : GaussianScanResult ℤ :=
  ⟨x, x.size + 1⟩
def gaussianScanIntToNat (x : ℤ) : GaussianScanResult ℕ :=
  ⟨x.toNat, x.natAbs.size + 1⟩
def gaussianScanIntNeg (x : ℤ) : GaussianScanResult ℤ :=
  ⟨-x, 2 * (x.natAbs.size + 1)⟩
def gaussianScanIntAdd (x y : ℤ) : GaussianScanResult ℤ :=
  ⟨x + y, 4 * (x.natAbs.size + y.natAbs.size + 2)⟩
def gaussianScanIntSub (x y : ℤ) : GaussianScanResult ℤ :=
  ⟨x - y, 4 * (x.natAbs.size + y.natAbs.size + 2)⟩

/-- Cast both inputs, execute one binary product and copy its magnitude. -/
def gaussianScanNatMul (x y : ℕ) : GaussianScanResult ℕ :=
  let r := gaussianSignedMul (x : ℤ) (y : ℤ)
  ⟨r.value.natAbs, r.charge + x.size + y.size + r.value.natAbs.size + 3⟩
def gaussianScanIntMul (x y : ℤ) : GaussianScanResult ℤ :=
  let r := gaussianSignedMul x y
  ⟨r.value, r.charge + r.value.natAbs.size + 1⟩
/-- Execute Euclidean divmod once, retaining only the copied quotient. -/
def gaussianScanIntDiv (x : ℤ) (D : ℕ) : GaussianScanResult ℤ :=
  let r := gaussianChargedSignedDivision x D
  ⟨r.value.quotient, r.charge + r.value.quotient.natAbs.size + 1⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
