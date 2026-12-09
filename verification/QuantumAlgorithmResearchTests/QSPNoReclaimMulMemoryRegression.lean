import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicMulMemory
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Qatlib.Tests.QSPNoReclaimMulMemoryRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- G286: equality of the FULL legacy record, with rounds and actual charge.
example : ∀ (x y : ℕ),
    (gaussianMemoryNaturalMul x y).erasure = gaussianNaturalMul x y :=
  gaussian_memory_natural_mul_erasure

-- G287: the actual list of cells, with saved prefixes and copied outputs.
example : ∀ (x y : ℕ),
    gaussianDivisionAllocated (gaussianMemoryNaturalMul x y).allocations ≤
      128 * (gaussianNaturalMul x y).charge := gaussian_memory_natural_mul_allocation

-- G288: both erasure and allocation; signed and zero operands unrestricted.
example : ∀ (x y : ℤ),
    let r := gaussianMemorySignedMul x y
    r.erasure = gaussianSignedMul x y ∧
    gaussianDivisionAllocated r.allocations ≤ 256 * (gaussianSignedMul x y).charge :=
  gaussian_memory_signed_mul_certificate

-- G289: the maximum over allocation prefixes includes the original inputs.
example : ∀ (x y : ℤ),
    let r := gaussianMemorySignedMul x y
    let initial := gaussianSignedMulInputBits x y
    gaussianDivisionArenaPeak initial r.allocations =
      initial + gaussianDivisionAllocated r.allocations ∧
    initial + gaussianDivisionAllocated r.allocations ≤
      32768 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := gaussian_memory_signed_mul_peak

-- Exact sibling-consumer interfaces, independently bound to literal types.
example : ∀ (x y : ℤ),
    (gaussianMemorySignedMul x y).erasure = gaussianSignedMul x y :=
  gaussian_memory_signed_mul_erasure
example : ∀ (x y : ℤ),
    gaussianDivisionAllocated (gaussianMemorySignedMul x y).allocations ≤
      256 * (gaussianSignedMul x y).charge := gaussian_memory_signed_mul_allocation

#print axioms gaussian_memory_natural_mul_erasure
#print axioms gaussian_memory_natural_mul_allocation
#print axioms gaussian_memory_signed_mul_erasure
#print axioms gaussian_memory_signed_mul_allocation
#print axioms gaussian_memory_signed_mul_certificate
#print axioms gaussian_memory_signed_mul_peak
run_cmd do
  for target in #[``gaussianMemoryNaturalMul, ``gaussianMemorySignedMul,
      ``gaussian_memory_natural_mul_erasure, ``gaussian_memory_natural_mul_allocation,
      ``gaussian_memory_signed_mul_erasure, ``gaussian_memory_signed_mul_allocation,
      ``gaussian_memory_signed_mul_certificate, ``gaussian_memory_signed_mul_peak] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

-- First descent prefix and bit precede all child allocations.
example : ((gaussianMemoryNaturalMul 13 7).allocations.take 2) =
    [.natural 6, .control 5] := by decide
-- Both actual double and conditional sum are retained. Zero bits skip the sum.
example : GaussianDivisionCell.natural 84 ∈ (gaussianMemoryNaturalMul 13 7).allocations ∧
    GaussianDivisionCell.natural 91 ∈ (gaussianMemoryNaturalMul 13 7).allocations := by decide
example : (gaussianMemoryMulStep 7 6 false ⟨42, 3, 0⟩).allocations =
    [.natural 84, .natural 4, .natural 84, .natural 4, .control 16] := by decide
example : (gaussianMemoryMulStep 7 6 true ⟨42, 3, 0⟩).allocations =
    [.natural 84, .natural 91, .natural 4, .natural 91, .natural 4, .control 16] := by decide

-- Signed cast, actual correction, output copy, rounds and record bank.
example : (gaussianMemorySignedMul (-13) 7).erasure = gaussianSignedMul (-13) 7 := by decide
example : ((gaussianMemorySignedMul (-13) 7).allocations.take 3) =
    [.natural 13, .natural 7, .control 32] := by decide
example : ((gaussianMemorySignedMul (-13) 7).allocations.reverse.take 5) =
    [.control 8, .natural 4, .integer (-91), .integer (-91), .integer 91] := by decide
example : (gaussianMemorySignedMul (-13) (-7)).erasure.value = 91 := by decide
example : (gaussianMemorySignedMul 13 (-7)).erasure.value = -91 := by decide
example : (gaussianMemorySignedMul 13 7).erasure.value = 91 := by decide

-- Empty radix initializes AND copies both fields; y is borrowed.
example : (gaussianMemoryNaturalMul 0 239).erasure = ⟨0, 0, 9⟩ := by decide
example : (gaussianMemoryNaturalMul 0 239).allocations =
    [.natural 0, .natural 0, .natural 0, .natural 0, .control 16] := by decide
example : gaussianDivisionAllocated (gaussianMemoryNaturalMul 0 239).allocations = 20 := by decide
example : (gaussianMemorySignedMul 0 (-239)).erasure.value = 0 := by decide
example : (gaussianMemorySignedMul (-239) 0).erasure.rounds = 8 := by decide
example : gaussianSignedMulInputBits 0 0 = 4 := by decide

-- Long NONZERO input traverses every bit; zero y does not erase the radix.
example : (gaussianMemoryNaturalMul (2^32 + 17) 239).erasure.value =
    (2^32 + 17) * 239 := by decide
example : (gaussianMemoryNaturalMul (2^32 + 17) 0).erasure.rounds = 33 := by decide
example : 1024 < gaussianDivisionAllocated
    (gaussianMemoryNaturalMul (2^32 + 17) 239).allocations := by decide
example (m : ℕ) :
    gaussianDivisionArenaPeak
      (gaussianSignedMulInputBits (-((2 : ℤ)^m + 17)) (-239))
      (gaussianMemorySignedMul (-((2 : ℤ)^m + 17)) (-239)).allocations ≤
      32768 * ((-((2 : ℤ)^m + 17)).natAbs.size + (-239 : ℤ).natAbs.size + 2)^2 := by
  have h := gaussian_memory_signed_mul_peak (-((2 : ℤ)^m + 17)) (-239)
  exact h.1.trans_le h.2

private def probe (x y : ℤ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let r := gaussianMemorySignedMul x y
  (x.natAbs.size, r.erasure.charge, r.scanCharge, gaussianDivisionAllocated r.allocations,
    gaussianDivisionArenaPeak (gaussianSignedMulInputBits x y) r.allocations)
#eval [probe (2^32 + 17) 239, probe (-13) 7, probe (-13) (-7), probe 0 (-239), probe (-239) 0]

end Qatlib.Tests.QSPNoReclaimMulMemoryRegression
