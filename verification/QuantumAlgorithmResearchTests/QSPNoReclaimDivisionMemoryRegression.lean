import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDivisionMemory
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Qatlib.Tests.QSPNoReclaimDivisionMemoryRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- G274: full literal frozen type, including the complete old charge receipt.
example : ∀ (D n : ℕ),
    (gaussianMemoryNaturalDivision D n).erasure = gaussianChargedNaturalDivision D n :=
  gaussian_memory_natural_erasure
#print axioms gaussian_memory_natural_erasure

-- G275: no positivity premise, and cumulative actual allocation, not a budget.
example : ∀ (D n : ℕ),
    gaussianDivisionAllocated (gaussianMemoryNaturalDivision D n).allocations ≤
      64 * (gaussianChargedNaturalDivision D n).charge :=
  gaussian_memory_natural_allocation
#print axioms gaussian_memory_natural_allocation

-- G276: full signed erasure AND allocation-to-old-actual-charge envelope.
example : ∀ (n : ℤ) (D : ℕ),
    let r := gaussianMemorySignedDivision n D
    r.erasure = gaussianChargedSignedDivision n D ∧
    gaussianDivisionAllocated r.allocations ≤ 64 * (gaussianChargedSignedDivision n D).charge :=
  gaussian_memory_signed_certificate
#print axioms gaussian_memory_signed_certificate

-- G277: initial input is included; peak is the maximum over allocation prefixes.
example : ∀ (n : ℤ) (D : ℕ),
    let r := gaussianMemorySignedDivision n D
    let initial := gaussianSignedDivisionInputBits n D
    gaussianDivisionArenaPeak initial r.allocations =
      initial + gaussianDivisionAllocated r.allocations ∧
    initial + gaussianDivisionAllocated r.allocations ≤
      8192 * (n.natAbs.size + D.size + 2) ^ 2 :=
  gaussian_memory_signed_peak
#print axioms gaussian_memory_signed_peak
#print axioms gaussian_division_arena_peak
#print axioms gaussian_memory_division_step_value
#print axioms gaussian_memory_natural_prefix_lower

-- The actual prefix ledger has a quadratic lower bound, independent of D/q.
example (D n : ℕ) : n.size * (n.size + 1) ≤
    2 * gaussianDivisionAllocated (gaussianMemoryNaturalDivision D n).allocations :=
  gaussian_memory_natural_prefix_lower D n

run_cmd do
  let targets := #[
    ``gaussian_memory_natural_erasure, ``gaussian_memory_natural_allocation,
    ``gaussian_memory_signed_certificate, ``gaussian_memory_signed_peak,
    ``gaussian_memory_natural_prefix_lower, ``gaussian_division_arena_peak,
    ``gaussian_memory_division_step_value]
  for target in targets do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

-- A long NONZERO numerator and a two-bit quotient still traverse all 33 bits.
example : (gaussianMemoryNaturalDivision (2^31) (2^32 + 17)).erasure.value =
    ⟨2, 17, 33⟩ := by decide
example : GaussianDivisionCell.natural (2^31 + 8) ∈
    (gaussianMemoryNaturalDivision (2^31) (2^32 + 17)).allocations := by decide
example : 1024 < gaussianDivisionAllocated
    (gaussianMemoryNaturalDivision (2^31) (2^32 + 17)).allocations := by decide

-- Negative nonmultiple: both signed correction cells are genuinely allocated.
example : (gaussianMemorySignedDivision (-22) 7).erasure.value = ⟨-4, 6, 5⟩ := by decide
example : GaussianDivisionCell.integer (-4) ∈
    (gaussianMemorySignedDivision (-22) 7).allocations ∧
    GaussianDivisionCell.integer 6 ∈ (gaussianMemorySignedDivision (-22) 7).allocations := by decide
example : (gaussianMemorySignedDivision (-21) 7).erasure.value = ⟨-3, 0, 5⟩ := by decide
example : (gaussianMemorySignedDivision 22 7).erasure.value = ⟨3, 1, 5⟩ := by decide

-- Zero divisor exits without radix recursion and copies the original integer.
example : (gaussianMemorySignedDivision (-31) 0).erasure = ⟨⟨0, -31, 0⟩, 6⟩ := by decide
example : (gaussianMemorySignedDivision (-31) 0).allocations =
    [.integer 0, .integer (-31), .natural 0, .control 16] := by decide

-- Empty radix still allocates initialized/output cells; D is not recopied.
example : (gaussianMemoryNaturalDivision 239 0).erasure = ⟨⟨0, 0, 0⟩, 9⟩ := by decide
example : gaussianDivisionAllocated (gaussianMemoryNaturalDivision 239 0).allocations = 19 := by decide
example : (gaussianMemorySignedDivision 0 239).erasure.value = ⟨0, 0, 0⟩ := by decide
example : (gaussianMemoryNaturalDivision 0 19).erasure = gaussianChargedNaturalDivision 0 19 :=
  gaussian_memory_natural_erasure 0 19

-- General inputs consume the original-size bound without a supplied word oracle.
example (m : ℕ) :
    gaussianDivisionArenaPeak
      (gaussianSignedDivisionInputBits (-((2 : ℤ)^m + 19)) 239)
      (gaussianMemorySignedDivision (-((2 : ℤ)^m + 19)) 239).allocations ≤
      8192 * ((-((2 : ℤ)^m + 19)).natAbs.size + (239 : ℕ).size + 2)^2 := by
  have h := gaussian_memory_signed_peak (-((2 : ℤ)^m + 19)) 239
  exact h.1.trans_le h.2

/-- Executable probe: input magnitude bits, old actual charge, executed shared
scan charge, cumulative allocation, arena peak. Receipt/trace evaluation is
instrumentation and its host memory is NOT the quantity in these tuples. -/
private def probe (n : ℤ) (D : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let r := gaussianMemorySignedDivision n D
  (n.natAbs.size, r.erasure.charge, r.scanCharge, gaussianDivisionAllocated r.allocations,
    gaussianDivisionArenaPeak (gaussianSignedDivisionInputBits n D) r.allocations)

#eval [probe (2^32 + 17) (2^31), probe (-22) 7, probe (-31) 0, probe 0 239]

end Qatlib.Tests.QSPNoReclaimDivisionMemoryRegression
