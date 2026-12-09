import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSourceMemory
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Qatlib.Tests.QSPNoReclaimSourceMemoryRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- Full literal types, independently of the canonical target definitions.
example : ∀ (e b : ℕ) (n : ℤ),
    (gaussianMemorySourceScalar e b n).erasure = gaussianBinarySourceScalar e b n :=
  gaussian_memory_source_scalar_erasure

example : ∀ (e b : ℕ) (n : ℤ),
    gaussianDivisionAllocated (gaussianMemorySourceScalar e b n).allocations ≤
      4096 * (gaussianBinarySourceScalar e b n).charge :=
  gaussian_memory_source_scalar_allocation

example : ∀ (d b : ℕ) (input : GaussianDyadicArray d),
    (gaussianMemorySourceArray d b input).erasure = gaussianBinarySourceArray d b input :=
  gaussian_memory_source_array_erasure

example : ∀ (d b : ℕ) (input : GaussianDyadicArray d),
    let r := gaussianMemorySourceArray d b input
    let initial := gaussianSourceArrayInputBits d b input
    gaussianDivisionArenaPeak initial r.allocations =
      initial + gaussianDivisionAllocated r.allocations ∧
    initial + gaussianDivisionAllocated r.allocations ≤
      2 ^ 40 * (gaussianArrayPayload input + b + 16) ^ 2 :=
  gaussian_memory_source_array_peak

example : ∀ (d k s : ℕ) (P : GaussianFourierPrecisions) (E : ℕ) (input : GaussianDyadicArray d),
    gaussianMemorySourcePlannedBody d k s P E input =
      generalFloorPlannedScanRun d k s P E (gaussianBinarySourceArray d P.first input).values :=
  gaussian_memory_source_planned_body_erasure

#print axioms gaussian_memory_source_scalar_erasure
#print axioms gaussian_memory_source_scalar_allocation
#print axioms gaussian_memory_source_array_erasure
#print axioms gaussian_memory_source_array_peak
#print axioms gaussian_memory_source_planned_body_erasure
#print axioms gaussian_memory_source_array_allocation
#print axioms gaussian_memory_source_short_trace
#print axioms gaussian_source_array_initial_cells

run_cmd do
  for target in #[``gaussian_memory_source_scalar_erasure,
      ``gaussian_memory_source_scalar_allocation, ``gaussian_memory_source_array_erasure,
      ``gaussian_memory_source_array_peak, ``gaussian_memory_source_planned_body_erasure,
      ``gaussian_memory_source_array_allocation, ``gaussian_memory_source_short_trace,
      ``gaussian_source_array_initial_cells] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

-- Upward, full downward signed correction, equal precision, zero, short branch.
example : (gaussianMemorySourceScalar 1 3 (-3)).erasure.value = -12 := by decide
example : (gaussianMemorySourceScalar 1 3 3).erasure.value = 12 := by decide
example : (gaussianMemorySourceScalar 3 1 (-22)).erasure.value = -6 := by decide
example : (gaussianMemorySourceScalar 3 1 22).erasure.value = 5 := by decide
example : (gaussianMemorySourceScalar 3 3 (-7)).erasure.value = -7 := by decide
example : (gaussianMemorySourceScalar 3 1 0).erasure.value = 0 := by decide
example : (gaussianMemorySourceScalar 100 0 (-1)).erasure.value = -1 := by decide

-- The exact huge-exponent trace is tiny and contains NO materialized power.
example : (gaussianMemorySourceScalar (2^256) 0 (-7)).allocations =
    [.natural 7, .natural 3, .natural (2^256), .control 32,
      .integer (-1), .integer (-1), .control 4] := by decide

private def signedInput : GaussianDyadicArray 1 := ⟨3, #v[(-22, 21), (0, -1)]⟩
example : (gaussianMemorySourceArray 1 1 signedInput).erasure.values = #v[(-6, 5), (0, -1)] := by
  apply Vector.ext
  intro i hi
  simp only [gaussianMemorySourceArray, Vector.getElem_map]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +revert

-- d=0 still has one pair; zero source returns and array cells remain allocated.
private def zeroInput : GaussianDyadicArray 0 := ⟨100, #v[(0, 0)]⟩
example : (gaussianMemorySourceArray 0 0 zeroInput).erasure.values = #v[(0, 0)] := by
  apply Vector.ext
  intro i hi
  have hz : i = 0 := by omega
  subst i
  simp only [gaussianMemorySourceArray, Vector.getElem_map]
  decide +revert
example : 0 < gaussianDivisionAllocated (gaussianMemorySourceArray 0 0 zeroInput).allocations := by
  simp only [gaussianMemorySourceArray, gaussian_division_allocated_append,
    gaussianDivisionAllocated, GaussianDivisionCell.bits]
  omega
example : gaussianSourceArrayInputBits 0 0 zeroInput = 32 := by decide

-- Evaluation exercises the actual new interpreter; even 2^(2^100000) cannot
-- be materialized. Only the encoded exponent itself and its difference exist.
#eval do
  let e := Nat.shiftLeft 1 100000
  let input : GaussianDyadicArray 0 := ⟨e, #v[(-7, 0)]⟩
  let r := gaussianMemorySourceArray 0 0 input
  unless r.erasure.values == #v[(-1, 0)] do
    throw (IO.userError "huge source exponent conversion")
  let allocation := gaussianDivisionAllocated r.allocations
  unless allocation > 0 && allocation < 1000000 do
    throw (IO.userError "huge source exponent arena")
  IO.println ("huge exponent source", e.size, r.erasure.charge, allocation,
    gaussianDivisionArenaPeak (gaussianSourceArrayInputBits 0 0 input) r.allocations)

end Qatlib.Tests.QSPNoReclaimSourceMemoryRegression
