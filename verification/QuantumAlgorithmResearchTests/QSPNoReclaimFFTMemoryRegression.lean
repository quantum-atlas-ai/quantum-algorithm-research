import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicFFTMemory
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Qatlib.Tests.QSPNoReclaimFFTMemoryRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

-- Independent literal expectations, including full erasure and every binder.
example : ∀ (D : ℕ) (x y : GaussianDyadicScalar),
    let r := gaussianMemoryComplexMul D x y
    r.erasure = gaussianBinaryComplexMul D x y ∧
    gaussianDivisionAllocated r.allocations ≤
      65536 * ((gaussianBinaryComplexMul D x y).charge + 1) :=
  gaussian_memory_complex_certificate

example : ∀ (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)),
    (gaussianMemoryFFTControl D k t xs).erasure = gaussianFFTControl D k t xs :=
  gaussian_memory_fft_control_erasure

example : ∀ (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)),
    gaussianDivisionAllocated (gaussianMemoryFFTControl D k t xs).allocations ≤
      2 ^ 22 * ((gaussianFFTControl D k t xs).binary.charge +
        (gaussianFFTControl D k t xs).controlCharge) :=
  gaussian_memory_fft_control_allocation

example : ∀ (D k : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)),
    let r := gaussianMemoryFFTControlPositive D k t xs
    r.erasure = gaussianFFTControlPositive D k t xs ∧
    gaussianDivisionAllocated r.allocations ≤
      2 ^ 24 * ((gaussianFFTControlPositive D k t xs).binary.charge +
        (gaussianFFTControlPositive D k t xs).controlCharge) :=
  gaussian_memory_fft_control_positive_certificate

#print axioms gaussian_memory_complex_certificate
#print axioms gaussian_memory_fft_control_erasure
#print axioms gaussian_memory_fft_control_allocation
#print axioms gaussian_memory_fft_control_positive_certificate
#print axioms gaussian_memory_fft_control_initial_peak
run_cmd do
  for target in #[``gaussianMemoryComplexMul, ``gaussianMemoryFFTControl,
      ``gaussianMemoryFFTControlPositive, ``gaussian_memory_complex_certificate,
      ``gaussian_memory_fft_control_erasure, ``gaussian_memory_fft_control_allocation,
      ``gaussian_memory_fft_control_positive_certificate,
      ``gaussian_memory_fft_control_initial_peak] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

private def emptyTable : GaussianFFTStoredTable 0 := #v[]
private def oneInput : Vector GaussianDyadicScalar (2 ^ 0) := #v[(-3, 1)]
private def table : GaussianFFTStoredTable 1 := #v[ #[(0, 2)] ]
private def input : Vector GaussianDyadicScalar (2 ^ 1) := #v[(-3, 1), (1, -3)]

-- The singleton still allocates its output payload, indices, counters, headers.
example : (gaussianMemoryFFTControl 0 0 emptyTable oneInput).erasure.binary.run.values =
    oneInput := by rw [gaussian_memory_fft_control_erasure]; rfl
example : gaussianDivisionAllocated
    (gaussianMemoryFFTControl 0 0 emptyTable oneInput).allocations = 97 := by decide
example : gaussianFFTMemoryInitialBits 0 0 emptyTable oneInput = 23 := by decide
example : ((gaussianMemoryFFTControl 0 0 emptyTable oneInput).allocations.take 6) =
    [.natural 0, .natural 1, .natural 1, .natural 0, .natural 0, .control 32] := by decide

-- Signed nonreal inputs and a nonreal stored twiddle distinguish the two signs.
example : (gaussianMemoryFFTControl 2 1 table input).erasure.binary.run.values =
    #v[(0, 2), (-6, 0)] := by
  rw [gaussian_memory_fft_control_erasure]
  apply Vector.ext
  intro i hi
  have hi' : i < 2 := hi
  interval_cases i <;> decide +revert
example : (gaussianMemoryFFTControlPositive 2 1 table input).erasure.binary.run.values =
    #v[(-6, 0), (0, 2)] := by
  rw [gaussian_memory_fft_control_positive_erasure]
  apply Vector.ext
  intro i hi
  have hi' : i < 2 := hi
  interval_cases i <;>
    simp only [gaussianFFTControlPositive, gaussianFFTControl, Vector.getElem_map,
      Vector.getElem_ofFn] <;> decide +revert
example : (gaussianMemoryFFTControl 2 1 table input).erasure.binary.run.products = 1 ∧
    (gaussianMemoryFFTControl 2 1 table input).erasure.binary.run.additions = 2 := by decide

-- D=0 executes the total primitive branches, with quotient zero and retained data.
example : (gaussianMemoryComplexMul 0 (-3, 1) (1, -3)).erasure.value = (0, 0) := by decide
example : (gaussianMemoryFFTControl 0 1 table input).erasure.binary.run.values =
    #v[(-3, 1), (-3, 1)] := by
  rw [gaussian_memory_fft_control_erasure]
  apply Vector.ext
  intro i hi
  have hi' : i < 2 := hi
  interval_cases i <;> decide +revert
example : (gaussianMemoryFFTControlPositive 0 1 table input).erasure.binary.run.values =
    #v[(-3, 1), (-3, 1)] := by
  rw [gaussian_memory_fft_control_positive_erasure]
  apply Vector.ext
  intro i hi
  have hi' : i < 2 := hi
  interval_cases i <;>
    simp only [gaussianFFTControlPositive, gaussianFFTControl, Vector.getElem_map,
      Vector.getElem_ofFn] <;> decide +revert
example : (gaussianMemoryComplexMul 2 (-3, 1) (1, -3)).erasure =
    gaussianBinaryComplexMul 2 (-3, 1) (1, -3) := by decide

-- Even an unshaped table has full erasure and allocation-to-fee guarantees.
example (D : ℕ) :
    gaussianDivisionAllocated (gaussianMemoryFFTControl D 1 #v[#[]] input).allocations ≤
      2 ^ 22 * ((gaussianFFTControl D 1 #v[#[]] input).binary.charge +
        (gaussianFFTControl D 1 #v[#[]] input).controlCharge) :=
  gaussian_memory_fft_control_allocation D 1 #v[#[]] input

-- The no-reclamation trace accounts for the initial arena at every prefix.
example (D k initial : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) :
    gaussianDivisionArenaPeak initial (gaussianMemoryFFTControl D k t xs).allocations =
      initial + gaussianDivisionAllocated (gaussianMemoryFFTControl D k t xs).allocations :=
  gaussian_division_arena_peak _ _

-- Optional word-certificate corollary includes all actual supplied buffers.
example (D k W : ℕ) (t : GaussianFFTStoredTable k)
    (xs : Vector GaussianDyadicScalar (2 ^ k)) (ht : GaussianFFTTableShaped t)
    (hw : GaussianFFTIntegerBounded (D : ℤ) k (gaussianFFTTableRead t)
      (fun j => xs[j.val]) (2 ^ W - 1)) :
    gaussianDivisionArenaPeak (gaussianFFTMemoryInitialBits D k t xs)
      (gaussianMemoryFFTControl D k t xs).allocations ≤
      gaussianFFTMemoryInitialBits D k t xs +
        2 ^ 36 * (k + 1) * 2 ^ k * (W + k + 2) ^ 2 :=
  gaussian_memory_fft_control_initial_peak D k W t xs ht hw

end Qatlib.Tests.QSPNoReclaimFFTMemoryRegression
