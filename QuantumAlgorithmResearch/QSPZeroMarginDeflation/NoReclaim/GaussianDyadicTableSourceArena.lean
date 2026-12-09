import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicTableSourceArenaModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDegreeSourceArena
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.TableGenerationLifetimeCertificate
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Full-record SOURCE erasure into the current root table-generation consumer.
The SOURCE fields are definitionally those of the degree SOURCE frontend.
The inherited window bounds remain separate; no total-space or simultaneous
lifetime claim is made. Legacy scan receipts are not host diagnostic time. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem table_source_arena_previous_eq (d t : ℕ) (input : GaussianDyadicArray d) :
    (tableSourceArenaRun d t input).previous = tableGenerationRetainedRun d t input := by
  simp only [tableSourceArenaRun, tableGenerationRetainedRun,
    gramCauchyDegreeTableGenerationRun, gaussian_memory_source_array_erasure]

/-- G305: entire root retained record and all three exact actual SOURCE fields,
with the inherited current degree-grid SOURCE identity and quadratic bound. -/
theorem table_source_arena_trace : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let plan := gramCauchyDegreePlan d t
  let source := gaussianMemorySourceArray d plan.value.first input
  let initial := gaussianSourceArrayInputBits d plan.value.first input
  let L := gaussianArrayPayload input
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let r := tableSourceArenaRun d t input
  r.previous = tableGenerationRetainedRun d t input ∧
  r.sourceInitialBits = initial ∧
  r.sourceAllocatedBits = gaussianDivisionAllocated source.allocations ∧
  r.sourcePeakBits = gaussianDivisionArenaPeak initial source.allocations ∧
  r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
  r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) := by
  intro d t input
  exact ⟨table_source_arena_previous_eq d t input, degree_source_arena_trace d t input⟩

/-- G306: the entire root certificate on the actual returned retained consumer,
including its sealed array and every window, together with SOURCE space. -/
theorem table_source_arena_endpoint : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let wrapper := tableSourceArenaRun d t input
  let actual := wrapper.previous
  let w := actual.previous
  let run := w.previous
  let r := run.previous
  let a := r.2.2.value
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  wrapper.previous = tableGenerationRetainedRun d t input ∧
  a = (tableGenerationRetainedRun d t input).previous.previous.previous.2.2.value ∧
  actual.previous = tableExpRetainedRun d t input ∧
  actual.peak ≤ 2 * L + (2 : ℕ) ^ 20 * 2 ^ k * A + (2 : ℕ) ^ 92 * A ^ 4 ∧
  w.ledger.retainedCharge ≤ (2 : ℕ) ^ 112 * (L ^ 2 + 2 ^ k * A ^ 7) ∧
  w.ledger.retainedCharge ≤ (2 : ℕ) ^ 132 * (L ^ 2 + (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 7) ∧
  run.expScalarPeak ≤ (2 : ℕ) ^ 72 * A ^ 4 ∧
  r.1.2.2.expScalarPeak ≤ (2 : ℕ) ^ 100 * A ^ 6 ∧
  input.precision.size + gaussianVectorFootprint input.coefficients +
    r.1.2.2.previous.previous.previous.previous.fftSetupWordPeak ≤
      2 * L + (2 : ℕ) ^ 20 * 2 ^ k * A + (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A ∧
  q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), a.coefficients[i.val].1.natAbs.size ≤ a.precision + 2 ∧
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) ∧
  wrapper.sourcePeakBits = wrapper.sourceInitialBits + wrapper.sourceAllocatedBits ∧
  wrapper.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) := by
  intro d t input hd hP
  have heq := table_source_arena_previous_eq d t input
  have h := table_generation_retained_certificate d t input hd hP
  have hspace := (table_source_arena_trace d t input).2.2.2.2
  dsimp only at h hspace ⊢
  rw [← heq] at h
  rcases h with ⟨hprevious, hpeak, hcharge, hdegreeCharge, hexp, hinnerExp,
    hfft, hdegree, hcircle, hcoordinates⟩
  exact ⟨heq, by rw [heq], hprevious, hpeak, hcharge, hdegreeCharge, hexp,
    hinnerExp, hfft, hdegree, hcircle, hcoordinates, hspace⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
