import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDegreeSourceArenaModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSourceMemory
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreePlan
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.DegreeRetainedScansResult
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Full-record erasure and original-input endpoint for the current degree grid.
SOURCE is the sole no-reclamation arena. Legacy retainedCharge and diagnostic
scanCharge have different meanings; this gives no total-space or time bound. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open Matrix
open scoped Matrix.Norms.L2Operator

/-- G301: erasing the one memory source preserves the entire current root run. -/
theorem degree_source_arena_previous_eq (d t : ℕ) (input : GaussianDyadicArray d) :
    (degreeSourceArenaRun d t input).previous = degreeRetainedScanRun d t input := by
  simp only [degreeSourceArenaRun, degreeRetainedScanRun,
    gramCauchyDegreeExpOutputRun, gramCauchyDegreeExpPreparedRun,
    gaussian_memory_source_array_erasure]

/-- Proof-only factoring of the complete supplied parameter record. Rewriting
all eight paid words together avoids changing indices inside a dependent stage.
The paid plan and its receipt are never recomputed with a different half scan. -/
private def degreeSourcePeakClaim (d : ℕ) (input : GaussianDyadicArray d)
    (p : GaussianParameterValues) (budget : ℕ) : Prop :=
  let source := gaussianMemorySourceArray d p.first input
  let initial := gaussianSourceArrayInputBits d p.first input
  gaussianDivisionArenaPeak initial source.allocations =
    initial + gaussianDivisionAllocated source.allocations ∧
  gaussianDivisionArenaPeak initial source.allocations ≤ budget

private theorem degree_source_arena_peak_bound (d t : ℕ) (input : GaussianDyadicArray d) :
    let L := gaussianArrayPayload input
    let s := t + 5
    let k := gramCauchyDegreeGrid d s
    let v := s + (d + 1).size + 2
    let A := k + s + v + 16
    let r := degreeSourceArenaRun d t input
    r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
      r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) := by
  change degreeSourcePeakClaim d input (gramCauchyDegreePlan d t).value _
  rw [(gram_cauchy_degree_plan_values d t).2.1]
  let L := gaussianArrayPayload input
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let b := (gaussianOptimizedPrecisions k s v).first
  have hA : 16 ≤ A := by dsimp only [A]; omega
  have hb : b ≤ 32 * A := (gaussian_optimized_precision_envelope k s v).1
  have hpeak := gaussian_memory_source_array_peak d b input
  change gaussianDivisionArenaPeak (gaussianSourceArrayInputBits d b input)
      (gaussianMemorySourceArray d b input).allocations =
        gaussianSourceArrayInputBits d b input +
          gaussianDivisionAllocated (gaussianMemorySourceArray d b input).allocations ∧
    gaussianDivisionArenaPeak (gaussianSourceArrayInputBits d b input)
      (gaussianMemorySourceArray d b input).allocations ≤ 2 ^ 54 * (L ^ 2 + A ^ 2)
  refine ⟨hpeak.1, ?_⟩
  rw [hpeak.1]
  apply hpeak.2.trans
  have hsquare : (L + b + 16) ^ 2 ≤ (L + 33 * A) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hnonneg : 0 ≤ ((L : ℤ) - 33 * (A : ℤ)) ^ 2 := sq_nonneg _
  have hquad : (L + 33 * A) ^ 2 ≤ 2 * L ^ 2 + 2178 * A ^ 2 := by
    exact_mod_cast (show ((L : ℤ) + 33 * A) ^ 2 ≤
        2 * (L : ℤ) ^ 2 + 2178 * (A : ℤ) ^ 2 by nlinarith only [hnonneg])
  change 2 ^ 40 * (L + b + 16) ^ 2 ≤ 2 ^ 54 * (L ^ 2 + A ^ 2)
  norm_num only [Nat.reducePow]
  nlinarith only [hsquare, hquad, Nat.zero_le (L ^ 2), Nat.zero_le (A ^ 2)]

/-- G302: exact fields of the actual SOURCE trace and its degree-grid bound. -/
theorem degree_source_arena_trace (d t : ℕ) (input : GaussianDyadicArray d) :
  let plan := gramCauchyDegreePlan d t
  let source := gaussianMemorySourceArray d plan.value.first input
  let initial := gaussianSourceArrayInputBits d plan.value.first input
  let L := gaussianArrayPayload input
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let r := degreeSourceArenaRun d t input
  r.sourceInitialBits = initial ∧
  r.sourceAllocatedBits = gaussianDivisionAllocated source.allocations ∧
  r.sourcePeakBits = gaussianDivisionArenaPeak initial source.allocations ∧
  r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
  r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) := by
  exact ⟨rfl, rfl, rfl, degree_source_arena_peak_bound d t input⟩

/-- G303: original full-circle hypotheses give the root endpoint on the actual
sealed output, with both retained-charge bounds and the same SOURCE trace. -/
theorem degree_source_arena_endpoint (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let r := degreeSourceArenaRun d t input
  let w := r.previous
  let a := w.previous.2.2.value
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  a = (degreeRetainedScanRun d t input).previous.2.2.value ∧
  w.retainedCharge ≤ (2 : ℕ) ^ 112 * (L ^ 2 + 2 ^ k * A ^ 7) ∧
  w.retainedCharge ≤ (2 : ℕ) ^ 132 * (L ^ 2 + (d + 1) *
    (3 * (d + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 7) ∧
  q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  (∀ i : Fin (d + 1), a.coefficients[i.val].1.natAbs.size ≤ a.precision + 2 ∧
    a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) ∧
  r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
  r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) := by
  have h := degree_retained_scan_endpoint d t input hd hP
  have heq := degree_source_arena_previous_eq d t input
  have hspace := degree_source_arena_peak_bound d t input
  dsimp only at h hspace ⊢
  rw [← heq] at h
  exact ⟨by rw [heq], h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hspace⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
