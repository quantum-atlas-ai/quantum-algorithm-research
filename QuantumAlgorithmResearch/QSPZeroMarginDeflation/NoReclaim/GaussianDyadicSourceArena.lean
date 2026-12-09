import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSourceArenaModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSourceMemory
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPlannedScans
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Same-execution SOURCE space and original-input full-circle certificates.
Only the SOURCE prefix has the no-reclamation arena interpretation. All
reference producers below occur in proofs or proof-only factoring definitions.
There is no time bound on the memory interpreter's diagnostic scanCharge. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Proof-only factoring, so the entire dependent plan rewrites atomically. -/
private def sourceArenaBody (d : ℕ) (input : GaussianDyadicArray d) (plan : GaussianPublicPlan) :
    GaussianSourceArenaRun d :=
  let source := gaussianMemorySourceArray d plan.precisions.first input
  let stage := generalFloorPlannedScanRun d plan.k plan.s plan.precisions
    plan.outputExponent source.erasure.values
  let out := gaussianBinaryExtract d plan.k plan.outputExponent
    stage.previous.previous.previous.fourth.binary.run.values
  let initial := gaussianSourceArrayInputBits d plan.precisions.first input
  ⟨out.output, initial, gaussianDivisionAllocated source.allocations,
    gaussianDivisionArenaPeak initial source.allocations⟩

/-- Proof-only projection of the existing planned producer with a supplied plan. -/
private def plannedArenaOutput (d : ℕ) (input : GaussianDyadicArray d) (plan : GaussianPublicPlan) :
    GaussianDyadicArray d :=
  let source := gaussianBinarySourceArray d plan.precisions.first input
  let stage := generalFloorPlannedScanRun d plan.k plan.s plan.precisions
    plan.outputExponent source.values
  (gaussianBinaryExtract d plan.k plan.outputExponent
    stage.previous.previous.previous.fourth.binary.run.values).output

/-- G294: all input values, including d=0, have the same total planned output. -/
theorem gaussian_source_arena_output_eq (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorSourceArenaRun d t input).output =
      gaussianPlannedScanOutput (generalFloorPlannedScanFiniteRun d t input) := by
  change (sourceArenaBody d input (gaussianScanPublicPlan d t).value).output =
    plannedArenaOutput d input (gaussianScanPublicPlan d t).value
  simp only [sourceArenaBody, plannedArenaOutput, gaussian_memory_source_array_erasure]

/-- G295: the actual SOURCE trace's peak, in original encoded input parameters. -/
theorem gaussian_source_arena_peak_bound (d t : ℕ) (input : GaussianDyadicArray d) :
    let L := gaussianArrayPayload input
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let T := k + s + v + 16
    let r := generalFloorSourceArenaRun d t input
    r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
      r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + T ^ 2) := by
  change let r := sourceArenaBody d input (gaussianScanPublicPlan d t).value
    r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
      r.sourcePeakBits ≤ _
  rw [gaussian_scan_public_plan_value]
  let L := gaussianArrayPayload input
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let T := k + s + v + 16
  let b := (gaussianOptimizedPrecisions k s v).first
  have hT : 16 ≤ T := by dsimp only [T]; omega
  have hb : b ≤ 32 * T := (gaussian_optimized_precision_envelope k s v).1
  have hpeak := gaussian_memory_source_array_peak d b input
  change gaussianDivisionArenaPeak (gaussianSourceArrayInputBits d b input)
      (gaussianMemorySourceArray d b input).allocations =
        gaussianSourceArrayInputBits d b input +
          gaussianDivisionAllocated (gaussianMemorySourceArray d b input).allocations ∧
    gaussianDivisionArenaPeak (gaussianSourceArrayInputBits d b input)
      (gaussianMemorySourceArray d b input).allocations ≤ 2 ^ 54 * (L ^ 2 + T ^ 2)
  refine ⟨hpeak.1, ?_⟩
  rw [hpeak.1]
  apply hpeak.2.trans
  have hsquare : (L + b + 16) ^ 2 ≤ (L + 33 * T) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hnonneg : 0 ≤ ((L : ℤ) - 33 * (T : ℤ)) ^ 2 := sq_nonneg _
  have hquad : (L + 33 * T) ^ 2 ≤ 2 * L ^ 2 + 2178 * T ^ 2 := by
    exact_mod_cast (show ((L : ℤ) + 33 * T) ^ 2 ≤
        2 * (L : ℤ) ^ 2 + 2178 * (T : ℤ) ^ 2 by nlinarith only [hnonneg])
  change 2 ^ 40 * (L + b + 16) ^ 2 ≤ 2 ^ 54 * (L ^ 2 + T ^ 2)
  norm_num only [Nat.reducePow]
  nlinarith only [hsquare, hquad, Nat.zero_le (L ^ 2), Nat.zero_le (T ^ 2)]

/-- G296: the actual memory-source output retains the original full-circle
residual, Bool L2 Gram, degree and payload guarantees, with SOURCE space only. -/
theorem gaussian_source_arena_finite_certificate (d t : ℕ) (input : GaussianDyadicArray d) (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let L := gaussianArrayPayload input
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let T := k + s + v + 16
    let r := generalFloorSourceArenaRun d t input
    let out := r.output
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput out))
    out = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    gaussianArrayPayload out ≤ out.precision.size + (d + 1) * (2 * out.precision + 6) ∧
    r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
      r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + T ^ 2) := by
  have h := (gaussian_planned_scan_finite_certificate d t input hd hP).2
  have heq := gaussian_source_arena_output_eq d t input
  change gaussianPlannedScanOutput (generalFloorPlannedScanFiniteRun d t input) =
    gaussianArrayFiniteOutput d t input ∧ _ at h
  dsimp only
  rw [← heq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, gaussian_source_arena_peak_bound d t input⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
