import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicTableSourceArena
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Independent literal G305/G306 consumers. SOURCE has an actual no-reclamation
arena; the inherited table/exp/FFT windows and legacy retained scan receipts
remain separate quantities. They do not certify combined total space. -/
set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimTableSourceArenaRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open Matrix
open scoped Matrix.Norms.L2Operator

-- Complete G305, independently stated without importing research Contracts.
theorem checkG305 : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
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
  r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) :=
  table_source_arena_trace

-- Complete G306: all identities, both fees, every root window, full circle,
-- coefficient widths and SOURCE; only the original two hypotheses.
theorem checkG306 : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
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
  wrapper.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) :=
  table_source_arena_endpoint

-- These inspect the actual children by reduction, not a reference execution.
theorem actual_plan (d t : ℕ) (input : GaussianDyadicArray d) :
    (tableSourceArenaRun d t input).previous.previous.previous.previous.1.1 =
      gramCauchyDegreePlan d t := rfl

theorem actual_source (d t : ℕ) (input : GaussianDyadicArray d) :
    (tableSourceArenaRun d t input).previous.previous.previous.previous.1.2.1 =
      (gaussianMemorySourceArray d (gramCauchyDegreePlan d t).value.first input).erasure := rfl

theorem actual_generation (d t : ℕ) (input : GaussianDyadicArray d) :
    let plan := gramCauchyDegreePlan d t
    let source := gaussianMemorySourceArray d plan.value.first input
    (tableSourceArenaRun d t input).previous.previous.previous.previous.1.2.2 =
      (generalFloorPreparedTableGenerationRun d plan.value source.erasure.values).previous.previous := rfl

theorem actual_extract_seal (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := (tableSourceArenaRun d t input).previous.previous.previous.previous
    let view := r.1.2.2.previous.previous.previous.previous
    let stages := view.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.previous.stages
    r.2.1 = gaussianBinaryExtract d r.1.1.value.k r.1.1.value.exponent
      stages.fourth.binary.run.values ∧
    r.2.2 = gaussianBoundarySeal r.2.1.output := ⟨rfl, rfl⟩

-- The root table-generation window is returned intact, including input storage.
theorem actual_table_window (d t : ℕ) (input : GaussianDyadicArray d) :
    let plan := gramCauchyDegreePlan d t
    let source := gaussianMemorySourceArray d plan.value.first input
    (tableSourceArenaRun d t input).previous.peak =
      input.precision.size + gaussianVectorFootprint input.coefficients +
        (generalFloorPreparedTableGenerationRun d plan.value source.erasure.values).peak := rfl

-- Every one of the seventeen entries is taken from the same actual children.
theorem actual_seventeen_entries (d t : ℕ) (input : GaussianDyadicArray d) :
    let w := (tableSourceArenaRun d t input).previous.previous
    let r := w.previous.previous
    let prep := r.1
    let setup := prep.2.2.previous.previous.previous.previous
    let boundary := setup.previous.previous.previous.previous
    let table := boundary.previous
    let control := table.previous
    let assembly := control.previous
    let reduction := assembly.previous
    let pi := reduction.previous
    let exp := pi.previous
    let split := exp.previous
    let log := split.previous
    let stages := log.stages
    w.entries = [prep.1.charge, prep.2.1.charge, setup.setupCharge,
      (gaussianFFTControlErase stages).kernel.fftCharge, r.2.1.charge, r.2.2.charge,
      stages.pointCharge, gaussianFFTControlStageCharge stages, boundary.boundaryCharge,
      log.logCharge, split.splitCharge, exp.extraCharge, pi.piCharge, reduction.reductionCharge,
      assembly.assemblyCharge, control.setupCharge, table.tableCharge] := rfl

-- Degree zero is total: retain the entire record and every exact SOURCE field,
-- with no positive-degree or circle promise. It still has one coefficient pair.
theorem zero_record_trace (t : ℕ) (input : GaussianDyadicArray 0) :
    let plan := gramCauchyDegreePlan 0 t
    let source := gaussianMemorySourceArray 0 plan.value.first input
    let initial := gaussianSourceArrayInputBits 0 plan.value.first input
    let L := gaussianArrayPayload input
    let s := t + 5
    let k := gramCauchyDegreeGrid 0 s
    let v := s + (0 + 1).size + 2
    let A := k + s + v + 16
    let r := tableSourceArenaRun 0 t input
    r.previous = tableGenerationRetainedRun 0 t input ∧
    r.sourceInitialBits = initial ∧
    r.sourceAllocatedBits = gaussianDivisionAllocated source.allocations ∧
    r.sourcePeakBits = gaussianDivisionArenaPeak initial source.allocations ∧
    r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
    r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) := checkG305 0 t input

private def saturated : GaussianDyadicArray 1 := ⟨1, Vector.ofFn ![(1, 0), (0, 1)]⟩

private theorem saturated_eval (z : ℂ) :
    (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval z =
      (1 + Complex.I * z) / 2 := by
  apply Complex.ext <;>
    norm_num [generalFloorInput, Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
      Fin.sum_univ_succ, gaussianDyadicDecode, gaussianArrayInput, saturated,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem saturated_circle (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval z‖ ≤ 1 := by
  rw [saturated_eval, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (1 : ℂ) (Complex.I * z)
  simp only [norm_mul, norm_one, Complex.norm_I, hz, mul_one] at h
  apply (div_le_one (by norm_num)).mpr
  linarith

example : ((generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval 1).im =
    (1 : ℝ) / 2 := by rw [saturated_eval]; norm_num
example : ‖(-Complex.I : ℂ)‖ = 1 := by simp
example : ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval
    (-Complex.I)‖ = 1 := by rw [saturated_eval]; norm_num

-- One joint consumer of the same returned sealed array, full-circle residual
-- and explicit Bool L2 Gram, SOURCE, table window and BOTH retained fees.
private theorem saturated_same_run (t : ℕ) :
    let s := t + 5
    let k := gramCauchyDegreeGrid 1 s
    let v := s + (1 + 1).size + 2
    let A := k + s + v + 16
    let L := gaussianArrayPayload saturated
    let wrapper := tableSourceArenaRun 1 t saturated
    let actual := wrapper.previous
    let w := actual.previous
    let r := w.previous.previous
    let a := r.2.2.value
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    a = (tableGenerationRetainedRun 1 t saturated).previous.previous.previous.2.2.value ∧
    actual.peak ≤ 2 * L + (2 : ℕ) ^ 20 * 2 ^ k * A + (2 : ℕ) ^ 92 * A ^ 4 ∧
    w.ledger.retainedCharge ≤ (2 : ℕ) ^ 112 * (L ^ 2 + 2 ^ k * A ^ 7) ∧
    w.ledger.retainedCharge ≤ (2 : ℕ) ^ 132 * (L ^ 2 + (1 + 1) *
      (3 * (1 + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 7) ∧
    q.natDegree ≤ 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖((circleCompletion p q z)ᴴ * circleCompletion p q z - 1 : Matrix Bool Bool ℂ)‖ ≤
        1 / (2 : ℝ) ^ t) ∧
    (∀ i : Fin (1 + 1), a.coefficients[i.val].1.natAbs.size ≤ a.precision + 2 ∧
      a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) ∧
    wrapper.sourcePeakBits = wrapper.sourceInitialBits + wrapper.sourceAllocatedBits ∧
    wrapper.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) := by
  have h := checkG306 1 t saturated (by decide) saturated_circle
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

-- Only small SOURCE conversions are evaluated; no full FFT is executed.
example : (gaussianMemorySourceScalar 3 0 (-7)).erasure.value = -1 := by decide
example : (gaussianMemorySourceScalar 2 0 (-7)).erasure.value = -2 := by decide
example : (gaussianMemorySourceScalar 3 3 (-7)).erasure.value = -7 := by decide
example : (gaussianMemorySourceScalar 2 3 (-7)).erasure.value = -14 := by decide
example : (gaussianMemorySourceScalar 3 0 0).allocations =
    [.natural 0, .natural 0, .natural 3, .control 32,
      .integer 0, .integer 0, .control 4] := by decide
example : (gaussianMemorySourceScalar 3 0 (-7)).allocations =
    [.natural 7, .natural 3, .natural 3, .control 32,
      .integer (-1), .integer (-1), .control 4] := by decide
example : (gaussianMemorySourceScalar (2 ^ 256) 0 (-7)).allocations =
    [.natural 7, .natural 3, .natural (2 ^ 256), .control 32,
      .integer (-1), .integer (-1), .control 4] := by
  have hpow : (2 : ℕ)^256 =
      115792089237316195423570985008687907853269984665640564039457584007913129639936 := by decide
  have h := gaussian_memory_source_short_trace (2 ^ 256) 0 (-7) (by decide) (by decide)
  rw [hpow] at h ⊢
  simpa [show Nat.size 7 = 3 by decide] using h

private def zeroDegreeInput : GaussianDyadicArray 0 := ⟨3, #v[(-7, 0)]⟩
example : (gaussianMemorySourceArray 0 0 zeroDegreeInput).erasure.values =
    #v[(-1, 0)] := by
  apply Vector.ext
  intro i hi
  have hz : i = 0 := by omega
  subst i
  simp only [gaussianMemorySourceArray, Vector.getElem_map]
  decide +revert

#print axioms table_source_arena_trace
#print axioms table_source_arena_endpoint
#print axioms checkG305
#print axioms checkG306
#print axioms saturated_same_run
#print axioms actual_seventeen_entries
#print axioms gaussian_memory_source_short_trace

run_cmd do
  for target in #[``table_source_arena_trace, ``table_source_arena_endpoint,
      ``checkG305, ``checkG306, ``actual_plan, ``actual_source, ``actual_generation,
      ``actual_extract_seal, ``actual_table_window, ``actual_seventeen_entries,
      ``zero_record_trace, ``saturated_eval, ``saturated_circle, ``saturated_same_run,
      ``gaussian_memory_source_short_trace, ``tableSourceArenaRun] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

end Qatlib.Tests.QSPNoReclaimTableSourceArenaRegression
