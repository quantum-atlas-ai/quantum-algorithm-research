import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicDegreeSourceArena
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Independent contracts and same-input consumers for the current degree-grid
SOURCE arena. Retained scan receipts are the legacy seventeen counters, not
memory scanCharge or all-machine time. Only SOURCE has an arena peak here.
The separate table-generation lifetime wrapper is not certified by these tests. -/
set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimDegreeSourceArenaRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open Matrix
open scoped Matrix.Norms.L2Operator

-- Complete literal G301; no contract abbreviation or extra premise.
theorem checkG301 : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  (degreeSourceArenaRun d t input).previous = degreeRetainedScanRun d t input :=
  degree_source_arena_previous_eq

-- Complete literal G302; no contract abbreviation or extra premise.
theorem checkG302 : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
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
  r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) :=
  degree_source_arena_trace

-- Complete literal G303; no contract abbreviation or extra premise.
theorem checkG303 : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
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
  r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) :=
  degree_source_arena_endpoint

-- Inspect the actual children: one root paid plan, one memory SOURCE, and
-- the current root prepared exp-stage consuming that SOURCE's returned values.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (degreeSourceArenaRun d t input).previous.previous.1.1 =
      gramCauchyDegreePlan d t := rfl

example (d t : ℕ) (input : GaussianDyadicArray d) :
    (degreeSourceArenaRun d t input).previous.previous.1.2.1 =
      (gaussianMemorySourceArray d (gramCauchyDegreePlan d t).value.first input).erasure := rfl

example (d t : ℕ) (input : GaussianDyadicArray d) :
    (degreeSourceArenaRun d t input).previous.previous.1.2.2 =
      generalFloorPreparedExpStageRun d (gramCauchyDegreePlan d t).value
        (gaussianMemorySourceArray d (gramCauchyDegreePlan d t).value.first input).erasure.values := rfl

-- A small plan is evaluated, never its exponentially larger FFT execution.
example : (gramCauchyDegreePlan 17 15).value.k = 39 := by decide
example : (gramCauchyDegreePlan 0 0).value.k = 26 := by decide

-- Complete record and SOURCE peak are total even at degree zero, without an
-- analytic promise. Degree zero still represents one pair of coefficients.
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (degreeSourceArenaRun 0 t input).previous = degreeRetainedScanRun 0 t input :=
  checkG301 0 t input

example (t : ℕ) (input : GaussianDyadicArray 0) :
    let plan := gramCauchyDegreePlan 0 t
    let source := gaussianMemorySourceArray 0 plan.value.first input
    let initial := gaussianSourceArrayInputBits 0 plan.value.first input
    let L := gaussianArrayPayload input
    let s := t + 5
    let k := gramCauchyDegreeGrid 0 s
    let v := s + (0 + 1).size + 2
    let A := k + s + v + 16
    let r := degreeSourceArenaRun 0 t input
    r.sourceInitialBits = initial ∧
    r.sourceAllocatedBits = gaussianDivisionAllocated source.allocations ∧
    r.sourcePeakBits = gaussianDivisionArenaPeak initial source.allocations ∧
    r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
    r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) := checkG302 0 t input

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

-- Non-real polynomial, and an actual zero-margin circle point.
example : (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval 1 =
    (1 + Complex.I) / 2 := by rw [saturated_eval, mul_one]
example : ((generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval 1).im =
    (1 : ℝ) / 2 := by rw [saturated_eval]; norm_num
example : ‖(-Complex.I : ℂ)‖ = 1 := by simp
example : ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval
    (-Complex.I)‖ = 1 := by rw [saturated_eval]; norm_num

-- One joint consumer: original P, actual sealed q, BOTH retained receipts,
-- every circle point's residual and Bool L2 Gram, widths, and the SAME SOURCE.
private theorem saturated_same_run (t : ℕ) :
    let s := t + 5
    let k := gramCauchyDegreeGrid 1 s
    let v := s + (1 + 1).size + 2
    let A := k + s + v + 16
    let L := gaussianArrayPayload saturated
    let r := degreeSourceArenaRun 1 t saturated
    let w := r.previous
    let a := w.previous.2.2.value
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    a = (degreeRetainedScanRun 1 t saturated).previous.2.2.value ∧
    w.retainedCharge ≤ (2 : ℕ) ^ 112 * (L ^ 2 + 2 ^ k * A ^ 7) ∧
    w.retainedCharge ≤ (2 : ℕ) ^ 132 * (L ^ 2 + (1 + 1) *
      (3 * (1 + 1).size + s + 4) * 2 ^ ((s + 1) / 2) * A ^ 7) ∧
    q.natDegree ≤ 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    (∀ i : Fin (1 + 1), a.coefficients[i.val].1.natAbs.size ≤ a.precision + 2 ∧
      a.coefficients[i.val].2.natAbs.size ≤ a.precision + 2) ∧
    r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
    r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + A ^ 2) :=
  checkG303 1 t saturated (by decide) saturated_circle

-- Explicitly fix the Gram matrix index and norm, using the above same run.
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    let r := degreeSourceArenaRun 1 t saturated
    let a := r.previous.previous.2.2.value
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
    circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖((circleCompletion p q z)ᴴ * circleCompletion p q z - 1 : Matrix Bool Bool ℂ)‖ ≤
      1 / (2 : ℝ) ^ t :=
  (saturated_same_run t).2.2.2.2.1 z hz

-- SOURCE-only huge-exponent diagnostic: seven tiny cells, no full FFT or
-- materialized 2^(2^256). Reuse the exact source lemma with explicit premises.
example : (gaussianMemorySourceScalar (2 ^ 256) 0 (-7)).allocations =
    [.natural 7, .natural 3, .natural (2 ^ 256), .control 32,
      .integer (-1), .integer (-1), .control 4] := by
  have hpow : (2 : ℕ)^256 =
      115792089237316195423570985008687907853269984665640564039457584007913129639936 := by decide
  have h := gaussian_memory_source_short_trace (2 ^ 256) 0 (-7) (by decide) (by decide)
  rw [hpow] at h ⊢
  simpa [show Nat.size 7 = 3 by decide] using h

#print axioms degree_source_arena_previous_eq
#print axioms degree_source_arena_trace
#print axioms degree_source_arena_endpoint
#print axioms checkG301
#print axioms checkG302
#print axioms checkG303
#print axioms saturated_same_run
#print axioms gaussian_memory_source_short_trace

run_cmd do
  for target in #[``degree_source_arena_previous_eq, ``degree_source_arena_trace,
      ``degree_source_arena_endpoint, ``checkG301, ``checkG302, ``checkG303,
      ``saturated_eval, ``saturated_circle, ``saturated_same_run,
      ``gaussian_memory_source_short_trace, ``degreeSourceArenaRun] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

end Qatlib.Tests.QSPNoReclaimDegreeSourceArenaRegression
