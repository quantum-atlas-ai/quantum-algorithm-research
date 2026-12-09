import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSourceArena
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPNoReclaimSourceArenaRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open Matrix
open scoped Matrix.Norms.L2Operator

-- Independent literal canonical types, with all original input hypotheses.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    (generalFloorSourceArenaRun d t input).output =
      gaussianPlannedScanOutput (generalFloorPlannedScanFiniteRun d t input) :=
  gaussian_source_arena_output_eq

example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    let L := gaussianArrayPayload input
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let T := k + s + v + 16
    let r := generalFloorSourceArenaRun d t input
    r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
      r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + T ^ 2) := gaussian_source_arena_peak_bound

example : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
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
      r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + T ^ 2) := gaussian_source_arena_finite_certificate

#print axioms gaussian_source_arena_output_eq
#print axioms gaussian_source_arena_peak_bound
#print axioms gaussian_source_arena_finite_certificate

run_cmd do
  for target in #[``gaussian_source_arena_output_eq, ``gaussian_source_arena_peak_bound,
      ``gaussian_source_arena_finite_certificate] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

-- The same real conversion supplies BOTH the numerical values and arena trace.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    let plan := (gaussianScanPublicPlan d t).value
    let source := gaussianMemorySourceArray d plan.precisions.first input
    let stage := generalFloorPlannedScanRun d plan.k plan.s plan.precisions
      plan.outputExponent source.erasure.values
    let out := gaussianBinaryExtract d plan.k plan.outputExponent
      stage.previous.previous.previous.fourth.binary.run.values
    let initial := gaussianSourceArrayInputBits d plan.precisions.first input
    generalFloorSourceArenaRun d t input =
      (⟨out.output, initial, gaussianDivisionAllocated source.allocations,
        gaussianDivisionArenaPeak initial source.allocations⟩ : GaussianSourceArenaRun d) := rfl

-- No validity hypothesis is needed for the total-value or arena assertions.
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorSourceArenaRun 0 t input).output =
      gaussianPlannedScanOutput (generalFloorPlannedScanFiniteRun 0 t input) :=
  gaussian_source_arena_output_eq 0 t input

example (t : ℕ) (input : GaussianDyadicArray 0) :
    let r := generalFloorSourceArenaRun 0 t input
    r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits :=
  (gaussian_source_arena_peak_bound 0 t input).1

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

-- Non-real original input with an actual zero-margin point.
example : ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))).eval (-Complex.I)‖ = 1 := by
  rw [saturated_eval]
  norm_num

-- Every circle point, the Bool L2 operator norm, and the SAME returned output.
example (t : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput saturated))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput
      (generalFloorSourceArenaRun 1 t saturated).output))
    circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t :=
  (gaussian_source_arena_finite_certificate 1 t saturated (by decide) saturated_circle).2.2.1 z hz

example (t : ℕ) :
    let L := gaussianArrayPayload saturated
    let s := t + 5
    let k := gaussianSqrtGrid 1 s
    let v := s + (1 + 1).size + 2
    let T := k + s + v + 16
    let r := generalFloorSourceArenaRun 1 t saturated
    r.output = gaussianArrayFiniteOutput 1 t saturated ∧
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.output))).natDegree ≤ 1 ∧
    gaussianArrayPayload r.output ≤ r.output.precision.size + (1 + 1) * (2 * r.output.precision + 6) ∧
    r.sourcePeakBits = r.sourceInitialBits + r.sourceAllocatedBits ∧
      r.sourcePeakBits ≤ 2 ^ 54 * (L ^ 2 + T ^ 2) := by
  have h := gaussian_source_arena_finite_certificate 1 t saturated (by decide) saturated_circle
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end Qatlib.Tests.QSPNoReclaimSourceArenaRegression
