import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScanPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Independent literal full-type consumers for frozen G242-G244, the actual
shared-plan path, zero inputs, finite scalar outputs and nonzero scan charges. -/
set_option autoImplicit false
namespace Tests.QSPParameterScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped Matrix.Norms.L2Operator

example : ∀ (d t : ℕ),
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianOptimizedPrecisions k s v
    (gaussianParameterScan d t).value =
      ⟨s, k, v, P.first, P.log, P.half, P.last, P.last + k⟩ :=
  gaussian_parameter_scan_value

example (d t : ℕ) : (gaussianParameterScanTrace d t).steps.length = 43 :=
  gaussian_parameter_trace_length d t

example (x : ℕ) : (gaussianScanNatHalf x).value = x / 2 :=
  gaussian_scan_nat_half_value x

example : (gaussianParameterScan 0 0).value =
    ⟨5, 27, 8, 300, 226, 254, 83, 110⟩ := by decide
example : (gaussianParameterScan 1 0).value =
    ⟨5, 29, 9, 317, 239, 269, 88, 117⟩ := by decide
example : (gaussianParameterScan 2 1).value =
    ⟨6, 30, 10, 333, 252, 283, 93, 123⟩ := by decide
example : (gaussianParameterScan 3 10).value =
    ⟨15, 37, 20, 450, 345, 383, 136, 173⟩ := by decide
example : (gaussianParameterScan 0 0).charge = 2305 := by decide

-- G243, with the exact count and every declared selector/copy/control fee.
example : ∀ (d t : ℕ),
    let m := (d + 1).size
    let S := t + m + 16
    (gaussianParameterScanTrace d t).steps.length = 43 ∧
      (gaussianParameterScan d t).charge ≤ 4096 + 8 * m + 512 * S.size :=
  gaussian_parameter_scan_certificate

-- G244's complete independent expected type, not an alias of the canonical Prop.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
    0 < d →
    (∀ z : ℂ, ‖z‖ = 1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let r := generalFloorParameterScanFiniteRun d t input
    let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
    let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.previous.previous.output))
    r.previous = generalFloorLogControlFiniteRun d t input ∧
    r.parameterCharge = (gaussianParameterScan d t).charge ∧
    r.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
      ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
    r.previous.previous.previous.sourceCharge + r.previous.previous.previous.fftCharge +
      r.previous.previous.previous.pointCharge + r.previous.previous.previous.outputCharge +
      r.previous.previous.controlCharge + r.previous.logCharge + r.parameterCharge ≤
        2 ^ 96 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 5) :=
  gaussian_parameter_control_finite_certificate

-- This definitional consumer pins the value-supplying execution, not merely
-- the mathematical equality to a parallel old producer plus a new fee.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    generalFloorParameterScanFiniteRun d t input =
      (let plan := gaussianParameterScan d t
       let p := plan.value
       let source := gaussianBinarySourceArray d p.first input
       let r := generalFloorPreparedParameterLogControlRun d p source.values
       let erased := gaussianFFTControlErase r.stages
       let out := gaussianBinaryExtract d p.k p.exponent r.stages.fourth.binary.run.values
       ⟨⟨⟨⟨out.output, source.charge, erased.kernel.fftCharge, r.stages.pointCharge, out.charge⟩,
           gaussianFFTControlStageCharge r.stages⟩, r.logCharge⟩, plan.charge⟩) := by
  rfl

example (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterScanFiniteRun d t input).previous =
      generalFloorLogControlFiniteRun d t input :=
  gaussian_parameter_control_finite_previous d t input

#print axioms gaussian_scan_nat_half_value
#print axioms gaussian_parameter_scan_value
#print axioms gaussian_parameter_trace_length
#print axioms gaussian_parameter_scan_certificate
#print axioms gaussian_parameter_control_finite_certificate

end Tests.QSPParameterScanRegression
