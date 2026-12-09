import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterExpPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPParameterExpRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G262: complete literal frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let r := generalFloorParameterExpFiniteRun d t input
  r.previous = generalFloorExtendedExpFiniteRun d t input ∧
  gaussianParameterExpErase r = generalFloorParameterScanFiniteRun d t input ∧
  r.parameterCharge = (gaussianParameterScan d t).charge :=
  gaussian_parameter_exp_finite_records
#print axioms gaussian_parameter_exp_finite_records

-- G263: complete literal frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterExpFiniteRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorExtendedExpFiniteRun d t input ∧
  gaussianParameterExpErase r = generalFloorParameterScanFiniteRun d t input ∧
  r.parameterCharge = (gaussianParameterScan d t).charge ∧
  r.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  r.previous.previous.previous.previous.previous.sourceCharge + r.previous.previous.previous.previous.previous.fftCharge +
    r.previous.previous.previous.previous.previous.pointCharge + r.previous.previous.previous.previous.previous.outputCharge +
    r.previous.previous.previous.previous.controlCharge + r.previous.previous.previous.logCharge + r.previous.previous.splitCharge +
    r.previous.extraCharge + r.parameterCharge ≤ (2 : ℕ) ^ 109 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_parameter_exp_finite_certificate
#print axioms gaussian_parameter_exp_finite_certificate

-- One actual plan controls source precision, FFT grid and output exponent.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    generalFloorParameterExpFiniteRun d t input =
      (let plan := gaussianParameterScan d t
       let p := plan.value
       let source := gaussianBinarySourceArray d p.first input
       let r := generalFloorPreparedParameterExpRun d p source.values
       let erased := gaussianFFTControlErase r.previous.previous.stages
       let out := gaussianBinaryExtract d p.k p.exponent r.previous.previous.stages.fourth.binary.run.values
       ⟨⟨⟨⟨⟨⟨out.output, source.charge, erased.kernel.fftCharge, r.previous.previous.stages.pointCharge, out.charge⟩,
           gaussianFFTControlStageCharge r.previous.previous.stages⟩, r.previous.previous.logCharge⟩,
           r.previous.splitCharge⟩, r.extraCharge⟩, plan.charge⟩) := rfl

-- Pure projection recovers all older parameter fields, even at zero degree.
example (t : ℕ) (input : GaussianDyadicArray 0) :
    gaussianParameterExpErase (generalFloorParameterExpFiniteRun 0 t input) =
      generalFloorParameterScanFiniteRun 0 t input := gaussian_parameter_exp_finite_erase 0 t input
example (input : GaussianDyadicArray 0) :
    (generalFloorParameterExpFiniteRun 0 0 input).parameterCharge = 2305 := by
  change (gaussianParameterScan 0 0).charge = 2305
  decide

end Qatlib.Tests.QSPParameterExpRegression
