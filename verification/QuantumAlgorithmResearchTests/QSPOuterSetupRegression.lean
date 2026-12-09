import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOuterSetupPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPOuterSetupRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- Independent complete literal G302.
example : ∀ (p : GaussianParameterValues),
  (gaussianOuterSetupScan p).value =
    (⟨2 ^ p.k, 2 ^ p.first, 2 ^ p.log, 2 ^ p.half, 2 ^ p.last,
      2 * p.first + p.s, p.s + 2, rfl⟩ : GaussianOuterSetupValues p.k) :=
  gaussian_outer_setup_scan_value
#print axioms gaussian_outer_setup_scan_value

-- Independent complete literal G303.
example : ∀ (p : GaussianParameterValues),
  (gaussianOuterSetupScan p).charge ≤
    4096 * (p.k + p.s + p.first + p.log + p.half + p.last + 16) :=
  gaussian_outer_setup_scan_charge
#print axioms gaussian_outer_setup_scan_charge

-- Independent complete literal G304.
example : (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
    (generalFloorPreparedOuterSetupRun d p source).previous = generalFloorPreparedTableScanRun d p source) ∧
  (∀ (d t : ℕ) (input : GaussianDyadicArray d),
    (generalFloorParameterOuterSetupRun d t input).previous = generalFloorParameterTableScanRun d t input) :=
  gaussian_outer_setup_previous_certificate
#print axioms gaussian_outer_setup_previous_certificate

-- Independent complete literal G305.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterOuterSetupRun d t input
  let prev := r.previous
  let old := prev.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterTableScanRun d t input ∧
  r.setupCharge = (gaussianOuterSetupScan (gaussianParameterScan d t).value).charge ∧
  prev.previous = generalFloorParameterControlledSplitRun d t input ∧
  prev.previous.previous = generalFloorParameterAssemblyFiniteRun d t input ∧
  prev.previous.previous.previous = generalFloorParameterReductionFiniteRun d t input ∧
  prev.previous.previous.previous.previous = generalFloorParameterPiFiniteRun d t input ∧
  prev.previous.previous.previous.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + prev.previous.previous.previous.previous.piCharge +
    prev.previous.previous.previous.reductionCharge + prev.previous.previous.assemblyCharge + prev.previous.setupCharge + prev.tableCharge +
    r.setupCharge ≤ (2 : ℕ) ^ 115 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_parameter_outer_setup_certificate
#print axioms gaussian_parameter_outer_setup_certificate

example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let w := (gaussianOuterSetupScan p).value
    let raw := Vector.ofFn (fun j : Fin w.count => if h : j.val < d + 1 then source[j.val] else (0, 0))
    let r := generalFloorPreparedOuterSetupRun d p source
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.first = gaussianFFTControlPositive w.firstDen p.k
      (gaussianScanFFTStorage p.first p.k).previous.previous (raw.cast w.count_eq) := rfl
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterOuterSetupRun d t input).setupCharge =
      (gaussianOuterSetupScan (gaussianParameterScan d t).value).charge := rfl
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorParameterOuterSetupRun 0 t input).previous = generalFloorParameterTableScanRun 0 t input :=
  gaussian_parameter_outer_setup_previous 0 t input
end Qatlib.Tests.QSPOuterSetupRegression
