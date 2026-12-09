import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBoundaryPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPBoundaryScanRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G306: independent literal expected type.
example : ∀ (m j : ℕ) (source : Vector GaussianDyadicScalar m),
  let r := gaussianBoundaryRead source j
  r.value = (if h : j < m then source[j] else (0, 0)) ∧
  r.charge ≤ 8 * (j.size + m.size + 8) + 2 :=
  gaussian_boundary_read_certificate
#print axioms gaussian_boundary_read_certificate

-- G307: independent literal expected type.
example : ∀ (d n : ℕ) (source : Vector GaussianDyadicScalar (d + 1)),
  let r := gaussianBoundaryPad d n source
  r.values = Vector.ofFn (fun j : Fin n => if h : j.val < d + 1 then source[j.val] else (0, 0)) ∧
  r.charge ≤ 128 * (n + 1) * ((d + 1).size + n.size + 8) :=
  gaussian_boundary_pad_certificate
#print axioms gaussian_boundary_pad_certificate

-- G308: independent literal expected type.
example : ∀ (d : ℕ) (a : GaussianDyadicArray d),
  let r := gaussianBoundarySeal a
  r.value = a ∧ r.charge ≤ 64 * (a.precision.size + (d + 1).size + 8) :=
  gaussian_boundary_seal_certificate
#print axioms gaussian_boundary_seal_certificate

-- G309: independent literal expected type.
example : ∀ (d : ℕ) (p : GaussianParameterValues)
  (source : Vector GaussianDyadicScalar (d + 1)),
  (generalFloorPreparedBoundaryRun d p source).previous = generalFloorPreparedTableScanRun d p source :=
  gaussian_prepared_boundary_previous
#print axioms gaussian_prepared_boundary_previous

-- G310: independent literal expected type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  (generalFloorParameterBoundaryRun d t input).boundaryCharge ≤ (2 : ℕ) ^ 16 * 2 ^ k * (k + s + v + 16) :=
  gaussian_parameter_boundary_charge
#print axioms gaussian_parameter_boundary_charge

-- G311: independent literal expected type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterBoundaryRun d t input
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterTableScanRun d t input ∧
  r.previous.previous = generalFloorParameterControlledSplitRun d t input ∧
  r.previous.previous.previous = generalFloorParameterAssemblyFiniteRun d t input ∧
  r.previous.previous.previous.previous = generalFloorParameterReductionFiniteRun d t input ∧
  r.previous.previous.previous.previous.previous = generalFloorParameterPiFiniteRun d t input ∧
  r.previous.previous.previous.previous.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.previous.previous.previous.piCharge + r.previous.previous.previous.previous.reductionCharge + r.previous.previous.previous.assemblyCharge + r.previous.previous.setupCharge + r.previous.tableCharge + r.boundaryCharge ≤
      (2 : ℕ) ^ 115 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_parameter_boundary_certificate
#print axioms gaussian_parameter_boundary_certificate

-- The exact boundary between the legal branch and zero filling.
example : (gaussianBoundaryRead (#v[(3, -5), (7, 9)] : Vector GaussianDyadicScalar 2) 1).value = (7, 9) := by decide
example : (gaussianBoundaryRead (#v[(3, -5), (7, 9)] : Vector GaussianDyadicScalar 2) 2).value = (0, 0) := by decide
example : (gaussianBoundaryPad 1 0 (#v[(3, -5), (7, 9)])).values = #v[] := Vector.eq_empty
example : (gaussianBoundaryPad 1 1 (#v[(3, -5), (7, 9)])).values = #v[(3, -5)] := by
  rw [gaussian_boundary_pad_values]
  apply Vector.ext
  intro i hi
  interval_cases i
  simp [Vector.getElem_ofFn]
example : (gaussianBoundaryPad 1 3 (#v[(3, -5), (7, 9)])).values = #v[(3, -5), (7, 9), (0, 0)] := by
  rw [gaussian_boundary_pad_values]
  apply Vector.ext
  intro i hi
  interval_cases i <;> simp [Vector.getElem_ofFn]

-- The paid header preserves the actual extracted coefficient vector.
example (d : ℕ) (a : GaussianDyadicArray d) :
    (gaussianBoundarySeal a).value.coefficients = a.coefficients := rfl
example (d : ℕ) (a : GaussianDyadicArray d) :
    (gaussianBoundarySeal a).value.precision = a.precision := rfl

-- The first FFT consumes the new padding, not a reference reconstruction.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := generalFloorPreparedBoundaryRun d p source
    let stages := r.previous.previous.previous.previous.previous.previous.previous.previous.stages
    stages.first = gaussianFFTControlPositive (2 ^ p.first) p.k
      (gaussianScanFFTStorage p.first p.k).previous.previous
      (gaussianBoundaryPad d (2 ^ p.k) source).values := rfl
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedBoundaryRun d p source).boundaryCharge =
      (gaussianBoundaryPad d (2 ^ p.k) source).charge := rfl
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorParameterBoundaryRun 0 t input).previous = generalFloorParameterTableScanRun 0 t input :=
  gaussian_parameter_boundary_previous 0 t input
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterBoundaryRun d t input).previous.previous.previous.previous.previous.previous.parameterCharge =
      (gaussianParameterScan d t).charge := rfl

end Qatlib.Tests.QSPBoundaryScanRegression
