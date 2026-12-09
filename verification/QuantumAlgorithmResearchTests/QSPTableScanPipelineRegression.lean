import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicTableScanPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPTableScanPipelineRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G297: complete frozen type.
example : ∀ (b level : ℕ),
  let pi := gaussianIntegerPi (b + 4)
  let r := gaussianScanTwiddleRow pi b level
  r.value = (Vector.ofFn (fun j : Fin (2 ^ level) => gaussianDirectTwiddle pi b level j.val)).toArray ∧
  r.charge ≤ (2 : ℕ) ^ 49 * 2 ^ level * (b + level + 88) ^ 5 :=
  gaussian_scan_twiddle_row_certificate
#print axioms gaussian_scan_twiddle_row_certificate

-- G298: complete frozen type.
example : ∀ (b k : ℕ),
  let r := gaussianScanFFTStorage b k
  r.previous = gaussianPiFFTStorage b k ∧
  r.tableCharge ≤ (2 : ℕ) ^ 52 * 2 ^ k * (b + k + 88) ^ 5 :=
  gaussian_scan_fft_storage_certificate
#print axioms gaussian_scan_fft_storage_certificate

-- G299: complete frozen type.
example : ∀ (d : ℕ) (p : GaussianParameterValues)
  (source : Vector GaussianDyadicScalar (d + 1)),
  (generalFloorPreparedTableScanRun d p source).previous = generalFloorPreparedControlledSplitRun d p source :=
  gaussian_prepared_table_scan_previous
#print axioms gaussian_prepared_table_scan_previous

-- G300: complete frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  (generalFloorParameterTableScanRun d t input).tableCharge ≤ (2 : ℕ) ^ 90 * 2 ^ k * (k + s + v + 16) ^ 5 :=
  gaussian_parameter_table_scan_charge
#print axioms gaussian_parameter_table_scan_charge

-- G301: complete frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterTableScanRun d t input
  let old := r.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterControlledSplitRun d t input ∧
  r.previous.previous = generalFloorParameterAssemblyFiniteRun d t input ∧
  r.previous.previous.previous = generalFloorParameterReductionFiniteRun d t input ∧
  r.previous.previous.previous.previous = generalFloorParameterPiFiniteRun d t input ∧
  r.previous.previous.previous.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.previous.previous.piCharge + r.previous.previous.previous.reductionCharge + r.previous.previous.assemblyCharge + r.previous.setupCharge + r.tableCharge ≤
      (2 : ℕ) ^ 114 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_parameter_table_scan_certificate
#print axioms gaussian_parameter_table_scan_certificate

example (b : ℕ) : (gaussianScanFFTStorage b 0).previous.piCharge = (gaussianScanPi (b + 4)).charge := rfl
example (b : ℕ) : (gaussianScanFFTStorage b 0).tableCharge = (gaussianScanNatAdd b 4).charge + 8 * (b.size + 8) := by
  simp only [gaussianScanFFTStorage, Fin.sum_univ_zero, Nat.size_zero, Nat.add_zero]
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := generalFloorPreparedTableScanRun d p source
    r.tableCharge = (gaussianScanFFTStorage p.first p.k).tableCharge + (gaussianScanFFTStorage p.log p.k).tableCharge +
      (gaussianScanFFTStorage p.half p.k).tableCharge + (gaussianScanFFTStorage p.last p.k).tableCharge := rfl
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := generalFloorPreparedTableScanRun d p source
    let stages := r.previous.previous.previous.previous.previous.previous.previous.stages
    stages.fourth = gaussianFFTControl (2 ^ p.last) p.k (gaussianScanFFTStorage p.last p.k).previous.previous
      (gaussianControlledSplitArray p.half (p.s + 2) p.last stages.third.binary.run.values).previous.previous.previous.previous.previous.values := rfl
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorParameterTableScanRun 0 t input).previous = generalFloorParameterControlledSplitRun 0 t input :=
  gaussian_parameter_table_scan_previous 0 t input

-- The actual charged length word controls the materialized row.
example (pi : GaussianLogFraction) (b level : ℕ) :
    let count := gaussianScanNatPow2 level
    let entries := Vector.ofFn (fun j : Fin count.value => gaussianScanDirectTwiddle pi b level j.val)
    (gaussianScanTwiddleRow pi b level).value = (entries.map (fun r => r.value)).toArray := rfl

end Qatlib.Tests.QSPTableScanPipelineRegression
