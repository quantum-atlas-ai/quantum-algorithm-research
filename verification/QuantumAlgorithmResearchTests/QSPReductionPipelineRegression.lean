import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! R39: one paid pi, reduction and angle feed the actual phase exp and FFT.
All older contracts remain. Split assembly, tables and storage stay separate. -/
set_option autoImplicit false
namespace Qatlib.Tests.QSPReductionPipelineRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G275: complete pre-proof frozen type.
example : ∀ (a b : ℕ) (y : ℤ),
  let r := gaussianExtendedReducedAngle a y b
  r.pi = (gaussianScanPi (b + y.natAbs.size + 2)).value ∧
  r.reduction = gaussianPhaseReduction a y r.pi.value ∧
  r.value = gaussianReducedAngle a y b ∧
  r.piCharge = (gaussianScanPi (b + y.natAbs.size + 2)).charge ∧
  r.piCharge + r.reductionCharge = (gaussianScanReducedAngle a y b).charge :=
  gaussian_extended_reduced_angle_records
#print axioms gaussian_extended_reduced_angle_records

-- G276: complete pre-proof frozen type.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianReductionSplitCore a x B b
  r.previous = gaussianPiSplitCore a x B b ∧
  r.reductionCharge ≤ (2 : ℕ) ^ 40 * (a + gaussianSplitPrecision B b + x.2.natAbs.size + 80) ^ 5 :=
  gaussian_reduction_split_certificate
#print axioms gaussian_reduction_split_certificate

-- G277: complete pre-proof frozen type.
example : ∀ (d : ℕ) (p : GaussianParameterValues)
  (source : Vector GaussianDyadicScalar (d + 1)),
  (generalFloorPreparedReductionRun d p source).previous = generalFloorPreparedPiRun d p source :=
  gaussian_prepared_reduction_previous
#print axioms gaussian_prepared_reduction_previous

-- G278: complete pre-proof frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  (generalFloorParameterReductionFiniteRun d t input).reductionCharge ≤ (2 : ℕ) ^ 80 * 2 ^ k * (k + s + v + 16) ^ 5 :=
  gaussian_parameter_reduction_charge
#print axioms gaussian_parameter_reduction_charge

-- G279: complete pre-proof frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterReductionFiniteRun d t input
  let old := r.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterPiFiniteRun d t input ∧
  r.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.previous.piCharge + r.reductionCharge ≤
      (2 : ℕ) ^ 111 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_parameter_reduction_finite_certificate
#print axioms gaussian_parameter_reduction_finite_certificate


-- Fourth FFT consumes the newly paid reduction/angle path, definitionally.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := generalFloorPreparedReductionRun d p source
    let stages := r.previous.previous.previous.previous.stages
    stages.fourth = gaussianFFTControl (2 ^ p.last) p.k (gaussianPiFFTStorage p.last p.k).previous
      (gaussianReductionSplitArray p.half (p.s + 2) p.last stages.third.binary.run.values).previous.previous.previous.values := rfl
example (a B b : ℕ) (x : GaussianDyadicScalar) :
    let paid := gaussianExtendedReducedAngle a x.2 (gaussianSplitPrecision B b)
    (gaussianReductionSplitCore a x B b).previous.previous.previous.value.reduction = paid.reduction ∧
    (gaussianReductionSplitCore a x B b).previous.piCharge = paid.piCharge ∧
    (gaussianReductionSplitCore a x B b).reductionCharge = paid.reductionCharge := ⟨rfl, rfl, rfl⟩
example (a B b : ℕ) : (gaussianReductionSplitArray a B b (#v[] : Vector GaussianDyadicScalar 0)).reductionCharge = 0 := by simp [gaussianReductionSplitArray]
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterReductionFiniteRun d t input).previous.previous.parameterCharge = (gaussianParameterScan d t).charge := rfl
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorParameterReductionFiniteRun 0 t input).previous = generalFloorParameterPiFiniteRun 0 t input :=
  gaussian_parameter_reduction_previous 0 t input

end Qatlib.Tests.QSPReductionPipelineRegression
