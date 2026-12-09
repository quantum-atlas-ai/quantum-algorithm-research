import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicPiPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPPiPipelineRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G267: complete frozen type; no intermediate caller certificate.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianPiSplitCore a x B b
  r.previous = gaussianExtendedSplitCore a x B b ∧
  r.piCharge = (gaussianScanPi (gaussianSplitPrecision B b + x.2.natAbs.size + 2)).charge ∧
  r.piCharge ≤ (2 : ℕ) ^ 30 * (gaussianSplitPrecision B b + x.2.natAbs.size + 10) ^ 5 :=
  gaussian_pi_split_certificate
#print axioms gaussian_pi_split_certificate

-- G268: complete frozen type; no intermediate caller certificate.
example : ∀ (b k : ℕ),
  let r := gaussianPiFFTStorage b k
  r.previous = gaussianFFTDirectStorage b k ∧
  r.piCharge = (gaussianScanPi (b + 4)).charge ∧
  r.piCharge ≤ (2 : ℕ) ^ 30 * (b + 12) ^ 5 :=
  gaussian_pi_fft_storage_certificate
#print axioms gaussian_pi_fft_storage_certificate

-- G269: complete frozen type; no intermediate caller certificate.
example : ∀ (d : ℕ) (p : GaussianParameterValues)
  (source : Vector GaussianDyadicScalar (d + 1)),
  (generalFloorPreparedPiRun d p source).previous = generalFloorPreparedParameterExpRun d p source :=
  gaussian_prepared_pi_previous
#print axioms gaussian_prepared_pi_previous

-- G270: complete frozen type; no intermediate caller certificate.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  (generalFloorParameterPiFiniteRun d t input).piCharge ≤ (2 : ℕ) ^ 67 * 2 ^ k * (k + s + v + 16) ^ 5 :=
  gaussian_parameter_pi_charge
#print axioms gaussian_parameter_pi_charge

-- G271: complete frozen type; no intermediate caller certificate.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterPiFiniteRun d t input
  let old := r.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.piCharge ≤
      (2 : ℕ) ^ 110 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_parameter_pi_finite_certificate
#print axioms gaussian_parameter_pi_finite_certificate

-- Empty sample arrays do not invent a scalar pi call; empty tables still pay one.
example (a B b : ℕ) (xs : Vector GaussianDyadicScalar 0) :
    (gaussianPiSplitArray a B b xs).piCharge = 0 := by simp [gaussianPiSplitArray]
example (b : ℕ) : (gaussianPiFFTStorage b 0).piCharge = (gaussianScanPi (b + 4)).charge := rfl

-- The pi used by reduction is the very paid fraction, not the old reference.
example (a B b : ℕ) (x : GaussianDyadicScalar) :
    let pi := gaussianScanPi (gaussianSplitPrecision B b + x.2.natAbs.size + 2)
    (gaussianPiSplitCore a x B b).previous.previous.value.reduction =
      gaussianPhaseReduction a x.2 pi.value.value := rfl

-- The same shared pi supplies every actual entry of the stored table.
example (b k : ℕ) :
    let pi := gaussianScanPi (b + 4)
    (gaussianPiFFTStorage b k).previous = Vector.ofFn (fun l : Fin k =>
      (Vector.ofFn (fun j : Fin (2 ^ l.val) => gaussianDirectTwiddle pi.value.value b l.val j.val)).toArray) := rfl

-- The fourth transform consumes the array produced by the new split calls.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := generalFloorPreparedPiRun d p source
    let stages := r.previous.previous.previous.stages
    stages.fourth = gaussianFFTControl (2 ^ p.last) p.k (gaussianPiFFTStorage p.last p.k).previous
      (gaussianPiSplitArray p.half (p.s + 2) p.last stages.third.binary.run.values).previous.previous.values := rfl

-- Exact cost decomposition: all four table pi calls and the actual split array.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := generalFloorPreparedPiRun d p source
    let stages := r.previous.previous.previous.stages
    r.piCharge = (gaussianPiFFTStorage p.first p.k).piCharge + (gaussianPiFFTStorage p.log p.k).piCharge +
      (gaussianPiFFTStorage p.half p.k).piCharge + (gaussianPiFFTStorage p.last p.k).piCharge +
      (gaussianPiSplitArray p.half (p.s + 2) p.last stages.third.binary.run.values).piCharge := rfl

-- One parameter execution supplies its exact prior fee. Erasure also covers d=0.
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterPiFiniteRun d t input).previous.parameterCharge = (gaussianParameterScan d t).charge := rfl
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorParameterPiFiniteRun 0 t input).previous = generalFloorParameterExpFiniteRun 0 t input :=
  gaussian_parameter_pi_finite_previous 0 t input
#print axioms gaussian_parameter_pi_finite_previous

end Qatlib.Tests.QSPPiPipelineRegression
