import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExtendedExpPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
set_option autoImplicit false
namespace Qatlib.Tests.QSPExtendedExpRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G257: complete literal frozen type, including all fields and premises.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianExtendedIntegerExp a x B b
  r.previous = gaussianLoopScanIntegerExp a x B b ∧
  r.previous.charge + r.extraCharge = (gaussianScanIntegerExp a x B b).charge :=
  gaussian_extended_integer_exp_certificate
#print axioms gaussian_extended_integer_exp_certificate

-- G258: complete literal frozen type, including all fields and premises.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianExtendedSplitCore a x B b
  r.previous = gaussianLoopScanSplitCore a x B b ∧
  (∀ W : ℕ, GaussianSplitAllWorkBounded a x B b W →
    r.previous.charge + r.extraCharge ≤ 4194304 * gaussianSplitExpLoopSteps B b * (W + 16) ^ 2) :=
  gaussian_extended_split_certificate
#print axioms gaussian_extended_split_certificate

-- G259: complete literal frozen type, including all fields and premises.
example : ∀ (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)),
  (generalFloorPreparedExtendedExpRun d k s v source).previous =
    generalFloorPreparedSplitControlRun d k s v source :=
  gaussian_prepared_extended_exp_previous
#print axioms gaussian_prepared_extended_exp_previous

-- G260: complete literal frozen type, including all fields and premises.
example : ∀ (d k s v : ℕ) (input : GaussianDyadicArray d),
  d + 1 ≤ 2 ^ k →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let source := gaussianBinarySourceArray d (gaussianOptimizedPrecisions k s v).first input
  (generalFloorPreparedExtendedExpRun d k s v source.values).extraCharge ≤
    (2 : ℕ) ^ 107 * 2 ^ k * (k + s + v + 16) ^ 7 :=
  gaussian_extended_exp_stage_charge
#print axioms gaussian_extended_exp_stage_charge

-- G261: complete literal frozen type, including all fields and premises.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorExtendedExpFiniteRun d t input
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput r.previous.previous.previous.previous.output))
  r.previous = generalFloorSplitControlFiniteRun d t input ∧
  r.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  r.previous.previous.previous.previous.sourceCharge + r.previous.previous.previous.previous.fftCharge +
    r.previous.previous.previous.previous.pointCharge + r.previous.previous.previous.previous.outputCharge +
    r.previous.previous.previous.controlCharge + r.previous.previous.logCharge + r.previous.splitCharge +
    r.extraCharge ≤ (2 : ℕ) ^ 108 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_extended_exp_finite_certificate
#print axioms gaussian_extended_exp_finite_certificate

-- The paid finish supplies the returned data, while fees are partitioned once.
example (a B b : ℕ) (x : GaussianDyadicScalar) :
    let setup := gaussianScanExpSetup a B b
    let r := gaussianScanExpLoop x setup.value.denominator setup.value.terms
    let q := gaussianScanSquareLoop ⟨r.value.numerator, r.value.denominator⟩ setup.value.squarings
    let finish := gaussianScanExpFinish b setup.value.terms setup.value.squarings r.value q.value
    let out := gaussianExtendedIntegerExp a x B b
    out.previous.value = finish.value ∧ out.previous.charge = r.charge + q.charge ∧
      out.extraCharge = setup.charge + finish.charge := ⟨rfl, rfl, rfl⟩

-- Fourth FFT reads this expanded array, not an old producer's output.
example (d k s v : ℕ) (source : Vector GaussianDyadicScalar (d + 1)) :
    let P := gaussianOptimizedPrecisions k s v
    let r := generalFloorPreparedExtendedExpRun d k s v source
    let samples := gaussianExtendedSplitArray P.half (s + 2) P.last r.previous.previous.stages.third.binary.run.values
    r.previous.previous.stages.fourth = gaussianFFTControl (2 ^ P.last) k
      (gaussianFFTDirectStorage P.last k) samples.previous.values ∧
      r.extraCharge = samples.extraCharge ∧ r.previous.splitCharge = samples.previous.charge :=
  ⟨rfl, rfl, rfl⟩

-- Empty arrays still pay the old header, but perform no scalar exp calls.
example (a B b : ℕ) (xs : Vector GaussianDyadicScalar 0) :
    (gaussianExtendedSplitArray a B b xs).extraCharge = 0 := by simp [gaussianExtendedSplitArray]
example (a B b : ℕ) (xs : Vector GaussianDyadicScalar 0) :
    (gaussianExtendedSplitArray a B b xs).previous.charge = a.size + B.size + b.size + 8 := by
  rw [gaussian_extended_split_array_previous]
  simp [gaussianLoopScanSplitArray]

end Qatlib.Tests.QSPExtendedExpRegression
