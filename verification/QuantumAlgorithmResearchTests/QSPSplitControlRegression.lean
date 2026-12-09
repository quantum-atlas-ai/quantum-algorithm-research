import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitControlPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

set_option autoImplicit false
namespace Qatlib.Tests.QSPSplitControlRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G287: complete frozen type.
example : ∀ (B b : ℕ),
  (gaussianScanSplitSetup B b).value = (gaussianSplitPrecision B b, gaussianSplitPrecision B b + 3) ∧
  (gaussianScanSplitSetup B b).charge ≤ 256 * (B + b + 16) :=
  gaussian_scan_split_setup_certificate
#print axioms gaussian_scan_split_setup_certificate

-- G288: complete frozen type.
example : ∀ (value : GaussianDyadicScalar) (re ph : GaussianCountedExpResult)
  (pi : GaussianCountedPi) (red : GaussianPhaseReduction),
  let r := gaussianScanSplitRecord value re ph pi red
  r.value = ⟨value, gaussianAddArithmetic (gaussianAddArithmetic re.arithmetic
    (gaussianAddArithmetic ph.arithmetic pi.arithmetic)) ⟨8, 2, 6⟩,
    re.terms, ph.terms, pi.arithmetic.additions - 1, red, 1⟩ ∧
  r.charge ≤ 2048 * (gaussianArithmeticMass re.arithmetic + gaussianArithmeticMass ph.arithmetic +
    gaussianArithmeticMass pi.arithmetic + re.terms + ph.terms + value.1.natAbs.size + value.2.natAbs.size +
    red.quotient.natAbs.size + red.remainder.natAbs.size + red.denominator.size + 16) :=
  gaussian_scan_split_record_certificate
#print axioms gaussian_scan_split_record_certificate

-- G289: complete frozen type.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianControlledSplitCore a x B b
  r.previous = gaussianAssemblySplitCore a x B b ∧
  (∀ W : ℕ, GaussianSplitAllWorkBounded a x B b W →
    r.setupCharge ≤ 262144 * (W + gaussianSplitExpLoopSteps B b + gaussianSplitPrecision B b + x.2.natAbs.size + 64)) :=
  gaussian_controlled_split_certificate
#print axioms gaussian_controlled_split_certificate

-- G290: complete frozen type.
example : ∀ (d : ℕ) (p : GaussianParameterValues)
  (source : Vector GaussianDyadicScalar (d + 1)),
  (generalFloorPreparedControlledSplitRun d p source).previous = generalFloorPreparedAssemblyRun d p source :=
  gaussian_prepared_controlled_split_previous
#print axioms gaussian_prepared_controlled_split_previous

-- G291: complete frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  (generalFloorParameterControlledSplitRun d t input).setupCharge ≤ (2 : ℕ) ^ 56 * 2 ^ k * (k + s + v + 16) ^ 3 :=
  gaussian_parameter_controlled_split_charge
#print axioms gaussian_parameter_controlled_split_charge

-- G292: complete frozen type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterControlledSplitRun d t input
  let old := r.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterAssemblyFiniteRun d t input ∧
  r.previous.previous = generalFloorParameterReductionFiniteRun d t input ∧
  r.previous.previous.previous = generalFloorParameterPiFiniteRun d t input ∧
  r.previous.previous.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.previous.piCharge + r.previous.previous.reductionCharge + r.previous.assemblyCharge + r.setupCharge ≤
      (2 : ℕ) ^ 113 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_parameter_controlled_split_certificate
#print axioms gaussian_parameter_controlled_split_certificate

example : (gaussianScanSplitSetup 0 0).value = (4, 7) := rfl
example : (gaussianControlledSplitArray 0 0 0 (#v[] : Vector GaussianDyadicScalar 0)).setupCharge = 0 := rfl
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorParameterControlledSplitRun 0 t input).previous = generalFloorParameterAssemblyFiniteRun 0 t input :=
  gaussian_parameter_controlled_split_previous 0 t input

-- The retained numerical result is copied by the paid production-record call.
example (a B b : ℕ) (x : GaussianDyadicScalar) :
    let setup := gaussianScanSplitSetup B b
    let re := gaussianExtendedIntegerExp a (x.1, 0) B setup.value.1
    let angle := gaussianExtendedReducedAngle a x.2 setup.value.1
    let ph := gaussianExtendedIntegerExp setup.value.2 (0, angle.value) 8 setup.value.2
    let finish := gaussianScanSplitAssembly setup.value.1 b re.previous.value.value ph.previous.value.value
    (gaussianControlledSplitCore a x B b).previous.previous.previous.previous.previous.value =
      (gaussianScanSplitRecord finish.value re.previous.value ph.previous.value angle.pi angle.reduction).value := rfl

end Qatlib.Tests.QSPSplitControlRegression
