import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAssemblyPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! R41: actual numerical split assembly in the shared-plan pipeline.
All previous records/fees remain; counters, remaining setup/tables/space are separate. -/
set_option autoImplicit false
namespace Qatlib.Tests.QSPAssemblyPipelineRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

-- G283: complete pre-proof type.
example : ∀ (a B b : ℕ) (x : GaussianDyadicScalar),
  let r := gaussianAssemblySplitCore a x B b
  r.previous = gaussianReductionSplitCore a x B b ∧
  (∀ W : ℕ, GaussianSplitAllWorkBounded a x B b W →
    r.assemblyCharge ≤ 16777216 * (W + 16) ^ 2) :=
  gaussian_assembly_split_certificate
#print axioms gaussian_assembly_split_certificate

-- G284: complete pre-proof type.
example : ∀ (d : ℕ) (p : GaussianParameterValues)
  (source : Vector GaussianDyadicScalar (d + 1)),
  (generalFloorPreparedAssemblyRun d p source).previous = generalFloorPreparedReductionRun d p source :=
  gaussian_prepared_assembly_previous
#print axioms gaussian_prepared_assembly_previous

-- G285: complete pre-proof type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  (generalFloorParameterAssemblyFiniteRun d t input).assemblyCharge ≤ (2 : ℕ) ^ 100 * 2 ^ k * (k + s + v + 16) ^ 6 :=
  gaussian_parameter_assembly_charge
#print axioms gaussian_parameter_assembly_charge

-- G286: complete pre-proof type.
example : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterAssemblyFiniteRun d t input
  let old := r.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  r.previous = generalFloorParameterReductionFiniteRun d t input ∧
  r.previous.previous = generalFloorParameterPiFiniteRun d t input ∧
  r.previous.previous.previous = generalFloorParameterExpFiniteRun d t input ∧
  gaussianParameterExpErase old = generalFloorParameterScanFiniteRun d t input ∧
  old.parameterCharge = (gaussianParameterScan d t).charge ∧
  old.previous.previous.previous.previous.previous.output = gaussianArrayFiniteOutput d t input ∧ q.natDegree ≤ d ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual p q z ≤ 1 / (2 : ℝ) ^ t ∧
    ‖(circleCompletion p q z)ᴴ * circleCompletion p q z - 1‖ ≤ 1 / (2 : ℝ) ^ t) ∧
  old.previous.previous.previous.previous.previous.sourceCharge + old.previous.previous.previous.previous.previous.fftCharge +
    old.previous.previous.previous.previous.previous.pointCharge + old.previous.previous.previous.previous.previous.outputCharge +
    old.previous.previous.previous.previous.controlCharge + old.previous.previous.previous.logCharge + old.previous.previous.splitCharge +
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.piCharge + r.previous.reductionCharge + r.assemblyCharge ≤
      (2 : ℕ) ^ 112 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) :=
  gaussian_parameter_assembly_finite_certificate
#print axioms gaussian_parameter_assembly_finite_certificate

-- Definition-level dependency: actual paid finishing supplies the fourth FFT.
example (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)) :
    let r := generalFloorPreparedAssemblyRun d p source
    let stages := r.previous.previous.previous.previous.previous.stages
    stages.fourth = gaussianFFTControl (2 ^ p.last) p.k (gaussianPiFFTStorage p.last p.k).previous
      (gaussianAssemblySplitArray p.half (p.s + 2) p.last stages.third.binary.run.values).previous.previous.previous.previous.values := rfl
example (a B b : ℕ) : (gaussianAssemblySplitArray a B b (#v[] : Vector GaussianDyadicScalar 0)).assemblyCharge = 0 := by simp [gaussianAssemblySplitArray]
example (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterAssemblyFiniteRun d t input).previous.previous.previous.parameterCharge = (gaussianParameterScan d t).charge := rfl
example (t : ℕ) (input : GaussianDyadicArray 0) :
    (generalFloorParameterAssemblyFiniteRun 0 t input).previous = generalFloorParameterReductionFiniteRun 0 t input :=
  gaussian_parameter_assembly_previous 0 t input
end Qatlib.Tests.QSPAssemblyPipelineRegression
