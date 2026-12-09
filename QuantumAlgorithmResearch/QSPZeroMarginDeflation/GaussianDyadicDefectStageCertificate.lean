import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDefectStagePipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Same-run full-circle guarantees for the selected FFT and defect windows. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G358: the newly executed defect map adds no N factor to scalar scratch. -/
theorem gaussian_parameter_defect_stage_bounds : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterDefectStageRun d t input
  r.defectPrimitivePeak ≤ (2 : ℕ) ^ 31 * (k + s + v + 16) ^ 2 ∧
  r.selectedWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 33 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) := by
  intro d t input hd hP
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  let B := 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * A
  let stage := generalFloorParameterDefectStageRun d t input
  have hp := gaussian_parameter_defect_primitive_peak d t input hP
  have hprev := (gaussian_setup_live_peak d t input hd hP).2
  rw [← gaussian_parameter_defect_stage_previous] at hprev
  have he := gaussian_parameter_defect_stage_upper d t input
  refine ⟨hp, ?_⟩
  change stage.previous.fftSetupWordPeak ≤ B + (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A at hprev
  change stage.defectPrimitivePeak ≤ (2 : ℕ) ^ 31 * A ^ 2 at hp
  change stage.selectedWordPeak ≤ B + (2 : ℕ) ^ 33 * A ^ 2 + 1024 * A
  calc
    _ ≤ stage.previous.fftSetupWordPeak + stage.defectPrimitivePeak := he
    _ ≤ (B + (2 : ℕ) ^ 32 * A ^ 2 + 1024 * A) + (2 : ℕ) ^ 31 * A ^ 2 := Nat.add_le_add hprev hp
    _ ≤ B + (2 : ℕ) ^ 33 * A ^ 2 + 1024 * A := by
      norm_num
      nlinarith only [Nat.zero_le (A ^ 2)]

/-- G359: the new defect output really enters the preserved all-circle consumer. -/
theorem gaussian_parameter_defect_stage_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let stage := generalFloorParameterDefectStageRun d t input
  let setup := stage.previous
  let prim := setup.previous
  let ctx := prim.previous
  let live := ctx.previous
  let r := live.previous
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  stage.previous = generalFloorParameterSetupLiveRun d t input ∧
  stage.defectPrimitivePeak ≤ (2 : ℕ) ^ 31 * (k + s + v + 16) ^ 2 ∧
  stage.selectedWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 33 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) ∧
  stage.selectedWordPeak = max setup.fftSetupWordPeak stage.defectWindowPeak ∧
  setup.previous = generalFloorParameterFFTPrimitiveRun d t input ∧
  setup.setupCharge = (gaussianOuterSetupScan (gaussianParameterScan d t).value).charge ∧
  setup.setupWords = gaussianOuterSetupWords (gaussianOuterSetupScan (gaussianParameterScan d t).value).value ∧
  setup.fftSetupWordPeak = prim.fftWordPeak + setup.setupWords ∧
  setup.fftSetupWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) ∧
  prim.previous = generalFloorParameterFFTContextRun d t input ∧
  prim.primitivePeak ≤ (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 ∧
  prim.fftWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 ∧
  prim.fftWordPeak = ctx.fftContextPeak + prim.primitivePeak ∧
  ctx.previous = generalFloorParameterFFTLifetimeRun d t input ∧
  ctx.fftContextPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) ∧
  live.previous = generalFloorParameterBoundaryRun d t input ∧
  live.fftVectorPeak ≤ 32768 * 2 ^ k * (k + s + v + 16) ∧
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
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.previous.previous.previous.piCharge + r.previous.previous.previous.previous.reductionCharge + r.previous.previous.previous.assemblyCharge + r.previous.previous.setupCharge + r.previous.tableCharge + r.boundaryCharge + setup.setupCharge ≤
      (2 : ℕ) ^ 116 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  intro d t input hd hP
  have heq := gaussian_parameter_defect_stage_previous d t input
  have hp := gaussian_parameter_defect_stage_bounds d t input hd hP
  have h := gaussian_setup_live_certificate d t input hd hP
  rw [← heq] at h
  exact ⟨heq, hp.1, hp.2, rfl, h⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
