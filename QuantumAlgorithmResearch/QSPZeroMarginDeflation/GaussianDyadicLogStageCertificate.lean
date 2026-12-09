import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicLogStagePipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Same-run original-input six-window certificate and unchanged scan costs. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_parameter_log_stage_bounds : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterLogStageRun d t input
  r.logScalarPeak ≤ (2 : ℕ) ^ 80 * (k + s + v + 16) ^ 4 ∧
  r.selectedWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 33 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) + (2 : ℕ) ^ 80 * (k + s + v + 16) ^ 4 := by
  intro d t input hd hP
  have heq := gaussian_parameter_log_stage_previous d t input
  have hp := gaussian_parameter_log_scalar_peak d t input hd hP
  have hb := (gaussian_parameter_defect_stage_bounds d t input hd hP).2
  rw [← heq] at hb
  refine ⟨hp, ?_⟩
  exact (gaussian_parameter_log_stage_envelope d t input).2.trans (Nat.add_le_add hb hp)

theorem gaussian_parameter_log_stage_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let run := generalFloorParameterLogStageRun d t input
  let stage := run.previous
  let setup := stage.previous
  let prim := setup.previous
  let ctx := prim.previous
  let live := ctx.previous
  let r := live.previous
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  run.previous = generalFloorParameterDefectStageRun d t input ∧
  run.logScalarPeak ≤ (2 : ℕ) ^ 80 * (k + s + v + 16) ^ 4 ∧
  run.selectedWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 33 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) + (2 : ℕ) ^ 80 * (k + s + v + 16) ^ 4 ∧
  run.selectedWordPeak = max stage.selectedWordPeak run.logWindowPeak ∧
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
  have heq := gaussian_parameter_log_stage_previous d t input
  have hb := gaussian_parameter_log_stage_bounds d t input hd hP
  have h := gaussian_parameter_defect_stage_certificate d t input hd hP
  rw [← heq] at h
  exact ⟨heq, hb.1, hb.2, rfl, h⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
