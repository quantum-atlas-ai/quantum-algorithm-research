import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSetupGeneration
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Original-input seventh-window bounds, with the unchanged full-circle certificate. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- G384: source and raw input are retained; tables do not yet exist. -/
theorem gaussian_setup_generation_window_bounds : ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterSetupGenerationRun d t input
  r.setupGenerationPeak ≤ (2 : ℕ) ^ 16 * (k + s + v + 16) ∧
  r.setupWindowPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 17 * 2 ^ k * (k + s + v + 16) := by
  intro d t input hd
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let N := 2 ^ k
  let A := k + s + v + 16
  let L := gaussianArrayPayload input
  let p := gaussianParameterReference d t
  let src := gaussianBinarySourceArray d p.first input
  let r := generalFloorPreparedFFTContextRun d p src.values
  have hfit : d + 1 ≤ N := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp only [s]; omega)).2.1
    change 2 * d < N at h
    omega
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hNA : A ≤ N * A := Nat.le_mul_of_pos_left _ (by omega)
  have hs : (d + 1).size ≤ k + 1 := by
    simpa only [N, Nat.size_pow] using Nat.size_le_size hfit
  have hheader : (d + 1).size + 1 ≤ A := by dsimp only [A]; omega
  have henv := gaussian_optimized_precision_envelope k s v
  have hb : p.first ≤ 32 * A := henv.1
  have hcount : 2 * (d + 1) * p.first ≤ 64 * N * A := by
    calc
      _ ≤ 2 * N * (32 * A) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hfit) hb
      _ = _ := by ring
  have hsrc0 := gaussian_fft_context_source_bound d p.first input
  have hsrc : gaussianVectorFootprint src.values ≤ L + 128 * N * A := by
    change gaussianVectorFootprint src.values ≤ L + 2 * (d + 1) * p.first + (d + 1).size + 1 at hsrc0
    nlinarith only [hsrc0, hcount, hheader, hNA, Nat.zero_le (N * A)]
  have hraw : input.precision.size + gaussianVectorFootprint input.coefficients ≤ L + N * A := by
    have heq : input.precision.size + gaussianVectorFootprint input.coefficients = L + (d + 1).size + 1 := by
      dsimp only [gaussianVectorFootprint, L, gaussianArrayPayload]
      omega
    rw [heq]
    omega
  have hg0 := (gaussian_parameter_outer_setup_lifetime_certificate d t).2.2.2.1
  rw [gaussian_parameter_scan_value] at hg0
  have hg : (gaussianOuterSetupLifetime p).peak ≤ (2 : ℕ) ^ 16 * A := hg0
  have hgN : (gaussianOuterSetupLifetime p).peak ≤ 65536 * N * A := by
    norm_num at hg
    nlinarith only [hg, hNA]
  have hf := gaussian_setup_generation_fields d t input
  dsimp only
  constructor
  · rw [hf.1, gaussian_parameter_scan_value]
    exact hg
  · rw [hf.2.1, hf.1, gaussian_parameter_scan_value]
    change input.precision.size + gaussianVectorFootprint input.coefficients +
      (gaussianVectorFootprint src.values + (gaussianOuterSetupLifetime p).peak) ≤
        2 * L + (2 : ℕ) ^ 17 * N * A
    norm_num
    nlinarith only [hraw, hsrc, hgN, Nat.zero_le (N * A)]

private theorem setup_generation_window_absorbed (L N A : ℕ) :
    2 * L + (2 : ℕ) ^ 17 * N * A ≤
      2 * L + (2 : ℕ) ^ 20 * N * A + (2 : ℕ) ^ 33 * A ^ 2 + 1024 * A + (2 : ℕ) ^ 80 * A ^ 4 := by
  norm_num
  nlinarith only [Nat.zero_le (N * A), Nat.zero_le (A ^ 2), Nat.zero_le (A ^ 4)]

/-- G386: one output, all old fees, and the extra generation window. -/
theorem gaussian_setup_generation_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let gen := generalFloorParameterSetupGenerationRun d t input
  let run := gen.previous
  let stage := run.previous
  let setup := stage.previous
  let prim := setup.previous
  let ctx := prim.previous
  let live := ctx.previous
  let r := live.previous
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
  gen.previous = generalFloorParameterLogStageRun d t input ∧
  gen.setupGenerationPeak ≤ (2 : ℕ) ^ 16 * (k + s + v + 16) ∧
  gen.setupWindowPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 17 * 2 ^ k * (k + s + v + 16) ∧
  gen.selectedWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 33 * (k + s + v + 16) ^ 2 + 1024 * (k + s + v + 16) + (2 : ℕ) ^ 80 * (k + s + v + 16) ^ 4 ∧
  gen.selectedWordPeak = max run.selectedWordPeak gen.setupWindowPeak ∧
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
  have heq := gaussian_parameter_setup_generation_previous d t input
  have h := gaussian_parameter_log_stage_certificate d t input hd hP
  rw [← heq] at h
  have hb := gaussian_setup_generation_window_bounds d t input hd
  have hf := gaussian_setup_generation_fields d t input
  dsimp only
  refine ⟨heq, hb.1, hb.2, ?_, hf.2.2, h⟩
  rw [hf.2.2]
  exact max_le h.2.2.1 (hb.2.trans (setup_generation_window_absorbed _ _ _))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
