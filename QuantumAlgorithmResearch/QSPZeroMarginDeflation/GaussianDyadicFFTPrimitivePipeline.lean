import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTPrimitivePipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTPrimitive
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTContextPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Same-run original-input certificate for vector context and active radix scratch. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_prepared_fft_primitive_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedFFTPrimitiveRun d p source).previous = generalFloorPreparedFFTContextRun d p source := by
  dsimp only [generalFloorPreparedFFTPrimitiveRun, generalFloorPreparedFFTContextRun]
  simp only [gaussian_fft_primitive_previous, gaussian_fft_primitive_positive_previous]

theorem gaussian_parameter_fft_primitive_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterFFTPrimitiveRun d t input).previous = generalFloorParameterFFTContextRun d t input := by
  dsimp only [generalFloorParameterFFTPrimitiveRun, generalFloorParameterFFTContextRun]
  rw [gaussian_prepared_fft_primitive_previous]

theorem gaussian_parameter_fft_primitive_total (d t : ℕ) (input : GaussianDyadicArray d) :
    let r := generalFloorParameterFFTPrimitiveRun d t input
    r.fftWordPeak = r.previous.fftContextPeak + r.primitivePeak := rfl

/-- G341: entire prior records belong to this one replaced execution. -/
theorem gaussian_fft_primitive_pipeline_records : (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
    (generalFloorPreparedFFTPrimitiveRun d p source).previous = generalFloorPreparedFFTContextRun d p source) ∧
  (∀ (d t : ℕ) (input : GaussianDyadicArray d),
    (generalFloorParameterFFTPrimitiveRun d t input).previous = generalFloorParameterFFTContextRun d t input) :=
  ⟨gaussian_prepared_fft_primitive_previous, gaussian_parameter_fft_primitive_previous⟩

private theorem primitive_pipeline_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous = gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous, gaussian_pi_fft_storage_previous]

private theorem primitive_pipeline_counted_table (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem primitive_pipeline_samples (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianControlledSplitArray a B b xs).previous.previous.previous.previous.previous.values =
      xs.map (fun x => (gaussianOptimizedSplitCore a x B b).value) := by
  rw [gaussian_controlled_split_array_previous, gaussian_assembly_split_array_previous,
    gaussian_reduction_split_array_previous, gaussian_pi_split_array_previous,
    gaussian_extended_split_array_previous, gaussian_loop_scan_split_array_values]

private theorem primitive_pipeline_reference (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    let padded := Vector.ofFn (fun j : Fin (2 ^ k) =>
      if h : j.val < d + 1 then q.source ⟨j.val, h⟩ else (0, 0))
    (generalFloorParameterFFTPrimitiveRun d t input).primitivePeak =
      max (gaussianFFTPrimitiveLivePositive (2 ^ P.first) k (gaussianFFTDirectStorage P.first k) padded).peak
        (max (gaussianFFTPrimitiveLive (2 ^ P.log) k (gaussianFFTDirectStorage P.log k) (q.logs.map (fun z => z.value))).peak
          (max (gaussianFFTPrimitiveLivePositive (2 ^ P.half) k (gaussianFFTDirectStorage P.half k) q.bins).peak
            (gaussianFFTPrimitiveLive (2 ^ P.last) k (gaussianFFTDirectStorage P.last k) (q.samples.map (fun z => z.value))).peak)) := by
  dsimp only [generalFloorParameterFFTPrimitiveRun]
  rw [gaussian_parameter_scan_value]
  dsimp only [generalFloorPreparedFFTPrimitiveRun, gaussianParameterReference,
    GaussianParameterValues.precisions, generalFloorOptimizedResourceRun]
  simp only [primitive_pipeline_table, gaussian_boundary_pad_values, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, primitive_pipeline_samples,
    gaussian_fft_primitive_previous, gaussian_fft_primitive_positive_previous,
    gaussian_fft_lifetime_previous, gaussian_fft_lifetime_positive_previous,
    Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map, Function.comp_def,
    gaussianScanIntToNat, gaussian_fft_control_positive_value, gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2, primitive_pipeline_counted_table,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]

/-- Every active scalar primitive receives the old generated word audit. -/
theorem gaussian_parameter_fft_primitive_peak (d t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterFFTPrimitiveRun d t input).primitivePeak ≤ (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 := by
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let W := 256 * A
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  let padded := Vector.ofFn (fun j : Fin (2 ^ k) =>
    if h : j.val < d + 1 then q.source ⟨j.val, h⟩ else (0, 0))
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gaussian_sqrt_grid_sufficient d s hd (by dsimp only [s]; omega)).2.1
    change 2 * d < 2 ^ k at h
    omega
  have hdata0 := gaussian_optimized_four_fft_work d k s v (gaussianArrayInput input) hfit hP
  have hdata : GaussianFFTIntegerBounded ((2 : ℤ) ^ P.first) k q.firstTable.table
      (fun j => gaussianScalarConj padded[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.log) k q.logTable.table (fun j => q.logs[j.val].value) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.half) k q.halfTable.table (fun j => gaussianScalarConj q.bins[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.last) k q.lastTable.table (fun j => q.samples[j.val].value) (2 ^ W - 1) := by
    simpa only [padded, Vector.getElem_ofFn, GaussianOptimizedFourFFTWorkBounded] using hdata0
  have htables (b : ℕ) : gaussianFFTTableRead (gaussianFFTDirectStorage b k) =
      (gaussianCountedDirectTable b k).table := by
    rw [(gaussian_fft_direct_storage_correct b k).2, primitive_pipeline_counted_table]
  have ht1 : q.firstTable.table = (gaussianCountedDirectTable P.first k).table := rfl
  have ht2 : q.logTable.table = (gaussianCountedDirectTable P.log k).table := rfl
  have ht3 : q.halfTable.table = (gaussianCountedDirectTable P.half k).table := rfl
  have ht4 : q.lastTable.table = (gaussianCountedDirectTable P.last k).table := rfl
  have h1 := gaussian_fft_primitive_positive_peak (2 ^ P.first) k W
    (gaussianFFTDirectStorage P.first k) padded
    (by simpa only [htables, ht1, Nat.cast_pow, Nat.cast_ofNat] using hdata.1)
  have h2 := gaussian_fft_primitive_peak (2 ^ P.log) k W
    (gaussianFFTDirectStorage P.log k) (q.logs.map (fun z => z.value))
    (by simpa only [htables, ht2, Nat.cast_pow, Nat.cast_ofNat, Vector.getElem_map] using hdata.2.1)
  have h3 := gaussian_fft_primitive_positive_peak (2 ^ P.half) k W
    (gaussianFFTDirectStorage P.half k) q.bins
    (by simpa only [htables, ht3, Nat.cast_pow, Nat.cast_ofNat] using hdata.2.2.1)
  have h4 := gaussian_fft_primitive_peak (2 ^ P.last) k W
    (gaussianFFTDirectStorage P.last k) (q.samples.map (fun z => z.value))
    (by simpa only [htables, ht4, Nat.cast_pow, Nat.cast_ofNat, Vector.getElem_map] using hdata.2.2.2)
  have harg : W + 4 ≤ 260 * A := by dsimp only [W, A]; omega
  have common : 16384 * (W + 4) ^ 2 ≤ (2 : ℕ) ^ 32 * A ^ 2 := by
    have hh := Nat.mul_le_mul_left 16384 (Nat.pow_le_pow_left harg 2)
    norm_num
    nlinarith only [hh, Nat.zero_le (A ^ 2)]
  dsimp only
  rw [primitive_pipeline_reference]
  exact max_le (h1.trans common) (max_le (h2.trans common) (max_le (h3.trans common) (h4.trans common)))

/-- G342: primitive and enclosing-window bounds are for one actual run. -/
theorem gaussian_parameter_fft_primitive_bounds : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let r := generalFloorParameterFFTPrimitiveRun d t input
  r.primitivePeak ≤ (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 ∧
  r.fftWordPeak ≤ 2 * gaussianArrayPayload input + (2 : ℕ) ^ 20 * 2 ^ k * (k + s + v + 16) +
    (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 := by
  intro d t input hd hP
  have hp := gaussian_parameter_fft_primitive_peak d t input hd hP
  have hc := gaussian_parameter_fft_context_peak d t input hd hP
  rw [← gaussian_parameter_fft_primitive_previous] at hc
  dsimp only
  refine ⟨hp, ?_⟩
  rw [gaussian_parameter_fft_primitive_total]
  exact Nat.add_le_add hc hp

/-- G343: unchanged all-circle output and fees, with same-run primitive residency. -/
theorem gaussian_parameter_fft_primitive_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let prim := generalFloorParameterFFTPrimitiveRun d t input
  let ctx := prim.previous
  let live := ctx.previous
  let r := live.previous
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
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
    old.previous.extraCharge + old.parameterCharge + r.previous.previous.previous.previous.previous.piCharge + r.previous.previous.previous.previous.reductionCharge + r.previous.previous.previous.assemblyCharge + r.previous.previous.setupCharge + r.previous.tableCharge + r.boundaryCharge ≤
      (2 : ℕ) ^ 115 * ((gaussianArrayPayload input) ^ 2 + 2 ^ k * (k + s + v + 16) ^ 7) := by
  intro d t input hd hP
  have heq := gaussian_parameter_fft_primitive_previous d t input
  have old := gaussian_parameter_fft_context_certificate d t input hd hP
  rw [← heq] at old
  have hb := gaussian_parameter_fft_primitive_bounds d t input hd hP
  exact ⟨heq, hb.1, hb.2, gaussian_parameter_fft_primitive_total d t input, old⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
