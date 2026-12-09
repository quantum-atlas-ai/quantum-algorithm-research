import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTLifetimePipelineModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTLifetime
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBoundaryPipeline
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Original-input bounds for the four LOCAL FFT vector-residency peaks.
All four calls actually execute the lifetime producer; external live objects
and scalar scratch are not silently included in this local-scope maximum. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem gaussian_prepared_fft_lifetime_previous (d : ℕ) (p : GaussianParameterValues)
    (source : Vector GaussianDyadicScalar (d + 1)) :
    (generalFloorPreparedFFTLifetimeRun d p source).previous = generalFloorPreparedBoundaryRun d p source := by
  dsimp only [generalFloorPreparedFFTLifetimeRun, generalFloorPreparedBoundaryRun]
  simp only [gaussian_fft_lifetime_previous, gaussian_fft_lifetime_positive_previous]

theorem gaussian_parameter_fft_lifetime_previous (d t : ℕ) (input : GaussianDyadicArray d) :
    (generalFloorParameterFFTLifetimeRun d t input).previous = generalFloorParameterBoundaryRun d t input := by
  dsimp only [generalFloorParameterFFTLifetimeRun, generalFloorParameterBoundaryRun]
  rw [gaussian_prepared_fft_lifetime_previous]

/-- G320: arbitrary parameters and zero-degree inputs retain whole records. -/
theorem gaussian_fft_lifetime_pipeline_records :
    (∀ (d : ℕ) (p : GaussianParameterValues) (source : Vector GaussianDyadicScalar (d + 1)),
      (generalFloorPreparedFFTLifetimeRun d p source).previous = generalFloorPreparedBoundaryRun d p source) ∧
    (∀ (d t : ℕ) (input : GaussianDyadicArray d),
      (generalFloorParameterFFTLifetimeRun d t input).previous = generalFloorParameterBoundaryRun d t input) :=
  ⟨gaussian_prepared_fft_lifetime_previous, gaussian_parameter_fft_lifetime_previous⟩

private theorem lifetime_pipeline_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous = gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous, gaussian_pi_fft_storage_previous]

private theorem lifetime_pipeline_counted_table (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1

private theorem lifetime_pipeline_samples (a B b : ℕ) {m : ℕ}
    (xs : Vector GaussianDyadicScalar m) :
    (gaussianControlledSplitArray a B b xs).previous.previous.previous.previous.previous.values =
      xs.map (fun x => (gaussianOptimizedSplitCore a x B b).value) := by
  rw [gaussian_controlled_split_array_previous, gaussian_assembly_split_array_previous,
    gaussian_reduction_split_array_previous, gaussian_pi_split_array_previous,
    gaussian_extended_split_array_previous, gaussian_loop_scan_split_array_values]

private theorem lifetime_pipeline_reference (d t : ℕ) (input : GaussianDyadicArray d) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    let padded := Vector.ofFn (fun j : Fin (2 ^ k) =>
      if h : j.val < d + 1 then q.source ⟨j.val, h⟩ else (0, 0))
    (generalFloorParameterFFTLifetimeRun d t input).fftVectorPeak =
      max (gaussianFFTLifetimePositive (2 ^ P.first) k (gaussianFFTDirectStorage P.first k) padded).peak
        (max (gaussianFFTLifetime (2 ^ P.log) k (gaussianFFTDirectStorage P.log k) (q.logs.map (fun z => z.value))).peak
          (max (gaussianFFTLifetimePositive (2 ^ P.half) k (gaussianFFTDirectStorage P.half k) q.bins).peak
            (gaussianFFTLifetime (2 ^ P.last) k (gaussianFFTDirectStorage P.last k) (q.samples.map (fun z => z.value))).peak)) := by
  dsimp only [generalFloorParameterFFTLifetimeRun]
  rw [gaussian_parameter_scan_value]
  dsimp only [generalFloorPreparedFFTLifetimeRun, gaussianParameterReference,
    GaussianParameterValues.precisions, generalFloorOptimizedResourceRun]
  simp only [lifetime_pipeline_table, gaussian_boundary_pad_values, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, lifetime_pipeline_samples,
    gaussian_fft_lifetime_previous, gaussian_fft_lifetime_positive_previous,
    Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map, Function.comp_def,
    gaussianScanIntToNat, gaussian_fft_control_positive_value, gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2, lifetime_pipeline_counted_table,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]

/-- G321: original input validity discharges all four local work audits. -/
theorem gaussian_parameter_fft_lifetime_peak (d t : ℕ) (input : GaussianDyadicArray d)
    (hd : 0 < d)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    let s := t + 5
    let k := gaussianSqrtGrid d s
    let v := s + (d + 1).size + 2
    (generalFloorParameterFFTLifetimeRun d t input).fftVectorPeak ≤ 32768 * 2 ^ k * (k + s + v + 16) := by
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
    rw [(gaussian_fft_direct_storage_correct b k).2, lifetime_pipeline_counted_table]
  have ht1 : q.firstTable.table = (gaussianCountedDirectTable P.first k).table := rfl
  have ht2 : q.logTable.table = (gaussianCountedDirectTable P.log k).table := rfl
  have ht3 : q.halfTable.table = (gaussianCountedDirectTable P.half k).table := rfl
  have ht4 : q.lastTable.table = (gaussianCountedDirectTable P.last k).table := rfl
  have h1 := gaussian_fft_lifetime_positive_peak_bound (2 ^ P.first) k W
    (gaussianFFTDirectStorage P.first k) padded
    (by simpa only [htables, ht1, Nat.cast_pow, Nat.cast_ofNat] using hdata.1)
  have h2 := gaussian_fft_lifetime_peak_bound (2 ^ P.log) k W
    (gaussianFFTDirectStorage P.log k) (q.logs.map (fun z => z.value))
    (by simpa only [htables, ht2, Nat.cast_pow, Nat.cast_ofNat, Vector.getElem_map] using hdata.2.1)
  have h3 := gaussian_fft_lifetime_positive_peak_bound (2 ^ P.half) k W
    (gaussianFFTDirectStorage P.half k) q.bins
    (by simpa only [htables, ht3, Nat.cast_pow, Nat.cast_ofNat] using hdata.2.2.1)
  have h4 := gaussian_fft_lifetime_peak_bound (2 ^ P.last) k W
    (gaussianFFTDirectStorage P.last k) (q.samples.map (fun z => z.value))
    (by simpa only [htables, ht4, Nat.cast_pow, Nat.cast_ofNat, Vector.getElem_map] using hdata.2.2.2)
  have harg : W + k + 2 ≤ 258 * A := by dsimp only [W, A]; omega
  have common (c : ℕ) (hc : c ≤ 64) : c * 2 ^ k * (W + k + 2) ≤ 32768 * 2 ^ k * A := by
    calc
      _ ≤ 64 * 2 ^ k * (258 * A) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) harg
      _ ≤ _ := by nlinarith only [Nat.zero_le (2 ^ k * A)]
  dsimp only
  rw [lifetime_pipeline_reference]
  exact max_le (h1.trans (common 64 (le_refl _)))
    (max_le (h2.trans (common 32 (by decide)))
      (max_le (h3.trans (common 64 (le_refl _))) (h4.trans (common 32 (by decide)))))


/-- G322: local residency and the unchanged all-circle scan certificate. -/
theorem gaussian_parameter_fft_lifetime_certificate : ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let live := generalFloorParameterFFTLifetimeRun d t input
  let r := live.previous
  let old := r.previous.previous.previous.previous.previous.previous
  let p := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  let q := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput old.previous.previous.previous.previous.previous.output))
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
  have heq := gaussian_parameter_fft_lifetime_previous d t input
  have h := gaussian_parameter_boundary_certificate d t input hd hP
  rw [← heq] at h
  exact ⟨heq, gaussian_parameter_fft_lifetime_peak d t input hd hP, h⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
