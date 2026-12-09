import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeFFTWindowModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreePaidScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFFTContextPipeline
set_option backward.isDefEq.respectTransparency false
/-! Rebuild actual per-call work audits at the paid new grid; canonical old-grid
window theorems cannot be substituted here. All retained fields stay intact. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

private def window_parameters (k s v : ℕ) : GaussianParameterValues :=
  let P := gaussianOptimizedPrecisions k s v
  ⟨s, k, v, P.first, P.log, P.half, P.last, P.last + k⟩

private theorem stored_table (b k : ℕ) :
    (gaussianScanFFTStorage b k).previous.previous = gaussianFFTDirectStorage b k := by
  rw [gaussian_scan_fft_storage_previous, gaussian_pi_fft_storage_previous]
private theorem counted_table (b k : ℕ) :
    (gaussianCountedDirectTable b k).table = gaussianDirectTwiddles b k :=
  (gaussian_counted_direct_table_correct b k).1
private theorem split_samples (a B b : ℕ) {m : ℕ} (xs : Vector GaussianDyadicScalar m) :
    (gaussianControlledSplitArray a B b xs).previous.previous.previous.previous.previous.values =
      xs.map (fun x => (gaussianOptimizedSplitCore a x B b).value) := by
  rw [gaussian_controlled_split_array_previous, gaussian_assembly_split_array_previous,
    gaussian_reduction_split_array_previous, gaussian_pi_split_array_previous,
    gaussian_extended_split_array_previous, gaussian_loop_scan_split_array_values]

private theorem vector_reference (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    let padded := Vector.ofFn (fun j : Fin (2 ^ k) =>
      if h : j.val < d + 1 then q.source ⟨j.val, h⟩ else (0, 0))
    (generalFloorPreparedFFTLifetimeRun d (window_parameters k s v) (gaussianBinarySourceArray d (window_parameters k s v).first input).values).fftVectorPeak =
      max (gaussianFFTLifetimePositive (2 ^ P.first) k (gaussianFFTDirectStorage P.first k) padded).peak
        (max (gaussianFFTLifetime (2 ^ P.log) k (gaussianFFTDirectStorage P.log k) (q.logs.map (fun z => z.value))).peak
          (max (gaussianFFTLifetimePositive (2 ^ P.half) k (gaussianFFTDirectStorage P.half k) q.bins).peak
            (gaussianFFTLifetime (2 ^ P.last) k (gaussianFFTDirectStorage P.last k) (q.samples.map (fun z => z.value))).peak)) := by
  dsimp only [generalFloorPreparedFFTLifetimeRun, window_parameters,
    GaussianParameterValues.precisions, generalFloorOptimizedResourceRun]
  simp only [stored_table, gaussian_boundary_pad_values, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, split_samples,
    gaussian_fft_lifetime_previous, gaussian_fft_lifetime_positive_previous,
    Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map, Function.comp_def,
    gaussianScanIntToNat, gaussian_fft_control_positive_value, gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2, counted_table,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]


private theorem generic_vector_bound (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    (generalFloorPreparedFFTLifetimeRun d (window_parameters k s v) (gaussianBinarySourceArray d (window_parameters k s v).first input).values).fftVectorPeak ≤ 32768 * 2 ^ k * (k + s + v + 16) := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let W := 256 * A
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  let padded := Vector.ofFn (fun j : Fin (2 ^ k) =>
    if h : j.val < d + 1 then q.source ⟨j.val, h⟩ else (0, 0))
  have hdata0 := gaussian_optimized_four_fft_work d k s v (gaussianArrayInput input) hfit hP
  have hdata : GaussianFFTIntegerBounded ((2 : ℤ) ^ P.first) k q.firstTable.table
      (fun j => gaussianScalarConj padded[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.log) k q.logTable.table (fun j => q.logs[j.val].value) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.half) k q.halfTable.table (fun j => gaussianScalarConj q.bins[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.last) k q.lastTable.table (fun j => q.samples[j.val].value) (2 ^ W - 1) := by
    simpa only [padded, Vector.getElem_ofFn, GaussianOptimizedFourFFTWorkBounded] using hdata0
  have htables (b : ℕ) : gaussianFFTTableRead (gaussianFFTDirectStorage b k) =
      (gaussianCountedDirectTable b k).table := by
    rw [(gaussian_fft_direct_storage_correct b k).2, counted_table]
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
  rw [vector_reference]
  exact max_le (h1.trans (common 64 (le_refl _)))
    (max_le (h2.trans (common 32 (by decide)))
      (max_le (h3.trans (common 64 (le_refl _))) (h4.trans (common 32 (by decide)))))
private theorem primitive_reference (d k s v : ℕ) (input : GaussianDyadicArray d) :
    let P := gaussianOptimizedPrecisions k s v
    let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
    let padded := Vector.ofFn (fun j : Fin (2 ^ k) =>
      if h : j.val < d + 1 then q.source ⟨j.val, h⟩ else (0, 0))
    (generalFloorPreparedFFTPrimitiveRun d (window_parameters k s v) (gaussianBinarySourceArray d (window_parameters k s v).first input).values).primitivePeak =
      max (gaussianFFTPrimitiveLivePositive (2 ^ P.first) k (gaussianFFTDirectStorage P.first k) padded).peak
        (max (gaussianFFTPrimitiveLive (2 ^ P.log) k (gaussianFFTDirectStorage P.log k) (q.logs.map (fun z => z.value))).peak
          (max (gaussianFFTPrimitiveLivePositive (2 ^ P.half) k (gaussianFFTDirectStorage P.half k) q.bins).peak
            (gaussianFFTPrimitiveLive (2 ^ P.last) k (gaussianFFTDirectStorage P.last k) (q.samples.map (fun z => z.value))).peak)) := by
  dsimp only [generalFloorPreparedFFTPrimitiveRun, window_parameters,
    GaussianParameterValues.precisions, generalFloorOptimizedResourceRun]
  simp only [stored_table, gaussian_boundary_pad_values, gaussian_binary_source_array_value,
    gaussian_scan_log_array_values, split_samples,
    gaussian_fft_primitive_previous, gaussian_fft_primitive_positive_previous,
    gaussian_fft_lifetime_previous, gaussian_fft_lifetime_positive_previous,
    Vector.getElem_ofFn, Vector.getElem_map, Vector.map_map, Function.comp_def,
    gaussianScanIntToNat, gaussian_fft_control_positive_value, gaussian_fft_control_value,
    (gaussian_fft_direct_storage_correct _ _).2, counted_table,
    gaussian_binary_positive_value, gaussian_binary_fft_value, gaussianBinaryDefectSetup,
    gaussian_binary_defect_core_value, gaussian_binary_half_value, Nat.cast_pow, Nat.cast_ofNat]


private theorem generic_primitive_bound (d k s v : ℕ) (input : GaussianDyadicArray d)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) :
    (generalFloorPreparedFFTPrimitiveRun d (window_parameters k s v) (gaussianBinarySourceArray d (window_parameters k s v).first input).values).primitivePeak ≤ (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 := by
  let P := gaussianOptimizedPrecisions k s v
  let A := k + s + v + 16
  let W := 256 * A
  let q := generalFloorOptimizedResourceRun d k s v (gaussianArrayInput input)
  let padded := Vector.ofFn (fun j : Fin (2 ^ k) =>
    if h : j.val < d + 1 then q.source ⟨j.val, h⟩ else (0, 0))
  have hdata0 := gaussian_optimized_four_fft_work d k s v (gaussianArrayInput input) hfit hP
  have hdata : GaussianFFTIntegerBounded ((2 : ℤ) ^ P.first) k q.firstTable.table
      (fun j => gaussianScalarConj padded[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.log) k q.logTable.table (fun j => q.logs[j.val].value) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.half) k q.halfTable.table (fun j => gaussianScalarConj q.bins[j.val]) (2 ^ W - 1) ∧
    GaussianFFTIntegerBounded ((2 : ℤ) ^ P.last) k q.lastTable.table (fun j => q.samples[j.val].value) (2 ^ W - 1) := by
    simpa only [padded, Vector.getElem_ofFn, GaussianOptimizedFourFFTWorkBounded] using hdata0
  have htables (b : ℕ) : gaussianFFTTableRead (gaussianFFTDirectStorage b k) =
      (gaussianCountedDirectTable b k).table := by
    rw [(gaussian_fft_direct_storage_correct b k).2, counted_table]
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
  rw [primitive_reference]
  exact max_le (h1.trans common) (max_le (h2.trans common) (max_le (h3.trans common) (h4.trans common)))

private theorem footprint_one_envelope (b k A : ℕ) (hb : b ≤ 32 * A)
    (hk : k + 8 ≤ A) :
    gaussianStoredTableFootprint (gaussianScanFFTStorage b k).previous.previous ≤ 128 * 2 ^ k * A := by
  calc
    _ ≤ 2 ^ k * (2 * b + k + 8) := gaussian_stored_table_footprint_bound b k
    _ ≤ 2 ^ k * (128 * A) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private theorem footprint_four_envelope (p : GaussianParameterValues) (A : ℕ)
    (hk : p.k + 8 ≤ A) (hfirst : p.first ≤ 32 * A) (hlog : p.log ≤ 32 * A)
    (hhalf : p.half ≤ 32 * A) (hlast : p.last ≤ 32 * A) :
    gaussianFourStoredTableFootprint p ≤ 512 * 2 ^ p.k * A := by
  have h1 := footprint_one_envelope p.first p.k A hfirst hk
  have h2 := footprint_one_envelope p.log p.k A hlog hk
  have h3 := footprint_one_envelope p.half p.k A hhalf hk
  have h4 := footprint_one_envelope p.last p.k A hlast hk
  unfold gaussianFourStoredTableFootprint
  calc
    _ ≤ (128 * 2 ^ p.k * A + 128 * 2 ^ p.k * A) + 128 * 2 ^ p.k * A + 128 * 2 ^ p.k * A :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
    _ = 512 * 2 ^ p.k * A := by ring


/-- R76/G442: complete frozen scoped residency contract. -/
theorem gram_cauchy_degree_fft_vector_peak :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := gramCauchyDegreeFFTWindowRun d t input
  w.previous.2.2.previous.previous.previous.fftVectorPeak ≤ 32768 * 2 ^ k * (k + s + v + 16) := by
  intro d t input hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gram_cauchy_degree_grid_size d s).2.1
    change 2 * d < 2 ^ k at h
    omega
  change (generalFloorPreparedSetupLiveRun d (gramCauchyDegreePlan d t).value
    (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values).previous.previous.previous.fftVectorPeak ≤ _
  rw [gaussian_prepared_setup_live_previous, gaussian_prepared_fft_primitive_previous,
    gaussian_prepared_fft_context_previous, (gram_cauchy_degree_plan_values d t).2.1]
  exact generic_vector_bound d k s v input hfit hP

/-- R76/G443: complete frozen scoped residency contract. -/
theorem gram_cauchy_degree_fft_table_footprint :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d),
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := gramCauchyDegreeFFTWindowRun d t input
  gaussianFourStoredTableFootprint w.previous.1.value ≤ 512 * 2 ^ k * (k + s + v + 16) := by
  intro d t input
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let A := k + s + v + 16
  change gaussianFourStoredTableFootprint (gramCauchyDegreePlan d t).value ≤ _
  rw [(gram_cauchy_degree_plan_values d t).2.1]
  have he := gaussian_optimized_precision_envelope k s v
  change (window_parameters k s v).first ≤ 32 * A ∧ (window_parameters k s v).log ≤ 32 * A ∧
    (window_parameters k s v).half ≤ 32 * A ∧ (window_parameters k s v).last ≤ 32 * A at he
  exact footprint_four_envelope (window_parameters k s v) A (by dsimp only [window_parameters, A]; omega)
    he.1 he.2.1 he.2.2.1 he.2.2.2

/-- R76/G445: complete frozen scoped residency contract. -/
theorem gram_cauchy_degree_fft_primitive_peak :
    ∀ (d t : ℕ) (input : GaussianDyadicArray d), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖ ≤ 1) →
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let w := gramCauchyDegreeFFTWindowRun d t input
  w.previous.2.2.previous.primitivePeak ≤ (2 : ℕ) ^ 32 * (k + s + v + 16) ^ 2 := by
  intro d t input hd hP
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  have hfit : d + 1 ≤ 2 ^ k := by
    have h := (gram_cauchy_degree_grid_size d s).2.1
    change 2 * d < 2 ^ k at h
    omega
  change (generalFloorPreparedSetupLiveRun d (gramCauchyDegreePlan d t).value
    (gaussianBinarySourceArray d (gramCauchyDegreePlan d t).value.first input).values).previous.primitivePeak ≤ _
  rw [gaussian_prepared_setup_live_previous, (gram_cauchy_degree_plan_values d t).2.1]
  exact generic_primitive_bound d k s v input hfit hP

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
